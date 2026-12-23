import RelrNumber
import RelrStrings
import RelrCorpus

/-!
A small static linker specification for the x86 object corpus. It accepts
one data contribution per object. Only direct absolute word relocations
against the three named definitions in a single input are supported.
The output supplies placement addresses but no relocation decisions.
-/
namespace Relr.Elf.Objects

open Mixed History

private abbrev Check := Except String

private def guardOk (test : Bool) (reason : String) : Check Unit :=
  if test then .ok () else .error reason

structure Section where
  index : Nat
  kind : Nat
  flags : Nat
  start : Nat
  size : Nat
  link : Nat
  info : Nat
  stride : Nat

/-- SHT_CREL uses a byte stream instead of fixed-width ELF rows. -/
def crelKind : Nat := 0x40000014

def Section.relocations (s : Section) := s.kind == 4 || s.kind == 9 || s.kind == crelKind

structure Symbol where
  name : List Nat
  sect : Nat
  info : Nat
  other : Nat
  value : Nat
  size : Nat

def Symbol.binding (s : Symbol) := s.info / 16
def Symbol.kind (s : Symbol) := s.info % 16

structure FileInfo where
  sections : Array Section
  table : Nat
  symbols : Array Symbol

def readSection (b : ByteArray) (w i p : Nat) : Section :=
  let u := number b
  let k := p + 8 + 4*w
  ⟨i, u (p+4) 4, u (p+8) w, u (p+8+2*w) w, u (p+8+3*w) w,
   u k 4, u (k+4) 4, u (k+8+w) w⟩

def stringAt (b : ByteArray) (start stop : Nat) : Check (List Nat) := do
  guardOk (stop ≤ b.size) "string table outside file"
  let some endPos := terminator b start (stop-start) | throw "unterminated symbol name"
  return (List.range (endPos-start)).map fun j => bytes b (start+j)

private def gather (b : ByteArray) (start : Nat) : Nat → List Nat → List Nat
  | 0, out => out
  | n+1, out => gather b start n (bytes b (start+n) :: out)
private theorem gathered (b : ByteArray) (start n : Nat) (out : List Nat) :
    gather b start n out = (List.range n).map (fun j => bytes b (start+j)) ++ out := by
  induction n generalizing out with
  | zero => rfl
  | succ n ih => simp [gather,ih,List.range_succ]
/-- Reads a name in one pass from its end, without a list of positions. -/
def stringDirect (b : ByteArray) (start stop : Nat) : Check (List Nat) := do
  guardOk (stop ≤ b.size) "string table outside file"
  let some endPos := terminator b start (stop-start) | throw "unterminated symbol name"
  return gather b start (endPos-start) []
@[csimp] theorem stringAt_direct : stringAt = stringDirect := by
  funext b start stop
  simp [stringAt,stringDirect,gathered]

def nameAt (b : ByteArray) (strings : Section) (i : Nat) : Check (List Nat) :=
  stringAt b (strings.start + i) (strings.start + strings.size)

def readSymbol (b : ByteArray) (w : Nat) (st strings : Section) (i : Nat) : Check Symbol := do
  let p := st.start + i*(if w == 4 then 16 else 24)
  let info := if w == 4 then p+12 else p+4
  let name ← nameAt b strings (number b p 4)
  return ⟨name,number b (info+2) 2,number b info 1,number b (info+1) 1,
    number b (p+w) w,number b (p+2*w) w⟩

/-- A stripped input may lack a symbol table altogether. No relocation,
group, extended symbol index, dynamic symbol table or sh_link may refer
to a missing table. Section zero may still carry the extended section count
and string table index. -/
def symbolIndependent (s : Section) : Bool :=
  (s.index == 0 || s.link == 0) && s.kind != 2 && !s.relocations && s.kind != 11 &&
    s.kind != 17 && s.kind != 18

/- ELF64 extended section numbering. Keep reserved *symbol* values
above the whole range of physical section indices. An escape entry
referring to section 0xfff1 denotes real storage, not SHN_ABS. -/
def sectionCount (b : ByteArray) :=
  let n := number b 60 2
  if n == 0 then number b (number b 40 8 + 32) 8 else n

def sectionNames (b : ByteArray) :=
  let n := number b 62 2
  if n == 0xffff then number b (number b 40 8 + 40) 4 else n

def directoryEncoding (b : ByteArray) :=
  let p := number b 40 8
  let n := sectionCount b
  let names := sectionNames b
  (if n ≥ 0xff00 then number b 60 2 == 0 else number b 60 2 == n && number b (p+32) 8 == 0) &&
    (if names ≥ 0xff00 then number b 62 2 == 0xffff else number b 62 2 == names && number b (p+40) 4 == 0) &&
    names < n

def indexTable (b : ByteArray) (sections : Array Section) (st : Section) :
    Check (Option Section) := do
  let tables := sections.toList.filter (·.kind == 18)
  if tables.isEmpty then return none
  let [t] := tables | throw "multiple extended symbol index tables"
  guardOk (t.link == st.index && t.info == 0 && t.flags == 0 &&
    t.stride == 4 && t.size == st.size / 24 * 4 &&
    t.start % 4 == 0 && t.start + t.size ≤ b.size &&
    number b (number b 40 8 + 64*t.index + 48) 8 == 4) "invalid extended symbol index table"
  return some t

def resolveIndex (b : ByteArray) (extra : Option Section) (i raw : Nat) : Check Nat := do
  let large := extra.elim 0 fun t => number b (t.start + 4*i) 4
  if raw == 0xffff then
    guardOk (large ≥ 0xff00 && large < sectionCount b) "invalid SHN_XINDEX section"
    return large
  guardOk (large == 0) "unexpected extended symbol index"
  if raw < 0xff00 then
    guardOk (raw < sectionCount b) "direct symbol section out of range"
    return raw
  -- SHN_X86_64_LCOMMON is processor-specific, even when a different
  -- architecture uses the same generic ELF64 record layout.
  guardOk (raw == 0xfff1 || raw == 0xfff2 || (raw == 0xff02 && number b 18 2 == 62))
    "unsupported reserved symbol index"
  return 0x100000000 + raw

def indexedSymbol (b : ByteArray) (st strings : Section) (extra : Option Section) (i : Nat) :
    Check Symbol := do
  let sym ← readSymbol b 8 st strings i
  return {sym with sect := ← resolveIndex b extra i sym.sect}

def indexedSymbols (b : ByteArray) (sections : Array Section) (st strings : Section) :
    Check (List Symbol) := do
  let extra ← indexTable b sections st
  (List.range (st.size/24)).mapM (indexedSymbol b st strings extra)

/-- Use the same logical section numbers for static inputs and outputs.
ELF fields in the raw reader and dynamic symbol tables stay unmodified. -/
def indexedFile (kind : Nat) := kind == 1 || kind == 2

def readInfoFor (w kind machine : Nat) (b : ByteArray) (tableKind := 2) : Except String FileInfo := do
  let u := number b
  let small := w == 4
  let eh := if small then 52 else 64
  let sh := if small then 40 else 64
  let sy := if small then 16 else 24
  guardOk ((w == 4 || w == 8) && b.size ≥ eh && u 0 4 == 0x464c457f &&
    u 4 1 == w/4 && u 5 2 == 0x101 && u 16 2 == kind &&
    u 18 2 == machine && u 20 4 == 1 &&
    u (eh-12) 2 == eh && u (eh-6) 2 == sh)
    (if machine == 3 || machine == 62 then "expected x86 ELF" else "unexpected ELF format or machine")
  let start := u (24+2*w) w
  let n := if small then u (eh-4) 2 else sectionCount b
  let indexed := w == 8 && indexedFile kind && tableKind == 2
  guardOk (n > 0 && n < 0x100000000 && start ≥ eh && start + sh*n ≤ b.size &&
    (if indexed then directoryEncoding b else n < 0xff00 && n == u (eh-4) 2)) "section headers"
  let sections := (List.range n).toArray.map fun i => readSection b w i (start+i*sh)
  if kind == 1 then
    guardOk (sections.toList.all fun s =>
      if s.index == 0 then s.kind == 0 else
        s.kind != 0 && (s.kind == 8 || s.start + s.size ≤ b.size)) "invalid input section extent"
  if kind == 1 && w == 8 && tableKind == 2 && sections.toList.all symbolIndependent then
    guardOk (u (start+24) 8 == 0 && u (start+32) 8 ≤ b.size && u (start+44) 4 == 0 &&
      sections[u (start+40) 4]?.any (fun s => s.start+s.size ≤ b.size))
      "invalid null section of symbol-free object"
    return ⟨sections,0,#[]⟩
  let [st] := sections.toList.filter (fun s => s.kind == tableKind) | throw "expected one symbol table"
  let some strings := sections[st.link]? | throw "string table index"
  guardOk (st.stride == sy && st.size % sy == 0 && st.start + st.size ≤ b.size &&
    strings.kind == 3 && strings.start + strings.size ≤ b.size) "bad symbol or string table"
  let parser := if indexed then indexedSymbols b sections st strings
    else (List.range (st.size / sy)).mapM (readSymbol b w st strings)
  let syms ← parser
  return ⟨sections,st.index,syms.toArray⟩

def readInfoAs (w kind : Nat) (b : ByteArray) : Except String FileInfo :=
  readInfoFor w kind (if w == 4 then 3 else 62) b

private def readInfo (w : Nat) (input : Bool) (b : ByteArray) : Check FileInfo :=
  readInfoAs w (if input then 1 else 3) b

private def ascii (s : String) := s.toList.map Char.toNat

private def definition (file : FileInfo) (name : String) : Check Symbol := do
  let key := ascii name
  let [sym] := file.symbols.toList.filter (fun s => s.name == key) | throw s!"ambiguous or missing {name}"
  guardOk (sym.sect > 0 && sym.sect < file.sections.size) s!"undefined {name}"
  return sym

private def targets := ["target", "pivot", "tail"]

private def contributions := ["odd", "north", "east", "south", "west"]

/-- Static source value, independent of the packed convention. The REL
word or RELA addend is kept separate from the symbol's link address. -/
structure Slot where
  site : Nat
  symbol : Option Nat
  addend : Nat
  deriving Repr

private def records (b : ByteArray) (w : Nat) (file : FileInfo) (data : Section)
    (addresses : List (List Nat × Nat)) : Check (List (Nat × Nat × Nat)) := do
  let rs := file.sections.toList.filter fun s => (s.kind == 4 || s.kind == 9) && s.info == data.index
  if rs.isEmpty then return []
  let [r] := rs | throw "multiple input relocation sections"
  let stride := if w == 4 then 8 else 24
  guardOk (r.kind == (if w == 4 then 9 else 4) && r.stride == stride &&
    r.size % stride == 0 && r.start + r.size ≤ b.size && r.link == file.table) "bad static relocation table"
  let mut result := []
  for i in [:r.size / stride] do
    let p := r.start + i*stride
    let offset := number b p w
    let info := number b (p+w) w
    let radix := if w == 4 then 256 else 2^32
    -- R_386_32 and R_X86_64_64 both have type number one.
    guardOk (offset + w ≤ data.size && info % radix == 1) "expected absolute data relocation"
    let some sym := file.symbols[info / radix]? | throw "relocation symbol index"
    guardOk (sym.binding == 1 || sym.binding == 2) "expected external symbol"
    let some value := addresses.lookup sym.name | throw "unknown relocation target"
    let addend := if w == 4 then number b (data.start + offset) w else number b (p+2*w) w
    result := (offset, value, addend) :: result
  return result.reverse

/-- The address-free contribution of one word from an input section.
A symbol is represented by its offset from the input anchor. -/
structure Recipe where
  label : String
  offset : Nat
  displacement : Option Nat
  addend : Nat

private def slots (w : Nat) (b : ByteArray) (info : FileInfo) (label : String)
    (addresses : List (List Nat × Nat)) : Check (List Recipe) := do
  let site ← definition info label
  let [data] := info.sections.toList.filter (fun s => s.size > 0 && (s.flags &&& 3) == 3)
    | throw "expected one nonempty writable contribution"
  guardOk (site.binding == 1 && site.sect == data.index && data.kind == 1 &&
    data.flags == 3 && data.start + data.size ≤ b.size &&
    site.value + site.size ≤ data.size && site.size > 0 && site.size % w == 0) "invalid object data extent"
  let mut relocations ← records b w info data addresses
  let mut result := []
  for i in [:site.size / w] do
    let offset := site.value + i*w
    if let (p, v, a) :: tail := relocations then
      if p == offset then
        result := Recipe.mk label (i*w) (some v) a :: result
        relocations := tail
        continue
    result := Recipe.mk label (i*w) none (number b (data.start + offset) w) :: result
  guardOk relocations.isEmpty "unmatched static relocation"
  return result.reverse

structure Plan where
  symbols : List (List Nat × Nat)
  recipes : List Recipe

/-- Derive static addends, references and displacements solely from the
ET_REL inputs. All target symbols live in one read-only contribution. -/
def plan (w : Nat) (inputs : List ByteArray) : Check Plan := do
  guardOk (inputs.length == contributions.length) "expected five objects"
  let files ← inputs.mapM (readInfo w true)
  let some owner := files[1]? | throw "missing definition object"
  let original ← definition owner "target"
  let some ro := owner.sections[original.sect]? | throw "definition section"
  let some obj := inputs[1]? | throw "missing definition bytes"
  guardOk (ro.kind == 1 && ro.flags == 2 && ro.start + ro.size ≤ obj.size) "expected read-only definitions"
  for name in targets ++ contributions do
    let key := ascii name
    let defs := files.flatMap fun info => info.symbols.toList.filter (fun s => s.name == key && s.sect != 0)
    guardOk (defs.length == 1) "conflicting or missing definitions"
  let mut displacements := []
  for name in targets do
    let sym ← definition owner name
    guardOk (sym.sect == original.sect && original.value ≤ sym.value && sym.value < ro.size &&
      sym.binding == (if name == "pivot" then 2 else 1)) "wrong input definition"
    displacements := (ascii name, sym.value - original.value) :: displacements
  let mut groups := []
  for input in inputs, info in files, label in contributions do
    let row ← slots w input info label displacements
    groups := row :: groups
  return ⟨displacements, groups.reverse.flatten⟩

private def positions (w : Nat) (b : ByteArray) (p : Plan) : Check (Nat × (String → Nat)) := do
  let output ← readInfo w false b
  let anchor := (← definition output "target").value
  for name in targets do
    let some displacement := p.symbols.lookup (ascii name) | throw "missing input definition"
    let address := (← definition output name).value
    guardOk (address == anchor + displacement) "changed definition spacing"
  let mut bases := []
  for label in contributions do
    bases := (label, (← definition output label).value) :: bases
  return (anchor, fun label => (bases.lookup label).getD 0)

def Recipe.place (anchor : Nat) (base : String → Nat) (r : Recipe) : Slot :=
  ⟨base r.label + r.offset, r.displacement.map (anchor + ·), r.addend⟩

def inputWidth (inputs : List ByteArray) : Nat :=
  if inputs.head?.map (fun b => bytes b 4) == some 1 then 4 else 8

/-- Output placements are used only after computing the input plan. -/
def resolve (w : Nat) (b : ByteArray) (inputs : List ByteArray) : Check (Nat × List Slot) :=
  if w != inputWidth inputs then .error "different object width" else
    match plan w inputs with
    | .error reason => .error reason
    | .ok p =>
      match positions w b p with
      | .error reason => .error reason
      | .ok (anchor, base) => .ok (anchor, p.recipes.map (Recipe.place anchor base))

def Slot.request (w : Nat) (packed : Bool) (s : Slot) : Field :=
  match s.symbol with
  | none => ⟨s.site, .fixed, s.addend⟩
  | some v => ⟨s.site, if packed && s.site % 2 == 0 then .implicit else .explicit,
      (v + s.addend) % modulus w⟩

def Slot.runtime (w bias : Nat) (s : Slot) :=
  match s.symbol with
  | none => s.addend
  | some v => (bias + v + s.addend) % modulus w

/-- Check the association supplied by the generator against the actual
assembled objects, including the constants and the odd control word. -/
def auditObjects (b : ByteArray) (inputs : List ByteArray) (fs : List Field)
    (present strict : Bool) (anchor : Nat) : Except String (Parsed × List Observation) :=
  match auditSource b fs present strict anchor with
  | .error reason => .error reason
  | .ok (e, out) =>
    match resolve e.width b inputs with
    | .error reason => .error reason
    | .ok (origin, source) =>
      if origin = anchor ∧ source.map (Slot.request e.width present) = fs then .ok (e, out)
      else .error "different input object fields"

private def asRead (w : Nat) (packed : Bool) (s : Slot) : Field :=
  let f := s.request w packed
  if w == 4 && f.kind == .explicit then { f with kind := .implicit } else f

private theorem slot_spec (s : Slot) (w bias : Nat) (packed : Bool) :
    let f := asRead w packed s
    f.site = s.site ∧ (if f.kind = .fixed then 0 else 1) =
      (if s.symbol.isSome then 1 else 0) ∧ intended w bias f = s.runtime w bias := by
  cases s with
  | mk p v a =>
    cases v with
    | none => simp [asRead, Slot.request, intended, Slot.runtime]
    | some v =>
      have arith : ((v + a) % modulus w + bias) % modulus w = (bias + v + a) % modulus w := by
        rw [Nat.mod_add_mod, Nat.add_comm (v+a) bias, Nat.add_assoc]
      simp only [asRead, Slot.request, intended, Slot.runtime]
      split <;> split <;> simp [arith]

/-- For every source slot extracted from the original objects, the
loaded word equals the original constant or the relocated symbol plus
its original addend. This holds for any interleaving of both tables,
including when static input and final dynamic relocation types differ. -/
theorem object_sound {b : ByteArray} {inputs : List ByteArray} {fs : List Field}
    {present strict : Bool} {anchor : Nat} {e : Parsed} {out : List Observation}
    (accepted : auditObjects b inputs fs present strict anchor = .ok (e, out)) :
    auditSource b fs present strict anchor = .ok (e, out) ∧
    ∃ source, resolve e.width b inputs = .ok (anchor, source) ∧
      source.map (Slot.request e.width present) = fs ∧
      ∀ bias ops, ops.Perm e.ops → ∀ s ∈ source,
        peek e.width (loaded b e bias ops) s.site = s.runtime e.width bias ∧
        visits ops s.site = if s.symbol.isSome then 1 else 0 := by
  unfold auditObjects at accepted
  cases ha : auditSource b fs present strict anchor with
  | error reason => rw [ha] at accepted; contradiction
  | ok pair =>
    obtain ⟨img, vals⟩ := pair
    simp only [ha] at accepted
    cases hr : resolve img.width b inputs with
    | error reason => rw [hr] at accepted; contradiction
    | ok data =>
      obtain ⟨origin, source⟩ := data
      simp only [hr] at accepted
      split at accepted
      · rename_i h
        obtain ⟨rfl, eq⟩ := h
        cases accepted
        refine ⟨rfl, source, hr, eq, ?_⟩
        intro bias ops perm s hs
        have result := ((source_sound ha).2 bias ops perm).1
        have physicalOrder : (physical fs).Perm fs := List.mergeSort_perm _ _
        have member : s.request e.width present ∈ physical fs :=
          physicalOrder.mem_iff.mpr (by rw [← eq]; exact List.mem_map_of_mem hs)
        have norm : asRead e.width present s ∈ normalize e.width (physical fs) :=
          List.mem_map_of_mem member
        obtain ⟨site, count, value⟩ := slot_spec s e.width bias present
        have val := result.values _ norm
        have n := result.counts _ norm
        rw [site, value] at val
        rw [site, count] at n
        exact ⟨val, n⟩
      · contradiction


def Recipe.sample (w : Nat) (r : Recipe) : Observation :=
  match r.displacement with
  | none => (0, r.addend)
  | some d => (1, (d + r.addend) % modulus w)

theorem place_signature (w : Nat) (hw : w = 4 ∨ w = 8) (anchor : Nat)
    (base : String → Nat) (packed : Bool) (rs : List Recipe) :
    signature w anchor ((rs.map (Recipe.place anchor base)).map (Slot.request w packed)) =
      rs.map (Recipe.sample w) := by
  simp only [signature, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro r _
  cases r with
  | mk name offset v addend =>
    cases v with
    | none => simp [Recipe.place, Slot.request, Recipe.sample]
    | some d =>
      have eq := displacement w hw (d + addend) 0 anchor
      simp only [Nat.zero_add, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right] at eq
      rw [Nat.add_comm (d + addend) anchor, ← Nat.add_assoc] at eq
      simp only [Recipe.place, Slot.request, Recipe.sample, Option.map_some]
      have ne : (if packed && (base name + offset) % 2 == 0 then
          Kind.implicit else Kind.explicit) ≠ Kind.fixed := by split <;> decide
      erw [ite_eq_right ne,eq]

/-- The entire comparison vector can be computed without any output
file, using only the original input object bytes. -/
theorem object_prediction {b : ByteArray} {inputs : List ByteArray} {fs : List Field}
    {present strict : Bool} {anchor : Nat} {e : Parsed} {out : List Observation}
    (accepted : auditObjects b inputs fs present strict anchor = .ok (e, out)) :
    ∃ p, plan (inputWidth inputs) inputs = .ok p ∧
      out = p.recipes.map (Recipe.sample (inputWidth inputs)) := by
  obtain ⟨audited, source, ok, req, _⟩ := object_sound accepted
  have sig : out = signature e.width anchor fs := by
    unfold auditSource at audited
    split at audited
    · contradiction
    · cases audited; rfl
  rw [sig, ← req]
  unfold resolve at ok
  split at ok
  · contradiction
  · rename_i h
    have width : e.width = inputWidth inputs := by simpa using h
    rw [width] at ok ⊢
    cases hp : plan (inputWidth inputs) inputs with
    | error reason => rw [hp] at ok; contradiction
    | ok p =>
      simp only [hp] at ok
      split at ok
      · contradiction
      · cases ok
        have hw : inputWidth inputs = 4 ∨ inputWidth inputs = 8 := by
          unfold inputWidth
          split <;> simp
        exact ⟨p, rfl, place_signature _ hw _ _ _ _⟩

/-- Any two accepted outputs from identical inputs have the same
observations in source order. No signature equality, width, order,
placement, packing or bias relation is required of the outputs. -/
theorem object_equivalent {b c : ByteArray} {inputs : List ByteArray}
    {e d : Parsed} {fs gs : List Field} {p q s t : Bool}
    {a z : Nat} {x y : List Observation}
    (left : auditObjects b inputs fs p s a = .ok (e, x))
    (right : auditObjects c inputs gs q t z = .ok (d, y))
    (bias₁ bias₂ : Nat) {xs ys : List Action} (hx : xs.Perm e.ops) (hy : ys.Perm d.ops) :
    observe b e a bias₁ xs (fs.map Field.site) = observe c d z bias₂ ys (gs.map Field.site) := by
  have compare := source_equivalent (object_sound left).1 (object_sound right).1 bias₁ bias₂ hx hy
  obtain ⟨l, hl, rfl⟩ := object_prediction left
  obtain ⟨r, hr, rfl⟩ := object_prediction right
  rw [hl] at hr
  cases hr
  exact compare.mpr rfl

end Relr.Elf.Objects
