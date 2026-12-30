import LinkReferenceEntityImage

/-! Names that stand for places in the image, such as _end. Linkers agree
about what each name is for, not about its exact value. GNU ld, LLD and
Bald align __bss_start to the first zero-filled section, the reference does
not. Any value that serves the purpose is accepted here. -/
namespace LinkReference.Named
open LinkObjects LinkPlan LinkResolve Relr.Elf

/-- Like Boundaries.supply, with the values chosen by the linker. -/
def supply (r : Request) (xs : List Boundaries.Symbol) (value : Boundaries.Symbol → Nat) : Request :=
  { r with options := { r.options with
    definitions := r.options.definitions ++ xs.map fun s => ⟨s.name,value s,none⟩
    markers := xs.filterMap Boundaries.marker? ++ r.options.markers
    hidden := if xs.any (fun s => s.name.bytes == Boundaries.dsoHandle.name.bytes) then
      Boundaries.dsoHandle.name.bytes :: r.options.hidden else r.options.hidden } }

theorem supply_value (r : Request) (xs : List Boundaries.Symbol) (ps : List Program) :
    Boundaries.supply r xs ps = supply r xs fun s => Boundaries.value ps s.kind := rfl

/-- The names that one link defines, with their values. -/
structure Choice where
  symbols : List Boundaries.Symbol := []
  value : Boundaries.Symbol → Nat := fun _ => 0
  /-- __start_ and __stop_ of sections in the image. -/
  bounds : List SectionBounds.Binding := []
  /-- The same for sections that no live code asks for or that do not exist. -/
  omitted : List SectionBounds.Edge := []
  /-- A weak use of _DYNAMIC. A static image has no dynamic table. -/
  dynamic : Bool := false

def Choice.sections (c : Choice) (r : Request) : Request :=
  SectionBounds.supply (WeakDynamic.supply r c.dynamic) c.omitted c.bounds

def Choice.request (c : Choice) (r : Request) : Request := supply (c.sections r) c.symbols c.value

/-- The choice defines exactly the names that the selected inputs use and
do not define, and it changes no selection. -/
inductive Resolves (r : Request) (c : Choice) : Job → Prop
  | intro {ms i ps a ms' i' ps' a' j} :
      r.members = .ok ms → decodeWith r.regular ms r.options .reference = .ok (i,ps,a) →
      c.dynamic = WeakDynamic.missing r.options i →
      (let es := SectionBounds.requests r.options i ps
       let enabled := SectionBounds.active r i ps es
       c.bounds.map SectionBounds.Binding.edge = enabled ∧
       c.omitted = (es.filter fun s => !enabled.any fun e => e.name.bytes == s.name.bytes) ++
         SectionBounds.Absent.find r.options i ps es) →
      (c.sections r).members = .ok ms' →
      decodeWith r.regular ms' (c.sections r).options .reference = .ok (i',ps',a') →
      -- The first names change no selection either, and each stands for the sections of its edge.
      (select i').map Object.fileSlot = (select i).map Object.fileSlot →
      (∀ x ∈ c.bounds, x.target.bases.map Prod.fst = x.edge.ids) →
      c.symbols = Boundaries.missing (c.sections r) i' ps' →
      decodedJob (c.request r) = .ok j →
      (select j.source.input).map Object.fileSlot = (select i).map Object.fileSlot →
      Resolves r c j

/-- One output section of GNU ld's built-in script. Bald also collects a few names of old compilers and other machines.
A linker can keep any of them apart. -/
structure Collected where
  name : String
  /-- Execute (4) and write (1). Assemblers add empty sections of these names
  to every object, so the output section always has these flags. -/
  flags : Nat
  /-- Names that stand alone or in front of a dot. -/
  names : List String
  /-- Names that stand alone. -/
  alone : List String := []
  /-- What a name can start with. -/
  starts : List String := []

/-- The first match counts. -/
def collected : List Collected :=
  [⟨".text",4,[".text",".gnu.linkonce.t"],[".stub"],[]⟩,
   ⟨".rodata",0,[".rodata",".gnu.linkonce.r"],[],[]⟩,
   ⟨".data.rel.ro",1,[".data.rel.ro",".gnu.linkonce.d.rel.ro"],[],[]⟩,
   ⟨".data",1,[".data",".gnu.linkonce.d",".gnu.linkonce.s"],[],[]⟩,
   ⟨".bss",1,[".bss",".gnu.linkonce.b",".gnu.linkonce.sb"],[],[]⟩,
   ⟨".tdata",1,[".tdata",".gnu.linkonce.td"],[],[]⟩,
   ⟨".tbss",1,[".tbss",".gnu.linkonce.tb"],[".tcommon"],[]⟩,
   ⟨".init_array",1,[".init_array",".ctors"],[],[]⟩,
   ⟨".fini_array",1,[".fini_array",".dtors"],[],[]⟩,
   ⟨".gcc_except_table",0,[".gcc_except_table"],[],[]⟩,
   ⟨".ldata",1,[".ldata",".gnu.linkonce.l"],[],[]⟩,
   ⟨".lrodata",0,[".lrodata",".gnu.linkonce.lr"],[],[]⟩,
   ⟨".lbss",1,[".lbss",".gnu.linkonce.lb"],["LARGE_COMMON"],[]⟩,
   ⟨".srodata",0,[".srodata"],[],[]⟩,
   ⟨".gnu_extab",0,[],[],[".gnu_extab"]⟩,
   ⟨".ARM.exidx",0,[".gnu.linkonce.armexidx"],[],[".ARM.exidx"]⟩,
   ⟨".ARM.extab",0,[".gnu.linkonce.armextab"],[],[".ARM.extab"]⟩,
   ⟨".debug_info",0,[".gnu.linkonce.wi"],[],[]⟩,
   ⟨".debug_line",0,[],[".debug_line_end"],[".debug_line."]⟩]

def collector (name : List Nat) : Option Collected :=
  collected.find? fun r =>
    (r.names.any fun n => name == LinkReserved.ascii n || (LinkReserved.ascii (n ++ ".")).isPrefixOf name) ||
      (r.alone.any fun n => name == LinkReserved.ascii n) || r.starts.any fun n => (LinkReserved.ascii n).isPrefixOf name

/-- The output section of an input section. Other names are their own. -/
def outputName (name : List Nat) : List Nat := ((collector name).map fun r => LinkReserved.ascii r.name).getD name

/-- The file stores these bytes. -/
def Filed (ps : List Program) (start size : Nat) : Prop :=
  ∃ h ∈ ps, h.segment.kind = 1 ∧ h.segment.vaddr ≤ start ∧ start + size ≤ h.segment.vaddr + h.segment.filesz

instance (ps start size) : Decidable (Filed ps start size) := by unfold Filed; infer_instance

/-- A program can clear everything from `v` to `_end`. Data with contents ends before `v`, except in `.bss`, where it would be lost. Zero-filled
`.bss` starts after `v`, unless the file stores it. Other zero-filled data can lie on both sides. -/
def Divides (j : Job) (l : Layout) (ps : List Program) (v : Nat) : Prop :=
  ∀ p ∈ j.parts, partPermissions p = 6 ∧ 0 < p.size ∧ isTls p.flags = false ∧ p.block.unwind = false →
    let bss := outputName p.name = LinkReserved.ascii ".bss"
    if p.zeroFill then bss → v ≤ (atId l p.block.id).address ∨ Filed ps (atId l p.block.id).address p.size
    else (atId l p.block.id).address + p.size ≤ v ∨ bss

instance (j l ps v) : Decidable (Divides j l ps v) := by unfold Divides; infer_instance

/-- Without writable data, GNU ld starts an empty data segment on the page after the last contents, as far
into it. The names can lie there. -/
def spare (j : Job) : Nat :=
  if j.parts.any fun p => partPermissions p == 6 && decide (0 < p.size) && !isTls p.flags then 0 else 4096

/-- A part with a place of its own. Linkers can merge strings and constants, and rewrite unwind records. `.tbss` takes no memory. -/
def rests (p : Part) : Bool :=
  decide (0 < p.size) && p.flags &&& 16 == 0 && !p.block.unwind && !(isTls p.flags && p.zeroFill)

/-- All parts end before `v`, or only the code. -/
def Past (j : Job) (l : Layout) (code : Bool) (v : Nat) : Prop :=
  ∀ p ∈ j.parts, rests p = true → (code = true → p.flags &&& 4 ≠ 0) → (atId l p.block.id).address + p.size ≤ v

instance (j l code v) : Decidable (Past j l code v) := by unfold Past; infer_instance

/-- What the names are good for. A segment can end later than its contents, where an aligned section without contents or the end of
RELRO follows them. Then `etext` and `_end` can lie in between. -/
def Serves (j : Job) (l : Layout) (ps : List Program) (k : Boundaries.Kind) (v : Nat) : Prop :=
  let last := Boundaries.value ps .memoryEnd
  match k with
  | .header => v = Boundaries.value ps k
  | .textEnd => v = Boundaries.value ps k ∨ Past j l true v ∧ v ≤ Boundaries.value ps k
  | .dataEnd | .bssStart => Divides j l ps v ∧ v ≤ up last + spare j
  | .memoryEnd => (last ≤ v ∨ Past j l false v) ∧ v ≤ up last + spare j
  -- Only the length of an empty range matters, see Together.
  | .empty _ | .iplt _ => v < 2^47

instance (j l ps k v) : Decidable (Serves j l ps k v) := by
  unfold Serves
  cases k <;> infer_instance

/-- Both ends of one empty range. -/
def paired : Boundaries.Kind → Boundaries.Kind → Bool
  | .empty x, .empty y => decide (x.family = y.family)
  | .iplt _, .iplt _ => true
  | _, _ => false

/-- The parts lie from start to stop with no gaps besides alignment. -/
def Packed (l : Layout) : Nat → List Part → Nat → Prop
  | start, [], stop => start = stop
  | start, p :: ps, stop =>
    (atId l p.block.id).address = Packing.roundTo (max 1 p.alignment) start ∧
      Packed l ((atId l p.block.id).address + p.size) ps stop

instance decidePacked (l : Layout) : (start : Nat) → (ps : List Part) → (stop : Nat) →
    Decidable (Packed l start ps stop)
  | start, [], stop => inferInstanceAs (Decidable (start = stop))
  | _, p :: ps, stop =>
    have := decidePacked l ((atId l p.block.id).address + p.size) ps stop
    inferInstanceAs (Decidable (_ ∧ _))

def usual (name : List Nat) : Nat := ((collector name).map Collected.flags).getD 0

/-- The output sections that GNU ld's built-in script fills with inputs of any type. -/
def listed : List String :=
  [".text",".data",".data1",".data.rel.ro",".rodata",".rodata1",".tdata",".tbss",".bss",".srodata",".ldata",
   ".lrodata",".lbss",".init_array",".fini_array",".preinit_array",".gcc_except_table"]

def mixed (name : List Nat) : Bool := listed.any fun n => outputName name == LinkReserved.ascii n

/-- The parts share an output section in GNU ld. Notes and zero-filled data
called `.foo` do not go to the same `.foo` as other data. `SHF_EXCLUDE` and
`SHF_GNU_MBIND` also set inputs apart. LLD has only one `.foo`. -/
def together (p q : Part) : Bool :=
  outputName q.name == outputName p.name &&
    (mixed p.name || (q.note == p.note && q.zeroFill == p.zeroFill && q.flags &&& 0x81000000 == p.flags &&& 0x81000000))

/-- The inputs that share the output section of the first one. It can be empty. -/
def leading : List Part → List Part
  | [] => []
  | p :: ps => (p :: ps).filter (together p)

/-- A program can walk inputs of the section between the two names: all of them, as in LLD, or
those in the first output section of this name, as in GNU ld. The linker chooses their order. -/
def Spans (j : Job) (l : Layout) (x : SectionBounds.Binding) : Prop :=
  let ps := j.parts.filter fun p => x.edge.ids.contains p.block.id
  ∃ qs start stop, (qs.Perm ps ∨ qs.Perm (leading ps)) ∧
    (∀ p ∈ qs, start % max 1 p.alignment = 0) ∧ Packed l start qs stop ∧
    x.target.value = (if x.edge.stop then stop else start) ∧
    x.target.bases = x.edge.ids.map fun id => (id,(atId l id).address)

/-- Every value serves its purpose in the image with these segments. -/
def Placed (c : Choice) (j : Job) (l : Layout) (ps : List Program) : Prop :=
  (∀ s ∈ c.symbols, Boundaries.defined ps s = true ∧ Serves j l ps s.kind (c.value s)) ∧
  (∀ s ∈ c.symbols, ∀ t ∈ c.symbols, paired s.kind t.kind = true → c.value s = c.value t) ∧
  ∀ x ∈ c.bounds, Spans j l x

/-- Only the loadable segments matter. -/
theorem Placed.loads {c j l ps qs} (same : ps.filter (·.segment.kind == 1) = qs.filter (·.segment.kind == 1))
    (ok : Placed c j l ps) : Placed c j l qs := by
  have nested (xs : List Program) (f : Program → Bool) :
      (xs.filter (·.segment.kind == 1)).filter f = xs.filter fun p => p.segment.kind == 1 && f p := by
    rw [List.filter_filter]
    congr 1
    funext p
    exact Bool.and_comm ..
  have header : EmptyArrays.headerLoad ps = EmptyArrays.headerLoad qs := by
    have step (xs : List Program) : EmptyArrays.headerLoad xs =
        (xs.filter (·.segment.kind == 1)).find? fun p => p.segment.offset == 0 && p.segment.filesz ≥ 64 := by
      unfold EmptyArrays.headerLoad
      rw [List.find?_filter]
      congr 1
      funext p
      apply Bool.eq_iff_iff.mpr
      simp [and_assoc]
    rw [step,step,same]
  have live : (ps.filter fun p => p.segment.kind == 1 && p.segment.memsz != 0) =
      qs.filter fun p => p.segment.kind == 1 && p.segment.memsz != 0 := by
    rw [← nested,← nested,same]
  have value (k : Boundaries.Kind) : (match k with | .empty _ | .iplt _ => False | _ => True) →
      Boundaries.value ps k = Boundaries.value qs k := by
    intro simple
    cases k <;> first | exact simple.elim | simp only [Boundaries.value,header,live]
  have filed (start size : Nat) : Filed ps start size ↔ Filed qs start size := by
    have only (xs : List Program) : Filed xs start size ↔ ∃ h ∈ xs.filter (·.segment.kind == 1),
        h.segment.vaddr ≤ start ∧ start + size ≤ h.segment.vaddr + h.segment.filesz := by
      simp [Filed,List.mem_filter,and_assoc]
    rw [only,only,same]
  have divides (v : Nat) : Divides j l ps v ↔ Divides j l qs v := by simp only [Divides,filed]
  refine ⟨fun s m => ?_,ok.2⟩
  obtain ⟨here,serves⟩ := ok.1 s m
  constructor
  · rw [← here]
    unfold Boundaries.defined
    rw [header]
  · unfold Serves at serves ⊢
    rw [← value .memoryEnd trivial]
    cases h : s.kind <;> simp only [h] at serves ⊢ <;>
      first | exact serves | (rw [← value _ trivial]; exact serves) | (rw [← divides]; exact serves)

/-- Zero-filled data can also be stored in the file, for example next to
initialized data in an output section of the same name. -/
def stored (ids : List Nat) (p : Part) : Part :=
  if p.zeroFill && ids.contains p.block.id then
    {p with zeroFill := false, block := {p.block with sites := (List.range p.size).map (Sharing.zeroSite p.block.id)}}
  else p

def store (j : Job) (ids : List Nat) : Job :=
  if ids.isEmpty then j else
  let filled := (j.parts.map (stored ids)).map Part.block
  {j with
    parts := j.parts.map (stored ids)
    source := {j.source with blocks := j.source.blocks.map fun b => (filled.find? (·.id == b.id)).getD b}}

/-- The job without its unwind records. Linkers join equal headers of the
records, and only an index that the command asks for leads to them. -/
def unframed (j : Job) : Job :=
  let ps := j.parts.filter (!·.block.unwind)
  {j with parts := ps, source := {j.source with blocks := ps.map Part.block, gc := false}}

/-- Input sections with different names, such as `.gcc_except_table.a` and
`.gcc_except_table.b`, share an output section. Read-only data in it gets the permissions of its
writable or executable neighbors, or those that the output section always
has. The linker chooses which sections it joins. -/
def joined (ps : List Part) (ids : List Nat) (p : Part) : Part :=
  if ids.contains p.block.id then
    let near := ps.filter (together p)
    {p with flags := near.foldl (fun f q => f ||| (q.flags &&& 5)) (p.flags ||| usual p.name)}
  else p

def join (j : Job) (ids : List Nat) : Job :=
  if ids.isEmpty then j else {j with parts := j.parts.map (joined j.parts ids)}

/-- The file holds these parts. Pooling still depends on the flags of the
input sections. -/
def Holds (j : Job) (l : Layout) (b : ByteArray) : Prop :=
  Implements j l b ∨ ∃ ids xs, Sharing.Preserves j xs l ∧ Sharing.Housed (join j ids) l (roles j.options.sharedCode (loads b)) ∧
    Implements (Sharing.physical (join j ids) xs) l b

theorem Holds.loaded {j l b} (ok : SectionBounds.Loaded j l b) : Holds j l b :=
  ok.imp id fun ⟨xs,file⟩ => ⟨[],xs,file⟩

end LinkReference.Named
