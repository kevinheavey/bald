import SystemLinkCompare
import SystemLinkThread

/-! Thread-local accesses in a file of another linker. The comparison has found where each input
section is and that every access may be there in this form. This records, for each of them, how the
code finds its variable: the GOT entry and what the entry asks for, or the number that a replacement
stores. `SystemLinkTlsCompareProofs` says what that means for a running program. -/
namespace SystemLink.Compare
open Std Relr Relr.Elf
open Thread (Way Variable Asks Quiet asked)
open LinkReference.TlsLower (Form gdForm ldForm subForm ieForm descForm loadTP)

/-- A signed 32-bit number as it is added to an address. -/
def widen (d : Nat) : Nat := if d < 2^31 then d else d+(2^64-2^32)

variable (v : View) (b : ByteArray)

/-- The loader writes nothing here. -/
def Still (a n : Nat) : Prop := ∀ w ∈ v.writes b, w.1+w.2 ≤ a ∨ a+n ≤ w.1

/-- These bytes are in the file at an address. -/
def CodeAt (a : Nat) (code : List Nat) : Prop :=
  ∃ p ∈ v.offset b a code.length, ∀ i ∈ List.range code.length, bytes b (p+i) = code.getD i 0

instance (a : Nat) (code : List Nat) : Decidable (CodeAt v b a code) := by unfold CodeAt; infer_instance

/-- The number of this many bytes at an address. -/
def numberAt (a n : Nat) : Option Nat := (v.offset b a n).map fun p => number b p n

/-- The operand at `a`, which ends its instruction, names this address. -/
def leads (a : Nat) : Option Nat := (numberAt v b a 4).map fun d => (a+4+widen d) % 2^64

/-- A replacement is there, apart from the number that it stores. -/
def Written (a : Nat) (f : Form) : Prop :=
  ∃ p ∈ v.offset b a f.code.length, ∀ i ∈ List.range f.code.length,
    (∃ n ∈ f.imm, n ≤ i ∧ i < n+4) ∨ bytes b (p+i) = f.code.getD i 0

instance (a : Nat) (f : Form) : Decidable (Written v b a f) := by unfold Written; infer_instance

/-- What a local-dynamic call gives: the start of the block, or in a program the thread pointer. -/
inductive Origin where
  | block | pointer
  deriving DecidableEq, Repr

/-- How the code for one relocation is in the other file. -/
inductive Shape where
  /-- The instruction of the input, whose operand leads to this entry. -/
  | entry (way : Way) (site : Nat)
  /-- A load of the offset, in place of the address of a descriptor. -/
  | load (site : Nat)
  /-- In place of a call: the thread pointer plus the offset in this entry. -/
  | sum (form : Form) (site : Nat)
  /-- The offset from the thread pointer is a part of the code. -/
  | stored (form : Form) (position : Nat)
  /-- In place of a local-dynamic call, by subtracting this number from the thread pointer. -/
  | start (form : Form) (gap : Nat)
  /-- The field has an offset from the place that this section's code has found. -/
  | offset (width : Nat)
  /-- A stored zero in place of the descriptor for `_TLS_MODULE_BASE_`. Other offsets count from the thread pointer. -/
  | anchor (form : Form) (at_ : Nat)
  deriving DecidableEq, Repr

/-- The input bytes before and after a field. -/
def before (d : Contribution) (r : Reloc) (n : Nat) : List Nat :=
  if n ≤ r.offset ∧ r.offset ≤ d.size then (List.range n).map fun i => bytes d.data (r.offset-n+i) else []

def after (d : Contribution) (r : Reloc) : List Nat :=
  (List.range (min 15 (d.size-(r.offset+4)))).map fun i => bytes d.data (r.offset+4+i)

/-- The usual way of each relocation. -/
def wayOf : Nat → Option Way
  | 19 | 20 => some .general
  | 22 => some .initial
  | 34 => some .descriptor
  | _ => none

/-- The numbers of a program's own block. Other files get theirs from the loader. -/
structure Setting where
  program : Bool
  /-- How far the block starts below the thread pointer. -/
  gap : Nat

/-- The form replaces the input's code at this relocation. -/
def Replaces (d : Contribution) (r : Reloc) (f : Form) : Prop :=
  match r.code with
  | 19 => ((gdForm (before d r 4) (after d r)).or (gdForm (before d r 3) (after d r))).map (·.1) = some f
  | 20 => (ldForm (before d r 3) (after d r)).map (·.1) = some f
  | 22 => ieForm (before d r 3) = some f
  | 34 => descForm (before d r 3) = some f
  | _ => False

instance (d r f) : Decidable (Replaces d r f) := by unfold Replaces; split <;> infer_instance

/-- The code at `a` computes the place of this variable. `from_` is what the calls in this section give. -/
def Shape.Finds (d : Contribution) (r : Reloc) (a : Nat) (frame : Setting) (from_ : Origin) (x : Variable) : Shape → Prop
  | .entry w site => wayOf r.code = some w ∧ (r.code = 20 → from_ = .block) ∧ CodeAt v b (a-3) (before d r 3) ∧
      leads v b a = some site ∧ Asks v b frame.program frame.gap w site x
  | .load site => r.code = 34 ∧ (before d r 3).getD 1 0 = 0x8d ∧ CodeAt v b (a-3) ((before d r 3).set 1 0x8b) ∧
      leads v b a = some site ∧ Asks v b frame.program frame.gap .initial site x
  | .sum f site => r.code = 19 ∧ Replaces d r f ∧ 16 ≤ f.code.length ∧ CodeAt v b (a-f.back) (loadTP ++ [0x48,0x03,0x05]) ∧
      CodeAt v b (a-f.back+16) (f.code.drop 16) ∧ leads v b (a-f.back+12) = some site ∧
      Asks v b frame.program frame.gap .initial site x
  | .stored f n => r.code ≠ 20 ∧ Replaces d r f ∧ n+4 ≤ f.code.length ∧ frame.program = true ∧ f.imm = some n ∧ Written v b (a-f.back) f ∧
      ∃ d ∈ numberAt v b (a-f.back+n) 4, x = .own ((widen d+frame.gap) % 2^64)
  | .start f g => r.code = 20 ∧ frame.program = true ∧ f.imm = none ∧ Written v b (a-f.back) f ∧ x = .own 0 ∧
      (subForm g (before d r 3) (after d r)).map (·.1) = some f ∧
      g = if from_ = .pointer then 0 else frame.gap
  | .offset width => (width = 4 ∧ r.code = 21 ∨ width = 8 ∧ r.code = 17 ∨ width = 4 ∧ r.code = 23) ∧
      (from_ = .pointer → frame.program = true) ∧ (r.code = 23 → from_ = .pointer) ∧
      ∃ d ∈ numberAt v b a width, x = .own (((if width = 4 then widen d else d)+if from_ = .pointer then frame.gap else 0) % 2^64)
  | .anchor f n => r.code = 34 ∧ frame.program = true ∧ from_ = .pointer ∧ Replaces d r f ∧ n+4 ≤ f.code.length ∧ f.imm = some n ∧
      Written v b (a-f.back) f ∧ numberAt v b (a-f.back+n) 4 = some 0 ∧ x = .own 0

instance (d r a frame from_ x shape) : Decidable (Shape.Finds v b d r a frame from_ x shape) := by
  cases shape <;> (simp only [Shape.Finds]; infer_instance)

/-- The words of an entry that code goes through. The loader writes them whole or not at all. -/
def Shape.Settled : Shape → Prop
  | .entry w site => Quiet v b site ∧ (w = .general → Quiet v b (site+8))
  | .load site | .sum _ site => Quiet v b site
  | _ => True

/-- The variable is the one that the inputs name: the same name and version for the loader to find, or the
same place in the same input section. A missing optional variable has no place. -/
def Names {x : Image} {v : View} {b : ByteArray} (contents : Array (Contents x v b)) (k : Key) (addend : Int) (index : Nat) :
    Variable → Prop
  | .named row a => (a : Int) = addend % 2^64 ∧ ∃ s ∈ v.symbol b row,
      s.name = (x.wantedSymbol k).name ∧ s.version = (x.wantedSymbol k).version
  | .own off => match x.plan.place k with
    | .inside f n o => ∃ s ∈ contents[index]?, (x.plan.atoms[s.atom]!).file = f ∧ (x.plan.atoms[s.atom]!).data.index = n ∧
        ∃ t ∈ v.template, (off : Int) = ((s.base : Int)+o+addend-t.1) % 2^64
    | .layout _ => x.plan.label k = "_TLS_MODULE_BASE_" ∧ (off : Int) = addend % 2^64
    | .missing => True
    | _ => False

instance {x : Image} {v : View} {b : ByteArray} (contents : Array (Contents x v b)) (k : Key) (addend : Int) (index : Nat) (y : Variable) :
    Decidable (Names contents k addend index y) := by
  cases y <;> (simp only [Names]; first | infer_instance | (split <;> infer_instance))

/-- An operand ends its instruction four bytes later. -/
def addendOf (r : Reloc) : Int := if [17,21,23].contains r.code then r.addend else r.addend+4

/-- The bytes that a shape covers, as a distance back from the field and a length. -/
def Shape.span : Shape → Nat × Nat
  | .entry .. | .load _ => (3,7)
  | .sum f _ | .stored f _ | .start f _ | .anchor f _ => (f.back,f.code.length)
  | .offset width => (0,width)

/-- Whether this has the place that offsets count from, and no variable. -/
def Shape.anchors : Shape → Bool
  | .anchor .. => true
  | _ => false

/-- The way from a call to the word that has the address of the function. -/
inductive Call where
  /-- Through a PLT entry at `stub`, which can start with ENDBR64 before its jump. -/
  | direct (stub jump site : Nat)
  /-- Through the word itself. -/
  | indirect (site : Nat)
  deriving DecidableEq, Repr

def Call.site : Call → Nat
  | .direct _ _ site | .indirect site => site

/-- The call whose operand is at `a` goes this way. -/
def Call.Goes (v : View) (b : ByteArray) (a : Nat) : Call → Prop
  | .direct stub jump site => CodeAt v b (a-1) [0xe8] ∧ leads v b a = some stub ∧
      (jump = stub ∨ jump = stub+4 ∧ CodeAt v b stub [0xf3,0x0f,0x1e,0xfa]) ∧ CodeAt v b jump [0xff,0x25] ∧
      leads v b (jump+2) = some site
  | .indirect site => CodeAt v b (a-2) [0xff,0x15] ∧ leads v b a = some site

instance (v b a c) : Decidable (Call.Goes v b a c) := by cases c <;> (simp only [Call.Goes]; infer_instance)

/-- The call that belongs to an access with a module and an offset. It finds `__tls_get_addr` of the
library and version that the link has chosen. -/
structure Called (x : Image) (v : View) (b : ByteArray) (key : Key) (a : Nat) where
  call : Call
  goes : call.Goes v b a
  row : Nat
  word : v.word b call.site = some (.found row 0)
  symbol : ∃ s ∈ v.symbol b row, s.name = (x.wantedSymbol key).name ∧ s.version = (x.wantedSymbol key).version
  /-- The loader does not change the PLT entry. -/
  still : ∀ stub jump site, call = .direct stub jump site → Still v b stub (jump+6-stub)

/-- The relocation of the call that follows an access, if it is a usual one. -/
def callAfter (d : Contribution) (r : Reloc) : Option Reloc :=
  let next := fun delta => d.relocs.find? fun s => s.offset == r.offset+delta && [2,4,9,41].contains s.code && s.addend == -4
  match r.code with
  | 19 => next 8
  | 20 => (next 5).or (next 6)
  | _ => none

/-- One thread-local access of an input section, found in the other file. -/
structure Found (x : Image) (v : View) (b : ByteArray) (contents : Array (Contents x v b)) (setting : Setting) (s : Contents x v b)
    (from_ : Origin) where
  reloc : Reloc
  listed : reloc ∈ (origin x s.atom).relocs
  shape : Shape
  target : Variable
  finds : shape.Finds v b (origin x s.atom) reloc (s.base+reloc.offset) setting from_ target
  settled : shape.Settled v b
  room : shape.span.1 ≤ reloc.offset ∧ reloc.offset-shape.span.1+shape.span.2 ≤ (origin x s.atom).size
  /-- The place of the variable's section in `contents`. -/
  index : Nat
  /-- A local-dynamic call only finds the block. -/
  names : if reloc.code = 20 then target = .own 0 else
    Names contents (x.plan.link.key (x.plan.atoms[s.atom]!).file reloc.symbol) (addendOf reloc) index target
  anchored : shape.anchors = true → x.plan.label (x.plan.link.key (x.plan.atoms[s.atom]!).file reloc.symbol) = "_TLS_MODULE_BASE_"
  /-- The call after it, with its own relocation, if that goes to the loader's function in a usual way. -/
  called : Option ((c : Reloc) × Called x v b (x.plan.link.key (x.plan.atoms[s.atom]!).file c.symbol) (s.base+c.offset))

/-- Relocations that reach a variable. The marker of a descriptor's call and the call of `__tls_get_addr`
belong to the access before them. -/
def reaching (code : Nat) : Bool := [17,19,20,21,22,23,34].contains code

/-- All accesses of an input section. The loader does not write there. -/
structure Section (x : Image) (v : View) (b : ByteArray) (contents : Array (Contents x v b)) (setting : Setting) where
  part : Contents x v b
  listed : part ∈ contents
  still : Still v b part.base (origin x part.atom).size
  from_ : Origin
  found : Array (Found x v b contents setting part from_)
  /-- Accesses in a form that this does not know. -/
  others : List Reloc
  complete : ∀ r ∈ (origin x part.atom).relocs, reaching r.code = true → (∃ u ∈ found, u.reloc = r) ∨ r ∈ others

/-- The numbers that a program has for its own block. A shared object has none. -/
def setting (x : Image) (v : View) : Setting where
  program := !x.plan.shared
  gap := (v.template.map fun t => x.machine.threadPointer t.1 t.2.2.1 t.2.2.2-t.1).getD 0

private def candidates (v : View) (b : ByteArray) (d : Contribution) (r : Reloc) (a gap : Nat) : List Shape :=
  let forms := fun (l : List (Option Form)) => l.filterMap id
  let old := before d r 3
  let sums := fun (f : Form) => ((leads v b (a-f.back+12)).map (Shape.sum f)).toList
  let stored := fun (f : Form) => (f.imm.map (Shape.stored f)).toList
  let site := leads v b a
  match r.code with
  | 19 =>
    let fs := forms [((gdForm (before d r 4) (after d r)).or (gdForm old (after d r))).map (·.1)]
    (site.map (Shape.entry .general)).toList ++ fs.flatMap fun f => stored f ++ sums f
  | 20 => (site.map (Shape.entry .general)).toList ++
      [0,gap].filterMap fun g => (subForm g old (after d r)).map fun f => .start f.1 g
  | 22 => (site.map (Shape.entry .initial)).toList ++ (forms [ieForm old]).flatMap stored
  | 34 => (site.map (Shape.entry .descriptor)).toList ++ (site.map Shape.load).toList ++ (forms [descForm old]).flatMap stored ++
      (forms [descForm old]).flatMap fun f => (f.imm.map (Shape.anchor f)).toList
  | 17 => [.offset 8]
  | 21 | 23 => [.offset 4]
  | _ => []

/-- What the shape asks for. -/
private def Shape.variable (v : View) (b : ByteArray) (a : Nat) (s : Setting) (o : Origin) : Shape → Option Variable
  | .entry w site => asked v b s.gap w site
  | .load site | .sum _ site => asked v b s.gap .initial site
  | .stored f n => (numberAt v b (a-f.back+n) 4).map fun d => .own ((widen d+s.gap) % 2^64)
  | .start _ _ | .anchor _ _ => some (.own 0)
  | .offset width => (numberAt v b a width).map fun d =>
      .own (((if width = 4 then widen d else d)+if o = .pointer then s.gap else 0) % 2^64)

variable {x : Image} {b : ByteArray} {f : Option Folding}

/-- Decide that the loader leaves a place alone, by looking only nearby. -/
private def still? {v : View} (r : v.Read b) (spans : {a : Array Span // a = v.spans b}) (a n : Nat) : Option (PLift (Still v b a n)) :=
  if h : ∀ w ∈ beside spans.1 a n, w.1+w.2 ≤ a ∨ a+n ≤ w.1 then some ⟨r.beside (spans.2 ▸ h)⟩ else none

private def quiet? {v : View} (r : v.Read b) (spans : {a : Array Span // a = v.spans b}) (a : Nat) : Option (PLift (Quiet v b a)) :=
  if h : v.sites[a]? = none then (still? r spans a 8).map fun s => ⟨fun _ => s.down⟩ else some ⟨fun e => absurd e h⟩

private def settled? {v : View} (r : v.Read b) (spans : {a : Array Span // a = v.spans b}) : (s : Shape) → Option (PLift (s.Settled v b))
  | .entry w site => do
    let one ← quiet? r spans site
    if h : w = .general then
      let two ← quiet? r spans (site+8)
      return ⟨one.down,fun _ => two.down⟩
    else return ⟨one.down,fun e => absurd e h⟩
  | .load site | .sum _ site => quiet? r spans site
  | .stored .. | .start .. | .offset .. | .anchor .. => some ⟨trivial⟩

private def called? {v : View} (r : v.Read b) (spans : {a : Array Span // a = v.spans b}) (key : Key) (a : Nat) : Option (Called x v b key a) := do
  let first ← leads v b a
  let jump := if CodeAt v b first [0xf3,0x0f,0x1e,0xfa] then first+4 else first
  let call := if CodeAt v b (a-1) [0xe8] then Call.direct first jump ((leads v b (jump+2)).getD 0) else .indirect first
  let some (.found row _) := v.word b call.site | none
  let still : PLift (∀ stub jump site, call = .direct stub jump site → Still v b stub (jump+6-stub)) ← match e' : call with
    | .direct stub jump site => (still? r spans stub (jump+6-stub)).map fun s => ⟨fun _ _ _ e => by cases e'.symm.trans e; exact s.down⟩
    | .indirect _ => some ⟨fun _ _ _ e => by cases e'.symm.trans e⟩
  if h : call.Goes v b a ∧ v.word b call.site = some (.found row 0) ∧
      ∃ s ∈ v.symbol b row, s.name = (x.wantedSymbol key).name ∧ s.version = (x.wantedSymbol key).version then
    return ⟨call,h.1,row,h.2.1,h.2.2,still.down⟩
  else none

private def find? {v : View} (read : v.Read b) (spans : {a : Array Span // a = v.spans b}) (contents : Array (Contents x v b)) (setting : Setting)
    (homes : HashMap (Nat × Nat) Nat) (s : Contents x v b) (o : Origin) (r : Reloc) (listed : r ∈ (origin x s.atom).relocs) :
    Option {u : Found x v b contents setting s o // u.reloc = r} :=
  let d := origin x s.atom
  let a := s.base+r.offset
  let k := x.plan.link.key (x.plan.atoms[s.atom]!).file r.symbol
  let index := match x.plan.place k with
    | .inside f n _ => homes.getD (f,n) 0
    | _ => 0
  (candidates v b d r a setting.gap).findSome? fun shape => do
    let y ← shape.variable v b a setting o
    let settled ← settled? read spans shape
    if h : shape.Finds v b d r a setting o y ∧ (shape.span.1 ≤ r.offset ∧ r.offset-shape.span.1+shape.span.2 ≤ d.size) ∧
        (if r.code = 20 then y = .own 0 else Names contents k (addendOf r) index y) ∧
        (shape.anchors = true → x.plan.label k = "_TLS_MODULE_BASE_") then
      let called := match shape with
        | .entry .general _ => (callAfter d r).bind fun c => (called? read spans _ (s.base+c.offset)).map fun h => ⟨c,h⟩
        | _ => none
      return ⟨⟨r,listed,shape,y,h.1,settled.down,h.2.1,index,h.2.2.1,h.2.2.2,called⟩,rfl⟩
    else none

private def section? {v : View} (read : v.Read b) (spans : {a : Array Span // a = v.spans b}) (contents : Array (Contents x v b)) (setting : Setting)
    (homes : HashMap (Nat × Nat) Nat) (s : Contents x v b) (listed : s ∈ contents) (o : Origin) :
    Option {t : Section x v b contents setting // t.part = s} := do
  let still ← still? read spans s.base (origin x s.atom).size
  let rows := (origin x s.atom).relocs.attach.filter fun r => reaching r.1.code
  let hits := rows.map fun r => (r.1,(find? read spans contents setting homes s o r.1 r.2).map (·.1))
  let found := hits.filterMap (·.2)
  let others := (hits.filterMap fun h => if h.2.isSome then none else some h.1).toList
  return ⟨⟨s,listed,still.down,o,found,others,fun r hr real => by
    have hit : (r,(find? read spans contents setting homes s o r hr).map (·.1)) ∈ hits :=
      Array.mem_map.mpr ⟨⟨r,hr⟩,Array.mem_filter.mpr ⟨Array.mem_attach _ _,real⟩,rfl⟩
    cases h : find? read spans contents setting homes s o r hr with
    | some u =>
      exact .inl ⟨u.1,Array.mem_filterMap.mpr ⟨_,hit,by simp [h]⟩,u.2⟩
    | none =>
      rw [h] at hit
      exact .inr (Array.mem_toList_iff.mpr (Array.mem_filterMap.mpr ⟨_,hit,rfl⟩))⟩,rfl⟩

/-- Whether a section has thread-local accesses. -/
def threaded (x : Image) (i : Nat) : Bool := (origin x i).relocs.any fun r => reaching r.code

/-- The thread-local accesses of all compared sections. -/
structure Threads (a : Agreement x b f) where
  sections : Array (Section x a.view b a.report.contents (setting x a.view))
  /-- Sections in which the loader writes, such as data. -/
  others : List Nat
  complete : ∀ s ∈ a.report.contents, threaded x s.atom = true → (∃ t ∈ sections, t.part = s) ∨ s.atom ∈ others

/-- Find them all. The comparison has already decided that they agree, so nothing fails here: an access
that this does not know is in one of the lists of others. -/
def Agreement.accesses (a : Agreement x b f) : Threads a :=
  let read := (View.read_sound a.read).1
  let spans : {s : Array Span // s = a.view.spans b} := ⟨a.view.spans b,rfl⟩
  let homes : HashMap (Nat × Nat) Nat := a.report.contents.zipIdx.foldl (init := {}) fun m (s,i) =>
    let o := x.plan.atoms[s.atom]!
    m.insert (o.file,o.data.index) i
  let try_ := fun s listed => section? read spans a.report.contents (setting x a.view) homes s listed
  -- At most one of the two fits a section that finds its block.
  let best := fun s listed => match try_ s listed .block with
    | none => none
    | some t => if t.1.others.isEmpty then some t else
      match try_ s listed .pointer with
      | some u => if u.1.others.length < t.1.others.length then some u else some t
      | none => some t
  let hits := (a.report.contents.attach.filter fun s => threaded x s.1.atom).map fun s => ((s.1,(best s.1 s.2).map (·.1)) : _ × _)
  {sections := hits.filterMap (·.2)
   others := (hits.filterMap fun h => if h.2.isSome then none else some h.1.atom).toList
   complete := fun s hs real => by
    have hit : (s,(best s hs).map (·.1)) ∈ hits :=
      Array.mem_map.mpr ⟨⟨s,hs⟩,Array.mem_filter.mpr ⟨Array.mem_attach _ _,real⟩,rfl⟩
    cases h : best s hs with
    | some u =>
      rw [h] at hit
      exact .inl ⟨u.1,Array.mem_filterMap.mpr ⟨_,hit,rfl⟩,u.2⟩
    | none =>
      rw [h] at hit
      exact .inr (Array.mem_toList_iff.mpr (Array.mem_filterMap.mpr ⟨_,hit,rfl⟩))}

/-- The accesses found, and those that are not in a known form. -/
def Threads.count {a : Agreement x b f} (t : Threads a) : Nat × Nat :=
  t.sections.foldl (fun (n,m) s => (n+s.found.size,m+s.others.length)) (0,t.others.length)

end SystemLink.Compare
