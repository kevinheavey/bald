import SystemLinkUnwindInput

/-! Find each frame description of the inputs in a file that compares equal to the plan. The search
table leads from the function to its record, the record to its header, and both to the exception
table and the personality routine. The file can place, order and share them as it likes, and pad a
record or drop its padding, but the instructions must mean the same. -/
namespace SystemLink.Unwinding
open Std Relr.Elf LinkReference.Frames
open LinkReference.Dynamic.RuntimeCompare.Unwind (field)

variable {x : Image} {m : Atoms x} {b : ByteArray}

/-- Bytes `from_` to `to` of a record are the same in both files, except for a pointer. -/
def Same (b c : ByteArray) (p q from_ to : Nat) (pointer : Option Nat) : Prop :=
  ∀ j ∈ List.range' from_ (to-from_), (∃ f ∈ pointer, f ≤ j ∧ j < f+4) ∨ bytes b (p+j) = bytes c (q+j)

instance (b c p q from_ to pointer) : Decidable (Same b c p q from_ to pointer) := by unfold Same; infer_instance

/-- Where a file has a record and its header: the addresses, the sizes less four, and the positions. -/
structure Where where
  at_ : Nat
  cie : Nat
  len : Nat
  clen : Nat
  p : Nat
  q : Nat
  deriving Repr

/-- The unwinder finds this record of the inputs for the function at `code`. -/
structure FrameAt (s : Sight m b) {c : Contribution} (r : Recipe c) (code : Nat) (w : Where) : Prop where
  hit : s.table.size ≠ 0 ∧ Unwind.lookup s.table code = (code,w.at_)
  alone : ∀ row ∈ s.table, row.1 ≤ code ∨ code+r.span ≤ row.1
  record : s.Still w.at_ (4+w.len) w.p
  size : number b w.p 4 = w.len
  back : w.cie+number b (w.p+4) 4 = w.at_+4
  names : s.Leads (w.at_+8) code
  span : number b (w.p+12) 4 = r.span
  first : r.first ≤ 4+w.len
  head : Same b c.data w.p r.start 16 r.first r.lsda
  program : Cfa.decode (Relr.Store.read (bytes b) (w.p+r.first) (4+w.len-r.first)) = some r.ops
  header : s.Still w.cie (4+w.clen) w.q
  width : number b w.q 4 = w.clen ∧ number b (w.q+4) 4 = 0
  rules : r.rules ≤ 4+w.clen
  start : Same b c.data w.q r.cie 8 r.rules r.routine
  opening : Cfa.decode (Relr.Store.read (bytes b) (w.q+r.rules) (4+w.clen-r.rules)) = some r.opening

/-- The header leads to the word for this personality routine. -/
def RoutineAt (s : Sight m b) {i : Nat} {r : Recipe x.plan.atoms[i]!.data} (o : Routine m i r) (w : Where) : Prop :=
  ∃ slot ∈ s.place o.slot, s.Leads (w.cie+o.field) slot ∧ s.Points slot o.key 0

/-- The table at `a` has the bytes of the inputs, and its types lead to the words for theirs. -/
def KnownAt (s : Sight m b) {at_ : InputPlace} {span : Nat} (k : Known m at_ span) (a : Nat) : Prop :=
  (∃ p ∈ s.view.offset b a k.payload.length, s.Quiet a k.payload.length ∧
    k.source.mask (Relr.Store.read (bytes b) p k.payload.length) = k.source.data) ∧
  ∀ t ∈ k.types, ∃ slot ∈ s.place t.2.1, s.Leads (a+(k.payload.length-4*t.1)) slot ∧ s.Points slot t.2.2 0

/-- The record leads to the exception table. -/
def HandlerAt (s : Sight m b) {i : Nat} {r : Recipe x.plan.atoms[i]!.data} (h : Handler m i r) (w : Where) : Prop :=
  ∃ a ∈ s.place h.table, s.Leads (w.at_+h.field) a ∧ ∀ k ∈ h.known.toOption, KnownAt s k a

instance (s : Sight m b) {i} {r : Recipe x.plan.atoms[i]!.data} (o : Routine m i r) (w) : Decidable (RoutineAt s o w) := by
  unfold RoutineAt; infer_instance
instance (s : Sight m b) {at_ span} (k : Known m at_ span) (a) : Decidable (KnownAt s k a) := by unfold KnownAt; infer_instance
instance (s : Sight m b) {i} {r : Recipe x.plan.atoms[i]!.data} (h : Handler m i r) (w) : Decidable (HandlerAt s h w) := by
  unfold HandlerAt; infer_instance

/-- An unwinder stopped in this function finds everything that the inputs say about it. -/
structure Described.At (d : Described m) (s : Sight m b) (code : Nat) (w : Where) : Prop where
  place : s.place d.code = some code
  frame : FrameAt s d.recipe code w
  routine : ∀ o ∈ d.routine, RoutineAt s o w
  handler : ∀ h ∈ d.handler, HandlerAt s h w

/-! ## Rows of the table that belong to no compared function -/

/-- A function that no reference led to, or that the plan leaves out, and its record in the inputs. -/
structure Helper (x : Image) where
  file : Nat
  /-- The sections with the record and with the function, and the offset of the function. -/
  frames : Nat
  text : Nat
  off : Nat
  recipe : Recipe x.plan.link.source.files[file]!.sections[frames]!

def Helper.body (h : Helper x) : Contribution := x.plan.link.source.files[h.file]!.sections[h.text]!

/-- A relocation of the section can have changed the instruction at `q`. -/
def near (c : Contribution) (q : Nat) : Bool := c.relocs.any fun r => r.offset ≤ q+6 && q < r.offset+26

/-- The file has the whole function here, with its record. -/
def HelperAt (s : Sight m b) (h : Helper x) (code : Nat) (w : Where) : Prop :=
  FrameAt s h.recipe code w ∧ h.off+h.recipe.span ≤ h.body.data.size ∧
    ∃ p ∈ s.view.offset b code h.recipe.span, s.Quiet code h.recipe.span ∧
      ∀ j ∈ List.range h.recipe.span, near h.body (h.off+j) = true ∨ bytes b (p+j) = bytes h.body.data (h.off+j)

/-- Code that a linker writes for calls to other modules. It starts with a push of a word or an
indirect jump. -/
def Generated (s : Sight m b) (code : Nat) : Prop :=
  ∃ p ∈ s.view.offset b code 6, [[0xff,0x35],[0xff,0x25],[0xf3,0x0f,0x1e,0xfa,0xff,0x25],[0xf3,0x0f,0x1e,0xfa,0xf2,0xff],
    [0xf3,0x0f,0x1e,0xfa,0x68]].any (fun c => Relr.Store.read (bytes b) p c.length == c) = true

instance (s : Sight m b) (code) : Decidable (Generated s code) := by unfold Generated; infer_instance

/-- Why the table has this row. -/
def Explained (s : Sight m b) (ds : List (Described m)) (row : Unwind.Row) : Prop :=
  (∃ d ∈ ds, s.place d.code = some row.1) ∨ (∃ h w, HelperAt s h row.1 w) ∨ Generated s row.1

/-! ## The check -/

private def need (p : Prop) [Decidable p] (what : String) : Result (PLift p) := CoreLink.need p what

/-- Decide one condition after another, for a useful message. -/
def findFrame (s : Sight m b) {c : Contribution} (r : Recipe c) (code : Nat) : Result {w // FrameAt s r code w} := do
  let at_ := (Unwind.lookup s.table code).2
  let some p := s.view.offset b at_ 8 | throw "missing frame"
  let cie := at_+4-number b (p+4) 4
  let some q := s.view.offset b cie 8 | throw "missing frame header"
  let w : Where := ⟨at_,cie,number b p 4,number b q 4,p,q⟩
  let hit ← need _ "missing frame"
  let next ← need (Compare.alone s.table code r.span = true) "another frame starts in the function"
  let record ← need _ "the frame record can change"
  let size ← need _ "different frame size"
  let back ← need _ "different frame header pointer"
  let names ← need _ "the frame names other code"
  let span ← need _ "the frame has a different size of code"
  let first ← need _ "truncated frame record"
  let head ← need _ "different frame record"
  let program ← need _ "different frame instructions"
  let header ← need _ "the frame header can change"
  let width ← need _ "different frame header"
  let rules ← need _ "truncated frame header"
  let start ← need _ "different frame header"
  let opening ← need _ "different first frame instructions"
  return ⟨w,hit.down,Compare.alone_spec s.sorted (by rw [hit.down.2]) next.down,record.down,size.down,back.down,names.down,
    span.down,first.down,head.down,program.down,header.down,width.down,rules.down,start.down,opening.down⟩

def Described.find (d : Described m) (s : Sight m b) (code : Nat) (place : s.place d.code = some code) : Result {w // d.At s code w} := do
  let ⟨w,frame⟩ ← findFrame s d.recipe code
  let routine ← need (∀ o ∈ d.routine, RoutineAt s o w) "different personality routine"
  let handler ← need (∀ h ∈ d.handler, HandlerAt s h w) "different exception table or type"
  return ⟨w,place,frame,routine.down,handler.down⟩

/-- Run a check on every member of a list and keep what it proves. -/
def every {α : Type} {P : α → Prop} (xs : List α) (f : ∀ a, Result (PLift (P a))) : Result (PLift (∀ a ∈ xs, P a)) :=
  match xs with
  | [] => .ok ⟨by simp⟩
  | a::xs => do
    let one ← f a
    let more ← every xs f
    return ⟨by simp only [List.mem_cons,forall_eq_or_imp]; exact ⟨one.down,more.down⟩⟩

/-- Each function that the comparison has found has its frame, table and routine in the file. -/
def Covers (s : Sight m b) (ds : List (Described m)) : Prop :=
  ∀ d ∈ ds, ∀ code, s.place d.code = some code → ∃ w, d.At s code w

def covers (s : Sight m b) (ds : List (Described m)) : Result (PLift (Covers s ds)) :=
  every ds fun d => match h : s.place d.code with
    | none => .ok ⟨fun code e => by simp at e⟩
    | some code => match d.find s code h with
      | .ok w => .ok ⟨fun c e => by cases e; exact ⟨w.1,w.2⟩⟩
      | .error e =>
        let a := x.plan.atoms[d.code.1]!
        .error s!"{x.plan.link.source.files[a.file]!.path}:({a.data.name}+{d.code.2}): {e}"

/-- The frame descriptions of all input files by the size of the code, whether or not the plan has them. -/
private def helpers (x : Image) : HashMap Nat (List (Helper x)) := Id.run do
  let mut out : HashMap Nat (List (Helper x)) := {}
  for f in [:x.plan.link.source.files.size] do
    let file := x.plan.link.source.files[f]!
    for n in [:file.sections.size] do
      let c := x.plan.link.source.files[f]!.sections[n]!
      if !Frames.named c then continue
      let .ok rs := Frames.records c | continue
      for r in rs do
        let some start := r.cie | continue
        let some header := rs.find? (·.start == start) | continue
        let .ok subject := r.subject | continue
        let .inside i := file.symbols[subject.symbol]!.location | continue
        let .ok q := recipe x.plan.link.source.files[f]!.sections[n]! r header | continue
        let h : Helper x := ⟨f,n,i,((file.symbols[subject.symbol]!.value : Int)+subject.addend).toNat,q⟩
        out := out.insert q.span (h::out.getD q.span [])
  return out

private def findHelper (s : Sight m b) (h : Helper x) (code : Nat) : Result (PLift (∃ h w, HelperAt s h code w)) := do
  let ⟨w,frame⟩ ← findFrame s h.recipe code
  let fits ← need (h.off+h.recipe.span ≤ h.body.data.size) "different helper"
  let same ← need (∃ p ∈ s.view.offset b code h.recipe.span, s.Quiet code h.recipe.span ∧
      ∀ j ∈ List.range h.recipe.span, near h.body (h.off+j) = true ∨ bytes b (p+j) = bytes h.body.data (h.off+j)) "different helper"
  return ⟨h,w,frame,fits.down,same.down⟩

/-- Every row of the table is for a function of the inputs or for code of the linker's own. -/
def explained (s : Sight m b) (ds : List (Described m)) : Result (PLift (∀ row ∈ s.table.toList, Explained s ds row)) := do
  -- The row is checked again, so nothing depends on how the map was made.
  let known : HashMap Nat {a // ∃ d ∈ ds, s.place d.code = some a} := ds.attach.foldl (init := {}) fun t d =>
    match h : s.place d.1.code with
    | some a => t.insertIfNew a ⟨a,d.1,d.2,h⟩
    | none => t
  let others := Thunk.mk fun _ => helpers x
  every s.table.toList fun row =>
    match known[row.1]? with
    | some a => if h : a.1 = row.1 then .ok ⟨.inl (h ▸ a.2)⟩ else .error "inconsistent frames"
    | none =>
      if h : Generated s row.1 then .ok ⟨.inr (.inr h)⟩ else do
        let some p := s.view.offset b row.2 16 | throw "missing frame"
        let options := others.get.getD (number b (p+12) 4) []
        match options.findSome? fun h => (findHelper s h row.1).toOption with
        | some ok => return ⟨.inr (.inl ok.down)⟩
        | none => throw s!"the frame at {row.1} is for no function of the inputs"

end SystemLink.Unwinding
