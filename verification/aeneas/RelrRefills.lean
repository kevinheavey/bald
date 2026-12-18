import RelrSlot

/-! Slot selection and release. Map lookups are modeled by binding lists.
The allocator supplies an address or refuses the requested size. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.Changes.Refills
open decode Reader InPlace Edit alloc.vec

def key : Refill → SlotKind × Option Std.U64
  | .GeneralDynamic x => (.Pair, some x)
  | .InitialExec x => (.Offset, some x)
  | .LocalDynamic => (.Pair, none)

def width : SlotKind → Std.U64
  | .Pair => 16#u64
  | .Offset => 8#u64

def choose (kind : SlotKind) (target cached : Option Std.U64) (other : Bool)
    (slots : Slice Std.U64) (used : Nat) : decode.Choice :=
  match cached with
  | some addr => .Reuse addr
  | none =>
    if target.isSome && other then .Conflict
    else
      let offset := target.getD 0#u64
      match slots.val[used]? with
      | some addr => .Existing ⟨addr, kind, .Existing offset⟩
      | none => .Allocate (width kind) offset

theorem chooseEq (kind : SlotKind) (target cached : Option Std.U64) (other : Bool)
    (slots : Slice Std.U64) (used : Std.Usize) :
    choose_slot (BuiltinFnOnce _ _) kind target cached (fun _ => ok other) slots used =
      ok (choose kind target cached other slots used.val) := by
  cases cached with
  | some => rfl
  | none =>
    cases target <;> cases other <;> cases kind <;>
      simp [choose_slot, choose, core.option.Option.is_some, BuiltinFnOnce, core.option.Option.unwrap_or,
        lift, core.slice.Slice.get, SlotKind.Insts.CoreCmpPartialEqSlotKind.eq,
        Discriminant.read_discriminant, SlotKind.read_discriminant, width]
    all_goals split <;> simp_all

def remove (k : SlotKind) (addr : Std.U64) : Own := ⟨addr,k,.Removed⟩

private theorem remaining (s : Slice Std.U64) (k : SlotKind) (i : Nat) (xs : List Std.U64)
    (tail : s.val.drop i = xs) (v : Vec Own) (room : v.val.length + xs.length ≤ Std.Usize.max) :
    ∃ w, remove_unused_loop ⟨s,i⟩ v k = ok w ∧ w.val = v.val ++ xs.map (remove k) := by
  induction xs generalizing i v with
  | nil =>
    refine ⟨v, ?_, by simp⟩
    unfold remove_unused_loop
    rw [loop.eq_1]
    simp [remove_unused_loop.body, doneSlice s i tail]
  | cons x xs ih =>
    rw [List.length_cons] at room
    obtain ⟨u, push, added⟩ := returned (Vec.push_spec v (remove k x) (by omega))
    obtain ⟨w, run, eq⟩ := ih (i+1) (by rw [← List.drop_drop, tail]; rfl) u (by simp [added]; omega)
    refine ⟨w, ?_, by rw [eq]; simp [added]⟩
    unfold remove at push
    unfold remove_unused_loop at run ⊢
    rw [loop.eq_1]
    simp [remove_unused_loop.body, nextItem s i x xs tail, push]
    exact run

theorem releaseEq (v : Vec Own) (k : SlotKind) (s : Slice Std.U64) (n : Std.Usize)
    (room : v.val.length + (s.val.length - n.val) ≤ Std.Usize.max) :
    ∃ w, remove_unused v k s n = ok w ∧ w.val = v.val ++ (s.val.drop n.val).map (remove k) := by
  by_cases h : n.val < s.val.length
  · obtain ⟨w, run, eq⟩ := remaining (s.drop n) k 0 (s.val.drop n.val) (by simp [Slice.drop]) v
      (by simpa using room)
    refine ⟨w, ?_, eq⟩
    simp [remove_unused, h, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      Slice.length, h.le, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, run]
  · exact ⟨v, by simp [remove_unused, h], by simp [List.drop_eq_nil_of_le (Nat.le_of_not_gt h)]⟩

#print axioms chooseEq
#print axioms releaseEq

structure Inputs where
  pairs : Slice Std.U64
  offsets : Slice Std.U64
  requests : List Refill
  more : Nat → Std.U64 → Option Std.U64

abbrev Bindings := List (Option Std.U64 × Std.U64)

structure State where
  pairs : Bindings := []
  offsets : Bindings := []
  filled : List Own := []
  allocated : Nat := 0

def State.bindings (st : State) : SlotKind → Bindings
  | .Pair => st.pairs
  | .Offset => st.offsets

def State.record (st : State) (target : Option Std.U64) (o : Own) : State :=
  let item := (target, o.slot)
  let next := { st with filled := o :: st.filled }
  match o.kind with
  | .Pair => { next with pairs := item :: st.pairs }
  | .Offset => { next with offsets := item :: st.offsets }

def lookup (bs : Bindings) (target : Option Std.U64) :=
  (bs.find? fun x => x.1 == target).map Prod.snd

def opposite : SlotKind → SlotKind
  | .Pair => .Offset
  | .Offset => .Pair

def Inputs.slots (p : Inputs) : SlotKind → Slice Std.U64
  | .Pair => p.pairs
  | .Offset => p.offsets

def accept (p : Inputs) (st : State) (k : SlotKind) (target : Option Std.U64) :
    decode.Choice → Option State
  | .Conflict => none
  | .Reuse _ => some st
  | .Existing o => some (st.record target o)
  | .Allocate size off => do
    let addr ← p.more st.allocated size
    let next := st.record target ⟨addr, k, .Created off⟩
    some { next with allocated := st.allocated + 1 }

def stepSpec (p : Inputs) (st : State) (r : Refill) : Option State :=
  let (k,t) := key r
  let bs := st.bindings k
  let other := (lookup (st.bindings (opposite k)) t).isSome
  if bs.length ≤ Std.Usize.max then
    accept p st k t (choose k t (lookup bs t) other (p.slots k) bs.length)
  else none

def stepRust (p : Inputs) (st : State) (r : Refill) : Result (Option State) := do
  let pair ← slot_key r
  let k := pair.1
  let t := pair.2
  let bs := st.bindings k
  let other := fun (_ : Unit) => ok (lookup (st.bindings (opposite k)) t).isSome
  if bs.length ≤ Std.Usize.max then
    let c ← choose_slot (BuiltinFnOnce _ _) k t (lookup bs t) other (p.slots k) (idx bs.length)
    ok (accept p st k t c)
  else ok none

def actions (p : Inputs) : List Refill → State → Option State
  | [], st => some st
  | r :: rs, st => (stepSpec p st r).bind (actions p rs)

def run (p : Inputs) : List Refill → State → Result (Option State)
  | [], st => ok (some st)
  | r :: rs, st => do
    let step ← stepRust p st r
    match step with
    | none => ok none
    | some next => run p rs next

theorem actionsEq (p : Inputs) (rs : List Refill) (st : State) :
    run p rs st = ok (actions p rs st) := by
  induction rs generalizing st with
  | nil => rfl
  | cons r rs ih =>
    have sel : slot_key r = ok (key r) := by cases r <;> rfl
    have stepEq : stepRust p st r = ok (stepSpec p st r) := by
      simp only [stepRust, sel, bind_ok, stepSpec, chooseEq]
      split
      · rename_i room
        rw [idxVal _ room]
      · rfl
    simp only [run, stepEq, actions, bind_ok]
    cases stepSpec p st r with
    | none => rfl
    | some st' => exact ih st'

def edits (p : Inputs) (st : State) :=
  st.filled.reverse ++ (p.pairs.val.drop st.pairs.length).map (remove .Pair) ++
    (p.offsets.val.drop st.offsets.length).map (remove .Offset)

def finish (p : Inputs) (st : State) : Result (List Own) := do
  if h : st.filled.reverse.length ≤ Std.Usize.max then
    let v ← remove_unused (Vec.from st.filled.reverse h) .Pair p.pairs (idx st.pairs.length)
    let w ← remove_unused v .Offset p.offsets (idx st.offsets.length)
    ok w.val
  else fail .panic

structure Plan extends Inputs where
  fits : ∀ st, actions toInputs requests {} = some st →
    st.pairs.length ≤ Std.Usize.max ∧ st.offsets.length ≤ Std.Usize.max ∧
    (edits toInputs st).length ≤ Std.Usize.max

def spec (p : Plan) := (actions p.toInputs p.requests {}).map (edits p.toInputs)

def build (p : Plan) : Result (Option (List Own)) := do
  let result ← run p.toInputs p.requests {}
  match result with
  | none => ok none
  | some st => do
    let rows ← finish p.toInputs st
    ok (some rows)

theorem buildEq (p : Plan) : build p = ok (spec p) := by
  simp only [build, spec, actionsEq, bind_ok]
  cases h : actions p.toInputs p.requests {} with
  | none => rfl
  | some st =>
    obtain ⟨a,b,c⟩ := p.fits _ h
    have x := idxVal _ a
    have y := idxVal _ b
    simp only [edits, List.length_append, List.length_reverse, List.length_map, List.length_drop] at c
    have room : st.filled.reverse.length ≤ Std.Usize.max := by rw [List.length_reverse]; omega
    obtain ⟨v,first,vs⟩ := releaseEq (Vec.from st.filled.reverse room) .Pair p.pairs (idx st.pairs.length)
      (by simp [x]; omega)
    obtain ⟨w,last,ws⟩ := releaseEq v .Offset p.offsets (idx st.offsets.length)
      (by simp [vs,x,y]; omega)
    simp [finish, show st.filled.length ≤ Std.Usize.max by omega, first, last, vs, ws, x, y, edits]

#print axioms buildEq
end Relr.Extracted.Changes.Refills
