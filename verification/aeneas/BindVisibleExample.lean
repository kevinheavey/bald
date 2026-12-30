import BindVisible
import AssignedNamesCases
import UndefinedNamesCases
import RunForward
import WalkNotedExample

/-! An example for `finished_visible` and `visible_exact`: the table has one name, which an object defines. For the second theorem it is the `f` of `WalkNotedExample`, which two objects define. -/
open Aeneas Aeneas.Std Result
open BindFinish
namespace BindVisibleExample
set_option maxRecDepth 100000

abbrev Name := Assign.Global (σ := Unit)
/-- A name that is defined as a number, with this visibility. -/
def one (v : Std.U8) : Name := ⟨(),0#u32,.Absolute 5#u64 0#u64 0#u8 false,3#u8,0#u8,v,0#u8,.None,false,false,0#u8⟩
def names (v : Std.U8) : alloc.vec.Vec Name := .from [one v] (by simp; scalar_tac)
def plan : bald_resolve_assign.order.Plan := ⟨false,Slice.new _,Slice.new _⟩

/-- The step for undefined names, for a table with one name that is defined as a number. -/
def steps : bald_resolve_assign.order.Others (σ := Unit) Unit where
  __ := AssignedNamesCases.alone
  bind s sh gs v := match gs.val with
    | [g] => match g.def with
      | .Absolute .. => if g.rank = 3#u8 then ok (sh,gs,s,v) else fail .panic
      | _ => fail .panic
    | _ => fail .panic

private theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

theorem idle : bald_resolve_assign.Idle steps where
  target h := by rw [← same h]; exact ⟨rfl,rfl,rfl⟩
  numbers h := by rw [← same h]; exact ⟨rfl,rfl⟩
  forced h := by rw [← same h]; exact ⟨rfl,rfl⟩
  after h := by rw [← same h]; exact ⟨rfl,rfl⟩
  aliases h := by rw [← same h]; exact ⟨rfl,rfl⟩

theorem handled : Runs steps UndefinedNamesCases.alone UndefinedNamesCases.rules := by
  refine ⟨rfl,fun s sh gs v r ran => ?_⟩
  simp only [steps] at ran
  split at ran
  case h_2 => simp at ran
  rename_i g only_
  split at ran
  case h_2 => simp at ran
  rename_i value size kind named def_
  split at ran
  case isFalse => simp at ran
  rename_i rank
  rw [← same ran]
  let h : Undef.Global (σ := Unit) := ⟨UndefinedNamesCases.list [],g.strong,.Absolute value size kind named,3#u8,0#u8,g.visibility,0#u8,.None,false,false,0#u8⟩
  let hs : Slice (Undef.Global (σ := Unit)) := Slice.from [h] (by simp; scalar_tac)
  have listed : Seen (τ := Unit) gs.val hs.val := by
    refine ⟨by rw [only_]; simp [hs],fun i a b ha hb => ?_⟩
    rw [only_] at ha
    match i with
    | 0 =>
      cases ha
      have : b = h := by simpa [hs] using hb.symm
      subst this
      exact ⟨rank,rfl⟩
    | i+1 => simp at ha
  refine ⟨hs,hs,UndefinedNamesCases.list [],alloc.vec.Vec.new _,(),(),⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩,
    ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩,listed,listed,by simp [UndefinedNamesCases.list],?_,?_⟩
  · forward [bald_resolve_bind_undefined.bind.pending, UndefinedNamesCases.list]
  · forward [bald_resolve_bind_undefined.bind.bind_all, UndefinedNamesCases.list]

theorem runs (v : Std.U8) : ∃ r, bald_resolve_assign.order.settle steps () ⟨alloc.vec.Vec.new _,none⟩ (names v) (alloc.vec.Vec.new _) () plan () = ok r := by
  refine ⟨?_,?_⟩
  rotate_left
  · forward [bald_resolve_assign.order.settle, bald_resolve_assign.order.take_bounds, plan, steps, AssignedNamesCases.alone, names, one, U32.rMax, Usize.rMax]
    exact rfl

/-- The name keeps its definition. -/
theorem there {v : Std.U8} {r} (ran : bald_resolve_assign.order.settle steps () ⟨alloc.vec.Vec.new _,none⟩ (names v) (alloc.vec.Vec.new _) () plan () = ok r) :
    ∃ g, r.2.2.1.val[0]? = some g ∧ g.rank ≠ 0#u8 := by
  obtain ⟨_,_,_,_,_,bind_,first,last,_⟩ := bald_resolve_assign.settled_steady idle ran
  obtain ⟨g1,at1,_,r1⟩ := first 0 (one v) (by simp [names])
  obtain ⟨g2,at2,r2,_⟩ := leaves handled bind_ 0 g1 at1
  obtain ⟨g3,at3,_,r3⟩ := last 0 g2 at2
  exact ⟨g3,at3,r3 (r2 ▸ r1 (by simp [one]))⟩

/-- **A protected name stays protected.** -/
theorem stays_protected : ∃ r g, bald_resolve_assign.order.settle steps () ⟨alloc.vec.Vec.new _,none⟩ (names 3#u8) (alloc.vec.Vec.new _) () plan () = ok r ∧
    r.2.2.1.val[0]? = some g ∧ g.visibility = 3#u8 := by
  obtain ⟨r,ran⟩ := runs 3#u8
  obtain ⟨g,at_,strong⟩ := there ran
  exact ⟨r,g,ran,at_,finished_visible handled idle ran (i := 0) (g := one 3#u8) (by simp [names]) at_ strong⟩

/-- What the walk leaves for the `f` of `WalkNotedExample`. -/
def walked : Walk.Global (σ := Unit) := {SymbolStepCases.fresh with rank := 3#u8}

/-- **The name `f` has the default visibility in the finished table.** The second definition asks for a hidden one, but loses, so the Lean linker's notes agree. -/
theorem agrees : ∃ r g, bald_resolve_assign.order.settle steps () ⟨alloc.vec.Vec.new _,none⟩ (names 0#u8) (alloc.vec.Vec.new _) () plan () = ok r ∧
    r.2.2.1.val[0]? = some g ∧ g.visibility.val = SystemLink.noted (SystemLink.Resolved.notes SystemHiddenLink.chosen []) "f" ∧ g.visibility.val = 0 := by
  obtain ⟨r,ran⟩ := runs 0#u8
  obtain ⟨x,y,l,m,history,once,left,right⟩ := SystemHiddenLink.history
  obtain ⟨g,at_,strong⟩ := there ran
  have agree := visible_exact (h := walked) (g := one 0#u8) (i := 0) handled idle ran (WalkNotedExample.all left right) WalkNotedExample.occurs history
    (SystemHiddenLink.sorted x l y m) (WalkNotedExample.loads once) (fun _ _ => rfl) [] (p := (0,0)) WalkNotedExample.here (fun _ _ o mo => by cases Array.mem_toList_iff.mpr mo)
    (.inl WalkNotedExample.shown) (by rw [WalkNotedExample.both.1]; rfl) (by simp [names]) rfl at_ strong
  rw [WalkNotedExample.name_] at agree
  exact ⟨r,g,ran,at_,agree,agree.trans SystemHiddenLink.seen⟩

#print axioms stays_protected
#print axioms agrees
end BindVisibleExample
