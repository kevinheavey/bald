import ScanStarts
import ScanReach
import ScanGrouped
import ScanReachCases
import Evaluate

/-! The theorems about the order of the scan, for the inputs of `ScanReachCases`: an object, an archive with two members and another archive in its group, and a later
input. -/
open Aeneas Aeneas.Std Result bald_resolve_scan_order ScanReachCases
namespace ScanOrderExample
open ScanReach ScanStarts
open LinkResolve (Place)

theorem size : order.rank.val.length = 5 := by simp [order,words]
theorem sized : Sized order := ⟨by simp [order,words]⟩

/-- From input 3 on, GNU ld comes to input 4 of the next unit after it has gone back to the start of the group. -/
theorem group_first : Before (visits order 3) 1 4 := by
  obtain ⟨c,d,h1,h2,less⟩ := key_order order sized rfl 1#usize 4#usize 3#usize (by rw [size]; decide) (by rw [size]; decide) (by rw [size]; decide)
  exact (less_before order 3 1 4 (by rw [size]; decide) (by rw [size]; decide)).mp (.inl (by simp [ScanReach.group,Ahead,rankOf,startOf,order,words]))
/-- It never goes back to input 0. So that comes last. -/
theorem never_back : order.backward 0#usize 4#usize = ok true := by
  rw [backward_exact order rfl 0#usize 4#usize (by rw [size]; decide) (by rw [size]; decide)]
  simp [rankOf,order,words]
theorem last_of_all : Before (visits order 4) 4 0 :=
  passed_last order 4 4 0 (by rw [size]; decide) (by rw [size]; decide) (by simp [rankOf,order,words]) (by simp)
theorem free : order.blocks 0#usize 4#usize = ok false := blocks_never order rfl _ _

theorem rows : ScanGrouped.Rows order where
  size := sized
  up i j le hj := by
    rw [size] at hj
    interval_cases j <;> interval_cases i <;> simp [rankOf,order,words]
  first i hi := by
    rw [size] at hi
    interval_cases i <;> simp [startOf,order,words]
  whole i k hi low high := by
    rw [size] at hi
    interval_cases i <;> simp [startOf,order,words] at low ⊢ <;> interval_cases k <;> simp_all
/-- Input 3 has the group's archive before it, and input 4 is alone in its unit. -/
theorem in_group : order.grouped 3#usize = ok true ∧ order.grouped 4#usize = ok false := by
  obtain ⟨b,run,yes⟩ := ScanGrouped.grouped_exact order rows 3#usize (by rw [size]; decide)
  obtain ⟨c,run',no⟩ := ScanGrouped.grouped_exact order rows 4#usize (by rw [size]; decide)
  rw [yes.mpr (.inr ⟨1,by rw [size]; decide,by simp [rankOf,order,words],by simp [startOf,order,words]⟩)] at run
  refine ⟨run,?_⟩
  cases c with
  | false => exact run'
  | true =>
    rcases no.mp rfl with ⟨w,h,_⟩ | ⟨j,lt,same,other⟩
    · simp [order] at h
    · rw [size] at lt
      interval_cases j <;> simp [rankOf,startOf,order,words] at same other

/-! The same inputs as the driver gives them. -/
def given : Slice Std.U32 := .from [2#u32,4#u32,4#u32,4#u32,10#u32] (by scalar_tac)
def archive (i : Nat) : Option Str := if i = 1 ∨ i = 2 then some (toStr "a") else if i = 3 then some (toStr "b") else none
def names : core.ops.function.Fn Unit Std.Usize (Option Str) := ⟨⟨⟨fun _ i => ok (archive i.val)⟩,fun f i => ok (archive i.val,f)⟩,fun _ i => ok (archive i.val)⟩

run_def ranked : complete_ranks given
/-- Known ranks stay. -/
theorem ranks_stay : ranked.val = given.val :=
  known_ranks (by simp [given]) (by simp [given]) ranked_run

/-- Input 2 looks at the start of the one before it. -/
theorem back_one : UScalar.sub (2#usize) (1#usize) = ok 1#usize := by
  obtain ⟨z,run,_,e⟩ := Straight.minusSize 2#usize 1#usize (by decide)
  exact (show UScalar.sub _ _ = ok z from run).trans (congrArg ok (UScalar.eq_of_val_eq e))
/-- The loop from input 1 on. -/
run_def starts : archive_starts_loop names ⟨⟨given,1⟩,1#usize⟩ () (words [0#u32]) none using back_one
/-- Input 0 is no member. -/
theorem first_step : archive_starts_loop.body names () ⟨⟨given,0⟩,0#usize⟩ (alloc.vec.Vec.with_capacity Std.U32 (Slice.len given)) none =
    ok (.cont (⟨⟨given,1⟩,1#usize⟩,words [0#u32],none)) := by
  obtain ⟨z,add,_,e⟩ := Straight.plusSize 0#usize 1#usize (by show 0 + 1 ≤ _; scalar_tac)
  have e : z = 1#usize := UScalar.eq_of_val_eq e
  subst e
  have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U32) ⟨⟨given,0⟩,0#usize⟩ =
      ok (some (0#usize,2#u32),⟨⟨given,1⟩,1#usize⟩) := by
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next
    refine (Straight.pass (x := (some 2#u32,⟨given,1⟩)) ?_ _).trans ((Straight.pass add _).trans rfl)
    simp [core.slice.iter.IteratorSliceIter.next,given]
  have cast : UScalar.cast .U32 0#usize = 0#u32 := UScalar.eq_of_val_eq (by simp)
  obtain ⟨w,push,all⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity Std.U32 (Slice.len given)) 0#u32 (by simp [alloc.vec.Vec.with_capacity]; scalar_tac))
  have e : w = words [0#u32] := by
    apply alloc.vec.Vec.ext
    rw [all]; simp [alloc.vec.Vec.with_capacity,words]
  rw [e] at push
  unfold archive_starts_loop.body
  refine (Straight.pass next _).trans ?_
  refine (Straight.pass (x := none) rfl _).trans ?_
  refine (Straight.pass (x := none) rfl _).trans ?_
  simp only [lift,bind_ok,cast]
  exact (Straight.pass push _).trans rfl
theorem starts_run' : archive_starts names given () = ok starts := by
  unfold archive_starts
  refine (Straight.pass (x := (⟨given,0⟩ : core.slice.iter.Iter Std.U32)) rfl _).trans ((Straight.pass (x := (⟨⟨given,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U32))) rfl _).trans ?_)
  exact Evaluate.more first_step starts_run
/-- Both members of the first archive start at input 1. -/
theorem starts_are : ∀ i, i < 5 → rankAt starts.val i = startsOf (rankAt given.val) archive i := fun i h =>
  (starts_exact names (arch := archive) (fun _ _ => rfl) (by simp [given]) starts_run').2 i (by simpa [given] using h)

def place (i : Nat) : Place := if i = 0 then ⟨0,0,0⟩ else if i = 1 then ⟨1,0,0⟩ else if i = 2 then ⟨1,0,1⟩ else if i = 3 then ⟨1,1,0⟩ else ⟨2,0,0⟩
theorem laid : Laid 5 (rankAt given.val) archive place where
  order i j hi hj := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases ‹i = 0 ∨ _› with rfl | rfl | rfl | rfl | rfl <;> rcases ‹j = 0 ∨ _› with rfl | rfl | rfl | rfl | rfl <;> simp [place,Place.Lt]
  unit i j hi hj := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases ‹i = 0 ∨ _› with rfl | rfl | rfl | rfl | rfl <;> rcases ‹j = 0 ∨ _› with rfl | rfl | rfl | rfl | rfl <;> simp [place,rankAt,given]
  shelf i hi _ := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have other : toStr "a" ≠ toStr "b" := by decide +kernel
    rcases this with rfl | rfl | rfl | rfl
    · simp_all [rankAt,given]
    · exact ⟨fun _ => rfl,fun _ => ⟨_,rfl,rfl⟩⟩
    · simpa [place,archive] using Ne.symm other
    · simp [place,archive]
/-- The two members are in one archive, and the second is behind the first. -/
theorem together : startsOf (rankAt given.val) archive 1 = startsOf (rankAt given.val) archive 2 :=
  (starts_shelves laid (by decide) (by decide) (by simp [rankAt,given])).2.1.mpr rfl

end ScanOrderExample
