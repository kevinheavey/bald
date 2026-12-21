import LinkNativeAlign

/-! Output starts and boundaries between loads. With separate loadable
segments Rust rounds the file and memory cursors independently. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open Relr.Dynamic.Place Relr.Dynamic.Place.Extracted LinkObjects
open bald_layout_user_placement bald_layout_control bald_arithmetic
namespace LinkReference.Native
set_option maxHeartbeats 2000000

private theorem roundedAt (n : Nat) {a : Nat} (pos : 0 < a) :
    Mir.up n a = Packing.roundTo a n := by
  simpa using multiple (Nat.zero_le n) pos (dvd_zero _)

def alignStart (n a : Nat) : Result Nat := do
  let x ← checked_align_up_pow2 (scalar n) (scalar a)
  match x with
  | some v => ok v.val
  | none => fail .panic

theorem alignStart_ok {a n : Nat} (dvd : a ∣ maxAlignment)
    (fit : Packing.roundTo a n < bound) :
    alignStart n a = ok (Packing.roundTo a n) := by
  have valid := valid_align dvd
  have pos := valid_pos valid
  have na := scalar_ok (show a < bound from of_decide_eq_true (Bool.and_eq_true _ _ |>.mp valid).2)
  have nn := scalar_ok (lt_of_le_of_lt (Packing.rounded pos n).1 fit)
  obtain ⟨x,run,answer⟩ := returned (alignChecked (scalar n) (scalar a) (by rwa [na]))
  rw [nn,na,roundedAt _ pos,ite_eq_left fit] at answer
  cases x with
  | none => contradiction
  | some val =>
    have eq : val.val = Packing.roundTo a n := Option.some.inj answer
    simp [alignStart,run,eq]

private theorem roundedPage (n : Nat) : Mir.up n page = up n := by
  rw [roundedAt _ (by decide)]
  unfold Packing.roundTo page up
  omega

def separate (prev next : Std.U32) (n f : Nat) : Result (Nat × Nat) := do
  let x ← next_segment_start .Loadable prev next (scalar n) (scalar f) (scalar page)
  match x with
  | some pair => ok (project pair)
  | none => fail .panic

theorem separate_ok (prev next : Std.U32) {n f : Nat} (virt : up n < bound) (file : up f < bound) :
    separate prev next n f = ok (up n,up f) := by
  have pageSize := scalar_ok (show page < bound by decide)
  have nn := scalar_ok (lt_of_le_of_lt (up_spec n).1 virt)
  have ff := scalar_ok (lt_of_le_of_lt (up_spec f).1 file)
  obtain ⟨x,run,answer⟩ := returned (segment .Loadable prev next (scalar n) (scalar f) (scalar page)
    (by rw [pageSize]; decide))
  simp only [nn,ff,pageSize,pads,Mir.segment,ite_true,roundedPage,fit,virt,file,and_self] at answer
  cases x with
  | none => contradiction
  | some p =>
    have eq : project p = (up n,up f) := Option.some.inj answer
    simp [separate,run,eq]

end LinkReference.Native
