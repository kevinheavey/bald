import PeAppend

/-! A section of 13 bytes that gets a thing at its end, then all of another section, and then a thing in between. -/
open Aeneas Aeneas.Std Result bald_pe_write_plan
open AlignUp RunPacking PeLink.Meaning PeAppend
namespace AppendExample
-- Each overflow mode has its own spelling of a difference.
set_option linter.unusedSimpArgs false

def sec (align size : Std.U64) : OutSec := ⟨none,alloc.vec.Vec.new _,0#u32,align,size,0#u64,0#u64,true,none⟩

theorem four : Power 4#u64 := ⟨2,by decide,rfl⟩
theorem eight : Power 8#u64 := ⟨3,by decide,rfl⟩

/-- `r` is the next multiple of `a`. -/
private theorem up {x a m s r : Std.U64} (h : Power a) (less : m.val = a.val-1) (sum : Std.U64.checked_add x m = some s) (is : s &&& ~~~m = r) :
    bald_arithmetic.checked_align_up_pow2 x a = ok (some r) := by
  obtain ⟨z,minus,minus',zv⟩ := Straight.minus64 a 1#u64 (by have := h.pos; show 1 ≤ a.val; omega)
  obtain rfl : z = m := UScalar.eq_of_val_eq (by rw [zv,less]; rfl)
  have two : a.val.isPowerOfTwo := (power_iff a).mpr h
  simp [bald_arithmetic.checked_align_up_pow2,bald_arithmetic.Pow2Alignment.new,bald_arithmetic.Pow2Alignment.checked_align_up,bald_arithmetic.Pow2Alignment.align_down,
    core.num.U64.is_power_of_two,UScalar.is_power_of_two,lift,two,minus,minus',sum,is]

private theorem last : bald_arithmetic.checked_align_up_pow2 13#u64 8#u64 = ok (some 16#u64) := up eight (m := 7#u64) (s := 20#u64) rfl rfl rfl
private theorem first : bald_arithmetic.checked_align_up_pow2 0#u64 8#u64 = ok (some 0#u64) := up eight (m := 7#u64) (s := 7#u64) rfl rfl rfl
private theorem room : bald_arithmetic.checked_align_up_pow2 6#u64 8#u64 = ok (some 8#u64) := up eight (m := 7#u64) (s := 13#u64) rfl rfl rfl

def need : Key → Need
  | .part 0 0 => ⟨13,4,false⟩
  | .part 0 1 => ⟨2,8,false⟩
  | .own 0 => ⟨6,8,false⟩
  | _ => ⟨0,1,false⟩

/-- The section has the number 0. Another one of two bytes has the number 1. -/
def before : Packed where
  outs := [(13,4),(2,8)]
  spot
    | .part 0 0 => some (0,0)
    | .part 0 1 => some (1,0)
    | _ => none

private theorem known {k : Key} {i p : Nat} (h : before.spot k = some (i,p)) : (k = .part 0 0 ∧ i = 0 ∧ p = 0) ∨ (k = .part 0 1 ∧ i = 1 ∧ p = 0) := by
  unfold before at h
  dsimp only at h
  split at h <;> cases h
  · exact .inl ⟨rfl,rfl,rfl⟩
  · exact .inr ⟨rfl,rfl,rfl⟩

/-- Six bytes at a multiple of 8. -/
theorem appended : ∃ (p : Std.U64) (os : OutSec), (sec 4#u64 13#u64).append 8#u64 6#u64 = ok (some p,os) ∧ ∃ after, Packed.Step need before after ∧ after.spot (.own 0) = some (0,p.val) := by
  obtain ⟨r,os,run,spec⟩ := append_ok (sec 4#u64 13#u64) 8#u64 6#u64 four eight
  have some_ : ∃ p, r = some p := by
    have sum : Std.U64.checked_add 16#u64 6#u64 = some 22#u64 := rfl
    simp [OutSec.append,sec,last,sum,lift] at run
    exact ⟨_,run.1.symm⟩
  obtain ⟨p,rfl⟩ := some_
  exact ⟨p,os,run,_,(spec p rfl).1.give (y := before) (need := need) (i := 0) (k := .own 0) rfl (by decide) (by decide),by simp⟩

/-- The two bytes of the other section. -/
theorem merged : ∃ (p : Std.U64) (os : OutSec), (sec 4#u64 13#u64).append_section (sec 8#u64 2#u64) = ok (some p,os) ∧
    ∃ after, Packed.Step need before after ∧ after.spot (.part 0 1) = some (0,p.val) := by
  obtain ⟨r,os,run,spec⟩ := section_ok (sec 4#u64 13#u64) (sec 8#u64 2#u64) four eight
  have some_ : ∃ p, r = some p := by
    have sum : Std.U64.checked_add 16#u64 2#u64 = some 18#u64 := rfl
    simp [OutSec.append_section,OutSec.raw_size,OutSec.append,sec,last,sum,lift] at run
    exact ⟨_,run.1.symm⟩
  obtain ⟨p,rfl⟩ := some_
  exact ⟨p,os,run,_,(spec p rfl).merge (y := before) (need := need) (s := 1) (d := 0) (o := (0,8)) (by decide) rfl rfl,rfl⟩

/-- Six bytes ahead of all that is there. -/
theorem inserted : ∃ (p by_ : Std.U64) (os : OutSec), (sec 4#u64 13#u64).insert 0#u64 8#u64 6#u64 = ok (some (p,by_),os) ∧
    ∃ after last, Packed.Step need before after ∧ Packed.Step need after last ∧ last.spot (.part 0 0) = some (0,by_.val) ∧ last.spot (.own 0) = some (0,p.val) := by
  obtain ⟨r,os,run,spec⟩ := insert_ok (sec 4#u64 13#u64) 0#u64 8#u64 6#u64 four eight
  have some_ : ∃ p, r = some p := by
    have sum : Std.U64.checked_add 0#u64 6#u64 = some 6#u64 := rfl
    have sum2 : Std.U64.checked_add 13#u64 8#u64 = some 21#u64 := rfl
    have max_ : core.cmp.impls.OrdU64.max 4#u64 8#u64 = 8#u64 := rfl
    obtain ⟨d,minus,minus',dv⟩ := Straight.minus64 6#u64 0#u64 (by decide)
    obtain rfl : d = 6#u64 := UScalar.eq_of_val_eq dv
    simp [OutSec.insert,sec,first,room,sum,sum2,max_,minus,minus',lift] at run
    exact ⟨_,run.1.symm⟩
  obtain ⟨⟨p,by_⟩,rfl⟩ := some_
  have step := (spec p by_ rfl).step (y := before) (need := need) (i := 0) (fun _ => true) rfl (fun k q _ _ => Nat.zero_le q) (fun _ _ _ h => by cases h)
  have put := (spec p by_ rfl).put (y := before) (need := need) (i := 0) (moves := fun _ => true) (k := .own 0) rfl (Nat.zero_le _) (fun k q _ _ => Nat.zero_le q) (fun _ _ _ h => by cases h)
    (by decide) (by decide)
  exact ⟨p,by_,os,run,_,_,step,put,by simp [before],by simp⟩

#print axioms appended
#print axioms merged
#print axioms inserted
end AppendExample
