import MergeSplit
import MergeEnds

/-! A section that Bald may merge has a scan: its strings end at their first zero, and its constants have one size. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_layout_bin_merge_dedup
open bald_layout_bin_merge_core
variable {σ : Type} [Foreign σ]

theorem fragment_hashed (hashable : Hashable (σ := σ)) (hash2 : Bool) (bytes : List Std.U8) (small : bytes.length < 2^32) :
    ∃ f : FragStage, f.len.val = bytes.length ∧ Hashed (σ := σ) hash2 bytes f := by
  let s : Slice Std.U8 := .from bytes (by scalar_tac)
  have is : s.val = bytes := by simp [s]
  obtain ⟨h,one⟩ := hashable.1 s
  obtain ⟨h2,two⟩ := hashable.2 s
  let len : Std.U32 := Std.U32.ofNatCore bytes.length (by scalar_tac)
  have len_ : len.val = bytes.length := by simp [len]
  cases hash2 with
  | true => exact ⟨⟨h,h2,len⟩,len_,s,is,one,two⟩
  | false => exact ⟨⟨h,0#u64,len⟩,len_,s,is,one,rfl⟩

/-- From any place between two units, the rest of the section can be cut. -/
theorem cut_from (hashable : Hashable (σ := σ)) {data : List Std.U8} {strings hash2 : Bool} {u : Nat} (some_ : 0 < u) (whole : data.length % u = 0) (small : data.length < 2^32)
    (ends : strings = true → zeroAt data u (data.length - u)) : ∀ (n upto : Nat) (st : List FragStage), data.length - upto ≤ n → upto ≤ data.length → upto % u = 0 →
      Cut (σ := σ) data strings u hash2 st upto → ∃ st, Cut (σ := σ) data strings u hash2 st data.length := by
  classical
  intro n
  induction n with
  | zero => intro upto st few le _ cut; exact ⟨st,by rw [show data.length = upto by omega]; exact cut⟩
  | succ n ih =>
    intro upto st few le even cut
    by_cases done_ : upto = data.length
    · exact ⟨st,done_ ▸ cut⟩
    -- At least one unit is left.
    have room : upto + u ≤ data.length := by
      obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero even
      obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero whole
      have lt : a < b := Nat.lt_of_mul_lt_mul_left (a := u) (by omega)
      have := Nat.mul_le_mul_left u (Nat.succ_le_of_lt lt)
      rw [Nat.mul_succ] at this
      omega
    obtain ⟨len,piece⟩ : ∃ len, Piece data strings u upto len := by
      cases strings with
      | false => exact ⟨u,some_,room,even,Nat.mod_self u,rfl⟩
      | true =>
        have last : ∃ e, upto ≤ e ∧ e % u = 0 ∧ e + u ≤ data.length ∧ zeroAt data u e := by
          refine ⟨data.length - u,by omega,?_,by omega,ends rfl⟩
          have := Nat.add_mod_right (data.length - u) u
          rw [Nat.sub_add_cancel (by omega),whole] at this
          exact this.symm
        obtain ⟨from_,unit,inside,zero⟩ := Nat.find_spec last
        have least := fun i lt => Nat.find_min last (m := i) lt
        generalize Nat.find last = e at from_ unit inside zero least
        refine ⟨e + u - upto,by omega,by omega,even,?_,by rw [show upto + (e + u - upto) - u = e by omega]; exact zero,fun i lo hi iu at_ => ?_⟩
        · obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero even
          obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero unit
          have : e + u - upto = u * (b + 1 - a) := by rw [Nat.mul_sub,Nat.mul_add,Nat.mul_one,← hb,← ha]
          rw [this]; exact Nat.mul_mod_right u _
        · exact least i (by omega) ⟨lo,iu,by omega,at_⟩
    have inside := piece.inside
    have pos := piece.some_
    have size : ((data.drop upto).take len).length = len := by simp; omega
    obtain ⟨f,flen,hashed⟩ := fragment_hashed hashable hash2 ((data.drop upto).take len) (by rw [size]; omega)
    rw [size] at flen
    subst flen
    refine ih (upto + f.len.val) (st ++ [f]) (by omega) inside ?_ (cut.push f piece hashed)
    rw [Nat.add_mod,even,piece.length]; simp

/-- **Every section that can be merged has a scan.** -/
theorem cut_exists (hashable : Hashable (σ := σ)) {data : List Std.U8} {strings : Bool} (hash2 : Bool) {u : Nat} (some_ : 0 < u) (whole : data.length % u = 0) (small : data.length < 2^32)
    (ends : strings = true → zeroAt data u (data.length - u)) : ∃ st, Cut (σ := σ) data strings u hash2 st data.length :=
  cut_from hashable some_ whole small ends data.length 0 [] (Nat.sub_le _ _) (Nat.zero_le _) (Nat.zero_mod u) ⟨rfl,fun k f no => by simp at no⟩

#print axioms cut_exists
end bald_layout_bin_merge_dedup
