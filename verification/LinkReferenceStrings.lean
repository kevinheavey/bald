import LinkReferenceOrigin
import LinkReferenceNames

/-! Recover a bounded, NUL-terminated byte string from either input
format. No native text conversion or assumption about UTF-8 is needed. -/
namespace LinkObjects
open Relr.Elf Relr.Elf.Objects

theorem terminator_iff (b : ByteArray) (start room last : Nat) :
    terminator b start room = some last ↔
    start ≤ last ∧ last < start + room ∧ bytes b last = 0 ∧
      ∀ j, start ≤ j → j < last → bytes b j ≠ 0 := by
  induction room generalizing start with
  | zero =>
    simp only [terminator,reduceCtorEq,Nat.add_zero,false_iff]
    rintro ⟨lo,hi,_⟩
    omega
  | succ n ih =>
    rw [terminator]
    split
    · rename_i zero
      rw [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨Nat.le_refl _,by omega,zero,by intros; omega⟩
      · rintro ⟨lo,_,_,prior⟩
        have no := prior start (Nat.le_refl _)
        omega
    · rename_i nonzero
      rw [ih]
      constructor
      · rintro ⟨lo,hi,endAt,prior⟩
        refine ⟨by omega,by omega,endAt,?_⟩
        intro j left right
        rcases Nat.eq_or_lt_of_le left with rfl | less
        · exact nonzero
        exact prior j less right
      · rintro ⟨lo,hi,endAt,prior⟩
        have ne : start ≠ last := fun e => nonzero (e.symm ▸ endAt)
        exact ⟨by omega,by omega,endAt,fun j left => prior j (by omega)⟩

def StringBytes (b : ByteArray) (start stop : Nat) (xs : List Nat) : Prop :=
  stop ≤ b.size ∧ start + xs.length < stop ∧ bytes b (start + xs.length) = 0 ∧
    ∀ (j : Nat) (h : j < xs.length), xs[j] = bytes b (start+j) ∧ xs[j] ≠ 0

theorem string_iff {b : ByteArray} {start stop : Nat} {xs : List Nat} :
    stringAt b start stop = .ok xs ↔ StringBytes b start stop xs := by
  constructor
  · intro ok
    obtain ⟨_,guarded,rest⟩ := bind_read ok
    have bound := of_decide_eq_true (checked guarded)
    split at rest <;> try contradiction
    rename_i last term
    obtain ⟨lo,hi,zero,nonzero⟩ := (terminator_iff ..).mp term
    simp only [pure,Except.pure,Except.ok.injEq] at rest
    subst xs
    simp only [StringBytes,List.length_map,List.length_range,List.getElem_map,List.getElem_range]
    refine ⟨bound,by omega,by rwa [show start + (last-start) = last by omega],?_⟩
    intro j h
    exact ⟨trivial,nonzero _ (by omega) (by omega)⟩
  · rintro ⟨bound,hi,zero,nonzero⟩
    have term : terminator b start (stop-start) = some (start+xs.length) := by
      refine (terminator_iff ..).mpr ⟨by omega,by omega,zero,?_⟩
      intro j lo lim
      obtain ⟨same,nz⟩ := nonzero (j-start) (by omega)
      rw [show start + (j-start) = j by omega] at same
      rwa [← same]
    have exactBytes : (List.range xs.length).map (fun j => bytes b (start+j)) = xs := by
      apply List.ext_getElem (by simp)
      intro j _ h
      simpa using (nonzero j h).1.symm
    unfold stringAt
    rw [term]
    simp only [Nat.add_sub_cancel_left,exactBytes]
    have pass : decide (stop ≤ b.size) = true := decide_eq_true bound
    rw [pass]
    rfl

theorem StringBytes.small {b start stop xs} (h : StringBytes b start stop xs) :
    ∀ x ∈ xs, x < 256 := by
  intro x m
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
  rw [(h.2.2.2 j hj).1]
  unfold bytes
  split
  · exact UInt8.toNat_lt _
  · decide

end LinkObjects
