import LinkReferenceAArch64Patch
import LinkReferenceAArch64RelaxProofs

/-! Every patch is checked, including any superseded one. Resolution
retains the original relocation when no symbol supplies a word. -/
namespace LinkReference.AArch64.Patch
open Arch LinkObjects LinkPlan LinkResolve Relr.Elf

theorem resolved {j r out} (ok : resolve j r = .ok out) :
    (∀ t ∈ patches r, valid j t = true) ∧
    (((∀ t ∈ patches r, t.winner j = none) ∧ out = {r with more := []}) ∨
      ∃ pre t post d, patches r = pre ++ t :: post ∧ t.winner j = some d ∧
        (∀ q ∈ post, q.winner j = none) ∧ absolute j d = true ∧
        0 ≤ (d.value : Int) + t.addend ∧ (d.value : Int) + t.addend < 2^32 ∧
        out.owner = r.owner ∧ out.offset = r.offset ∧ out.code = 316 ∧
        (out.original : Int) = (d.value : Int) + t.addend) := by
  obtain ⟨_,check,rest⟩ := bind_read ok
  have all := List.all_eq_true.mp (show (patches r).all (valid j) = true from checked check)
  refine ⟨all,?_⟩
  dsimp only at rest
  split at rest
  case h_2 =>
    rename_i missing
    cases rest
    left
    refine ⟨?_,rfl⟩
    have no : (patches r).reverse.find? (fun t => (t.winner j).isSome) = none := by
      cases h : (patches r).reverse.find? (fun t => (t.winner j).isSome)
      · rfl
      · exact (missing _ h).elim
    simpa using List.find?_eq_none.mp no
  rename_i t found
  split at rest
  case h_2 => cases rest
  rename_i d winner
  cases rest
  have validRow := all t (List.mem_reverse.mp (List.mem_of_find?_eq_some found))
  simp [valid,winner] at validRow
  obtain ⟨_,after,before,eq,later⟩ := List.find?_eq_some_iff_append.mp found
  have split := congrArg List.reverse eq
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,
    List.append_assoc,List.singleton_append] at split
  right
  refine ⟨before.reverse,t,after.reverse,d,split,winner,?_,?_,?_,?_,rfl,rfl,rfl,?_⟩
  · simpa using later
  · exact validRow.2.1
  · exact validRow.2.2.1
  · exact validRow.2.2.2
  · exact Int.toNat_of_nonneg validRow.2.2.1

theorem selected {j rs out} (ok : select j rs = .ok out) :
    out.length = rs.length ∧ ∀ (i : Nat) r, rs[i]? = some r →
      ∃ q, out[i]? = some q ∧ resolve j r = .ok q := by
  unfold select at ok
  split at ok
  · exact read_slots ok
  rename_i skip
  cases ok
  refine ⟨rfl,?_⟩
  intro i r slot
  refine ⟨r,slot,?_⟩
  have row := List.mem_of_getElem? slot
  simp only [List.any_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',
    not_exists,not_and,not_or] at skip
  obtain ⟨code,more⟩ := skip r row
  have empty : r.more = [] := List.isEmpty_iff.mp (by simpa using more)
  simp [resolve,patches,code,empty,need,pure,Except.pure,Bind.bind,Except.bind]
  exact congrArg (fun more => {r with more}) empty.symm

theorem word_image {arch initial rs j b r} (file : (image arch j).encode = some b)
    (linked : AArch64.backend.relocate initial rs = .ok j ∨
      Relax.backend.relocate initial rs = .ok j)
    (row : r ∈ rs) (kind : r.code = 316) :
    r.place j % 4 = 0 ∧ number b (r.file j) 4 = r.original := by
  obtain ⟨_,_,_,_,ws,_,_,placement,enc,live⟩ :=
    Relax.independent linked row (by simp [kind])
  have encoded : emit (r.place j) r = .ok ws := by
    simp only [encode,kind,Nat.reduceBEq,Bool.or_self,ite_true] at enc
    simpa only [Fixup.place,placement] using! enc
  obtain ⟨_,step,done⟩ := bind_read encoded
  have limits := checked step
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at limits
  cases done
  exact ⟨limits.1,word_read file (live _ (List.mem_singleton_self _)) limits.2⟩

end LinkReference.AArch64.Patch
