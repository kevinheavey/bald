import ComdatMask
import IteratorStream

/-! Native discard masks accumulate the section numbers of losing
groups. Duplicates are harmless and the first invalid index stops
the walk before that index or any later member is written. -/
open Aeneas Aeneas.Std Result ControlFlow
open ComdatMask ComdatMask.bald_input_types
namespace LinkReference.Comdat
set_option maxHeartbeats 2000000

abbrev Mask := Slice Bool
abbrev Member := Std.U32

def walk : List Member → Mask → Bool × Mask
  | [], m => (true,m)
  | x :: xs, m =>
    if x.val < m.val.length then walk xs (m.set (UScalar.cast .Usize x) true)
    else (false,m)

private theorem stepped {it : core.slice.iter.Iter Member} {xs : List Member}
    (trace : IteratorStream.Reads core.slice.iter.IteratorSliceIter.next it xs) (m : Mask) :
    mark_members_loop it m = ok (walk xs m) := by
  induction trace generalizing m with
  | nil stop =>
    unfold mark_members_loop
    rw [loop.eq_def]
    simp [mark_members_loop.body,stop,walk]
  | @cons i j x xs step _ ih =>
    unfold mark_members_loop at ih ⊢
    rw [loop.eq_def]
    by_cases valid : x.val < m.val.length
    · have store : mark_members_loop.body i m = ok (cont (j,m.set (UScalar.cast .Usize x) true)) := by
        simp [mark_members_loop.body,step,SectionId.impl.index,Slice.update,valid,
          Slice.set,Slice.setAtNat]
      rw [walk,ite_eq_left valid]
      simp only [store,bind_ok]
      exact ih _
    · have stop : mark_members_loop.body i m = ok (done (false,m)) := by
        simp [mark_members_loop.body,step,SectionId.impl.index,valid]
      rw [walk,ite_eq_right valid]
      simp [stop]

theorem marked (m : Mask) (xs : Slice Member) :
    mark_members m xs = ok (walk xs.val m) := by
  simp only [mark_members,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok]
  exact stepped (IteratorStream.slice xs) m

def Contains (m : Mask) (n : Nat) := m.val[n]? = some true

theorem advance (m : Mask) (xs rest : List Member)
    (inside : ∀ x ∈ xs, x.val < m.val.length) :
    ∃ u, walk (xs ++ rest) m = walk rest u ∧ u.val.length = m.val.length ∧
      ∀ n, Contains u n ↔ Contains m n ∨ n ∈ xs.map UScalar.val := by
  induction xs generalizing m with
  | nil => exact ⟨m,rfl,rfl,by simp⟩
  | cons x xs ih =>
    have hit := inside x List.mem_cons_self
    obtain ⟨u,run,len,bits⟩ := ih (m.set (UScalar.cast .Usize x) true)
      (fun y h => by simpa using inside y (List.mem_cons_of_mem _ h))
    refine ⟨u,by rw [List.cons_append,walk,ite_eq_left hit,run],by simpa using len,?_⟩
    intro n
    rw [bits]
    by_cases eq : n = x.val
    · subst n
      simp [Contains,hit]
    · simp [Contains,eq,Ne.symm eq]

theorem success (m : Mask) (xs : Slice Member)
    (inside : ∀ x ∈ xs.val, x.val < m.val.length) :
    ∃ u, mark_members m xs = ok (true,u) ∧ u.val.length = m.val.length ∧
      ∀ n, Contains u n ↔ Contains m n ∨ n ∈ xs.val.map UScalar.val := by
  obtain ⟨u,run,len,bits⟩ := advance m xs.val [] inside
  rw [List.append_nil] at run
  exact ⟨u,by rw [marked,run,walk],len,bits⟩

theorem failure (m : Mask) (xs : Slice Member) (good rest : List Member) (bad : Member)
    (parts : xs.val = good ++ bad :: rest) (inside : ∀ x ∈ good, x.val < m.val.length)
    (outside : m.val.length ≤ bad.val) :
    ∃ u, mark_members m xs = ok (false,u) ∧ u.val.length = m.val.length ∧
      ∀ n, Contains u n ↔ Contains m n ∨ n ∈ good.map UScalar.val := by
  obtain ⟨u,run,len,bits⟩ := advance m good (bad :: rest) inside
  refine ⟨u,?_,len,bits⟩
  rw [marked,parts,run,walk,ite_eq_right (by omega)]

end LinkReference.Comdat
