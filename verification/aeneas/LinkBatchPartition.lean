import LinkKeyIdentity
import LinkBatchNative

/-! The input supplies names in file-slot order. Global IDs, their
bounds and the implication from equal IDs to related queries are results
of the construction. -/
open Aeneas Aeneas.Std Result Relr.Elf Relr.Elf.Objects
open LinkObjects LinkReference.Keys
namespace LinkReference.Batch
set_option maxHeartbeats 3000000

structure FileNames (ss : List Shard) (qs : List Label) (idx : Nat) (f : FileInfo)
    (same : Query → Query → Prop) : Prop where
  length : firstNonlocal f + qs.length = count f
  names : ∀ q ∈ qs, Admits ss q
  consistent : ∀ (i j : Nat) q, qs[i]? = some q → qs[j]? = some q →
    same (symbolAt idx f (firstNonlocal f + i)) (symbolAt idx f (firstNonlocal f + j))

/-- With no symbol table even an empty shard list suffices. -/
theorem FileNames.anonymous {b f} (read : readInfoAs 8 1 b = .ok f) (absent : f.table = 0)
    (ss : List Shard) (idx : Nat) (same : Query → Query → Prop) : FileNames ss [] idx f same := by
  obtain ⟨empty,first,_⟩ := anonymous_table read absent
  exact ⟨by simp [first,count,empty],by simp,by simp⟩

structure Routes (ss : List Shard) (bs : Bases) (qs : List Label) (xs : List Occurrence) : Prop where
  length : xs.length = qs.length
  atSlot : ∀ (i : Nat) x, xs[i]? = some x → ∃ q, qs[i]? = some q ∧ Routed ss bs q x

variable {ss : List Shard} {total : Std.U32} {bs : Bases} {t : LinkReference.Keys.Table}
    {qs : List Label} {idx : Nat} {f : FileInfo}

private theorem routes (alloc : Allocated ss total bs t) (valid : ∀ q ∈ qs, Admits ss q) :
    ∃ xs, Routes ss bs qs xs := by
  induction qs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons q qs ih =>
    obtain ⟨x,h⟩ := alloc.route (valid q List.mem_cons_self)
    obtain ⟨xs,tail⟩ := ih (fun r mem => valid r (List.mem_cons_of_mem _ mem))
    refine ⟨x :: xs,by simp [tail.length],?_⟩
    intro i y hy
    cases i with
    | zero =>
      simp at hy
      subst y
      exact ⟨q,rfl,h⟩
    | succ i => exact tail.atSlot i y hy

theorem file_numbers {same : Query → Query → Prop} (alloc : Allocated ss total bs t)
    (names : FileNames ss qs idx f same)
    (size : f.symbols.size ≤ 2^32) :
    ∃ xs, Routes ss bs qs xs ∧ FileNumbers t xs idx f total.val same := by
  obtain ⟨xs,rows⟩ := routes alloc names.names
  refine ⟨xs,rows,by rw [rows.length,names.length],size,?_,?_,?_⟩
  · rw [← wide total]
    scalar_tac
  · intro x mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨q,_,atName⟩ := rows.atSlot i x hit
    obtain ⟨_,id,_,_,proof,_,bound⟩ := alloc.number atName
    exact ⟨id,proof,bound⟩
  · intro i j x y id hi hj nx ny
    obtain ⟨p,hp,left⟩ := rows.atSlot i x hi
    obtain ⟨q,hq,right⟩ := rows.atSlot j y hj
    rw [alloc.identity left right nx ny] at hp
    exact names.consistent i j q hp hq

end LinkReference.Batch
