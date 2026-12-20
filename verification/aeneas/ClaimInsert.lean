import ClaimOrder

/-! Publishing a disjoint interval introduces exactly one new entry.
In particular insert never replaces a key on a successful claim. -/
open Aeneas Aeneas.Std Result alloc.collections.btree.map
namespace Wasm.Claim

abbrev alloc := core.alloc.AllocatorCloneGlobal

theorem noKey {m : Index} {a b : Std.U64} (v : Valid m)
    (positive : a.val < b.val) (clear : Clear m.entries a.val b.val)
    {l r : Rows} {h : Option Entry} (cut : Cut key a m.entries l h r) : h = none := by
  cases h with
  | none => rfl
  | some e =>
    have inside : e ∈ m.entries := by rw [cut.join]; simp
    have lo : e.1.val < e.2.val := v.positive e inside
    have eq : e.1.val = a.val := cut.equal e rfl
    have := clear e inside
    omega

theorem inserted {m : Index} (v : Valid m) (room : m.entries.length < Std.Usize.max)
    (a b : Std.U64) (positive : a.val < b.val) (clear : Clear m.entries a.val b.val) :
    ∃ after, BTreeMap.insert alloc core.cmp.OrdU64 m a b = ok (none,after) ∧
      Valid after ∧ after.entries.Perm ((a,b)::m.entries) := by
  obtain ⟨l,h,r,cut,_,_,update⟩ := BTreeMap.boundary alloc compares m a v.ordered v.fresh v.size
  have absent := noKey v positive clear cut
  subst h
  have join := cut.join
  simp only [Option.toList_none,List.append_nil] at join
  let after : Index := ⟨l ++ (a,b)::r,true⟩
  have perm : after.entries.Perm ((a,b)::m.entries) := by
    rw [join]
    exact List.perm_middle
  refine ⟨after,update b (Or.inr room),⟨?_,?_,by simp [after],?_⟩,perm⟩
  · intro e he
    rcases List.mem_cons.mp (perm.mem_iff.mp he) with rfl|mem
    · exact positive
    · exact v.positive e mem
  · change (l ++ (a,b)::r).Pairwise Gap
    have pairs := v.disjoint
    rw [join,List.pairwise_append] at pairs
    rw [List.pairwise_append,List.pairwise_cons]
    refine ⟨pairs.1,⟨?_,pairs.2.1⟩,?_⟩
    · intro e mem
      have lt : a.val < e.1.val := cut.after e mem
      have inside : e ∈ m.entries := by rw [join]; simp [mem]
      have hi : e.1.val < e.2.val := v.positive e inside
      exact (clear e inside).resolve_left (by omega)
    · intro e he y hy
      rcases List.mem_cons.mp hy with rfl|rest
      · have lt : e.1.val < a.val := cut.before e he
        have inside : e ∈ m.entries := by rw [join]; simp [he]
        exact (clear e inside).resolve_right (by omega)
      · exact pairs.2.2 e he y rest
  · rw [perm.length_eq,List.length_cons]
    exact room

#print axioms inserted

end Wasm.Claim
