import ShardRegions
import MergeProbe

/-! The table of a section gets the bases of its own output name. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open _root_.bald_layout_bin_merge_dedup (next_range range_returns read_slice at_slice got_mut_returns small_size read_array at_array)
open bald_layout_merge_types (OutputSectionId)
open bald_layout_bin_merge_finish.bald_layout_bin_merge_names (MergeNameId)

theorem name_made (i : Std.Usize) (small : i.val < 2^32) : Ends (MergeNameId.from_usize_unchecked i) fun id => id.val = i.val := by
  have top : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by rw [small_size]; rfl
  have le : i ≤ UScalar.cast .Usize core.num.U32.MAX := by rw [UScalar.le_equiv,top]; omega
  unfold MergeNameId.from_usize_unchecked
  simp only [lift,bind_ok,massert,le,ite_true]
  refine Ends.ret ?_
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt small

/-- Each name is found through its output section, if no two names have the same one. -/
theorem names_ends (osec_of : Slice OutputSectionId) (sections : Std.Usize) (few : osec_of.val.length < 2^32)
    (inside : ∀ o ∈ osec_of.val, o.val < sections.val)
    (apart : ∀ (i j : Nat) (a b : OutputSectionId), osec_of.val[i]? = some a → osec_of.val[j]? = some b → a.val = b.val → i = j) :
    Ends (names_of_outputs osec_of sections) fun r => r.val.length = sections.val ∧
      (∀ (i : Nat) (o : OutputSectionId), osec_of.val[i]? = some o → ∃ id : MergeNameId, id.val = i ∧ r.val[o.val]? = some (some id)) ∧
      ∀ (x : Nat) (id : MergeNameId), r.val[x]? = some (some id) → ∃ o, osec_of.val[id.val]? = some o ∧ o.val = x := by
  unfold names_of_outputs
  obtain ⟨v,run,all,_⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneOption MergeNameId.Insts.CoreCloneClone) none sections rfl)
  simp only [run,bind_ok]
  unfold names_of_outputs_loop
  refine Ends.loops (fun x => ∃ k, k ≤ osec_of.val.length ∧ x.1.start.val = k ∧ x.1.end.val = osec_of.val.length ∧ x.2.val.length = sections.val ∧
      (∀ (i : Nat) (o : OutputSectionId), i < k → osec_of.val[i]? = some o → ∃ id : MergeNameId, id.val = i ∧ x.2.val[o.val]? = some (some id)) ∧
      ∀ (x' : Nat) (id : MergeNameId), x.2.val[x']? = some (some id) → ∃ o, osec_of.val[id.val]? = some o ∧ o.val = x')
    (fun x => osec_of.val.length - x.1.start.val) ?_ ⟨0,Nat.zero_le _,rfl,by simp,by rw [all]; simp,fun i o lt => absurd lt (Nat.not_lt_zero _),fun x id no => by
      have := List.mem_of_getElem? no
      rw [all] at this
      cases (List.mem_replicate.mp this).2⟩
  rintro ⟨range,names⟩ ⟨k,within,at_,stop,len,found,back_⟩
  dsimp only at at_ stop len found back_
  unfold names_of_outputs_loop.body
  dsimp only [uncurry]
  refine (range_returns _).step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none =>
    obtain rfl : k = osec_of.val.length := by have := over rfl; omega
    exact Ends.ret ⟨len,fun i o at_ => found i o (List.getElem?_eq_some_iff.mp at_).1 at_,back_⟩
  | some new =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    refine Ends.step (name_made range.start (by omega)) fun id id_ => ?_
    refine (read_slice (by omega)).step fun o o_ => ?_
    have o_ := at_slice o o_
    have low := inside o (List.mem_of_getElem? o_)
    simp only [OutputSectionId.index,bind_ok]
    refine (got_mut_returns (by rw [small_size,len]; exact low)).step fun r r_ => Ends.ret ⟨⟨k+1,by omega,by dsimp only; omega,by dsimp only; rw [same]; exact stop,?_,?_,?_⟩,by dsimp only; omega⟩
    · dsimp only
      rw [(got_mut r r_).2,List.length_set]
      exact len
    · intro i p lt' p_
      dsimp only
      rw [(got_mut r r_).2,small_size,List.getElem?_set]
      by_cases eq : o.val = p.val
      · have := apart _ _ _ _ o_ p_ eq
        rw [ite_eq_left eq,ite_eq_left (by rw [len]; exact low)]
        exact ⟨id,by omega,rfl⟩
      · rw [ite_eq_right eq]
        refine found i p ?_ p_
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with lt' | rfl
        · exact lt'
        · rw [at_] at o_
          rw [o_] at p_
          cases p_
          exact absurd rfl eq
    · intro x id' here
      dsimp only at here
      rw [(got_mut r r_).2,small_size,List.getElem?_set] at here
      by_cases eq : o.val = x
      · rw [ite_eq_left eq,ite_eq_left (by rw [len]; exact low)] at here
        cases here
        exact ⟨o,by rw [id_]; exact o_,eq⟩
      · rw [ite_eq_right eq] at here
        exact back_ x id' here

/-- So a table whose section is in the output section of name `i` gets the bases of that name, which `place_name_ends` keeps below 4 GiB. -/
theorem bases_ends {shards : Std.Usize} (names : Slice (Option MergeNameId)) (all : Slice (Array Std.U64 shards)) (o : OutputSectionId) (i : Nat)
    (named : ∃ id : MergeNameId, id.val = i ∧ names.val[o.val]? = some (some id)) (bases : Array Std.U64 shards) (mine : all.val[i]? = some bases)
    (small : ∀ b ∈ bases.val, b.val < 2^32) :
    Ends (bases_in names all o) fun r => r.val.map (·.val) = bases.val.map (·.val) := by
  obtain ⟨id,id_,at_⟩ := named
  unfold bases_in
  simp only [OutputSectionId.index,bind_ok]
  refine (read_slice (by rw [small_size]; exact (List.getElem?_eq_some_iff.mp at_).1)).step fun n n_ => ?_
  have n_ := at_slice n n_
  rw [small_size,at_] at n_
  cases n_
  simp only [MergeNameId.index,bind_ok]
  refine (read_slice (by rw [small_size,id_]; exact (List.getElem?_eq_some_iff.mp mine).1)).step fun own own_ => ?_
  have own_ := at_slice own own_
  rw [small_size,id_,mine] at own_
  cases own_
  have spec := core.array.from_fn.spec shards (bases_in.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32 shards) bases
    (fun _ g => g = bases) (fun sh x => ∃ b, bases.val[sh]? = some b ∧ x.val = b.val) rfl fun sh g lt same => ?_
  · obtain ⟨r,run,each⟩ := Straight.result spec
    refine ⟨r,run,List.ext_getElem (by simp) fun sh one two => ?_⟩
    simp only [List.length_map] at one two
    obtain ⟨b,here,eq⟩ := each sh one
    rw [List.getElem?_eq_getElem two] at here
    cases here
    simpa using eq
  · subst same
    obtain ⟨b,got_⟩ := read_array (v := g) (i := sh) (by rw [g.property]; exact lt)
    have here := at_array b got_
    simp only [bases_in.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,bases_in.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut,uncurry,got_,lift,bind_ok]
    refine (WP.spec_ok _).mpr ⟨⟨b,here,?_⟩,rfl⟩
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (small b (List.mem_of_getElem? here))

#print axioms names_ends
#print axioms bases_ends
end bald_layout_bin_merge_finish
