import IndexedSearch
import MentionedLibraries
import FirstWitness

/-! Examples for the theorems about the index of all names, so that their assumptions can hold together. The two libraries are those of `FirstWitness`, of which only the
second one defines `x`. There are too few names for Bald to build an index, but what the theorems ask of the libraries for one holds, too. -/
open Aeneas Aeneas.Std Result
open bald_dynamic.bald_dso_definitions
namespace bald_dso_first_definition
namespace Example
set_option maxRecDepth 8192
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Both libraries. -/
def both : alloc.vec.Vec Lib := .from [library false,library true] (by simp; scalar_tac)

private theorem members {u : Lib} (mem : u ∈ both.val) : ∃ defined, u = library defined := by
  unfold both at mem
  rw [alloc.vec.Vec.from_val] at mem
  rcases List.mem_pair.mp mem with rfl | rfl <;> exact ⟨_,rfl⟩

/-- Each of them can go into an index. -/
theorem indexable (defined : Bool) : Indexable _root_.bald_dynamic.held_ (library defined) where
  parsed := ⟨_,parsed defined⟩
  unedited := rfl
  entries := _root_.bald_dynamic.each_entry

/-- **A walk over the keys of the second library meets `x`**, which is all that its list has. -/
theorem listed_walks_holds : Walks (σ := Real _root_.bald_dynamic.World) listedNames (library true) ∧ x ∈ listedNames (library true) :=
  ⟨listed_walks _root_.bald_dynamic.cells (indexable true),by simp [listedNames,library,source]⟩

private theorem small : (1#usize : Std.Usize).val * both.val.length < 2^21 := by simp [both]

/-- **The assumptions of `new_ok` hold together.** -/
theorem new_ok_holds : ∃ f, FirstDefinitions.new (σ := Real _root_.bald_dynamic.World) default both 1#usize = ok f ∧ f.dsos = both :=
  ⟨_,small_new _ _ _ small,(new_ok (names := listedNames) rfl
    (fun u mem => by obtain ⟨d,rfl⟩ := members mem; exact listed_walks _root_.bald_dynamic.cells (indexable d)) (small_new default both 1#usize small)).1⟩

private theorem clean : 0#u8 ∉ x.val := by simp [x]

/-- **The assumptions of `index_same` hold together.** -/
theorem index_same_holds : ∃ f, FirstDefinitions.new (σ := Real _root_.bald_dynamic.World) default both 1#usize = ok f ∧
    FirstDefinitions.get f x = FirstDefinitions.get ⟨both,none⟩ x :=
  ⟨_,small_new _ _ _ small,(index_same _root_.bald_dynamic.cells (small_new default both 1#usize small) (by simp [both])
    (fun _ u mem => by obtain ⟨d,rfl⟩ := members mem; exact indexable d) clean ⟨_,rfl⟩).2⟩

open Classical in
/-- What a library has for `x`. -/
noncomputable def found (u : Lib) : Option _root_.bald_dynamic.bald_dso_definitions.DsoSym :=
  if h : ∃ o, u.definition x = ok o then h.choose else none

private theorem defines_ {u : Lib} (mem : u ∈ both.val) : u.definition x = ok (found u) := by
  obtain ⟨d,rfl⟩ := members mem
  obtain ⟨record,_,is⟩ := _root_.bald_dynamic.definition_ok _root_.bald_dynamic.cells (library d) _ (parsed d)
  have h : ∃ o, (library d).definition x = ok o := ⟨_,is x clean⟩
  unfold found
  rw [dite_eq_left h]; exact h.choose_spec

private theorem asked : mention.FirstMentions.new (σ := Real _root_.bald_dynamic.World) default both 1#usize false = ok ⟨⟨both,none⟩,none⟩ := by
  have wide : (24#i32 : Std.I32).toNat < UScalarTy.Usize.numBits := by
    show 24 < System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  -- The shift with overflow checks and without them.
  obtain ⟨least,is,shift⟩ : ∃ i : Std.Usize, 0 < i.val ∧
      (1#usize <<< 24#i32 = ok i ∧ lift (Std.Usize.wrapping_shl 1#usize (IScalar.hcast .U32 24#i32)) = ok i) := by
    refine ⟨⟨(1#usize : Std.Usize).bv <<< (24#i32 : Std.I32).toNat⟩,?_,Straight.shl 1#usize 24#i32 ⟨by decide,wide⟩,?_⟩
    · show 0 < ((1#usize : Std.Usize).bv <<< 24).toNat
      rw [BitVec.toNat_shiftLeft,show (1#usize : Std.Usize).bv.toNat = 1 from by simp,Nat.one_shiftLeft,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (show 24 < UScalarTy.Usize.numBits from wide) : 2^24 < 2^UScalarTy.Usize.numBits)]
      exact Nat.pow_pos (by decide)
    · refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (1#usize : Std.Usize).bv.shiftLeft ?_))
      exact Nat.mod_eq_of_lt wide
  unfold mention.FirstMentions.new
  refine (Straight.pass (x := 0#usize) rfl _).trans ((Straight.pass (x := Std.Usize.saturating_mul 1#usize 0#usize) rfl _).trans ?_)
  refine Eq.trans (by first | exact Straight.pass shift.1 _ | exact Straight.pass shift.2 _) ?_
  have none_ : ¬ Std.Usize.saturating_mul 1#usize 0#usize ≥ least := by
    intro h
    have h : least.val ≤ (Std.Usize.saturating_mul 1#usize 0#usize).val := h
    simp [Std.Usize.saturating_mul,UScalar.saturating_mul] at h
    omega
  rw [ite_eq_right none_]
  exact (Straight.pass (x := none) rfl _).trans ((Straight.pass (small_new default both 1#usize small) _).trans rfl)

/-- **The assumptions of `skipped` hold together.** Bald may skip some libraries when it settles an import of `x`, here none, because it has no index. -/
theorem skipped_holds : ∃ m k, mention.FirstMentions.new (σ := Real _root_.bald_dynamic.World) default both 1#usize false = ok m ∧
    mention.FirstMentions.skip m x = ok k ∧ Skips (σ := Real _root_.bald_dynamic.World) both.val found typedNames x k.val := by
  obtain ⟨k,run,skips⟩ := skipped _root_.bald_dynamic.cells asked (by simp [both]) (fun _ u mem => by obtain ⟨d,rfl⟩ := members mem; exact indexable d)
    clean ⟨_,rfl⟩ fun u mem => defines_ mem
  exact ⟨_,k,asked,run,skips⟩

#print axioms listed_walks_holds
#print axioms new_ok_holds
#print axioms index_same_holds
#print axioms skipped_holds
end Example
end bald_dso_first_definition
