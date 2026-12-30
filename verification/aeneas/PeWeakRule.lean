import PeWeakKept
import PeLinkResolve

/-! The aliases of one name, one after another: Bald ends with the fallback that the Lean linker chooses, if that doesn't refuse them. -/
open Aeneas Aeneas.Std Result bald_pe_weak
open PeLink (WeakRule)
namespace PeWeakRust
variable {σ : Type} [Foreign σ] [Calls σ]

/-- How `lld-link` (`last`), LINK (`msvc`) and MinGW's `ld.lld` (`prefer`) choose. -/
def ruled (last msvc prefer : Bool) : WeakRule → Prop
  | .single => last = true ∧ msvc = false ∧ prefer = false
  | .alias => last = false ∧ msvc = true ∧ prefer = false
  | .defined => last = false ∧ msvc = false ∧ prefer = true
  | .first => False

open Classical in
/-- An alias as the Lean linker has it. `seen` is the fallback's name if other files can see it. -/
noncomputable def claimed (objects : Objects (σ := σ)) (seen : Alias → Option String) (a : Alias) : Option String × Bool × Nat :=
  (seen a,decide (Zero objects a),a.search.val)

/-- The Lean linker's choice. -/
def chooses (rule : WeakRule) (n : String) (f : Alias → Option String × Bool × Nat) (d : Alias) : List Alias → CoreLink.Result Alias
  | [] => .ok d
  | a::l => do
    let r ← rule.join n (f d) (f a)
    chooses rule n f (if r then a else d) l

open Classical in
/-- Bald's. -/
noncomputable def takes (objects : Objects (σ := σ)) (last msvc prefer : Bool) (d : Alias) (l : List Alias) : Alias :=
  l.foldl (fun d a => if Wins objects last msvc prefer d a then a else d) d

/-- **Both choose the same fallback.** `spelt`: a name that other files can see is one symbol. `native` leaves out ARM64EC, and `one` two files that define the
fallback's own name differently. -/
theorem chooses_same {objects : Objects (σ := σ)} {last msvc prefer : Bool} {rule : WeakRule} (is : ruled last msvc prefer rule) {seen : Alias → Option String}
    (spelt : ∀ a b, seen a = seen b → (seen a).isSome = true → a.fallback = b.fallback) {n : String} : ∀ {l : List Alias} {c d r : Alias},
      chooses rule n (claimed objects seen) c l = .ok r → (rule = .defined → ∀ a ∈ d::l, a.search ≠ anti ∧ ¬Strong objects a) →
      c.fallback = d.fallback → (rule = .single → d.search = anti → c.search = anti) → (rule ≠ .single → c = d) →
      r.fallback = (takes objects last msvc prefer d l).fallback
  | [], c, d, r, h, _, same_, _, _ => by cases h; exact same_
  | a::l, c, d, r, h, native, same_, weak, equal => by
    have v4 : anti.val = 4 := by simp [anti,bald_coff_types.IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY]
    have v3 : bald_coff_types.IMAGE_WEAK_EXTERN_SEARCH_ALIAS.val = 3 := by simp [bald_coff_types.IMAGE_WEAK_EXTERN_SEARCH_ALIAS]
    have four : ∀ x : Alias, x.search.val = 4 ↔ x.search = anti := fun x => ⟨fun h => UScalar.eq_of_val_eq (h.trans v4.symm),fun h => h ▸ v4⟩
    have three : ∀ x : Alias, x.search.val = 3 ↔ x.search = bald_coff_types.IMAGE_WEAK_EXTERN_SEARCH_ALIAS :=
      fun x => ⟨fun h => UScalar.eq_of_val_eq (h.trans v3.symm),fun h => h ▸ v3⟩
    unfold takes
    rw [List.foldl_cons]
    unfold chooses at h
    have again := is
    obtain ⟨b,joined,h⟩ := CoreLink.bind_ok.mp h
    cases rule with
    | first => exact is.elim
    | single =>
      obtain ⟨rfl,rfl,rfl⟩ := is
      have wins : Wins objects true false false d a ↔ a.search ≠ anti := by simp [Wins]
      simp only [WeakRule.join,claimed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at joined
      split at joined
      · -- The Lean linker keeps what it has.
        rename_i keeps
        cases joined
        by_cases z : a.search = anti
        · rw [ite_eq_right fun w => wins.mp w z]
          exact chooses_same (l := l) again spelt h (by simp) same_ weak (by simp)
        · rw [ite_eq_left (wins.mpr z)]
          have eq := keeps.resolve_right fun w => z ((four a).mp w)
          exact chooses_same (l := l) again spelt h (by simp) (spelt c a eq.2 eq.1) (fun _ w => (z w).elim) (by simp)
      · rename_i keeps
        split at joined
        · cases joined
          have z : a.search ≠ anti := fun w => keeps (.inr ((four a).mpr w))
          rw [ite_eq_left (wins.mpr z)]
          exact chooses_same (l := l) again spelt h (by simp) rfl (fun _ w => w) (by simp)
        · cases joined
    | «alias» =>
      obtain ⟨rfl,rfl,rfl⟩ := is
      cases equal (by simp)
      have wins : Wins objects false true false c a ↔ a.search.val = 3 ∧ c.search.val = 4 := by
        rw [three,four]
        simp only [Wins,Bool.false_eq_true,false_and,or_false,forall_const]
        refine ⟨fun w => w.2,fun w => ⟨fun z => ?_,w⟩⟩
        have a3 := (three a).mpr w.1
        have a4 := (four a).mpr z
        omega
      have b_ : b = true ↔ Wins objects false true false c a := by
        rw [wins]
        simp only [WeakRule.join,claimed,bne_iff_ne,beq_iff_eq,Bool.and_eq_true] at joined
        split at joined
        · rename_i w; cases joined; simp [w]
        · rename_i w
          split at joined
          · rename_i v; cases joined; exact ⟨fun _ => ⟨by simpa using w,v⟩,fun _ => rfl⟩
          · rename_i v
            split at joined
            · cases joined; simp [v]
            · cases joined
      by_cases w : Wins objects false true false c a
      · rw [ite_eq_left w]
        rw [ite_eq_left (b_.mpr w)] at h
        exact chooses_same (l := l) again spelt h (by simp) rfl (by simp) (fun _ => rfl)
      · rw [ite_eq_right w]
        rw [ite_eq_right fun x => w (b_.mp x)] at h
        exact chooses_same (l := l) again spelt h (by simp) rfl (by simp) (fun _ => rfl)
    | defined =>
      obtain ⟨rfl,rfl,rfl⟩ := is
      cases equal (by simp)
      have nd := native rfl c List.mem_cons_self
      have na := native rfl a (List.mem_cons_of_mem _ List.mem_cons_self)
      have wins : Wins objects false false true c a ↔ Zero objects c ∧ ¬Zero objects a := by
        simp [Wins,na.1,nd.1,nd.2,and_comm]
      have b_ : b = true ↔ Wins objects false false true c a := by
        rw [wins]
        simp only [WeakRule.join,claimed] at joined
        cases joined
        simp
      by_cases w : Wins objects false false true c a
      · rw [ite_eq_left w]
        rw [ite_eq_left (b_.mpr w)] at h
        exact chooses_same (l := l) again spelt h (fun _ x mem => native rfl x (List.mem_cons_of_mem _ mem)) rfl (by simp) (fun _ => rfl)
      · rw [ite_eq_right w]
        rw [ite_eq_right fun x => w (b_.mp x)] at h
        refine chooses_same (l := l) again spelt h (fun _ x mem => native rfl x ?_) rfl (by simp) (fun _ => rfl)
        exact (List.mem_cons.mp mem).elim (fun e => e ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
#print axioms chooses_same

end PeWeakRust
