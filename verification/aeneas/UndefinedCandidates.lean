import UndefinedDiagnose
import LoopRounds
import Straight

/-! Which undefined names Bald looks at when it decides whether to refuse a link. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_undefined_diagnose.bald_undefined_collect.candidates
-- The two overflow modes need different steps.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_resolve_types (Global Definition StrongReference)
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem bound {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private abbrev Candidate := bald_input_types.GlobalId × Option StrongReference × Std.U8

omit [Calls σ] in
/-- A name with a strong reference has a place that the reference comes from. -/
theorem strong_exact {g : Global (σ := σ)} {o} (ran : Global.strong_ref g = ok o) : o.isSome = true ↔ g.strong ≠ 0#u32 := by
  unfold Global.strong_ref at ran
  split at ran
  · rename_i h; cases same ran; exact iff_of_false (by simp) (fun other => other h)
  · rename_i h; cases same ran; exact ⟨fun _ => by rw [h]; decide,fun _ => rfl⟩
  · rename_i h; cases same ran; exact ⟨fun _ => by rw [h]; decide,fun _ => rfl⟩
  · rename_i h _ _
    obtain ⟨i,_,ran⟩ := bound ran
    obtain ⟨f,_,ran⟩ := bound ran
    cases same ran; exact ⟨fun _ => h,fun _ => rfl⟩

/-- Bald refuses to overlook a strong reference to a name that nothing defines. LLD mode treats a
weak definition that was lost with its COMDAT copy in another way. -/
theorem needed {g : Global (σ := σ)} {rules : CandidateRules} {b} (ran : needs_definition g rules = ok b)
    (rank : g.rank = 0#u8) (weak : g.def = .WeakUndef) (strong : g.strong ≠ 0#u32)
    (lost : g.lost_copy = .Weak → rules.ld_lld = false) : b = true := by
  simp only [needs_definition,bald_resolve_types.RANK_UNDEF,rank,weak,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true,
    bind_ok] at ran
  obtain ⟨o,reference,ran⟩ := bound ran
  obtain ⟨l,lost_,ran⟩ := bound ran
  have some_ := (strong_exact reference).mpr strong
  have lose : l = true → rules.ld_lld = false := by
    intro h; apply lost
    rw [h] at lost_
    cases c : g.lost_copy with
    | Weak => rfl
    | _ =>
      rw [c] at lost_
      simp [bald_resolve_types.LostCopy.Insts.CoreCmpPartialEqLostCopy.eq] at lost_
      exact absurd lost_ (by simp [Discriminant.read_discriminant,bald_resolve_types.LostCopy.read_discriminant])
  cases l with
  | false => simpa [some_] using ran.symm
  | true => simpa [some_,lose rfl] using ran.symm

/-- Only a name that nothing defines needs a definition. -/
theorem undefined_only {g : Global (σ := σ)} {rules : CandidateRules} (ran : needs_definition g rules = ok true) :
    g.rank = 0#u8 ∧ (g.def = .WeakUndef ∨ rules.reports_imports = true ∧ ∃ a b c d, g.def = .Dynamic a b c d) := by
  by_cases rank : g.rank = 0#u8
  · refine ⟨rank,?_⟩
    simp only [needs_definition,bald_resolve_types.RANK_UNDEF,rank,bne_self_eq_false,Bool.false_eq_true,ite_false] at ran
    generalize g.def = d at ran ⊢
    cases d with
    | WeakUndef => exact .inl rfl
    | Dynamic a b c d =>
      refine .inr ⟨?_,a,b,c,d,rfl⟩
      by_contra off
      rw [Bool.not_eq_true] at off
      simp only [off,Bool.false_eq_true,ite_false,bind_ok] at ran
      obtain ⟨u,_,ran⟩ := bound ran
      cases u <;> simp at ran
    | _ => simp at ran
  · simp [needs_definition,bald_resolve_types.RANK_UNDEF,rank] at ran

/-- The candidates `cs` are those of the globals `is` that need a definition, in the same order. -/
inductive Picked (globals : List (Global (σ := σ))) (rules : CandidateRules) : List Nat → List Candidate → Prop
  | nil : Picked globals rules [] []
  | skip {i is cs g} : globals[i]? = some g → needs_definition g rules = ok false → Picked globals rules is cs →
      Picked globals rules (i :: is) cs
  | pick {i is cs g c o} : globals[i]? = some g → needs_definition g rules = ok true → Global.strong_ref g = ok o →
      (show Std.U32 from c).val = i → Picked globals rules is cs → Picked globals rules (i :: is) ((c,o,g.visibility) :: cs)

private theorem Picked.append {globals : List (Global (σ := σ))} {rules : CandidateRules} {is js cs ds}
    (h : Picked globals rules is cs) (k : Picked globals rules js ds) : Picked globals rules (is ++ js) (cs ++ ds) := by
  induction h with
  | nil => exact k
  | skip a b _ hyp => exact .skip a b hyp
  | pick a b c d _ hyp => exact .pick a b c d hyp

private theorem indexed {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y eq; cases same h; exact eq

private theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  by_cases room : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true
  · rw [dite_eq_left room] at h
    rw [← same h]; simp
  · rw [dite_eq_right room] at h
    simp at h

private theorem added {globals : Slice (Global (σ := σ))} {markers rules} {i : Std.Usize} {v w : alloc.vec.Vec Candidate}
    (few : globals.val.length < 2^32) (final : rules.relocatable = false) (ran : add_candidate globals markers rules i v = ok w) :
    ∃ cs, w.val = v.val ++ cs ∧ Picked globals.val rules [i.val] cs := by
  unfold add_candidate at ran
  obtain ⟨g,at_,ran⟩ := bound ran
  obtain ⟨b,needs,ran⟩ := bound ran
  cases b with
  | false => cases same ran; exact ⟨[],by simp,.skip (indexed at_) needs .nil⟩
  | true =>
    simp only [ite_true] at ran
    obtain ⟨c,number,ran⟩ := bound ran
    rw [final] at ran
    obtain ⟨o,reference,ran⟩ := bound ran
    refine ⟨[(c,o,g.visibility)],pushed ran,.pick (indexed at_) needs reference ?_ .nil⟩
    have inside : i.val < globals.val.length := (List.getElem?_eq_some_iff.mp (indexed at_)).1
    have cut : (show Std.U32 from c) = UScalar.cast .U32 i := by
      unfold bald_input_types.GlobalId.from_usize_unchecked at number
      first
      | (obtain ⟨_,_,number⟩ := bound number
         obtain ⟨_,_,number⟩ := bound number
         obtain ⟨_,cast_,number⟩ := bound number
         rw [← same number]; exact (same cast_).symm)
      | (obtain ⟨_,cast_,number⟩ := bound number
         rw [← same number]; exact (same cast_).symm)
      | exact (same number).symm
    rw [cut,UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)

private theorem listed {globals : Slice (Global (σ := σ))} {markers rules} (few : globals.val.length < 2^32) (final : rules.relocatable = false)
    (undefined : Slice bald_input_types.GlobalId) : ∀ (xs : List bald_input_types.GlobalId) (i : Nat) (v w : alloc.vec.Vec Candidate),
    undefined.val.drop i = xs → undefined_candidates_loop0 ⟨undefined,i⟩ globals markers rules v = ok w →
    ∃ cs, w.val = v.val ++ cs ∧ Picked globals.val rules (xs.map fun c => (show Std.U32 from c).val) cs := by
  intro xs
  induction xs with
  | nil =>
    intro i v w rest ran
    rw [undefined_candidates_loop0,LoopRounds.last (y := v) (by simp [undefined_candidates_loop0.body,LoopRounds.noItem _ i rest])] at ran
    cases same ran; exact ⟨[],by simp,.nil⟩
  | cons x xs hyp =>
    intro i v w rest ran
    obtain ⟨next,rest',_⟩ := LoopRounds.item undefined i x xs rest
    rw [undefined_candidates_loop0,loop.eq_1] at ran
    simp only [undefined_candidates_loop0.body,next,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := bound ran
    obtain ⟨n,number,body⟩ := bound body
    obtain ⟨u,add,body⟩ := bound body
    rw [← same body] at ran
    have wide : n.val = (show Std.U32 from x).val := by
      simp only [bald_input_types.GlobalId.index] at number
      rw [← same number]; simp
    obtain ⟨cs,one,picked⟩ := added few final add
    obtain ⟨ds,all,others⟩ := hyp (i+1) u w rest' ran
    refine ⟨cs ++ ds,by rw [all,one,List.append_assoc],?_⟩
    rw [List.map_cons,← wide]
    exact picked.append others

private theorem ranged {globals : Slice (Global (σ := σ))} {markers rules} (few : globals.val.length < 2^32) (final : rules.relocatable = false) (n : Nat) :
    ∀ {a b : Std.Usize} {v w : alloc.vec.Vec Candidate}, b.val - a.val = n →
    undefined_candidates_loop1 ⟨a,b⟩ globals markers rules v = ok w →
    ∃ cs, w.val = v.val ++ cs ∧ Picked globals.val rules (List.range' a.val n) cs := by
  induction n with
  | zero =>
    intro a b v w left ran
    have done_ := LoopRounds.noNumber a b (by omega)
    rw [undefined_candidates_loop1,LoopRounds.last (y := v) (by simp [undefined_candidates_loop1.body,done_])] at ran
    cases same ran; exact ⟨[],by simp,.nil⟩
  | succ n hyp =>
    intro a b v w left ran
    obtain ⟨j,val,next⟩ := LoopRounds.number a b (by omega)
    rw [undefined_candidates_loop1,loop.eq_1] at ran
    simp only [undefined_candidates_loop1.body,next,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := bound ran
    obtain ⟨u,add,body⟩ := bound body
    rw [← same body] at ran
    obtain ⟨cs,one,picked⟩ := added few final add
    obtain ⟨ds,all,others⟩ := hyp (by omega) ran
    refine ⟨cs ++ ds,by rw [all,one,List.append_assoc],?_⟩
    rw [List.range'_succ,← val]
    exact picked.append others

/-- Bald looks at the listed names and at the globals from `tail` on, and picks exactly those that need a definition. -/
theorem candidates_exact {globals : Slice (Global (σ := σ))} {undefined markers : Slice bald_input_types.GlobalId} {tail : Std.Usize}
    {rules : CandidateRules} {out : alloc.vec.Vec Candidate} (few : globals.val.length < 2^32) (final : rules.relocatable = false)
    (ran : undefined_candidates globals (undefined,tail) markers rules = ok out) :
    Picked globals.val rules
      (undefined.val.map (fun c => (show Std.U32 from c).val) ++ List.range' tail.val (globals.val.length - tail.val)) out.val := by
  obtain ⟨it,start,ran⟩ := bound ran
  cases same start
  obtain ⟨v,first,ran⟩ := bound ran
  obtain ⟨cs,one,picked⟩ := listed few final undefined undefined.val 0 _ _ rfl first
  obtain ⟨ds,all,others⟩ := ranged few final (globals.val.length - tail.val) (by simp) ran
  rw [all,one]
  simpa using picked.append others

#print axioms needed
#print axioms undefined_only
#print axioms candidates_exact

/-- A name of the list that nothing defines and that has a strong reference is a candidate, with that reference. -/
theorem strong_found {globals : List (Global (σ := σ))} {rules : CandidateRules} {is cs} (picked : Picked globals rules is cs)
    {i g} (mem : i ∈ is) (at_ : globals[i]? = some g) (rank : g.rank = 0#u8) (weak : g.def = .WeakUndef)
    (strong : g.strong ≠ 0#u32) (lost : g.lost_copy = .Weak → rules.ld_lld = false) :
    ∃ c ∈ cs, (show Std.U32 from c.1).val = i ∧ c.2.1.isSome = true ∧ c.2.2 = g.visibility := by
  induction picked with
  | nil => cases mem
  | skip here needs _ hyp =>
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [at_] at here; cases here; cases needed needs rank weak strong lost
    · exact hyp mem
  | pick here _ reference number _ hyp =>
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [at_] at here; cases here
      exact ⟨_,List.mem_cons_self,number,(strong_exact reference).mpr strong,rfl⟩
    · obtain ⟨c,mem,h⟩ := hyp mem
      exact ⟨c,List.mem_cons_of_mem _ mem,h⟩

#print axioms strong_found

end bald_undefined_diagnose.bald_undefined_collect.candidates
