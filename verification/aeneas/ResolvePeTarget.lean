import ResolveName

/-! What `resolve_target` returns: the place of the symbol itself if the image keeps its section, a number, or what the name leads to. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_image_relocations bald_pe_image_relocations.bald_pe_resolve_target PeLink.Meaning ResolveName
namespace ResolvePeTarget
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

macro "done" h:ident : tactic => `(tactic| (
  simp only [bald_pe_write_types.RelocTarget.image,bald_pe_write_types.RelocTarget.absolute_value,bind_ok,bind_tc_ok,lift,ok.injEq,ite_true,
    core.result.Result.Ok.injEq] at $h:ident
  subst $h:ident))

abbrev Target := bald_pe_write_types.RelocTarget
abbrev Closure := named.closure.Insts.CoreOpsFunctionFnTupleOptionU64

/-- The placement of the section that a symbol is in, if the image keeps that. -/
structure Kept (c : RelocTargetContext) (s : bald_coff_types.Symbol) (p : bald_pe_write_plan.Placement) : Prop where
  is : ∃ k : Std.Usize, (k.val : Int) + 1 = s.section_number.val ∧ bald_pe_placements.Placements.get c.placements k = ok (some p)
  kept : p.disposition = .Retained

/-- A symbol that goes by its name: neither a local one of a section nor a local number. -/
structure Rest (s : bald_coff_types.Symbol) : Prop where
  inside : 0 < s.section_number.val → s.storage_class.val = 2 ∨ s.storage_class.val = 105
  number : s.section_number.val = -1 → s.storage_class.val = 2

/-- Where `resolve_target` finds what it returns. -/
inductive From (o : bald_coff.CoffObject) (s : bald_coff_types.Symbol) (i : bald_coff_types.SymbolId) (c : RelocTargetContext) (d : DiscardedLocal) : Target → Prop
  /-- The symbol's own section is in the image, and the symbol did not lose its name to another. -/
  | own {p k a} (kept : Kept c s p) (index : bald_coff_types.SymbolId.index i = ok k) (placed : bald_pe_local_rvas.Locals.placed c.local_rvas k s p = ok (some a))
    (there : a ≠ bald_pe_write_plan.NO_RVA) : From o s i c d ⟨a,.Image (some p.out)⟩
  /-- An earlier link recorded the address. -/
  | listed {a k t} (index : bald_coff_types.SymbolId.index i = ok k) (out : bald_pe_local_rvas.Locals.in_image c.local_rvas k s c.placements = ok none)
    (got : bald_pe_local_rvas.Locals.get c.local_rvas k = ok (some a)) (at_ : bald_pe_resolve_target.listed o s c a = ok (.Ok t)) (there : a ≠ bald_pe_write_plan.NO_RVA) : From o s i c d t
  | number (absolute : s.section_number.val = -1) (inner : s.storage_class.val ≠ 2) : From o s i c d ⟨UScalar.cast .U64 s.value,.Absolute⟩
  /-- The section of a local symbol is not in the image. -/
  | dropped {k t} (index : bald_coff_types.SymbolId.index i = ok k)
    (out : bald_pe_local_rvas.Locals.in_image c.local_rvas k s c.placements = ok none) (inside : 0 < s.section_number.val) (inner : s.storage_class.val ≠ 2 ∧ s.storage_class.val ≠ 105)
    (is : dropped_local o s c d = ok (.Ok t)) : From o s i c d t
  | id {f} (rest : Rest s) (is : defined o s i c = ok (some f)) : From o s i c d ⟨f.rva,.Image (some f.out)⟩
  | slot {a} (rest : Rest s) (is : x64_slot o s c = ok (some a)) : From o s i c d ⟨a,.Image none⟩
  | byName {n t} (rest : Rest s) (named : bald_coff.CoffObject.symbol_name o s = ok n) (is : resolve_name Closure n c (o,i) = ok (.Ok t)) : From o s i c d t
  /-- A debug section names a weak definition that is not in the image. -/
  | tomb {n e} (rest : Rest s) (named : bald_coff.CoffObject.symbol_name o s = ok n) (is : resolve_name Closure n c (o,i) = ok (.Err e)) (debug : d = .Ignore)
    (gone : fallback_dropped o i c = ok true) : From o s i c d ⟨0#u64,.Absolute⟩

/-- What `o?` goes on with. -/
theorem question {α β : Type} {o : Option α} {f : _ → Result (Option β)} {r : Option β}
    (h : (core.option.Try.branch o >>= f) = ok r) : (o = none ∧ f (.Break none) = ok r) ∨ ∃ x, o = some x ∧ f (.Continue x) = ok r := by
  cases o with
  | none => exact .inl ⟨rfl,by simpa [core.option.Try.branch] using h⟩
  | some x => exact .inr ⟨x,rfl,by simpa [core.option.Try.branch] using h⟩

theorem dropped_is (p : bald_pe_write_plan.Placement) : bald_pe_write_plan.Placement.dropped p = ok (match p.disposition with | .Retained => false | _ => true) := by
  unfold bald_pe_write_plan.Placement.dropped
  cases p.disposition <;>
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_pe_write_plan.Disposition.Insts.CoreCmpPartialEqDisposition.eq] <;>
    decide

/-- What `filter` keeps. -/
theorem filter_ok {α P : Type} {pred : core.ops.function.FnOnce P α Bool} {x : Option α} {q : P} {y : α}
    (h : core.option.Option.filter pred x q = ok (some y)) : x = some y ∧ pred.call_once q y = ok true := by
  cases x with
  | none => simp [core.option.Option.filter] at h
  | some a =>
    unfold core.option.Option.filter at h
    obtain ⟨b,hb,h⟩ := step h
    cases b with
    | false => simp at h
    | true =>
      have h := ok_inj h
      simp only [ite_true,Option.some.injEq] at h
      subst h
      exact ⟨rfl,hb⟩

theorem in_image_ok {l : bald_pe_local_rvas.Locals} {k : Std.Usize} {s : bald_coff_types.Symbol} {c : RelocTargetContext} {a p}
    (h : bald_pe_local_rvas.Locals.in_image l k s c.placements = ok (some (a,p))) :
    Kept c s p ∧ bald_pe_local_rvas.Locals.placed l k s p = ok (some a) ∧ a ≠ bald_pe_write_plan.NO_RVA := by
  unfold bald_pe_local_rvas.Locals.in_image at h
  obtain ⟨r,hr,h⟩ := step h
  obtain ⟨n,hn,h⟩ := step h
  obtain ⟨_,h1⟩ | ⟨n,e,h1⟩ := question h
  · simp [core.option.FromResidual.from_residual] at h1
  clear h; subst e; dsimp only at h1
  obtain ⟨j,hj,h1⟩ := step h1
  obtain ⟨_,h2⟩ | ⟨j,e,h2⟩ := question h1
  · simp [core.option.FromResidual.from_residual] at h2
  clear h1; subst e; dsimp only at h2
  obtain ⟨q,hq,h2⟩ := step h2
  obtain ⟨f,hf,h2⟩ := step h2
  obtain ⟨_,h3⟩ | ⟨f,e,h3⟩ := question h2
  · simp [core.option.FromResidual.from_residual] at h3
  clear h2; subst e; dsimp only at h3
  obtain ⟨a',ha,h3⟩ := step h3
  obtain ⟨g,hg,h3⟩ := step h3
  obtain ⟨_,h4⟩ | ⟨g,e,h4⟩ := question h3
  · simp [core.option.FromResidual.from_residual] at h4
  clear h3; subst e
  cases ok_inj h4
  obtain ⟨rfl,there⟩ := filter_ok hg
  obtain ⟨rfl,kept⟩ := filter_ok hf
  refine ⟨⟨⟨j,?_,hq⟩,?_⟩,ha,?_⟩
  · have less : j.val + 1 = n.val := by
      have e := ok_inj hj
      have spec := core.num.checked_sub_UScalar_bv_spec n 1#usize
      rw [show core.num.checked_sub_UScalar n 1#usize = some j from e] at spec
      scalar_tac
    have same : (n.val : Int) = s.section_number.val := by
      unfold Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from at hr
      have e := ok_inj hr
      split at e <;> subst e <;> simp [core.result.Result.ok] at hn
      subst hn
      simp_all
    omega
  · have kept : (bald_pe_write_plan.Placement.dropped p >>= fun b => (ok (decide (¬ b = true)) : Result Bool)) = ok true := kept
    obtain ⟨b,hb,kept⟩ := step kept
    rw [dropped_is] at hb
    cases e : p.disposition <;> rw [e] at hb <;> cases ok_inj hb <;> simp at kept
  · have := ok_inj (show ok (a != bald_pe_write_plan.NO_RVA) = ok true from there)
    simpa using this

theorem named_from {o s i c d t} (rest : Rest s) (run : named (σ := σ) o s i c d = ok (.Ok t)) : From o s i c d t := by
  unfold named at run
  obtain ⟨f,hf,run⟩ := step run
  cases f with
  | some f => done run; exact .id rest hf
  | none =>
  obtain ⟨a,ha,run⟩ := step run
  cases a with
  | some a => done run; exact .slot rest ha
  | none =>
  obtain ⟨n,hn,run⟩ := step run
  obtain ⟨r,hr,run⟩ := step run
  cases r with
  | Ok t' =>
    obtain ⟨b,_,run⟩ := step run
    cases b with
    | true =>
      obtain ⟨_,_,run⟩ := step run
      obtain ⟨_,_,run⟩ := step run
      cases ok_inj run
    | false => cases ok_inj run; exact .byName rest hn hr
  | Err e =>
    obtain ⟨b,hb,run⟩ := step run
    cases b with
    | false => cases ok_inj run
    | true =>
    obtain ⟨b,hg,run⟩ := step run
    cases b with
    | false => cases ok_inj run
    | true =>
      done run
      refine .tomb rest hn hr ?_ hg
      cases d with
      | Ignore => rfl
      | _ => exact absurd (of_decide_eq_true (ok_inj hb)) (by decide)

/-- **What `resolve_target` returns comes from one of these.** -/
theorem target_from {o s i c d t} (run : resolve_target (σ := σ) o s i c d = ok (.Ok t)) : From o s i c d t := by
  unfold resolve_target at run
  obtain ⟨k,hk,run⟩ := step run
  obtain ⟨p,hp,run⟩ := step run
  cases p with
  | some p =>
    obtain ⟨a,p⟩ := p
    simp [bald_pe_write_types.RelocTarget.image] at run
    subst run
    obtain ⟨kept,placed,there⟩ := in_image_ok hp
    exact .own kept hk placed there
  | none =>
  obtain ⟨b,_,run⟩ := step run
  cases b with
  | true => obtain ⟨_,_,run⟩ := step run; cases ok_inj run
  | false =>
  obtain ⟨a',ha,run⟩ := step run
  obtain ⟨r,hr,run⟩ := step run
  have ha' : ∀ b, r = .Ok b → a' = some b := by
    intro b e; subst e
    cases a' <;> simp [core.option.Option.Insts.AnyhowContextTNever.with_context] at hr ⊢; exact hr
  cases r with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at run
  | Ok a =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok] at run
  by_cases there : a = bald_pe_write_plan.NO_RVA
  swap
  · have : (a != bald_pe_write_plan.NO_RVA) = true := by simpa using there
    rw [ite_eq_left this] at run
    exact .listed hk hp (ha' a rfl ▸ ha) run there
  rw [ite_eq_right (by simp [there])] at run
  have ext : s.storage_class = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL ↔ s.storage_class.val = 2 := by
    simp [bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL,UScalar.eq_equiv]
  have weak : s.storage_class = bald_coff_types.IMAGE_SYM_CLASS_WEAK_EXTERNAL ↔ s.storage_class.val = 105 := by
    simp [bald_coff_types.IMAGE_SYM_CLASS_WEAK_EXTERNAL,UScalar.eq_equiv]
  have abs_ : s.section_number = bald_coff_types.IMAGE_SYM_ABSOLUTE ↔ s.section_number.val = -1 := by
    simp [bald_coff_types.IMAGE_SYM_ABSOLUTE,IScalar.eq_equiv]
  have pos : s.section_number > 0#i32 ↔ 0 < s.section_number.val := by scalar_tac
  -- Whatever the order of the tests, each way ends in one of these.
  repeat' split at run
  all_goals first
    | (refine named_from ⟨fun h => ?_,fun h => ?_⟩ run <;> simp_all)
    | (refine .dropped hk hp (pos.mp ?_) ⟨fun h => ?_,fun h => ?_⟩ run <;> simp_all)
    | (done run; refine .number (abs_.mp ?_) fun h => ?_ <;> simp_all)

#print axioms in_image_ok
#print axioms target_from
end ResolvePeTarget
