import ResolveBinding
import Straight

/-! Untyped references to one name: what each adds to the global, and what any run of them leaves alone. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_binding
variable {σ : Type} [Foreign σ]
set_option linter.unusedSimpArgs false
open bald_resolve_types bald_resolve_shard_state.undefined

/-- One untyped reference, as GNU ld and mold count it. Only the demand and the TLS record can change. -/
def seen (g : Global) (d : Declaration) : Global :=
  { g with
    tls := g.tls ||| 2#u8
    strong := if d.weak ∨ g.strong.val ≠ 0 then g.strong else U32.wrapping_add d.file 3#u32 }

private theorem strong_ref_exact (g : Global) : ∃ o, Global.strong_ref g = ok o ∧ (o.isSome = true ↔ g.strong.val ≠ 0) ∧
    ∀ f : bald_input_types.FileId, f.val + 3 = g.strong.val → o = some (.File f) := by
  unfold Global.strong_ref
  split
  · next h => rw [h]; exact ⟨_,rfl,by decide,fun f e => absurd e (by change f.val + 3 ≠ 0; omega)⟩
  · next h => rw [h]; exact ⟨_,rfl,by decide,fun f e => absurd e (by change f.val + 3 ≠ 1; omega)⟩
  · next h => rw [h]; exact ⟨_,rfl,by decide,fun f e => absurd e (by change f.val + 3 ≠ 2; omega)⟩
  · next h0 h1 h2 =>
    have n0 : g.strong.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
    have n1 : g.strong.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq e)
    have n2 : g.strong.val ≠ 2 := fun e => h2 (UScalar.eq_of_val_eq e)
    obtain ⟨z,run,wrapped,value⟩ := Straight.minus32 g.strong 3#u32 (by change 3 ≤ _; omega)
    refine ⟨some (.File z),?_,by simpa using n0,fun f e => ?_⟩
    · simp only [StrongReference.FILE_BASE,run,wrapped,lift,bind_ok,bind_tc_ok,bald_input_types.FileId.from_u32]
    · have : z = f := UScalar.eq_of_val_eq (by rw [value]; change _ - 3 = _; omega)
      rw [this]

private theorem plain_or (x : Std.U8) (h : (x &&& 2#u8 != 0#u8) = true) : x ||| 2#u8 = x := by
  have all : ∀ e : Fin 256, (BitVec.ofFin e &&& 2#8 ≠ 0#8) → BitVec.ofFin e ||| 2#8 = BitVec.ofFin (w := 8) e := by
    decide +kernel
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  refine all ⟨x.val,x.hBounds⟩ fun zero => ?_
  have : x &&& 2#u8 = 0#u8 := (UScalar.eq_equiv_bv_eq _ _).mpr zero
  rw [this] at h
  cases h

/-- An untyped reference makes exactly this change, and leaves the side tables alone. -/
theorem observe_exact (types : UndefinedTypes) (index : bald_resolve_shard_state.ShardGlobalId) (g : Global)
    (d : Declaration) (touched : alloc.vec.Vec Std.U32) (untyped : d.symbol_type = 0#u8) (small : d.file.val + 3 ≤ Std.U32.max) :
    observe_reference false types index g d touched = ok (types,seen g d,touched) := by
  obtain ⟨o,run,some_,-⟩ := strong_ref_exact g
  obtain ⟨o',run',some',-⟩ := strong_ref_exact { g with tls := g.tls ||| 2#u8 }
  have add : U32.checked_add d.file 3#u32 = some (U32.wrapping_add d.file 3#u32) := by
    have := U32.checked_add_bv_spec d.file 3#u32
    split at this
    · next z e => rw [e,Option.some.injEq]; exact (UScalar.eq_equiv_bv_eq _ _).mpr this.2.2
    · scalar_tac
  have update : UndefinedTypes.observe types false index { g with tls := g.tls ||| 2#u8 } d = ok (types,seen g d) := by
    unfold UndefinedTypes.observe
    simp only [run',bind_ok,bind_tc_ok,untyped,bald_elf_types.STT_NOTYPE,Bool.false_eq_true,ite_false,
      core.option.Option.is_some]
    cases weak : d.weak
    · by_cases nz : g.strong.val = 0
      · have none_ : o'.isSome = false := by
          rw [← Bool.not_eq_true]; intro h; exact some'.mp h nz
        cases o' with
        | some _ => cases none_
        | none =>
          simp only [Option.isSome_none,Bool.false_eq_true,ite_false,Global.set_strong_ref,bald_input_types.FileId.get,
            StrongReference.FILE_BASE,lift,add,core.option.Option.expect,Result.ofOption,bind_ok,bind_tc_ok,uncurry,seen,weak,nz,
            not_true_eq_false,ne_eq,or_self,bne_self_eq_false]
      · have some_' : o'.isSome = true := some'.mpr nz
        simp [some_',seen,weak,nz,uncurry]
    · simp [seen,weak,uncurry]
  unfold observe_reference
  simp only [untyped,run,bald_elf_types.STT_NOTYPE,bald_elf_types.STT_TLS,TLS_PLAIN_REFERENCE,lift,bind_ok,bind_tc_ok,ite_true,
    core.option.Option.is_some,uncurry,show (0#u8 = 6#u8) = False from by decide,ite_false,update]
  split
  · next h =>
    split
    · next plain =>
      have nz := some_.mp h
      have : seen g d = g := by simp only [seen,plain_or _ plain,nz,ne_eq,not_false_eq_true,or_true,ite_true]
      rw [this]
    · rfl
  · rfl
private theorem strong_only (g h : Global) (same : g.strong = h.strong) : Global.strong_ref g = Global.strong_ref h := by
  unfold Global.strong_ref
  rw [same]

private theorem demand_after (g : Global) (d : Declaration) (small : d.file.val + 3 ≤ Std.U32.max)
    (reference : Option StrongReference) (before : Global.strong_ref g = ok reference) :
    Global.strong_ref (seen g d) = ok (reference <|> if d.weak then none else some (.File d.file)) := by
  obtain ⟨o,run,some_,-⟩ := strong_ref_exact g
  rw [run,Result.ok.injEq] at before
  subst before
  by_cases nz : g.strong.val = 0
  · have : o = none := by
      cases o with
      | none => rfl
      | some _ => exact absurd nz (some_.mp rfl)
    subst this
    cases weak : d.weak
    · obtain ⟨z,-,wrapped,value⟩ := Straight.plus32 d.file 3#u32 small
      obtain ⟨o',run',-,file⟩ := strong_ref_exact (seen g d)
      rw [run',file d.file (by simp [seen,weak,nz,wrapped,value])]
      rfl
    · rw [strong_only (seen g d) g (by simp [seen,weak]),run]; rfl
  · rw [strong_only (seen g d) g (by simp [seen,nz]),run]
    cases o with
    | none => exact absurd (some_.mpr nz) (by decide)
    | some _ => rfl

/-- References from the inputs, in order. -/
def observeAll (types : UndefinedTypes) (index : bald_resolve_shard_state.ShardGlobalId) (g : Global)
    (touched : alloc.vec.Vec Std.U32) : List Declaration → Result (UndefinedTypes × Global × alloc.vec.Vec Std.U32)
  | [] => ok (types,g,touched)
  | d :: l => do
    let (types,g,touched) ← observe_reference false types index g d touched
    observeAll types index g touched l

/-- After any run of untyped references the demand is the one that was there, or else the first file with a strong
reference. The definition, its rank and every other field stay, so references may arrive between definitions. -/
theorem references_exact (types : UndefinedTypes) (index : bald_resolve_shard_state.ShardGlobalId) (g : Global)
    (touched : alloc.vec.Vec Std.U32) (l : List Declaration)
    (l_ : ∀ d ∈ l, d.symbol_type = 0#u8 ∧ d.file.val + 3 ≤ Std.U32.max) :
    ∃ strong, observeAll types index g touched l =
        ok (types,{ g with strong, tls := if l = [] then g.tls else g.tls ||| 2#u8 },touched) ∧
      ∀ reference, Global.strong_ref g = ok reference →
        Global.strong_ref { g with strong, tls := if l = [] then g.tls else g.tls ||| 2#u8 } =
          ok (reference <|> (l.find? fun d => !d.weak).map fun d => .File d.file) := by
  induction l generalizing g with
  | nil => exact ⟨g.strong,rfl,fun r h => by simpa using h⟩
  | cons d l ih =>
    have one := l_ d List.mem_cons_self
    obtain ⟨strong,run,reads⟩ := ih (seen g d) fun d m => l_ d (List.mem_cons_of_mem _ m)
    have twice : g.tls ||| 2#u8 ||| 2#u8 = g.tls ||| 2#u8 := by
      apply (UScalar.eq_equiv_bv_eq _ _).mpr
      exact (BitVec.or_assoc _ _ _).trans (congrArg _ (BitVec.or_self))
    have tls : (if l = [] then (seen g d).tls else (seen g d).tls ||| 2#u8) = g.tls ||| 2#u8 := by
      simp only [seen,twice,ite_self]
    refine ⟨strong,?_,fun reference h => ?_⟩
    · simp only [observeAll,observe_exact types index g d touched one.1 one.2,bind_ok,bind_tc_ok,uncurry,run,tls,
        ite_eq_right (List.cons_ne_nil d l)]
      rfl
    · have next := reads _ (demand_after g d one.2 reference h)
      refine (strong_only _ _ rfl).trans (next.trans ?_)
      cases reference <;> cases weak : d.weak <;> simp [List.find?_cons,weak]

/-- An example: a weak reference in file 4 asks for nothing, and the strong one in file 5 leaves its demand. -/
theorem demanded (types : UndefinedTypes) (index : bald_resolve_shard_state.ShardGlobalId) (g : Global) (touched : alloc.vec.Vec Std.U32) :
    ∃ h, observeAll types index { g with strong := 0#u32 } touched [⟨4#u32,0#u8,true⟩,⟨5#u32,0#u8,false⟩] = ok (types,h,touched) ∧
      Global.strong_ref h = ok (some (.File 5#u32)) := by
  obtain ⟨strong,run,reads⟩ := references_exact types index { g with strong := 0#u32 } touched [⟨4#u32,0#u8,true⟩,⟨5#u32,0#u8,false⟩]
    (by intro d m; rcases List.mem_cons.mp m with rfl | m
        · exact ⟨rfl,by scalar_tac⟩
        · rw [List.mem_singleton.mp m]; exact ⟨rfl,by scalar_tac⟩)
  exact ⟨_,run,reads none (by unfold Global.strong_ref; rfl)⟩

/-- The global before any reference or definition. -/
theorem undefined_exact (text : Slice Std.U8) (short : bald_global_name.ShortBytes)
    (made : bald_global_name.ShortBytes.new text = ok short) (value : bald_input_types.SymbolValue) :
    ∃ g, Global.undefined text = ok g ∧ g.name = short ∧ g.def = .WeakUndef ∧ g.rank = 0#u8 ∧ g.undef_type = 0#u8 ∧
      g.visibility = 0#u8 ∧ g.tls = 0#u8 ∧ g.lost_copy = .None ∧ g.version_alias = false ∧ g.variant_cc = false ∧
      g.unique = 0#u8 ∧ Global.strong_ref g = ok none ∧ Global.is_unbound_weak g value = ok true := by
  unfold Global.undefined
  simp only [made,bind_ok,bind_tc_ok]
  refine ⟨_,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,?_,rfl,?_⟩
  · rw [RANK_UNDEF]
  · rw [bald_elf_types.STT_NOTYPE]
  · rw [UniqueState.NONE]
  · have none_ : ∀ g : Global, g.strong = 0#u32 → g.def = .WeakUndef → Global.is_unbound_weak g value = ok true := by
      intro g zero weak
      have : Global.strong_ref g = ok none := by unfold Global.strong_ref; rw [zero]; rfl
      simp [Global.is_unbound_weak,this,Global.is_undefined_weak,weak]
    exact none_ _ rfl rfl

#print axioms observe_exact
#print axioms references_exact
#print axioms demanded
#print axioms undefined_exact
end bald_resolve_binding
