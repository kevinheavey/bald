import UndefinedDiagnose
import BaldStage

/-! The mutable borrow in bald-undefined-diagnose/src/lib.rs:130. The
forward state may acquire strong dynamic references. The lifetime
writeback reads a *later* file-global table, not the original one. -/
namespace LinkReference.Equivalence.DriverBoundLayout
open Aeneas Aeneas.Std Result bald_undefined_diagnose

variable {δ : Type} [Foreign δ]

private theorem step {α β : Type} {m : Result α} {k : α → Result β} {y}
    (h : (m >>= k) = ok y) : ∃ x, m = ok x ∧ k x = ok y := by
  cases m <;> simp_all

/-- Recover the actual inner call and its exact forward and backward
effects. This also covers a Rust error returned inside Aeneas success. -/
theorem footprint [Calls δ] {par diag inputs result after back}
    {r : bald_resolve_types.Resolution (σ := δ)}
    (ran : diagnose_live_undefined par diag r inputs = ok (result,after,back)) :
    ∃ candidates errors refs final,
      diagnose_undefined par diag candidates r.globals.deref r.file_globals.deref
        inputs r.strong_dynamic_references errors = ok (refs,final) ∧
      after = { r with strong_dynamic_references := refs } ∧
      back = fun later => { r with file_globals := later.file_globals } := by
  unfold diagnose_live_undefined at ran
  obtain ⟨_,_,ran⟩ := step ran
  obtain ⟨_,_,ran⟩ := step ran
  obtain ⟨_,_,ran⟩ := step ran
  obtain ⟨_,_,ran⟩ := step ran
  obtain ⟨candidates,_,ran⟩ := step ran
  obtain ⟨_,_,ran⟩ := step ran
  obtain ⟨errors,_,ran⟩ := step ran
  obtain ⟨⟨refs,final⟩,called,ran⟩ := step ran
  refine ⟨candidates,errors,refs,final,called,?_⟩
  obtain ⟨b,_,ran⟩ := step ran
  cases b
  · obtain ⟨_,_,ran⟩ := step ran
    obtain ⟨_,_,ran⟩ := step ran
    simp at ran
    exact ⟨ran.2.1.symm,ran.2.2.symm⟩
  · simp at ran
    exact ⟨ran.2.1.symm,ran.2.2.symm⟩

/-- Complete projection between the two generated definition types. -/
def definition : bald_resolve_types.Definition → SharedTypes.bald_resolve_types.Definition
  | .Section s => .Section ⟨s.file,s.sym⟩
  | .Common a b => .Common a b
  | .LinkerDefined => .LinkerDefined
  | .Absolute a b c d => .Absolute a b c d
  | .WeakUndef => .WeakUndef
  | .DeferredUndef => .DeferredUndef
  | .Dynamic a b c d => .Dynamic a b c d
  | .DiscardedCommon a => .DiscardedCommon a

variable {α : Type} [SharedTypes.Foreign α]

/-- The two catalogs abstract ShortBytes separately. Only that field
needs a caller-supplied conversion. No name lookup or reordering. -/
abbrev Names (δ α : Type) [Foreign δ] [SharedTypes.Foreign α] :=
  bald_global_name.ShortBytes (σ := δ) → SharedTypes.bald_global_name.ShortBytes (σ := α)

def global (names : Names δ α) (g : bald_resolve_types.Global (σ := δ)) :
    SharedTypes.bald_resolve_types.Global (σ := α) :=
  ⟨names g.name,g.strong,definition g.def,g.rank,g.undef_type,g.visibility,g.tls,
    match g.lost_copy with
    | .None => .None
    | .Strong => .Strong
    | .Unique => .Unique
    | .Weak => .Weak,
    g.version_alias,g.variant_cc,g.unique⟩

def binding (names : Names δ α) (args : UndefinedDiagnosticInputs (σ := δ))
    (r : bald_resolve_types.Resolution (σ := δ)) : BaldStage.Binding α :=
  ⟨r.globals.val.map (global names), r.file_globals.val.map (·.val),
    fun f s => args.discarded.val[f]?.join.any (·.val.getD s false)⟩

theorem preserved [Calls δ] (names : Names δ α) {par diag inputs result after back}
    {r : bald_resolve_types.Resolution (σ := δ)}
    (ran : diagnose_live_undefined par diag r inputs = ok (result,after,back)) :
    binding names inputs after = binding names inputs r ∧
    after.file_globals = r.file_globals ∧ after.globals = r.globals ∧
    back after = r ∧ ∀ later, (back later).file_globals = later.file_globals := by
  obtain ⟨_,_,_,_,_,rfl,rfl⟩ := footprint ran
  exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl⟩

#print axioms footprint
#print axioms preserved
end LinkReference.Equivalence.DriverBoundLayout
