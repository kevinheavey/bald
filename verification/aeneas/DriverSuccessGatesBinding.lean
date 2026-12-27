import DriverProductionRefusalRoot
import DriverSuccessGatesMasks

/-! Cross the two generated type families without choosing a replacement
binding. The only foreign conversion is for the opaque ShortBytes handle. -/
namespace LinkReference.Equivalence.DriverSuccessGates
open Aeneas Aeneas.Std bald_undefined_diagnose DriverProductionRefusal

abbrev Names (δ α : Type) [Foreign δ] [SharedTypes.Foreign α] :=
  bald_global_name.ShortBytes (σ := δ) → SharedTypes.bald_global_name.ShortBytes (σ := α)

def definition : bald_resolve_types.Definition → SharedTypes.bald_resolve_types.Definition
  | .Section s => .Section ⟨s.file,s.sym⟩
  | .Common a b => .Common a b
  | .LinkerDefined => .LinkerDefined
  | .Absolute a b c d => .Absolute a b c d
  | .WeakUndef => .WeakUndef
  | .DeferredUndef => .DeferredUndef
  | .Dynamic a b c d => .Dynamic a b c d
  | .DiscardedCommon n => .DiscardedCommon n

def lost : bald_resolve_types.LostCopy → SharedTypes.bald_resolve_types.LostCopy
  | .None => .None
  | .Strong => .Strong
  | .Unique => .Unique
  | .Weak => .Weak

variable {δ α : Type} [Foreign δ] [SharedTypes.Foreign α] (convert : Names δ α)

def row (g : bald_resolve_types.Global (σ := δ)) :
    SharedTypes.bald_resolve_types.Global (σ := α) :=
  ⟨convert g.name,g.strong,definition g.def,g.rank,g.undef_type,g.visibility,g.tls,
    lost g.lost_copy,g.version_alias,g.variant_cc,g.unique⟩

def binding (j : Job δ) : BaldStage.Binding α :=
  ⟨j.res.globals.val.map (row convert),j.res.file_globals.val.map (·.val),dropped j.args.discarded⟩

variable (x : BaldStage.Settings) (us : List (BaldStage.Parsed α)) (j : Job δ)

/-- Input field correspondence only. File-global numbers, globals and
the retained-section test follow from the actual return and masks. -/
structure Inputs : Prop where
  gc : j.args.gc_sections = x.gc
  fixed : j.args.pic = false
  exe : j.args.shared = false
  files : j.args.files.val.length = us.length
  slot : ∀ (k : Nat) o, j.args.files.val[k]? = some o →
    ∃ u, us[k]? = some u ∧ u.file.data = o.data ∧
      u.file.first_global = o.first_global ∧ u.file.symbols.val.map symbol = o.symbols.val ∧
      u.file.sections.val.map header = o.sections.val

theorem projection (d : Masks) (same : j.args.discarded = d) (h : Inputs x us j) :
    Projection ⟨x,us,binding convert j,kept d⟩ j := by
  subst d
  refine ⟨h.gc,h.fixed,h.exe,h.files,h.slot,rfl,?_,?_,?_⟩
  · simp [binding]
  · intro k g atRow
    refine ⟨row convert g,?_,rfl,rfl,rfl,?_⟩
    · simp [binding,atRow]
    · change definition g.def = .WeakUndef ↔ g.def = .WeakUndef
      cases g.def <;> simp [definition]
  · intro f o s sh mask _ _ _ _ atMask hit
    simp [kept,dropped,atMask,List.getD,hit]

theorem noStale (old : BaldStage.Binding α)
    (changed : old.files ≠ j.res.file_globals.val.map (·.val) ∨
      old.globals ≠ j.res.globals.val.map (row convert) ∨ old.dropped ≠ dropped j.args.discarded) :
    old ≠ binding convert j := by
  rintro rfl
  simp [binding] at changed

#print axioms projection
#print axioms noStale
end LinkReference.Equivalence.DriverSuccessGates
