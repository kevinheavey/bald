import DriverAliasStateProof
import DriverSectionEditsState
import DriverReservedStateBind
import DriverQuietLto
import DriverDiagnosedBinderReturn

/-! The mutable loan at resolution::run, from discarded_alias_values
to the shared LTO check. Each extraction has its own Resolution type.
Transport only the case where the entire returned view equals the loan.
In particular a successful write is not a certificate for this path. -/
namespace LinkReference.Equivalence.DriverAliasLater
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverResolutionState DriverDiagnosedBinder DriverDiagnoseJoin
open bald_script_gc_roots.DriverAliasState
open bald_elf_section_edits.DriverSectionEditsState

variable {δ α β γ : Type} [Foreign δ] [bald_script_gc_roots.Foreign α]
  [bald_elf_section_edits.Foreign β] [bald_elf_reserved_symbols.Foreign γ]

abbrev File (δ : Type) [Foreign δ] := bald_input_types.ObjectFile (σ := δ)

/-- Unread fields can have any representation. Below we copy the alias
IDs, COMMON flag, machine and ordered file slices from the live job.
The diagnostic translation hides SectionFeatures, so the reader must
decode that opaque field. The scan reads the decoded bits in file order. -/
structure Views (δ α β γ : Type) [Foreign δ] [bald_script_gc_roots.Foreign α]
    [bald_elf_section_edits.Foreign β] [bald_elf_reserved_symbols.Foreign γ] where
  features : bald_section_class.features.SectionFeatures (σ := δ) → Std.U16
  aliasState : Res δ → bald_script_gc_roots.bald_resolve_types.Resolution (σ := α)
  editState : Res δ → bald_elf_section_edits.bald_resolve_types.Resolution (σ := β)
  reservedState : Res δ → bald_elf_reserved_symbols.bald_resolve_types.Resolution (σ := γ)
  aliasFile : File δ → bald_script_gc_roots.bald_input_types.ObjectFile (σ := α)
  editFile : File δ → bald_elf_section_edits.bald_input_types.ObjectFile (σ := β)
  reservedFile : File δ → bald_elf_reserved_symbols.bald_input_types.ObjectFile (σ := γ)

def across {A B : Type} (f : A → B) (s : Slice A) : Slice B :=
  .from (s.val.map f) (by rw [List.length_map]; exact s.property)

variable (v : Views δ α β γ) (i : UndefinedDiagnosticInputs (σ := δ)) (r : Res δ)

def sectionFile (o : File δ) := { v.editFile o with section_features := v.features o.section_features }

def machineFile (o : File δ) := { v.reservedFile o with e_machine := o.e_machine }

def aliasLoan := { v.aliasState r with defsym_aliases := r.defsym_aliases }
def editLoan := { v.editState r with has_common := r.has_common }

noncomputable section

/-- A partial relation between nominally distinct mutable arguments.
Reject a changed view instead of projecting it back as the old state. -/
def unchanged {A B : Type} (live : A) (before after : B) : Option A := by
  classical
  exact if after = before then some live else none

theorem same {A B : Type} (live : A) (before : B) :
    unchanged live before before = some live := by simp [unchanged]

def aliases : Option (Res δ) :=
  match (discardedAliasValues (aliasLoan v r) (across v.aliasFile i.files)
      i.discarded i.ld_lld).match with
  | .ok post => unchanged r (aliasLoan v r) post
  | _ => none

def edited (post : Option (Mir.Outcome β)) : Option (Res δ) :=
  match post with
  | some (.returned value) => unchanged r (editLoan v r) value
  | _ => none

def common : Option (Res δ) :=
  edited v r (discardCommon (i.script.map fun _ => ()) (editLoan v r))

def references (shared : Bool)
    (layout : Option (Option (bald_script_sections.Sections (σ := δ)))) : Option (Res δ) :=
  if shared then none else
    edited v r (checkReferences (layout.map fun s => s.map fun _ => ())
      i.ld_lld i.relocatable (across (sectionFile v) i.files) (editLoan v r))

def dynamic : Option (Res δ) := do
  let post ← DriverReservedState.afterMarkers (v.reservedState r)
    (across (machineFile v) i.files) i.ld_lld i.shared i.relocatable
  unchanged r (v.reservedState r) post

def sites (q : Path δ) : ProjectedCalls δ :=
  { q.sites with
    discarded_alias_values := aliases v
    discard_common := common v
    check_script_discarded_references := fun a b s x => references v a x b s
    bind := dynamic v }

/-- The resolver's exported vector must be the one observed after GC.
No fact about globals, file-global indices or discard masks is needed. -/
theorem alias_return (opts : Slice (String × String)) (empty : opts.val = [])
    (exported : aliasIds opts = ok r.defsym_aliases) (gnu : i.ld_lld = false) :
    aliases v i r = some r := by
  let rows := alloc.vec.Vec.from i.discarded.val i.discarded.property
  obtain ⟨ids,produced,_,ran⟩ := gnu_produced opts empty (v.aliasState r)
    (across v.aliasFile i.files) rows
  have eq := ok_injective (produced.symm.trans exported)
  subst ids
  have back : rows.deref = i.discarded := by simp [rows,alloc.vec.Vec.deref]
  rw [back] at ran
  change discardedAliasValues (aliasLoan v r) (across v.aliasFile i.files) i.discarded false =
    ok (aliasLoan v r) at ran
  unfold aliases
  rw [gnu,ran]
  exact same _ _

theorem edit_return (script : i.script = none) (gnu : i.ld_lld = false)
    (clear : i.relocatable = true ∨ ClearGNU (across (sectionFile v) i.files)) :
    common v i r = some r ∧ references v i r false (some none) = some r := by
  obtain ⟨_,c,s⟩ := ordinary _ (editLoan v r) _ clear
  constructor
  · simp only [common,script,Option.map_none,c,edited,same]
  · simp only [references,gnu,Bool.false_eq_true,ite_false,Option.map_some,
      Option.map_none,s,edited,same]

theorem bind_return (gnu : i.ld_lld = false) (first : File δ)
    (head : i.files.val.head? = some first) (machine : first.e_machine = 62#u16) :
    dynamic v i r = some r := by
  have start : (across (machineFile v) i.files).val.head? = some (machineFile v first) := by
    simp only [across,Slice.from_val,List.head?_map,head,Option.map_some]
  have ran := (DriverReservedState.non_lld (v.reservedState r) _ _ start machine
    i.shared i.relocatable).2.2.2.1
  simp only [dynamic,gnu,ran,Option.bind_eq_bind,Option.bind_some,same]

#print axioms alias_return
#print axioms edit_return
#print axioms bind_return
end
end LinkReference.Equivalence.DriverAliasLater
