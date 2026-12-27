import DriverMissingStrongSelection
import DriverMissingStrongDiagnostic

/-! The link has a resolved cross-object call and a missing strong load
in the same kept section. Check both after strict name selection. -/
namespace DriverMissingStrong.Pair
open SystemLink SystemLink.Meaning SystemLink.Stages LinkReference LinkReference.Equivalence LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
attribute [local cbv_opaque] LinkReference.System.named

evaluated pieces : List Atom := atoms.toArray.toList
evaluated code : Atom := pieces[0]!
def load : Reloc := ⟨8,42,4,-4,none,none⟩
def call : Reloc := ⟨1,4,2,-4,none,none⟩

theorem regular :
    program.options.lazy = false ∧ program.options.multiple = false ∧
    chosen.map (·.path) = ["m.o","b.o"] ∧
    defs = [("_start",2),("f",2)] ∧ (defs.map Prod.fst).Nodup ∧
    chosen.all (fun file => file.symbols.all (·.binding != 2)) = true := by
  decide_cbv

theorem site : code.file = 0 ∧ code.data.index = 1 ∧ code.data.name = ".text" ∧
    code.data.relocs = #[call,load] ∧
    (Chosen.original program code).relocs = #[call,load] ∧
    program.link.source.files[0]!.symbols[4]!.binding = 1 ∧
    program.link.source.files[0]!.symbols[4]!.location = .undefined ∧
    program.link.name (program.link.key code.file load.symbol) = "v" ∧
    program.link.source.globals[program.link.key code.file load.symbol]!.owner = .undefined := by
  decide_cbv

theorem rooted : RootUse program code load := by
  constructor
  · rw [← Array.mem_toList_iff,show program.atoms.toList = pieces from pieces_is]
    exact List.mem_cons_self
  · rw [site.2.2.2.1]; simp
  · cbv
  · cbv
  · rw [site.2.2.2.2.1]; simp
  · refine ⟨program.link.key 0 1,?_,0,?_⟩
    · unfold Chosen.roots
      apply List.mem_append_left
      apply List.mem_filterMap.mpr
      exact ⟨"_start",by left,by cbv⟩
    · cbv

theorem lacks : program.plan.lacks (program.link.key code.file load.symbol) = true := by cbv

theorem resolved :
    call ∈ code.data.relocs ∧ program.options.machine.marker call.code = false ∧
    program.link.name (program.link.key code.file call.symbol) = "f" ∧
    program.link.place (program.link.key code.file call.symbol) = .inside 1 1 0 ∧
    program.plan.lacks (program.link.key code.file call.symbol) = false := by
  rw [site.2.2.2.1]
  decide_cbv

/-- Hold the key and place fixed. Neither an optional use nor a permitted
ordinary shared-library import suffices for the missing constructor. -/
theorem alternatives :
    let k := program.link.key code.file load.symbol
    let source := program.link.source
    let optional := {source with globals := source.globals.modify k fun g => {g with strong := false}}
    {program.plan with link := {program.link with source := optional}}.lacks k = false ∧
    {program.plan with options := {program.options with defs := false}}.lacks k = false := by
  cbv

theorem load_error : program.plan.relocation 0 code load =
    .error "m.o: undefined reference to `v'" := by cbv

theorem clashes : ClashesFor inv files args :=
  .missing asks rooted.atom rooted.reloc rooted.real lacks

theorem refused : referenceFor inv files args = none := reference_clashes_for clashes

#print axioms regular
#print axioms site
#print axioms resolved
#print axioms alternatives
#print axioms load_error
#print axioms clashes
#print axioms refused
end DriverMissingStrong.Pair
