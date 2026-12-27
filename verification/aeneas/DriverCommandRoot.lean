import DriverProductionCommandOpen
import DriverProductionRootBald

/-! The direct-file interface between the stage-90 argument operation
and the eager driver. CommandClaim.arguments chooses a witness of Runs.
The conversion below neither parses argv nor consults a domain proof.
A plain path cannot carry group structure or whole-archive intent. -/
namespace LinkReference.Equivalence.DriverCommandRoot
open CoreLink (Files)
open DriverGnuDomain DriverProductionCommand DriverProductionRoot
open BaldStage (Given)

def directPaths (disk : Files) : List (Sequence.Tree Given) → Option (List String)
  | [] => some []
  | .group _ :: _ => none
  | .leaf g :: rest =>
    if g.whole then none
    else if disk.read g.path = some g.bytes then
      (directPaths disk rest).map (g.path :: ·)
    else none

variable {disk : Files} {paths : List String} {strip : Bool}

/-- Success is lossless on this snapshot. Inverting the operation
recovers the entire list, including the bytes at every occurrence. -/
theorem recover {trees : List (Sequence.Tree Given)} (run : directPaths disk trees = some paths) :
    trees = leavesOf disk paths ∧ ∀ p ∈ paths, ∃ b, disk.read p = some b := by
  induction trees generalizing paths with
  | nil =>
    simp [directPaths] at run
    subst paths
    exact ⟨rfl,by simp⟩
  | cons t ts ih =>
    cases t with
    | group => cases run
    | leaf g =>
      obtain ⟨p,w,b⟩ := g
      simp only [directPaths] at run
      split at run
      · cases run
      split at run
      · rename_i found
        obtain ⟨ps,rest,rfl⟩ := Option.map_eq_some_iff.mp run
        obtain ⟨rfl,all⟩ := ih rest
        refine ⟨?_,?_⟩
        · simp_all [leavesOf,given]
        · intro q m
          rcases List.mem_cons.mp m with rfl | h
          · exact ⟨_,found⟩
          · exact all q h
      · cases run

theorem project (present : ∀ p ∈ paths, ∃ b, disk.read p = some b) :
    directPaths disk (leavesOf disk paths) = some paths := by
  induction paths with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨b,found⟩ := present p List.mem_cons_self
    have rest := ih (fun q m => present q (List.mem_cons_of_mem _ m))
    change directPaths disk (.leaf (given disk p) :: leavesOf disk ps) = _
    simp [directPaths,given,found,rest]

variable {σ : Type} [bald_args.Foreign σ] (d : CommandClaim.Driver σ)

noncomputable def command (disk : Files) (args : List String) :
    Option (BaldStage.Settings × List String) := do
  let (settings,trees) ← CommandClaim.arguments d disk args
  return (settings,← directPaths disk trees)

/-- Characterize the adapter even outside the GNU domain. It cannot
change settings, reorder leaves or silently replace a missing file
with the empty bytes used as the default in given. -/
theorem command_iff {args : List String} {x : BaldStage.Settings} :
    command d disk args = some (x,paths) ↔
      CommandClaim.arguments d disk args = some (x,leavesOf disk paths) ∧
      ∀ p ∈ paths, ∃ b, disk.read p = some b := by
  constructor
  · intro run
    unfold command at run
    obtain ⟨⟨y,trees⟩,opened,next⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨ps,projected_,eq⟩ := Option.bind_eq_some_iff.mp next
    change some (y,ps) = some (x,paths) at eq
    cases eq
    obtain ⟨rfl,present⟩ := recover projected_
    exact ⟨opened,present⟩
  · rintro ⟨opened,present⟩
    rw [command,opened]
    simp [project present]

theorem command_eq (fit : CommandFiles.Fits disk) (h : Domain disk (argv strip paths)) :
    command d disk (argv strip paths) = some (projected strip paths,paths) := by
  have present : ∀ p ∈ paths, ∃ b, disk.read p = some b := by
    intro p hp
    obtain ⟨b,_,found,_⟩ := (operands h p hp).read
    exact ⟨b,found⟩
  exact (command_iff d).mpr ⟨arguments d fit h,present⟩

variable {ρ : Type} [bald_output_apply_types.Foreign ρ]
  (parse : Bald.Settings → Nat → String → ByteArray → Option (Bald.Object ρ))
  (origin : Nat → bald_output_apply_types.bald_input_origin.Origin →
    bald_output_apply_types.bald_input_origin.Origin)

/-- Supply the command slot by construction. The actual eager parser
and per-index origin transformation remain caller obligations. -/
noncomputable def source : Bald.Source ρ := ⟨command d,parse,origin⟩

theorem frontCommand (i : BaldStage.Inner) (fit : CommandFiles.Fits disk)
    (h : Domain disk (argv strip paths)) :
    (Bald.front i (source d parse origin)).command disk (argv strip paths) =
      some (projected strip paths,paths) :=
  command_eq d fit h

#print axioms recover
#print axioms project
#print axioms command_iff
#print axioms command_eq
#print axioms frontCommand
end LinkReference.Equivalence.DriverCommandRoot
