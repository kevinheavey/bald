import DriverStages
import DriverRouteEvidenceSites

/-!
The loop in bald-layout/src/lib.rs, as labelled by DriverPaths.loops.
DriverPaths.compare checks the sets of local words (including errors), and
DriverPaths.run checks the union of exit names. DriverGraph.words/looped
separate .leave paths from retained words. A .foreign event is different:
it records an unaccounted failure *inside* a retained word.

The guard interpretation below is by inspection, not extracted Rust. In
particular the checker does not establish the correspondence of command
fields, layout data or return values with any execution.
-/
namespace LinkReference.Equivalence.DriverRouteEvidence
open CoreLink (Files)
open LinkRoutes LinkSchedule
open SystemLink.Meaning (Covers)

structure Layout where
  machine : SystemLink.Machine
  relocatable : Bool
  lld : Bool
  branchOption : Option Bool
  optLevel : Option Nat
  optimizeBB : Bool
  packed : Bool
  noInhibit : Bool
  relaxableGot : List Bool
  overlap : Option String
  executeOnlyReport : Bool

/-- Data independent of a schedule. The two settings for recovery have
different accepted spellings. Their correspondence with the Rust flag,
like that of the target with the selected machine, still needs a proof. -/
structure Ordinary (j : Command.Job) (l : Layout) : Prop where
  fixed : j.kind = .executable
  finalImage : j.finish.relocatable = false
  output : l.relocatable = j.finish.relocatable
  recovery : l.noInhibit = true → "--noinhibit-exec" ∈ j.given ∨ "--noinhibit_exec" ∈ j.given
  defaultBranch : l.branchOption = none
  level : l.lld = false ∨ l.optLevel = none
  optimize : l.optimizeBB = false
  unpacked : l.packed = false
  got : ∀ b ∈ l.relaxableGot, b = false
  disjoint : l.overlap = none
  report : l.executeOnlyReport = false

/-- The machine of the system selection (of the opened inputs for a
clash), and the actual job of this invocation. -/
def CommandFacts (inv : Invocation) (files : Files) (args : List String)
    (j : Command.Job) (l : Layout) : Prop :=
  HandsFor inv files args j ∧ ∃ o : SystemLink.Options, Covers o = true ∧ l.machine = o.machine

theorem commandFacts {inv files args} (h : MeantFor inv files args) :
    ∃ j o, HandsFor inv files args j ∧ Covers o = true := by
  have asked : ∀ p, AsksSystemFor inv files args p → ∃ j o, HandsFor inv files args j ∧ Covers o = true := by
    rintro p ⟨hands,_,_,covers,_⟩
    exact ⟨_,_,hands,covers⟩
  rcases h with ⟨p,a⟩ | clash
  · exact asked p a
  cases clash with
  | twice hands _ covers _ _ _ _ | lazyTwice hands _ covers _ _ _ => exact ⟨_,_,hands,covers⟩
  | missing a _ _ _ _ => exact asked _ a

/-- retry::options, Arch::calls_need_thunks and LayoutPlan::direct for
the architectures in SystemLink.Machine. -/
def direct (l : Layout) : Bool :=
  let thunks := [SystemLink.Machine.aarch64,.arm,.power,.ppc32].contains l.machine
  let loong := l.machine == .loongarch && !l.relocatable
  let jumps := l.optimizeBB && !l.relocatable
  !thunks && l.machine != .riscv && !loong && !(l.machine == .x86 && jumps)

/-- bald-layout-dyn-inputs::collect starts with true and accumulates
&= !scan.relaxable_got. These are the entries visited by the zip. -/
def noRelaxable (scans : List Bool) : Bool :=
  scans.foldl (fun acc b => acc && !b) true

theorem noRelaxable_of_scans {scans : List Bool} (h : ∀ b ∈ scans, b = false) :
    noRelaxable scans = true := by
  induction scans with
  | nil => rfl
  | cons b bs ih =>
    obtain rfl := h b (by simp)
    exact ih (fun x m => h x (.tail _ m))

/-- bald-args-state defaults branch_to_branch to Some(false) for GNU
and None for LLD. An explicit switch overrides that. bald-args-build-elf
then resolves None using the optimization level. -/
def branchToBranch (l : Layout) : Bool :=
  let initial := if l.lld then none else some false
  (l.branchOption.or initial).getD (l.optLevel.any (· ≥ 2))

theorem default_branch {j l} (h : Ordinary j l) : branchToBranch l = false := by
  rcases h.level with gnu | low
  · simp [branchToBranch,h.defaultBranch,gnu]
  · cases mode : l.lld <;> simp [branchToBranch,h.defaultBranch,low,mode]

/-- A fresh layout starts with an empty flip map (bald-layout-assign-finish).
Only relax_basic_blocks in compute_retry replaces it. -/
def finalChecks (l : Layout) (flips : List Nat) : Next :=
  if l.machine == .power then .check "bald_ppc64_toc_plan::may_need"
  else if l.machine != .x86 || !noRelaxable l.relaxableGot then .check "extend_far_targets"
  else if l.noInhibit then .leave .discarded
  else if branchToBranch l && !l.relocatable || !flips.isEmpty then .leave .branch
  else if l.overlap.isSome then .foreign
  else if l.executeOnlyReport then .check "bald_arm_purecode::report"
  else .settled

def next (l : Layout) : Next :=
  if !direct l then .leave .retry
  else if l.packed then .check "RELR planner"
  else finalChecks l []

/-- x86-64 is neither PPC64 (may_need returns false) nor RISC-V or
LoongArch (Arch::relaxes_code is false, so check_spent is skipped).
No script is available to downgrade a settled overlap to a warning. -/
theorem settled {inv files args j l} (facts : CommandFacts inv files args j l)
    (ordinary : Ordinary j l) : next l = .settled := by
  obtain ⟨hands,o,covers,machine⟩ := facts
  simp only [Covers,Bool.and_eq_true,beq_iff_eq] at covers
  have x86 := machine.trans covers.1
  have given : ∀ o ∈ j.given, o ∉ unshared := by
    obtain ⟨_,_,_,given,_,_,_⟩ := hands
    exact given
  have a : "--noinhibit-exec" ∉ j.given := fun h => given _ h (by decide)
  have b : "--noinhibit_exec" ∉ j.given := fun h => given _ h (by decide)
  have no : l.noInhibit = false := Bool.eq_false_iff.mpr fun t =>
    (ordinary.recovery t).elim a b
  simp [next,direct,finalChecks,x86,ordinary.optimize,ordinary.unpacked,
    noRelaxable_of_scans ordinary.got,no,default_branch ordinary,
    ordinary.disjoint,ordinary.report]

section Replay
variable {i : Between} (c : Calls i.types) (mix : Nat → List Stores → ByteArray)
    (files : Files) (args : List String)

/-- Check each observed result against the stage function. A missing
prerequisite (outer none) cannot be replayed as a failed call. -/
def replay : List (Atom Call) → LinkRoutes.State i.types → Option (LinkRoutes.State i.types)
  | [],s => some s
  | .call a true :: rest,s => (act c mix files args s a).bind fun t => t.bind (replay rest)
  | .call a false :: rest,s => match act c mix files args s a with
    | some none => replay rest s
    | _ => none
  | .foreign :: rest,s => replay rest s

variable {c mix files args}

theorem replay_sound : ∀ {calls s t}, replay c mix files args calls s = some t →
    Does c mix files args s calls t
  | [],_,_,h => by cases h; exact .nil
  | .call a true :: rest,s,t,h => by
    unfold replay at h
    obtain ⟨u,one,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,rfl,h⟩ := Option.bind_eq_some_iff.mp h
    exact .returned one (replay_sound h)
  | .call a false :: rest,s,t,h => by
    unfold replay at h
    split at h
    · exact .failed (by assumption) (replay_sound h)
    · cases h
  | .foreign :: rest,s,t,h => by
    unfold replay at h
    exact .foreign (replay_sound h)
end Replay

/-- The remaining execution interface. Neither the checker nor this
theorem proves that Rust made these observations or implemented Calls. -/
theorem drivesFor {i : Between} {c : Calls i.types} {inv : Invocation}
    {mix : Nat → List Stores → ByteArray} {on : Files → List String → Prop} {bald : Linker}
    (observe : ∀ files args, on files args → MeantFor inv files args →
      ∀ j o, HandsFor inv files args j → Covers o = true →
      ∃ l : Layout, ∃ other r calls s, l.machine = o.machine ∧ Ordinary j l ∧
        Accounts (∃ p, AsksSystemFor inv files args p) other ∧
        Returns (route other (next l)) .link r calls ∧
        replay c mix files args calls (start c) = some s ∧
        bald files args = if r then s.out else none) :
    DrivesFor c inv mix on bald := by
  intro files args here meant
  obtain ⟨j,o,hands,covers⟩ := commandFacts meant
  obtain ⟨l,other,r,calls,s,machine,ordinary,accounts,⟨n,run⟩,does,out⟩ :=
    observe files args here meant j o hands covers
  rw [settled (inv := inv) (files := files) (args := args) ⟨hands,o,covers,machine⟩ ordinary] at run
  obtain ⟨valid,clean⟩ := lift (accounts_route accounts) run
  exact ⟨r,calls,s,⟨n,valid⟩,replay_sound does,clean,out⟩

#print axioms settled
#print axioms drivesFor
end LinkReference.Equivalence.DriverRouteEvidence
