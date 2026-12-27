import DriverRouteReady
import DriverRouteFreshCases

/-! Guards for the direct PC32 command, before choosing any schedule.
As in DriverFreshExits the Rust guards are modelled by inspection. The
cache lookup and object reads use one snapshot, without option overrides.
The scan bound uses the reference input rows, so transfer to Rust requires
that scanning only visits these relocation kinds. -/
namespace LinkReference.Equivalence.DriverExitPair
open DriverFreshExits DriverRouteEvidence
open DriverPositiveExample.PC (files program first bfd)
open DriverRouteEvidence.Witness (j1)
open DriverRouteFresh (Checks risk clear)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem hands : HandsFor driver files argv j1 := by
  obtain @⟨j,_,_,_,_,hand,_,_,_,_⟩ := bfd.1
  have parsed : (driver.interpret argv : CoreLink.Snapshot _).run files = .ok Witness.stateOf :=
    by kernel_rfl
  have same : j = j1 := by
    obtain ⟨_,_,one,_,_,_,_⟩ := hand
    exact (congrArg Command.State.job (Except.ok.inj (one.symm.trans parsed))).trans Witness.job_
  rwa [← same]

/-- The literal disk contains only the operands. Keep even a decoder
accepting every byte string, an apparent selection hit and arbitrary
answers at the three independent repair sites. -/
theorem fresh (s : State) (a : s.cache ≠ some "a.o") (b : s.cache ≠ some "b.o") :
    Fresh files s := by
  refine ⟨?_,DriverRouteFresh.Cases.fresh.output,DriverRouteFresh.Cases.fresh.left,
    DriverRouteFresh.Cases.fresh.right⟩
  cases h : s.cache with
  | none => rfl
  | some path =>
    have ha : path ≠ "a.o" := fun e => a (h.trans (congrArg some e))
    have hb : path ≠ "b.o" := fun e => b (h.trans (congrArg some e))
    simp [DriverPositiveExample.PC.files,ha,hb]

/-- Archive reuse is impossible even on a warm disk. The two plain
objects preclude adding dependent libraries or their copies. -/
theorem populationOf (s : State) :
    inputs files s j1 = some [.object 0 false,.object 0 false] := by
  obtain ⟨a,ha,ea⟩ := DriverRouteFresh.Cases.fresh.left
  obtain ⟨b,hb,eb⟩ := DriverRouteFresh.Cases.fresh.right
  have paths : j1.inputs.mapM DriverFreshExits.operand = some ["a.o","b.o"] := by kernel_rfl
  unfold plain at ea eb
  unfold inputs
  rw [paths]
  simp [ha,hb,ea,eb]
  rfl

/-- Classify every state, including a decoded cache. In particular a
miss at fast_relink cannot subsequently leave through selection. -/
theorem classify (s : State) (pool : Pool) :
    branch files s j1 pool =
      if (repair (DriverFreshExits.loaded files s) false (s.probes pool)).isSome then .leave .repair
      else .proceed false := by
  have off := (ordinary_guards (fresh {s with cache := none} (by simp) (by simp)) hands).disabled
  change incremental j1 (request argv) s.eligible = false at off
  rw [branch,off,populationOf]
  rfl

/-- The four sources of pinned addresses in drop_patch_room. -/
structure Pins where
  script : Bool
  sectionStarts : List Nat
  rodata : Option Nat
  ldata : Option Nat

def pinned (p : Pins) : Bool :=
  p.script || !p.sectionStarts.isEmpty || p.rodata.isSome || p.ldata.isSome

/-- bald-elf-link-options takes image.incremental from replace-admit.
For x86-64 both Slots and Replace count as enabled. -/
def enabled (requested relocatable otherFormat : Bool) : Bool :=
  requested && !relocatable && !otherFormat

def dropPatchRoom (room : Bool) (p : Pins) := pinned p && room

/-- bald-elf-finish only tests drop_patch_room on Err. Preserve the
original error when the guard fails, even if recomputing would succeed. -/
def finishLayout {ε α : Type} (room : Bool) (p : Pins)
    (initial plain : Except ε α) : Except ε α :=
  match initial with
  | .error e => if dropPatchRoom room p then plain else .error e
  | .ok x => .ok x

theorem noDrop {fs s j} (g : Guards fs s j) (p : Pins) (otherFormat : Bool) :
    dropPatchRoom (enabled (incremental j (request argv) s.eligible)
      j.finish.relocatable otherFormat) p = false := by
  simp [dropPatchRoom,enabled,g.disabled]

theorem noSecond {fs s j} (g : Guards fs s j) {ε α : Type} (p : Pins)
    (otherFormat : Bool) (initial plain : Except ε α) :
    finishLayout (enabled (incremental j (request argv) s.eligible)
      j.finish.relocatable otherFormat) p initial plain = initial := by
  cases initial <;> simp [finishLayout,noDrop g]

/-- record_got_need in bald-reloc-scan-x86-64 sets relaxable_got on
these six types before checking whether the instruction can relax. -/
def mayRelax (codes : List Nat) : Bool :=
  codes.any fun code => [9,41,42,43,46,49].contains code

noncomputable def rows : List (List Nat) :=
  program.link.source.files.toList.map fun file =>
    file.sections.toList.flatMap fun sec => sec.relocs.toList.map (·.code)

theorem codes : rows = [[2],[]] := by kernel_rfl

/-- Even subsets, repeated visits and arbitrary regrouping are safe. -/
theorem scans {groups : List (List Nat)} (fromInputs : groups.flatten ⊆ rows.flatten) :
    ∀ b ∈ groups.map mayRelax, b = false := by
  intro b mem
  obtain ⟨group,hg,rfl⟩ := List.mem_map.mp mem
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨code,hc,yes⟩ := List.any_eq_true.mp hit
  have src := fromInputs (List.mem_flatten.mpr ⟨group,hg,hc⟩)
  simp [codes] at src
  subst code
  contradiction

noncomputable def checks : Checks := ⟨[],[0,1],none,none,rows.map mayRelax⟩

theorem got : ∀ b ∈ checks.scans, b = false := scans (groups := rows) (fun _ h => h)

def targets : List Nat := [first,LinkShared.second].map fun b => Relr.Elf.number b 18 2

theorem safe : risk j1 checks targets = clear := by
  rw [risk,(DriverRouteFresh.options hands).1,show targets = [62,62] by kernel_rfl]
  rfl

theorem settled : next (DriverRouteFresh.layout j1 program.options checks) = .settled :=
  DriverRouteEvidence.settled (inv := driver) (files := files) (args := argv)
    ⟨hands,program.options,DriverPositiveExample.PC.covers,rfl⟩
    (DriverRouteFresh.ordinary hands DriverPositiveExample.PC.covers got)

/-- No path, successful layout, replay or output hypothesis. -/
theorem exits (s : State) (a : s.cache ≠ some "a.o") (b : s.cache ≠ some "b.o") :
    Guards files s j1 ∧
    (∀ pool, branch files s j1 pool = .proceed false) ∧
    (∀ {ε α : Type} (p : Pins) (otherFormat : Bool) (initial plain : Except ε α),
      finishLayout (enabled (incremental j1 (request argv) s.eligible)
        j1.finish.relocatable otherFormat) p initial plain = initial) ∧
    risk j1 checks targets = clear ∧
    next (DriverRouteFresh.layout j1 program.options checks) = .settled := by
  have g := ordinary_guards (fresh s a b) hands
  exact ⟨g,proceeds g,fun {_ _} => noSecond g,safe,settled⟩

#print axioms hands
#print axioms classify
#print axioms noDrop
#print axioms noSecond
#print axioms scans
#print axioms exits
end LinkReference.Equivalence.DriverExitPair
