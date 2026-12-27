import DriverGuardBoundEarly
import DriverGuardBoundRows

/-! Bounds for the driver guard model by inspection. The reference parser,
target and settings are evaluated on the same direct operands. No claim
that Rust visits these rows, follows a schedule or writes a file. -/
namespace LinkReference.Equivalence.DriverGuardBound
open CoreLink (Files Snapshot)
open DriverGnuDomain DriverRouteEvidence DriverRouteFresh
open DriverFreshExits (Guards Pool branch)
open DriverExitPair (mayRelax)

def targets (fs : Files) (ps : List String) :=
  ps.map fun p => Relr.Elf.number (bytesAt fs p) 18 2

def rows (fs : Files) (ps : List String) := ps.map fun p => codes (bytesAt fs p)

/-- Use occurrence indices, so repeated path names do not shrink the bound. -/
def Order (ps : List String) (xs : List Nat) :=
  xs.Nodup ∧ xs ⊆ List.range ps.length

variable {fs : Files} {ps : List String} {s : DriverFreshExits.State}

theorem ranksOf (h : Domain fs (argv true ps)) {xs} (order : Order ps xs) :
    rankRisk xs = false := by
  have bound := order.1.length_le_of_subset order.2
  rw [List.length_range] at bound
  have size := bounded h
  simp [argv] at size
  exact decide_eq_false (by omega)

/-- Run the word-dependent tests on this invocation. Keep the original
model's remaining job fields and rank tests. -/
def risksFor (words : List String) (j : Command.Job) (d : Checks) (ms : List Nat) : Risks :=
  ⟨beforeParse j,rankRisk d.extracted || rankRisk d.visits,
    afterLoaded (previousLibrary words) (words.contains "--xosegment")
      j.finish.relocatable ms⟩

def layoutFor (words : List String) (j : Command.Job) (o : SystemLink.Options) (d : Checks) :
    Layout :=
  {DriverRouteFresh.layout j o d with
    branchOption := if words.contains "--branch-to-branch" then some true else none
    optimizeBB := words.contains "--optimize-bb-jumps"
    executeOnlyReport := j.options.flavor == some .lld &&
      words.any (·.startsWith "execute-only-report=")}

theorem agrees (h : Domain fs (argv true ps)) (o : SystemLink.Options) (d : Checks)
    (ms : List Nat) :
    risksFor (argv true ps) (command ps) d ms = risk (command ps) d ms ∧
    layoutFor (argv true ps) (command ps) o d = DriverRouteFresh.layout (command ps) o d := by
  obtain ⟨_,lib,xo,br,opt⟩ := switches h
  unfold risksFor layoutFor
  rw [lib,xo,br,opt]
  exact ⟨rfl,rfl⟩

theorem safe (h : Raw fs ps) {d : Checks}
    (ex : Order ps d.extracted) (vis : Order ps d.visits) :
    risksFor (argv true ps) (command ps) d (targets fs ps) = clear := by
  have ms : ∀ m ∈ targets fs ps, m = 62 := by
    intro m mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact (h.file hp).2.2.2
  obtain ⟨_,lib,xo,_⟩ := switches h.domain
  rw [risksFor,lib,xo,native ms,ranksOf h.domain ex,ranksOf h.domain vis]
  rfl

/-- A scan may repeat, regroup, or omit raw rows. No supplied scan flags. -/
theorem scans (h : Raw fs ps) {groups : List (List Nat)}
    (fromRows : groups.flatten ⊆ (rows fs ps).flatten) :
    ∀ b ∈ groups.map mayRelax, b = false := by
  intro b mem
  obtain ⟨group,hg,rfl⟩ := List.mem_map.mp mem
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨c,hc,yes⟩ := List.any_eq_true.mp hit
  obtain ⟨row,hr,atRow⟩ := List.mem_flatten.mp (fromRows (List.mem_flatten.mpr ⟨group,hg,hc⟩))
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have code := pc32 (h.file hp).2.1 c atRow
  subst c
  contradiction

/-- Instantiate the two option fields in the literal layout from the
actual argv. GNU mode disables the LLD-only report regardless of words. -/
theorem ordinaryOf (h : Raw fs ps) {o : SystemLink.Options}
    (machine : o.machine = .x86) (script : o.script = none)
    (d : Checks) {groups : List (List Nat)}
    (fromRows : groups.flatten ⊆ (rows fs ps).flatten) :
    Ordinary (command ps)
      (layoutFor (argv true ps) (command ps) o {d with scans := groups.map mayRelax}) := by
  obtain ⟨_,_,_,br,opt⟩ := switches h.domain
  have pendingNone : pending o d.script d.sections = none := by simp [pending,machine,script]
  refine ⟨rfl,rfl,rfl,?_,?_,.inl rfl,?_,rfl,scans h fromRows,pendingNone,rfl⟩
  · intro bad
    contradiction
  · simp only [layoutFor,br,Bool.false_eq_true,ite_false]
  · exact opt

/-- All direct occurrences visited in order, no archive extractions.
The two potential pending messages are arbitrary. -/
def checks (fs : Files) (ps : List String) (script sections : Option String) : Checks :=
  ⟨[],List.range ps.length,script,sections,(rows fs ps).map mayRelax⟩

theorem bound (h : Raw fs ps) (cold : Cold fs s) (script sections : Option String) :
    let j := command ps
    let d := checks fs ps script sections
    HandsFor inv fs (argv true ps) j ∧ Guards fs s j ∧
    (∀ pool : Pool, branch fs s j pool = .proceed false) ∧
    risk j d (targets fs ps) = clear ∧
    ∃ src o, (j.read : Snapshot _).run fs = .ok (src,none) ∧
      (System.target src : Snapshot _).run fs = .ok .x86 ∧
      (System.settings (System.yielding j) .x86 none : Snapshot _).run fs = .ok o ∧
      o.static = true ∧ o.machine = .x86 ∧ o.script = none ∧
      Ordinary j (DriverRouteFresh.layout j o d) ∧ next (DriverRouteFresh.layout j o d) = .settled := by
  obtain ⟨hand,src,o,read,_,machine,setting,x86,no,static⟩ := reference h.domain
  have cover : SystemLink.Meaning.Covers o = true := by simp [SystemLink.Meaning.Covers,x86,no]
  have ordinary := ordinaryOf h x86 no (checks fs ps script sections)
    (groups := rows fs ps) (fun _ m => m)
  obtain ⟨risks,layouts⟩ := agrees h.domain o (checks fs ps script sections) (targets fs ps)
  change Ordinary (command ps) (layoutFor (argv true ps) (command ps) o
    (checks fs ps script sections)) at ordinary
  rw [layouts] at ordinary
  refine ⟨hand,early h cold.missing,(exits h cold).1,risks.symm.trans (safe h ?_ ?_),
    src,o,read,machine,setting,static,x86,no,ordinary,?_⟩
  · exact ⟨List.nodup_nil,List.nil_subset _⟩
  · exact ⟨List.nodup_range,fun _ m => m⟩
  · exact settled (inv := inv) (files := fs) (args := argv true ps)
      ⟨hand,o,cover,rfl⟩ ordinary

#print axioms agrees
#print axioms safe
#print axioms scans
#print axioms ordinaryOf
#print axioms bound
end LinkReference.Equivalence.DriverGuardBound
