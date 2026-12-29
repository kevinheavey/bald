import DriverScopeDiskClaim
import DriverScopeJoinWriter
import DriverScopeJoinMeaning

/-! A single observed caller for the stripped GNU scope. The three
representatives are used only in proofs. Dispatch never classifies a disk.
Even native error payloads may depend on unrelated files. -/
namespace LinkReference.Equivalence.DriverScopeJoin
open CoreLink (Files)
open LinkRoutes (Types Calls)
open DriverProductionObserve (Native Output ReachedOutput Observed serial paths)
open DriverProductionRoot (Front calls between)
open DriverFreshExits (argv)
open DriverScopeDisk (Reads Scope original)
open DriverUnifiedScope (InputKind snapshot)
open DriverGnuDomain (inv)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {ε G P R D L : Type} {r : Native T ε G P R D L}
  {u : Caller r} {f : Front T} {t : Calls T} {fs disk : Files} {k : InputKind}

namespace Execution

theorem reread (e : Execution u f t fs) (a : Reads fs k) (b : Reads disk k) :
    DriverProductionRoot.expand f disk (r.settings e.g) paths = some e.batch := by
  obtain ⟨len,rows⟩ := DriverProductionRoot.expand_iff.mp e.opened
  apply DriverProductionRoot.expand_iff.mpr
  refine ⟨len,?_⟩
  intro i hi
  obtain ⟨bytes,obj,read,parsed,row⟩ := rows i hi
  refine ⟨bytes,obj,?_,parsed,row⟩
  have eq : disk.read paths[i] = fs.read paths[i] := by
    match i with
    | 0 => exact b.readA.trans a.readA.symm
    | 1 => exact b.readB.trans a.readB.symm
    | i+2 => simp [paths] at hi; omega
  exact eq.trans read

/-- The common command and two byte arrays determine all table calls after
opening. No injectivity of native settings, groups or populations. -/
theorem transport (e : Execution u f t fs)
    (a : Reads fs k) (b : Reads disk k) (same : f.command fs argv = f.command disk argv) :
    check f t fs = check f t disk ∧
    LinkRoutes.Stage.link (calls f t) fs argv = LinkRoutes.Stage.link (calls f t) disk argv := by
  have again := e.reread a b
  have start : (calls f t).openInputs fs argv = (calls f t).openInputs disk argv := by
    rw [DriverProductionRoot.opened f t e.cmd,
      DriverProductionRoot.opened f t (same.symm.trans e.cmd),again,e.opened]
  have eq : LinkRoutes.Stage.inputs (calls f t) fs argv =
      LinkRoutes.Stage.inputs (calls f t) disk argv := by
    unfold LinkRoutes.Stage.inputs
    rw [start]
    rfl
  exact ⟨by rw [check,check,eq],by unfold LinkRoutes.Stage.link; rw [eq]⟩

variable (e : Execution u f t fs)

/-- Local evidence at the two sites of DriverRefusalDiskCases. The
successful branch uses the pack and store returns of Delivered and the
writer at that exact post-diagnostic state. -/
def Exit (r : Native T ε G P R D L) (f : Front T) (t : Calls T) (g : G) (pop : P)
    (p : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop)) : InputKind → Prop
  | .caller => ∃ a d, r.bind pop = .ok a ∧ r.diagnose pop a = .ok d ∧
      ∃ o : Output r p a d, Nonempty (Image o.jobs.image)
  | .repeated => t.bind (r.settings g) (r.objects pop) p.dropped p.winners = none
  | .renamed => ∃ b, t.bind (r.settings g) (r.objects pop) p.dropped p.winners = some b ∧
      t.undefined (r.settings g) (r.objects pop) b (t.kept p.dropped) = none

abbrev Local := Exit r f t e.g e.pop e.prep

theorem table :
    check f t fs = (t.bind (r.settings e.g) (r.objects e.pop) e.prep.dropped e.prep.winners).map
      fun b => t.undefined (r.settings e.g) (r.objects e.pop) b (t.kept e.prep.dropped) := by
  rw [check,e.inputs]
  have bind : t.bind (r.settings e.g) (r.objects e.pop) e.prep.dropped e.prep.winners =
      (r.bind e.pop).toOption.map r.binding := e.gates.bind
  rw [bind]
  cases r.bind e.pop <;> rfl

def ResultAt : InputKind → Prop
  | .caller => ∃ bytes, u.run fs argv = .ok bytes ∧ Nonempty (Image bytes)
  | .repeated => ∃ err, r.bind e.pop = .error err ∧ u.run fs argv = .error err
  | .renamed => ∃ a err, r.bind e.pop = .ok a ∧ r.diagnose e.pop a = .error err ∧
      u.run fs argv = .error err

theorem carry (base : Execution u f t disk) (a : Reads fs k) (b : Reads disk k)
    (same : f.command fs argv = f.command disk argv) (facts : base.Local k)
    (write : k = .caller → ReachedOutput r e.pop e.prep) :
    e.ResultAt k ∧ Observed (calls f t) fs argv {r with run := u.run, expanded := u.expanded fs} e.pop := by
  obtain ⟨gate,link⟩ := e.transport a b same
  cases k with
  | caller =>
    obtain ⟨x,y,bound,ok,o,meaning⟩ := facts
    have good : check f t fs = some (some ()) := by
      rw [gate,base.check_eq,bound]
      change some ((r.diagnose base.pop x).toOption.map fun _ => ()) = _
      rw [ok]; rfl
    obtain ⟨v,w,bind,diag⟩ := e.passed good
    obtain ⟨out⟩ := write rfl v bind w diag
    obtain ⟨run,actual⟩ := e.image bind diag out
    have eq := Option.some.inj (actual.symm.trans (link.trans (base.image bound ok o).2))
    exact ⟨⟨_,run,eq.symm ▸ meaning⟩,e.observed (write rfl)⟩
  | repeated =>
    have bad : check f t fs = none := by
      rw [gate,base.table,show t.bind _ _ _ _ = none from facts]; rfl
    obtain ⟨err,failed,run⟩ := e.clash bad
    exact ⟨⟨err,failed,run⟩,e.observed fun _ ok => by rw [failed] at ok; cases ok⟩
  | renamed =>
    obtain ⟨x,bound,no⟩ := facts
    have bad : check f t fs = some none := by
      rw [gate,base.table,bound,Option.map_some,no]
    obtain ⟨v,err,bind,failed,run⟩ := e.missing bad
    refine ⟨⟨v,err,bind,failed,run⟩,e.observed ?_⟩
    intro x ok d diag
    cases Except.ok.inj (bind.symm.trans ok)
    rw [failed] at diag
    cases diag

end Execution

def Within (k : InputKind) : Prop :=
  k = .renamed → System.beyond DriverGnuDomain.MissingPair.inputs DriverGnuDomain.MissingPair.program = none

/-- Fix r, the caller, front and tail outside every quantifier over
disks. No command, writer or gate proof is requested outside MeantFor. -/
theorem joined
    (sample : ∀ k, Within k → ∃ e : Execution u f t (snapshot k), e.Local k)
    (runs : ∀ fs k, Reads fs k → Within k →
      f.command fs argv = f.command (snapshot k) argv ∧
      ∃ e : Execution u f t fs, k = .caller → ReachedOutput r e.pop e.prep) :
    SystemEquivalentIfFor inv Scope u.link ∧
    DrivesFor (i := between T) (calls f t) inv serial Scope u.link := by
  have all (fs k) (read : Reads fs k) (within : Within k) :
      ∃ e : Execution u f t fs, e.ResultAt k ∧
        Observed (calls f t) fs argv {r with run := u.run, expanded := u.expanded fs} e.pop := by
    obtain ⟨base,facts⟩ := sample k within
    obtain ⟨same,e,write⟩ := runs fs k read within
    exact ⟨e,e.carry base read (original k) same facts write⟩
  constructor
  · apply (DriverScopeDisk.obligations_iff _).mpr
    intro disk kind read
    cases kind with
    | caller =>
      obtain ⟨_,⟨bytes,run,⟨proof⟩⟩,_⟩ := all disk _ read (by intro h; cases h)
      exact ⟨bytes,congrArg Except.toOption run,proof.shows⟩
    | repeated =>
      obtain ⟨_,⟨_,_,run⟩,_⟩ := all disk _ read (by intro h; cases h)
      exact congrArg Except.toOption run
    | renamed =>
      intro within
      obtain ⟨_,⟨_,_,_,_,run⟩,_⟩ := all disk _ read (fun _ => within)
      exact congrArg Except.toOption run
  · intro disk args here meant
    have eq : args = argv := here.1
    subst args
    obtain ⟨kind,read⟩ := here.2
    have within := (DriverScopeDisk.meant_iff here).mp meant
    rw [read.kind] at within
    obtain ⟨_,_,ok,events,s,ret,does,clean,out,_⟩ := all disk kind read within
    exact ⟨ok,events,s,ret,does,fun _ => clean,out⟩

/-- If the native expander also depends only on these operands, the
population itself can be reused. Entry is the disk-dependent caller
reduction of DriverRefusalDisk.entry, applied after expansion and load.
This variant needs no per-disk forks, Gates or writer evidence. -/
theorem ofExpansion
    (sample : ∀ k, Within k → ∃ e : Execution u f t (snapshot k), e.Local k)
    (stable : ∀ fs k, Reads fs k → Within k →
      f.command fs argv = f.command (snapshot k) argv ∧
      r.expand fs argv = r.expand (snapshot k) argv)
    (enter : ∀ fs k, Reads fs k → Within k → ∀ g pop, r.expand fs argv = .ok g → r.load g = .ok pop →
      DriverProductionObserve.Entry {r with run := u.run, expanded := u.expanded fs} fs argv g pop) :
    SystemEquivalentIfFor inv Scope u.link ∧
    DrivesFor (i := between T) (calls f t) inv serial Scope u.link := by
  apply joined sample
  intro fs k read within
  obtain ⟨e,facts⟩ := sample k within
  obtain ⟨cmd,opened⟩ := stable fs k read within
  have entry := enter fs k read within e.g e.pop (opened.trans e.entry.opened) e.entry.loaded
  refine ⟨cmd,⟨e.g,e.pop,entry,cmd.trans e.cmd,e.batch,e.reread (original k) read,
    e.files,e.prep,e.gates⟩,?_⟩
  intro kind
  subst k
  obtain ⟨a,d,bound,ok,out,_⟩ := facts
  change ReachedOutput r e.pop e.prep
  intro x bind y diag
  cases Except.ok.inj (bound.symm.trans bind)
  cases Except.ok.inj (ok.symm.trans diag)
  exact ⟨out⟩

#print axioms ofExpansion
#print axioms Execution.carry
#print axioms joined
end LinkReference.Equivalence.DriverScopeJoin
