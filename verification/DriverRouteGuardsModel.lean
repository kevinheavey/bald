import DriverRouteGuards
import DriverRouteReadyControls
import DriverSlotPair
import DriverFramesPairExample

/-! A single-command model. Keep the ELF-magic parser, trivial binding and
marking of RouteReady.Controls. The layout observations and writer use the
reference image, independently of any driver return. This tests composition
and does not establish that Rust produces these observations or stores. -/
namespace LinkReference.Equivalence.DriverRouteGuards
open LinkRoutes LinkSchedule DriverRouteEvidence
open DriverFreshExits (argv)
open DriverPositiveExample.PC (files program first image)
open DriverRouteEvidence.Witness (j1)
open DriverRouteReady.Controls (types)
open DriverWitness (passes mix every write_every)
open DriverLastHint (Report retry)
open SystemLink.Stages (Setting described)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def settings (o : SystemLink.Options) : Setting where
  shared := o.kind == .shared
  moves := o.kind.pic
  page := o.pageSize
  relro := o.relro
  now := o.now
  stack := some o.execStack

theorem configured :
    LinkEvaluate.go (System.settings (System.yielding j1) .x86 none) files = .ok program.options ∧
    program.options.static = true ∧ program.options.machine = .x86 := by
  rw [DriverPositiveExample.PC.setting]
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

def recount := (described (program.grown []) (fun _ => true)).toOption.map List.length

theorem counted : recount = some 0 := by
  rw [recount,DriverFramesPair.Example.noRecords (extra := []) (by kernel_rfl)]
  rfl

/-- The assignment token records the end of loaded bytes. Use every
output section for the reach bound. Enable relaxation and allow wide
symbols so the GOT shortcut actually depends on the scan. -/
def report (rows : Option Nat) (endOffset : Nat) : Report where
  image := ⟨image.layout.sections.map (fun s => ⟨s.addr,s.offset,s.size⟩),[],
    endOffset,image.layout.thread⟩
  dynamicInfo := !program.options.static
  generatedPltUnwind := !image.plan.calls.isEmpty || !image.plan.resolutions.isEmpty
  rows := rows
  reserved := 0
  relax := true
  noRelaxableAddresses := noRelaxable DriverExitPair.checks.scans
  wideSymbols := true

theorem fits (addr : Nat) :
    DriverLastHint.Ordinary (settings program.options) (report recount addr) := by
  refine ⟨rfl,rfl,?_,rfl,?_,?_,?_⟩
  · simp only [report,configured.2.1,Bool.not_true]
  · have low : DriverLastHint.small (report recount 0) = true := by kernel_rfl
    change DriverLastHint.small (report recount addr) = true at low
    simpa only [DriverLastHint.small,Array.all_eq_true_iff_forall_mem,decide_eq_true_eq] using low
  · intro _ bad
    change noRelaxable DriverExitPair.checks.scans = false at bad
    rw [noRelaxable_of_scans DriverExitPair.got] at bad
    contradiction
  · intro n h
    change recount = some n at h
    exact Option.some.inj (h.symm.trans counted)

/-- Only the first hint is relevant. Preserve the possibility of a
changed count and a slow-path hint. The writer receives bytes as a
parameter so the replay proof works independently of their content. -/
def fixture (hint : Option Nat) (b : ByteArray) : Calls types.types :=
  { DriverRouteReady.Controls.model 0 with
    openInputs := fun _ (xs : List String) => if xs = argv then some (settings program.options,()) else none
    first := (0 : Nat)
    assign := fun _ _ _ _ _ => some image.layout.fileEnd
    next := fun _ _ _ _ _ => hint
    extent := fun _ _ _ _ _ => some b.size
    contents := fun _ _ _ _ _ => some ⟨every b,[]⟩ }

/-- On this one command the hint depends only on its fixed settings,
section addresses and recount. The end offset is not read by retry. -/
def hint (rows : Option Nat) :=
  retry (settings program.options) (report rows image.layout.fileEnd) id (some (1 : Nat))

def calls (b : ByteArray) := fixture (hint recount) b

def input : LinkRoutes.Program types.types :=
  ⟨settings program.options,[first,LinkShared.second],(),fun _ _ => true⟩

variable (b : ByteArray)

theorem selected : Stage.inputs (calls b) files argv = some input := rfl

def policy (p : LinkRoutes.Program types.types) (hp : Stage.inputs (calls b) files argv = some p) :
    DriverLastHint.Policy (calls b) p := by
  cases Option.some.inj (hp.symm.trans (selected b))
  exact ⟨settings program.options,report recount,fun _ => id,fun _ => some (1 : Nat),fun _ => rfl⟩

theorem ordinary (p hp a) (_ : Stage.addresses (calls b) p (calls b).first = some a) :
    DriverLastHint.Ordinary (policy b p hp).setting ((policy b p hp).report a) := by
  cases Option.some.inj (hp.symm.trans (selected b))
  exact fits a

theorem faithful : Faithful (calls b) files argv where
  overlap := by intro x xs raw us d s e z _ _ _ _ _ _ h; cases h
  apart := by
    intro p o a one two three four five _ _ _ h1 h2 h3 h4 h5
    cases h1; cases h2; cases h3; cases h4; cases h5
    simp [LinkRoutes.Apart]

def play (c : Calls types.types) := replay c mix files argv passes (start c)

theorem played :
    ∃ s, play (calls b) = some s ∧ s.objects = some [first,LinkShared.second] ∧
      s.out = some b := by
  have whole : mix b.size [every b ++ [],[],[],[],[]] = b := by
    simp only [mix,List.append_nil,List.flatten_cons,List.flatten_nil]
    exact write_every b
  have last : hint recount = none := (fits image.layout.fileEnd).stop _ _
  rw [calls,last]
  let c := fixture none b
  refine ⟨(play c).getD (start c),rfl,rfl,?_⟩
  exact congrArg some whole

/-- A recount of one instead of zero forces a new hint. The same
successful trace now fails the settled call's guard. -/
theorem changed : play (fixture (hint (some 1)) b) = none := by
  have more : hint (some 1) = some 1 := by kernel_rfl
  rw [more]
  rfl

#print axioms fits
#print axioms played
#print axioms changed
end
end LinkReference.Equivalence.DriverRouteGuards
