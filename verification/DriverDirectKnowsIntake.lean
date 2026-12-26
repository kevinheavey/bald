import DriverRegularKeep
import DriverDirectChooseRows

/-! The objects parsed by the regular route are exactly those edited by
the direct GNU reference job. Recover reference selection on that list
from the request, without requiring a successful relocation scan. -/
namespace LinkReference.Equivalence.DriverDirectKnows
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverGnuDomain DriverStripParity DriverDirectChoose DriverRegularKeep
open CoreLink (Files bind_ok)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {disk : Files} {paths : List String} {strip : Bool} {x : Run} {p : Selection}

private theorem visible {b : ByteArray} {f : ObjectFile}
    (ok : ObjectFile.decode b = .ok f) : f.withheld = false := by
  unfold ObjectFile.decode at ok
  split at ok
  case h_2 => cases ok
  dsimp only at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    rfl
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    rfl

/-- In this invocation the editor preserves every decoded object. The
only field written unconditionally is already false after decoding. -/
theorem edit {f : ObjectFile} (h : Read disk f) : readAt disk f.path = .ok f := by
  obtain ⟨_,read,_,ok⟩ := h
  have clear : f.withheld = false := by
    have result := label_ok ok
    cases dec : ObjectFile.decode f.bytes with
    | error => rw [dec] at result; cases result
    | ok raw =>
      rw [dec] at result
      have yes := visible dec
      exact (congrArg ObjectFile.withheld (Except.ok.inj result)).symm.trans yes
  unfold readAt DriverDomainOpen.edit
  rw [read]
  let finish := (state false []).job.finish
  change ((fun u : ObjectFile => {u with withheld := false}) <$>
    SystemLink.Finish.slim finish <$> SystemLink.Finish.bound finish <$>
    Resolved.plain options <$> ObjectFile.read f.path f.bytes) = _
  rw [ok]
  change Except.ok {f with withheld := false} = _
  rw [← clear]

private theorem edits {us : List ObjectFile} (all : ∀ u ∈ us, Read disk u) :
    (us.map ObjectFile.path).mapM (readAt disk) = .ok us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.map_cons,List.mapM_cons,edit (all _ List.mem_cons_self),
      ih (fun v h => all v (List.mem_cons_of_mem _ h))]
    rfl

/-- The reference records the named indices after trimming. -/
private theorem named {us : List ObjectFile}
    (ok : (direct options us []).map (labelInputs (us.map Input.object)) = .ok p) :
    ∃ ns, Chosen.choose options (us.map Input.object) ns = .ok p := by
  rw [← choose plain] at ok
  refine ⟨System.named (us.map Input.object) p.link,?_⟩
  unfold Chosen.choose at ok ⊢
  cases eq : settleNames options (us.map Input.object) with
  | error => rw [eq] at ok; cases ok
  | ok v =>
    obtain ⟨f,i⟩ := v
    rw [eq] at ok
    simp only [Bind.bind,Except.bind] at ok ⊢
    cases t : trim (us.map Input.object) f i <;> rw [t] at ok <;> cases ok
    rfl

/-- Both the strip and unstripped jobs use the model's returned input
order. No restriction on repeated operands or binding success beyond
the successful select call is needed here. -/
theorem choice (domain : Domain disk (argv strip paths))
    (ask : AsksSystemFor inv disk (argv strip paths) p)
    (run : (driven (calls options strip)).select disk (argv strip paths) = some x) :
    ∃ ns, Chosen.choose options (x.files.map Input.object) ns = .ok p := by
  obtain ⟨names,all⟩ := reads domain (LinkRoutes.known run).2.1
  have same := edits all
  rw [names] at same
  obtain ⟨us,read,_,result⟩ := batch domain (by
    rw [← names]
    intro path mem
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    exact ⟨_,_,(all u hu).2.1,(all u hu).2.2.2⟩)
  cases Except.ok.inj (read.symm.trans same)
  obtain ⟨hands,_,program,_⟩ := ask
  cases hands with
  | intro _ _ interpreted _ _ _ _ =>
    rw [parsed domain] at interpreted
    cases Except.ok.inj interpreted
    apply named
    rw [← result,exactJob domain]
    exact program

#print axioms edit
#print axioms choice
end LinkReference.Equivalence.DriverDirectKnows
