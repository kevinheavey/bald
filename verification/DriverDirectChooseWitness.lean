import DriverDirectChooseRows
import DriverOpenPair
import DriverNoGrowPair
import DriverPositiveExampleImage

/-! Run the reduction from both forms of the raw command, contrast a
live PC32 reference with a second occurrence of its provider. -/
namespace LinkReference.Equivalence.DriverDirectChoose
open SystemLink SystemLink.Stages
open DriverPositiveExample DriverGnuDomain DriverStripParity
open DriverRouteEvidence.Witness (o1)
open DriverOpenPair (Raw)
open SystemExample (b)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {d : CoreLink.Files}

theorem settings : options = o1 := by kernel_rfl

private theorem edited {path : String} {bytes : ByteArray} (read : d.read path = some bytes) :
    readAt d path =
      Finish.edit DriverRouteEvidence.Witness.j1.finish o1 path false bytes := by
  unfold readAt DriverDomainOpen.edit
  rw [read,settings]
  rfl

private theorem first (h : Raw d) : readAt d "a.o" = .ok PC.a :=
  (edited h.readA).trans PC.edit_a

private theorem second (h : Raw d) : readAt d "b.o" = .ok b :=
  (edited h.readB).trans PC.edit_b

theorem pairRun (h : Raw d) (strip : Bool) :
    let ps := ["a.o","b.o"]
    (∃ s, (job strip ps >>= System.opened).run d = .ok (s,o1,PC.inputs)) ∧
    direct options [PC.a,b] [] = .ok {PC.program with named := .ofList []} ∧
    (job strip ps >>= System.program).run d = .ok PC.program ∧
    Chosen.Settled o1 PC.inputs (System.named PC.inputs PC.fate.link) PC.program := by
  have dom : Domain d (argv true ["a.o","b.o"]) := h.domain
  obtain ⟨fs,read,opened,run⟩ := batch (toggle dom strip) (by
    intro path hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_,_,h.readA,PC.read_a⟩
    · exact ⟨_,_,h.readB,SystemExample.read_b⟩)
  simp only [List.mapM_cons,first h,second h] at read
  cases (show [PC.a,b] = fs from Except.ok.inj read)
  rw [settings] at opened
  have result : direct options [PC.a,b] [] = .ok {PC.program with named := .ofList []} := by
    rw [← choose plain,settings]
    change Chosen.choose o1 PC.inputs [] = _
    unfold Chosen.choose
    rw [PC.settles]
    change (trim PC.inputs PC.fate PC.index).bind _ = _
    rw [PC.trims]
    rfl
  rw [result] at run
  exact ⟨opened,result,run,DriverNoGrowPair.choice,PC.within,PC.plan,PC.plans⟩

def diagnostic := "b.o: multiple definition of `f', first defined in b.o"

-- The merge inspects the decoded object, leaving its backing bytes untouched.
attribute [local cbv_opaque] LinkShared.Run.two

private theorem collision : objects (request options) [b,b] = .error diagnostic := by
  rw [settings]
  cbv

/-- They are not the same number, so the linker does not let them pass. -/
private theorem harm : (request options).harmless ([b,b].map Input.object) = false := by
  unfold SystemLink.Request.harmless
  rw [search (q := {request options with multiple := true}) plain.machine plain.script,settings]
  cbv

/-- Both occurrences decode. The very same disk gives an error at the
second merge, before the scan or any section choice. -/
theorem repeated (h : Raw d) (strip : Bool) :
    let ps := ["b.o","b.o"]
    (∃ s, (job strip ps >>= System.opened).run d = .ok (s,options,[.object b,.object b])) ∧
    (job strip ps >>= System.program).run d = .error diagnostic ∧
    ∀ ns p, ¬ Chosen.Settled options [.object b,.object b] ns p := by
  have dom : Domain d (argv strip ["b.o","b.o"]) := by
    refine ⟨strip,_,rfl,by decide,by decide,?_⟩
    intro p hp
    simp at hp
    subst p
    exact ⟨by decide +kernel,by decide +kernel,h.knownB,_,h.readB,callee⟩
  obtain ⟨fs,read,opened,run⟩ := batch dom (by
    intro path hp
    simp at hp
    subst path
    exact ⟨_,_,h.readB,SystemExample.read_b⟩)
  simp only [List.mapM_cons,second h] at read
  cases (show [b,b] = fs from Except.ok.inj read)
  have failed (ns : List Nat) : direct options [b,b] ns = .error diagnostic := by
    simp only [direct,names,tolerant,collision,harm,Bool.and_false,Bool.false_eq_true,ite_false]
    rfl
  rw [failed] at run
  refine ⟨opened,run,fun ns p ok => ?_⟩
  have impossible := ok.1
  change Chosen.choose options ([b,b].map Input.object) ns = .ok p at impossible
  rw [choose plain,failed] at impossible
  cases impossible

#print axioms pairRun
#print axioms repeated
end LinkReference.Equivalence.DriverDirectChoose
