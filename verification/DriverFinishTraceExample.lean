import DriverFinishTrace
import DriverStaticOpenFinishExample

/-! Reuse the PC32 stores, layout and conditions. The fixture recognizes
two build-ID choices and deliberately keeps the same image for both. -/
namespace DriverFinishTrace.Example
open LinkReference LinkReference.Equivalence SystemLink.Stages
open DriverPositiveExample.PC
open DriverRouteEvidence.Witness (args stateOf j1 job_ o1)
open DriverStaticOpenFinish DriverStaticOpenFinish.Example
open DriverWitness (between programOf)
open LinkEvaluate (go_is)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def fixed : JoinWitness.Run :=
  { run with p := { program with options := { program.options with buildId := some 1 } } }

def load (fs : CoreLink.Files) (argv : List String) : Option JoinWitness.Run := do
  let s ← (((Invocation.driver "ld.bfd").interpret argv : CoreLink.Snapshot _).run fs).toOption
  match s.job.finish.buildId with
  | none => some run
  | some (.bytes b) => if b = ⟨#[1]⟩ then some fixed else none
  | _ => none

def options (r : JoinWitness.Run) : Settings := { buildId := r.p.options.buildId }
def bytes (_ : JoinWitness.Run) (_ : Nat) : ByteArray := ⟨#[1]⟩
def base : LinkRoutes.Calls between.types :=
  { calls with openInputs := fun fs argv => (load fs argv).map (·,()) }

def actual := DriverIdentifyCall.install base (DriverNoIdAtFinish.payload options bytes)

theorem parsed :
    ((Invocation.driver "ld.bfd").interpret args : CoreLink.Snapshot _).run files = .ok stateOf := by
  kernel_rfl

theorem loaded : load files args = some run := by
  unfold load
  rw [parsed]
  kernel_rfl

private theorem parser : Settings.ClaimFor meaning.invocation
    (fun fs argv => (load fs argv).map options) meaning.on where
  sound := by
    rintro _ _ o f s ⟨rfl,rfl⟩ ⟨j,_,_,_,hands,opened,informed,rfl,_⟩ ran
    obtain ⟨_,_,one,_,_,_,_⟩ := hands
    cases Except.ok.inj (one.symm.trans parsed)
    rw [job_] at opened informed ⊢
    cases opened.symm.trans ((go_is _ _).symm.trans opens)
    cases informed.symm.trans informs
    rw [loaded] at ran
    cases ran
    exact ⟨by kernel_rfl,List.all_eq_true.mp
      (show ((options run).conditions o1 j1.finish).all Prod.snd = true by kernel_rfl)⟩
  complete := by
    rintro _ _ _ _ ⟨rfl,rfl⟩
    rw [loaded]; rfl

/-- Changing the input reader and identify does not change the scan,
placement or any store. Transfer just the pre-finish evidence. -/
private theorem earlier {fs argv p extra kept x t l}
    (r : Ready (driven actual) meaning fs argv p extra kept x t l) :
    Ready (driven (disabled calls)) meaning fs argv p extra kept x t l :=
  ⟨r.chose,r.scanned,r.enough,r.placed⟩

private theorem fields : StaticWrite actual meaning where
  extent _ _ _ _ _ _ _ _ _ r := staticWrite.extent _ _ _ _ _ _ _ _ _ (earlier r)
  headers _ _ _ _ _ _ _ _ _ _ _ r := staticWrite.headers _ _ _ _ _ _ _ _ _ _ _ (earlier r)

private theorem stages : OutputOwes actual meaning := by
  intro stage sel slots _ _ _ _ _ _ _ _ _ _ r
  exact owes stage sel slots _ _ _ _ _ _ _ _ _ _ (earlier r)

private theorem selects {argv r} (h : load files argv = some r) :
    (driven actual).select files argv = some (programOf r) := by
  unfold driven LinkRoutes.Stage.inputs
  dsimp only [actual,DriverIdentifyCall.install,base]
  rw [h]
  rfl

theorem replay :
    actual.identify run file = some file ∧
    (driven actual).finish (programOf run) ((),()) file = some file ∧
    LinkRoutes.Stage.link actual files args = some file ∧ Shows program file ∧ ¬ Excused program := by
  have r : Ready (driven actual) meaning files args program [] (fun _ => true)
      (programOf run) run ((),()) := ⟨ready.chose,ready.scanned,ready.enough,ready.placed⟩
  obtain ⟨_,identified,finished,result,right⟩ := DriverFinishTrace.link base options bytes
    fields stages parser parsed (by kernel_rfl) ⟨rfl,rfl⟩ (by rw [loaded]; rfl)
    (selects loaded) r (written run ((),()))
  exact ⟨identified,finished,result,right,bfd.2.2⟩

/-- One extra argument reaches the same write. The missing descriptor
must now fail the final call and hence the entire link. -/
theorem missing :
    let argv := "--build-id=0x01" :: args
    (driven actual).select files argv = some (programOf fixed) ∧
    (driven actual).write (programOf fixed) fixed ((),()) = some file ∧
    actual.identify fixed file = none ∧ LinkRoutes.Stage.link actual files argv = none := by
  intro argv
  have chosen := selects (show load files ("--build-id=0x01" :: args) = some fixed by kernel_rfl)
  have made : (driven actual).write (programOf fixed) fixed ((),()) = some file :=
    DriverWitness.writes (programOf fixed) fixed ((),())
  have fail : actual.identify fixed file = none := requested
  exact ⟨chosen,made,fail,(lastCall chosen rfl rfl made).trans fail⟩

#print axioms replay
#print axioms missing
end
end DriverFinishTrace.Example
