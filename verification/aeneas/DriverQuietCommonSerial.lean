import DriverQuietCommonJob
import DriverPcSerial

/-! Supply the exact field read at the PcSerial interface. No claim
about the scan or layout phases between these two cuts. In particular
the serial classifier retains its own two-mask and link contracts. -/
noncomputable section
namespace LinkReference.Equivalence.DriverQuietCommon
open Aeneas Aeneas.Std
open bald_undefined_diagnose DriverProductionRefusal DriverDiagnoseJoin DriverCommonBridge
open DriverPcCombine DriverPcSerial
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {δ : Type} [bald_undefined_diagnose.Foreign δ]

/-- Keep the full result of dispatch observable, and feed only its
COMMON field to bin. The force switch is shared by the two calls. -/
def atBin (F : Type) (q : Path δ) (j : Job δ) (c : Columns)
    (force : Bool) (cut : DriverPcCombinedHandoff.Cut) :=
  (start F q j c force).bind fun (_,_,fs,r,d) =>
    (to607 cut force r.has_common []).map fun v => (fs,r,d,v)

theorem supplied {q : Path δ} {j : Job δ} {r : BoundResolution δ}
    (h : Outcome q j r) (gnu : j.args.ld_lld = false) (gc : j.args.gc_sections = false)
    (F : Type) (c : Columns) (force : Bool) (seed : BaldStage.Addresses) (threads : Nat)
    (links : Nat → Nat → Bool) :
    ∃! v : Returned, Produced seed threads 2 links force v ∧
      atBin F q (actual j r) c force ⟨v.1.outsecs,v.1.placements,pcMerge⟩ =
        some ([],store r c,j.args.discarded,v) ∧
      (store r c).file_globals = j.res.file_globals ∧
      (store r c).has_common = false := by
  obtain ⟨_,agree,clear,kept,_,_,transfer⟩ := diagnosed h gnu gc F c force
  obtain ⟨v,p,unique⟩ := produce seed threads links force
  refine ⟨v,⟨p,?_,kept,clear⟩,fun w hw => unique w hw.1⟩
  rw [atBin,transfer,Option.bind_some]
  dsimp only
  rw [agree,p.exit]
  rfl

/-- The wrong bit cannot explain even a different successful marked
return on the same dispatch. -/
theorem wrong {seed threads links force v}
    (p : Produced seed threads 2 links force v) (r : BoundResolution δ) :
    to607 ⟨v.1.outsecs,v.1.placements,pcMerge⟩ force
      ({r with has_common := true} : BoundResolution δ).has_common [] = none := by
  change to607 ⟨v.1.outsecs,v.1.placements,pcMerge⟩ force true [] = none
  cases run : to607 ⟨v.1.outsecs,v.1.placements,pcMerge⟩ force true [] with
  | none => rfl
  | some w =>
    have bit := (onReturn seed p.dispatch.returned run).2.1
    exact False.elim (Bool.false_ne_true (bit.trans pc_inputs.2).symm)

#print axioms supplied
#print axioms wrong
end LinkReference.Equivalence.DriverQuietCommon
