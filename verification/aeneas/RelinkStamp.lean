import InputName
import Straight
import ParseRun

/-! The stamp of a file is never the zero that a cache records for times that have not settled, so
such an input is always read again (`Trust.settled` in `RelinkAllowed`). -/
open Aeneas Aeneas.Std Result ParseRun bald_input_name
namespace RelinkStamp

theorem stamp_settled {inode changed stamp} (run : fold_stamp inode changed = ok stamp) : stamp.val ≠ 0 := by
  unfold fold_stamp at run
  repeat (obtain ⟨_,_,run⟩ := ParseRun.bind_ok.mp run)
  cases ParseRun.same run
  simp only [core.cmp.impls.OrdU32.max]
  split <;> scalar_tac

#print axioms stamp_settled
end RelinkStamp
