/-! The long options compete with the last `-z muldefs` in GNU mode.
LLD gives any `-z muldefs` priority over both long options. -/
namespace CliMultiple

inductive Flag where
  | allow | deny | muldefs
  deriving DecidableEq, Repr

def allowed (lld : Bool) (fs : List Flag) : Bool :=
  (lld && fs.contains .muldefs) || fs.getLast?.any (· != .deny)

theorem sticky (fs : List Flag) (h : Flag.muldefs ∈ fs) : allowed true fs = true := by
  simp [allowed, h]

theorem gnu (fs : List Flag) (last : Flag) :
    allowed false (fs ++ [last]) = (last != .deny) := by
  simp [allowed]

end CliMultiple
