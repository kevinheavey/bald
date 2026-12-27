import DriverPostApply

/-! MIR of finish_link_expanded's apply_post_resolution closure. These
are the projected fields of the adjusted LinkArgs at the call. The two
kind queries and the LLD binding bit are immaterial to the theorem.
Other option computations and scheduling are outside this slice. -/
namespace DriverPostApply

structure Captured where
  no_define_common : Bool
  shared : Bool
  relocatable : Bool
  why_live : List String
  gc_sections : Bool
  print_symbol_counts : Option String
  ld_lld : Bool
  icf : Option Bool

-- BEGIN CALL
def atCall (a : Captured) : Options where
  noDefineCommon := a.no_define_common
  executable := !a.shared && !a.relocatable
  symbols := a.why_live
  gc := a.gc_sections
  counts := a.print_symbol_counts
  lld := a.ld_lld
  icf := a.icf
  relocatable := a.relocatable
-- END CALL

/-- Read the successful Result and the two mutable outputs. The discarded
vector is borrowed through DerefMut, hence its complete slice is observed. -/
def applied (F : Type) {R D : Type} (a : Captured) (r : R) (d : D) :
    Option (List F × R × D) := do
  let (.ok (.folds fs), .resolution r', .discarded d') ← post F (atCall a) false false r d
    | none
  return (fs, r', d')

theorem at_apply {F R D : Type} (a : Captured) (r : R) (d : D)
    (common : a.no_define_common = false) (names : a.why_live = [])
    (counts : a.print_symbol_counts = none) (mode : a.icf = none) :
    applied F a r d = some ([], r, d) := by
  unfold applied
  rw [apply_preserves (atCall a) r d common names counts mode]
  rfl

#print axioms at_apply
end DriverPostApply
