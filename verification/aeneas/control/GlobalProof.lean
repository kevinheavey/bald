import GlobalGraph

/-! Compare all 621 block positions, including gaps and blocks
that only construct or filter an output record. -/
open Aeneas.Control Observe Observe.Contract Control_bald_layout_assign_values
namespace GlobalEffects
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

def check (t : Data.Table) := checkedAt blocks t events tag graph

theorem count : (flatten blocks).size = 621 := by
  rw [size_flatten]; decide +kernel

theorem checked_all : (List.range 621).all (check data_fn_general) = true := by
  decide +kernel

theorem verified : Correct fn_general data_fn_general events tag graph := by
  rw [← whole]
  apply checked
  intro i bound
  rw [count] at bound
  exact List.all_eq_true.mp checked_all i (List.mem_range.mpr bound)

theorem reduced {ask : Answers} {xs : List Event} (run : Trace compiled ask 0 xs) :
    Trace graph ask 0 xs :=
  preserve verified run

theorem replay {ask : Answers} {xs ys : List Event} {fuel : Nat}
    (run : Trace compiled ask 0 xs) (model : execute graph ask fuel 0 = some ys) :
    xs = ys :=
  (reduced run).unique (traced model)

#print axioms verified
#print axioms replay

end GlobalEffects
