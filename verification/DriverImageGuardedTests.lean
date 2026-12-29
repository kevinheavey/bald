import DriverImageGuardedStores

/-! Last-store controls for the GNU pair. The two GNU types differ by
one low byte. Neither an earlier tag nor a spare row may go unnoticed. -/
namespace LinkReference.Equivalence.DriverImageGuarded.Tests
open LinkRoutes

private def writes : Stores :=
  [(232,0x52),(32,64),(33,0),(34,0),(35,0),(36,0),(37,0),(38,0),(39,0),
   (56,4),(57,0),(232,0x51),(233,0xe5),(234,0x74),(235,0x64)]

theorem restored : Front writes 3 := by
  constructor <;> unfold Field <;> decide +kernel

theorem overwritten : ¬ Front (writes ++ [(232,0x52)]) 3 := by
  intro h
  have bad := h.stack 0 (by decide)
  contradiction

theorem spare : ¬ Front (writes ++ [(56,5)]) 3 := by
  intro h
  have bad := h.count 0 (by decide)
  contradiction

theorem shifted : ¬ Front (writes ++ [(32,120)]) 3 := by
  intro h
  have bad := h.start 0 (by decide)
  contradiction

#print axioms restored
#print axioms overwritten
#print axioms spare
#print axioms shifted
end LinkReference.Equivalence.DriverImageGuarded.Tests
