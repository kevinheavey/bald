import ScanReach

/-! When GNU ld has read a named file before it takes a member from an archive. -/
namespace ScanReach

/-- GNU ld reads input `g` before it comes from file `f` to member `m`: it has read it already, it comes to it first, or it never goes back to the member. -/
def ReadFirst (o : bald_resolve_scan_order.ScanOrder) (g m f : Nat) : Prop :=
  g < f ∨ rankOf o m < rankOf o f ∨ Before (visits o f) g m

end ScanReach
