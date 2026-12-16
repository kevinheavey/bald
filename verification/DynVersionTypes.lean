import RelrDynamic

namespace Relr.Dynamic

structure Version where
  name : NameBytes
  hidden : Bool
  provider : Option NameBytes
  deriving DecidableEq, Repr

structure Versions where
  entries : List (Option Version)
  definitions : List NameBytes
  requirements : List (NameBytes × NameBytes)
  locals : List Nat := []
  weakRequirements : List (NameBytes × NameBytes) := []
  legacy : List Nat := []
  hiddenGlobals : List Nat := []
  deriving DecidableEq, Repr

end Relr.Dynamic
