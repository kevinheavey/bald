import Std

/-! Shared target and relocation-code types used by the standalone ELF
proofs and the Aeneas refinement of Rust's per-target tables. -/
namespace Relr.Dynamic

namespace Abi

structure Target where
  width : Nat
  be : Bool
  rel : Bool
  relative : Nat
  absolute : Nat
  glob : Nat
  jump : Nat
  wordJump : Bool := true
  deriving DecidableEq, Repr

end Abi

namespace Parity

/-- Independent psABI numbers. A zero entry denotes an unavailable code. -/
structure Codes where
  copy : Nat
  irel : Nat
  tpoff : Nat
  descriptor : Nat
  moduleId : Nat
  dtpoff : Nat
  dtvBias : Nat
  deriving DecidableEq, Repr

end Parity

end Relr.Dynamic
