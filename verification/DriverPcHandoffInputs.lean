/-! Observables at bin_sections and the successful bin::<false> return.
Counts project container lengths. The order, profile and compression fields
use Rust variant numbers. The profile bits are in file order. -/
namespace DriverPcHandoff

structure Inputs where
  zeroToBss : Bool
  reloc : Bool
  script : Bool
  lld : Bool
  toc : Bool
  machines : List Nat
  priority : Nat
  links : Nat
  groups : Nat
  lines : Nat
  fragment : Bool
  order : Nat
  sections : Nat  -- BalancedOrder.sections length
  startup : Bool
  compression : Nat
  symbols : Nat
  profile : Nat
  edges : Nat
  profiles : List Bool
  deriving DecidableEq

/-- BinCore.0, .1 and .4. No assumptions on merge input contents. -/
structure Core (O R M : Type) where
  out : O
  rows : R
  merge : M
  deriving DecidableEq

/-- GNU input order, Hfsort enabled with no edges, no script or balanced
order, no deferred text groups and no priority or link-order inputs. -/
def gnu : Inputs where
  zeroToBss := false
  reloc := false
  script := false
  lld := false
  toc := true
  machines := [62, 62]
  priority := 0
  links := 0
  groups := 0
  lines := 0
  fragment := false
  order := 0
  sections := 0
  startup := false
  compression := 0
  symbols := 0
  profile := 1
  edges := 0
  profiles := [false, false]

def pcNames : List (List Nat) :=
  [[46,116,101,120,116], [46,100,97,116,97], [46,98,115,115]]

theorem mode : gnu.profile = 1 ∧ gnu.order = 0 ∧ gnu.toc = true := by decide
theorem distinct : { gnu with order := 1 } ≠ gnu := by decide

#print axioms mode
#print axioms distinct
end DriverPcHandoff
