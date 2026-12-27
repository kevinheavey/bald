import DriverPcItemsTrace

/-! Certificates for the ordinary caller. The responses below are
computed independently by the callee proofs. They do not contain a
rank, output fields, a list of kept indices or an answer from sink. -/
open Aeneas.Control Aeneas.Control.Data Control_bald_layout_bin_serial
namespace DriverPcItems
open Mir
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem boundary :
    (graph 52).bind (Option.map Block.exit) = some (.jump 53) ∧
    at? data_fn_classify 52 "_79" = some (.call
      "core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::next"
      [.move "_80" .other]) ∧
    (graph 53).bind (Option.map Block.exit) = some (.switch (.variant "_79")
      [("core::option::Option::None",54),("core::option::Option::Some",57)] none) := by
  decide +kernel

def answers (n : List Nat) : Readers :=
  ⟨some false,some false,some true,some none,some false,some none,
    some (false,false,false,5),some n,some true⟩

def inputRow (f i : Nat) (s : String) (flags kind size : Nat) : Row :=
  ⟨f,i,ascii s,flags,kind,0,size,1,true,false⟩

def textA := inputRow 0 1 ".text" 6 1 8
def dataA := inputRow 0 3 ".data" 3 1 1
def bssA := inputRow 0 4 ".bss" 3 8 0
def textB := inputRow 1 1 ".text" 6 1 1
def dataB := inputRow 1 2 ".data" 3 1 1
def bssB := inputRow 1 3 ".bss" 3 8 0

/-- Expected fields, in Rust declaration order. Used only in conclusions. -/
def ordinary (r : Row) : Payload :=
  ⟨r.index,r.name,r.name,none,false,false,false,0,r.flags,r.kind,r.stride,r.size,r.align⟩

theorem text_a : classify (answers textA.name) textA = .send (ordinary textA) := by decide +kernel
#print axioms text_a
theorem data_a : classify (answers dataA.name) dataA = .send (ordinary dataA) := by decide +kernel
#print axioms data_a
theorem bss_a : classify (answers bssA.name) bssA = .send (ordinary bssA) := by decide +kernel
#print axioms bss_a
theorem text_b : classify (answers textB.name) textB = .send (ordinary textB) := by decide +kernel
#print axioms text_b
theorem data_b : classify (answers dataB.name) dataB = .send (ordinary dataB) := by decide +kernel
#print axioms data_b
theorem bss_b : classify (answers bssB.name) bssB = .send (ordinary bssB) := by decide +kernel
#print axioms bss_b

theorem dropped_data : classify (answers dataA.name) {dataA with dropped := true} = .skip := by
  decide +kernel

theorem stale_class : classify (answers bssB.name) {bssB with named := false} = .skip := by
  decide +kernel

#print axioms boundary
#print axioms dropped_data
#print axioms stale_class
end DriverPcItems
