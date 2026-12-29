import Control_bald_layout_dyn_inputs
import Control_bald_layout_ifunc_aliases

/-! Normal MIR dispatch from inputs::collect to got::merge_files.

Use scripts/aeneas-control.sh with the following focused manifest, with
overflow checks and debug assertions both on and both off.

    layout-dyn-inputs ?collect inputs::collect
    layout-dyn-inputs ?deferred inputs::collect::*::call_mut @scan.deferred_global_addresses
    layout-dyn-inputs ?table inputs::collect::*::call_mut @scan.got.as_slice()
    layout-ifunc-aliases ?batch got::merge_all_global_addresses
    layout-ifunc-aliases ?length got::merge_all_global_addresses::*::call_mut @table.len()

The control projection follows normal edges. Iterator calls have their
ordered list meanings, borrows and derefs preserve the referred values,
and PARALLEL_DEMANDS denotes 1 << 18. The parallel implementation after
the guard is opaque. -/
namespace LinkReference.Equivalence.DriverSlotsDispatch
open Aeneas.Control Boolean Data
open Control_bald_layout_dyn_inputs Control_bald_layout_ifunc_aliases

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {Scan Entry : Type}

/-- A failed checked addition has no normal successor. On the empty
request path even intermediate sums are zero, in either profile. -/
def addLength (checked : Bool) (acc n : Nat) : Option Nat :=
  if checked && acc + n ≥ 2^64 then none else some ((acc + n) % 2^64)

def total (checked : Bool) (got : Scan → List Entry) (xs : List Scan) :=
  ((xs.map got).map List.length).foldlM (addLength checked) 0

theorem zero (checked : Bool) (got : Scan → List Entry) (xs : List Scan)
    (empty : ∀ s ∈ xs, got s = []) : total checked got xs = some 0 := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    have step : addLength checked 0 0 = some 0 := by cases checked <;> decide
    simp only [total,List.map_cons,empty s (by simp),List.length_nil,List.foldlM_cons,step]
    exact ih (fun t h => empty t (List.mem_cons_of_mem _ h))

-- The checked build has one extra temporary before this region.
private def checkedNames : Bool :=
  at? data_fn_collect 309 "_477" == some (.other "&_52")

private def tmp (i : Nat) := "_" ++ toString (if checkedNames then i else i - 1)

private def anyName :=
  "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any"

private def batchName := "bald_layout_ifunc_aliases::got::merge_all_global_addresses"
private def serialName := "bald_layout_ifunc_aliases::got::merge_files"

/-- Follow the helper from entry through its return. Its expensive
callee has arbitrary Boolean result. -/
private def guardRegion : Region := {
  external := fun _ w => match w.value with
    | .binary .lt (.move "_6" .usize) (.read "bald_layout_ifunc_aliases::got::PARALLEL_DEMANDS" .usize) =>
      some (.input "small")
    | .binary .ge (.move "_12" .usize) (.move "_14" .usize) => some (.input "many")
    | .call "bald_layout_ifunc_aliases::got::merge_all_global_addresses_in" _ => some (.input "parallel")
    | _ => none }

def helper := project bool_fn_batch guardRegion

/-- Block 9 calls the mutating implementation. Block 8 returns false
directly. Only the latter is reached for a short batch. -/
def entersParallel := project bool_fn_batch { guardRegion with
  stop := fun pc => match pc with
    | 8 => some (.value false)
    | 9 => some (.value true)
    | _ => none }

theorem shortCircuit (n : Nat) (small : n < 2^18) (many : Bool) :
    entersParallel.map (Expr.eval fun name =>
      if name == "small" then decide (n < 2^18) else many) = some false ∧
    at? data_fn_batch 9 "_0" = some (.call
      "bald_layout_ifunc_aliases::got::merge_all_global_addresses_in"
      [.move "_15" .other,.move "_16" .other,.move "_17" .other,.move "_18" .other]) ∧
    data_fn_batch.row? 8 = some [⟨"_0",.use (.bool false)⟩] := by
  simp only [small,decide_true]
  cases many <;> decide +kernel

#print axioms shortCircuit

/-- Inline the helper decision at the call. Observe arrival at the call
of merge_files, or the canonical bit there. Block 335 bypasses the call. -/
def caller (canonical : Bool) : Option Expr := do
  let batch ← helper
  project bool_fn_collect {
    entry := 309
    inputs := [(tmp 81,.input "gnu"),(tmp 101,.input "direct"),("_56",.input "lld")]
    external := fun _ w => match w.value with
      | .call name _ =>
        if name == anyName then some (.input "deferred")
        else if name == batchName then some batch else none
      | _ => none
    stop := fun pc => match pc with
      | 330 => some (if canonical then .place (tmp 519) else .value true)
      | 335 => some (.value false)
      | _ => none }

private def expected (canonical : Bool) : Expr :=
  let result := if canonical then Expr.input "lld" else .const true
  let serial := Expr.branch (.input "gnu") (.const true)
    (.branch (.input "direct") (.const true) result)
  let batch := Expr.branch (.input "small") (.const false)
    (.branch (.input "many") (.const false) (.input "parallel"))
  .branch (.input "deferred") (.branch (.const false) (.const false) serial)
    (.branch batch (.const false) serial)

private theorem graph (canonical : Bool) : caller canonical = some (expected canonical) := by
  cases canonical <;> decide +kernel

def observe (canonical deferred parallel gnu direct lld : Bool) (n files : Nat) :=
  (caller canonical).map (Expr.eval fun
    | "deferred" => deferred
    | "small" => decide (n < 2^18)
    | "many" => decide (files ≥ 2^31)
    | "parallel" => parallel
    | "gnu" => gnu
    | "direct" => direct
    | "lld" => lld
    | _ => false)

theorem selection (deferred parallel gnu direct lld : Bool) (n files : Nat) :
    observe false deferred parallel gnu direct lld n files =
      some (deferred || decide (n < 2^18) || decide (files ≥ 2^31) || !parallel) := by
  unfold observe
  rw [graph]
  simp [expected,Expr.eval]
  simp [Bool.or_assoc,← decide_not,Nat.not_le,Nat.not_lt]

#print axioms selection

/-- Standard iterator summaries at the calls. The length fold is not
evaluated when any file has pending global addresses. -/
def dispatch (checked : Bool) (got : Scan → List Entry) (pending : Scan → Bool)
    (xs : List Scan) (parallel gnu direct lld : Bool) : Option (Bool × Bool) := do
  let deferred := xs.any pending
  let n ← if deferred then some 0 else total checked got xs
  let serial ← observe false deferred parallel gnu direct lld n xs.length
  let canonical ← observe true deferred parallel gnu direct lld n xs.length
  return (serial,canonical)

/-- Applies directly to the file projection used by DriverProductionSlots.count
with got := fun s => s.got.val. No bound on the number of files, condition
on deferred addresses, or outcome of parallel merging is needed. -/
theorem fallback (checked : Bool) (got : Scan → List Entry) (pending : Scan → Bool)
    (xs : List Scan) (empty : ∀ s ∈ xs, got s = []) (parallel gnu direct lld : Bool) :
    dispatch checked got pending xs parallel gnu direct lld =
      some (true,gnu || direct || lld) := by
  unfold dispatch
  rw [zero checked got xs empty]
  simp [observe,graph,expected,Expr.eval,Bool.or_assoc]

#print axioms fallback

private def deref := "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"
private def iter := "core::slice::{[T]}::iter"
private def mapName := "core::iter::traits::iterator::Iterator::map"
private def sliceRef (p : String) := Rhs.other ("&(*" ++ p ++ ") with_metadata(read " ++ p ++ ".metadata)")
private def arg (i : Nat) := Arg.move (tmp i) .other
private def write (pc i : Nat) := at? data_fn_collect pc (tmp i)

private def closure (pc i : Nat) (name : String) : Bool :=
  match write pc i with
  | some (.construct ty none []) => ty.startsWith ("bald_layout_dyn_inputs::inputs::collect::{" ++ name ++ "}<")
  | _ => false

/-- Both iterators read per_file_got. Check the captures and the bodies
of the predicates selected by the manifest, including both reborrows. -/
theorem scanOperands :
    write 309 477 = some (.other "&_52") ∧
    write 309 476 = some (.call deref [arg 477]) ∧
    write 310 475 = some (sliceRef (tmp 476)) ∧
    write 310 474 = some (.call iter [arg 475]) ∧
    write 311 473 = some (.other ("&two-phase-mut " ++ tmp 474)) ∧
    closure 311 478 "closure#13" = true ∧
    write 311 472 = some (.call anyName [arg 473,arg 478]) ∧
    data_fn_deferred.row? 0 = some [⟨"_3",.use (.move "_2.0" .other)⟩,
      ⟨"_0",.use (.copy "(*_3).deferred_global_addresses" .bool)⟩] ∧
    write 314 484 = some (.other "&_52") ∧
    write 314 483 = some (.call deref [arg 484]) ∧
    write 315 482 = some (sliceRef (tmp 483)) ∧
    write 315 481 = some (.call iter [arg 482]) ∧
    closure 316 485 "closure#14" = true ∧
    write 316 480 = some (.call mapName [arg 481,arg 485]) ∧
    data_fn_table.row? 0 = some [⟨"_3",.use (.move "_2.0" .other)⟩,⟨"_4",.other "&(*_3).got"⟩,
      ⟨"_0",.call "alloc::vec::{alloc::vec::Vec<T>}::as_slice" [.move "_4" .other]⟩] ∧
    write 317 479 = some (.call "core::iter::traits::iterator::Iterator::collect" [arg 480]) := by
  decide +kernel

/-- The third argument of the helper feeds the map and usize sum.
The second comparison uses the number of tables, not the sum. -/
theorem batchOperands :
    write 318 488 = some (.other "&mut _54") ∧
    write 318 487 = some (.other ("&two-phase-mut (*" ++ tmp 488 ++ ")")) ∧
    write 318 492 = some (.other ("&" ++ tmp 479)) ∧
    write 318 491 = some (.other ("&(*" ++ tmp 492 ++ ")")) ∧
    write 318 490 = some (.call deref [arg 491]) ∧
    write 319 489 = some (sliceRef (tmp 490)) ∧
    write 320 471 = some (.call batchName [arg 486,arg 487,arg 489,arg 493]) ∧
    data_fn_batch.row? 0 = some [⟨"_9",sliceRef "_3"⟩,⟨"_8",.call iter [.move "_9" .other]⟩] ∧
    (match at? data_fn_batch 1 "_10" with
      | some (.construct ty none []) =>
        ty.startsWith "bald_layout_ifunc_aliases::got::merge_all_global_addresses::{closure}<"
      | _ => false) = true ∧
    at? data_fn_batch 1 "_7" = some (.call mapName [.move "_8" .other,.move "_10" .other]) ∧
    data_fn_length.row? 0 = some [⟨"_3",.use (.move "_2.0" .other)⟩,
      ⟨"_4",.other "&(*(*_3)) with_metadata(read (*_3).metadata)"⟩,
      ⟨"_0",.call "core::slice::{[T]}::len" [.move "_4" .other]⟩] ∧
    at? data_fn_batch 2 "_6" = some (.call "core::iter::traits::iterator::Iterator::sum" [.move "_7" .other]) ∧
    data_fn_batch.row? 5 = some [⟨"_13",sliceRef "_3"⟩,
      ⟨"_12",.call "core::slice::{[T]}::len" [.move "_13" .other]⟩] ∧
    at? data_fn_batch 6 "_14" = some (.binary (.shl (if checkedNames then .panic else .wrap))
      (.int .usize 1) (.int .i32 31)) := by
  decide +kernel

/-- The serial call borrows the same table and scans and passes the
observed bit in the fourth position of its options. -/
theorem serialOperands :
    write 324 501 = some (.other "&mut _54") ∧
    write 324 500 = some (.other ("&two-phase-mut (*" ++ tmp 501 ++ ")")) ∧
    write 324 505 = some (.other "&_52") ∧
    write 324 504 = some (.other ("&(*" ++ tmp 505 ++ ")")) ∧
    write 324 503 = some (.call deref [arg 504]) ∧
    write 325 502 = some (sliceRef (tmp 503)) ∧
    write 330 515 = some (.construct "()<bald_elf_types::Arch, bool, bool, bool, bool>" none
      [arg 516,.move (tmp 517) .bool,.move (tmp 518) .bool,.move (tmp 519) .bool,.move (tmp 522) .bool]) ∧
    write 330 499 = some (.call serialName [arg 500,arg 502,arg 506,arg 515,arg 523]) := by
  decide +kernel

#print axioms scanOperands
#print axioms batchOperands
#print axioms serialOperands
end LinkReference.Equivalence.DriverSlotsDispatch
