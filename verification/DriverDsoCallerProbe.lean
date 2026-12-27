import DriverDsoCallerMir
import DriverDsoCallerChunks

/-! Interpretation of the normal call sites of the exact-key DSO reader.
A name is a byte slice, not a string. EntryRef contains the ordinal for the
borrowed table. A symbol index is the second callback argument, *not* the
position of its key. The key count and callbacks are on the same immutable
Definitions, as are the later record reads. The two fixed borrows for
entry_by_name (lazy and name_hash_keys) are closed over in one operation.

Assume normal returns, allocation and ordinary Rust semantics for Vec,
Option and the reader: key_count is the size of the unedited zipped list
when positive, and for_each_key visits its indicated half-open slice once
in order. No distinctness or ordering of symbol indices is assumed.
-/
namespace DriverDsoCaller
open Relr.Dynamic.Rust

abbrev Key := List UInt8
abbrev EntryRef := Nat

structure Row where
  key : Key
  index : Nat
  deriving DecidableEq, Repr

structure Hit extends Row where
  target : EntryRef
  deriving DecidableEq, Repr

structure Snapshot where
  keyCount : Nat
  keyAt : Nat → Row
  record : Nat → Option Nat
  entryByName : Key → Option EntryRef
  batchNameLimit : Nat → Nat

/-- LazyLimit's obligation at this caller. Includes aliases and admits
the usize::MAX bypass. Does not require a converse for short keys. -/
def LengthCut (s : Snapshot) : Prop :=
  ∀ k t, s.entryByName k = some t → k.length ≤ s.batchNameLimit s.keyCount

/-- Unfiltered observation of one successful lookup. -/
def successful (s : Snapshot) (r : Row) : Option Hit :=
  (s.entryByName r.key).map fun t => ⟨r,t⟩

structure VisitState where
  hits : List Hit
  allowed : Bool := false
  reply : Option EntryRef := none

/-- The three dereferences of the callback environment are the same
limit, table and keys captured by probe at bb1. Only bb1 of the callback
calls entry_by_name. The discriminant branch precedes the push. -/
def visitMachine (s : Snapshot) (limit : Nat) (r : Row) : Machine Mir.Op VisitState where
  apply op v := match op with
    | .le => some {v with allowed := decide (r.key.length ≤ limit)}
    | .lt => some {v with allowed := decide (r.key.length < limit)}
    | .lookup => some {v with reply := s.entryByName r.key}
    | .tagEntry | .skip => some v
    | .push => v.reply.map fun t => {v with hits := v.hits ++ [⟨r,t⟩]}
    | _ => none
  read i v := match i with
    | 4 => some v.allowed.toNat
    | 8 => some v.reply.isSome.toNat
    | _ => none

def stopped {α : Type} : Result α → Option α
  | .stopped x => some x
  | _ => none

def callback (s : Snapshot) (limit : Nat) (v : List Hit) (r : Row)
    (code := Mir.visit) : Option (List Hit) :=
  (stopped (steps (visitMachine s limit r) code 5 (.pending 0 {hits := v}))).map VisitState.hits

theorem one (s : Snapshot) (cut : LengthCut s) (v : List Hit) (r : Row) :
    callback s (s.batchNameLimit s.keyCount) v r =
      some (v ++ (successful s r).toList) := by
  cases h : s.entryByName r.key with
  | none =>
    cases hc : decide (r.key.length ≤ s.batchNameLimit s.keyCount) <;>
      simp [callback, steps, tick, Mir.visit, visitMachine, jump, hc, h, stopped, successful,
        List.lookup, Bool.toNat]
  | some t =>
    have hc := cut _ _ h
    simp [callback, steps, tick, Mir.visit, visitMachine, jump, hc, h, stopped, successful,
      List.lookup, Bool.toNat]

def probeMachine (s : Snapshot) (limit : Nat) (positions : List Nat) :
    Machine Mir.Op (List Hit) where
  apply op v := match op with
    | .empty => some []
    | .visit => positions.foldlM (fun hits i => callback s limit hits (s.keyAt i)) v
    | .yieldHits => some v
    | _ => none
  read _ _ := none

def runProbe (s : Snapshot) (limit : Nat) (positions : List Nat) :=
  stopped (steps (probeMachine s limit positions) Mir.probe 3 (.pending 0 []))

def successes (s : Snapshot) (positions : List Nat) :=
  positions.filterMap (fun i => successful s (s.keyAt i))

private theorem appended (s : Snapshot) (cut : LengthCut s) (is : List Nat) (v : List Hit) :
    is.foldlM (fun hits i => callback s (s.batchNameLimit s.keyCount) hits (s.keyAt i)) v =
    some (v ++ successes s is) := by
  induction is generalizing v with
  | nil => simp [successes]
  | cons i rest ih =>
    rw [List.foldlM_cons, one s cut]
    simp only [Option.bind_some, Option.bind_eq_bind]
    rw [ih]
    cases h : successful s (s.keyAt i) <;> simp [successes, h]

theorem probe_hits (s : Snapshot) (cut : LengthCut s) (is : List Nat) :
    runProbe s (s.batchNameLimit s.keyCount) is = some (successes s is) := by
  simp [runProbe, steps, tick, Mir.probe, probeMachine, jump, appended s cut, stopped]

#print axioms one
#print axioms probe_hits
end DriverDsoCaller
