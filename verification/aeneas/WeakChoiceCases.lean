import PeIncrWeakFrontier

/-! Observations on two weak definitions, the first with value zero. -/
open Aeneas Aeneas.Std Result bald_pe_incr_weak_frontier
namespace WeakChoiceCases

abbrev Row := Std.U128 × source.Candidate

def weak (owner : Std.U32) (public_ : Bool) (v : Std.U32) : source.Candidate where
  owner := owner
  symbol := 5#u32
  target := 6#u32
  fallback := 7#u128
  «public» := public_
  source := .Absolute v

def answer {α β} (r : Result α) (f : α → Option β) : Option β :=
  match r.match with
  | .ok a => f a
  | _ => none

/-- The owner, symbol and target of a stored record. -/
def WeakSymbol : Option (Nat × Nat × Nat) :=
  answer (do let b ← source.Candidate.encode (weak 4#u32 true 9#u32); source.Candidate.decode b.slice) fun c =>
    c.map fun c => (c.owner.val, c.symbol.val, c.target.val)

def WeakOrder : Option Nat := answer (order 1#u64 2#u32) fun k => some k.val

/-- A value of zero stays out of the second index. -/
def WeakNonzero : Option (Nat × Bool) :=
  answer (Policy.index_entry .First 3#u128 (some (weak 1#u32 true 0#u32))) fun r => some (r.1.val, r.2)

/-- The answers of the second index, of a lookup, and about strong definitions. -/
def second (r : Option Row) : core.ops.function.FnOnce Unit Unit (Option (Option Row)) := ⟨fun _ _ => ok (some r)⟩
def fetch (c : Option source.Candidate) : core.ops.function.FnOnce Unit Std.U128 (Option (Option source.Candidate)) :=
  ⟨fun _ _ => ok (some c)⟩
def strength (b : Bool) : core.ops.function.FnMut Unit Std.U128 (Option Bool) :=
  { FnOnceInst := ⟨fun _ _ => ok (some b)⟩, call_mut := fun _ _ => ok (some b, ()) }

def owner (r : Result (Option (Option Row))) : Option (Nat × Nat) :=
  answer r fun r => r.join.map fun r => (r.1.val, r.2.owner.val)

/-- A public weak definition of zero, a second one, and no strong definition. -/
def WeakStrong := owner (Policy.choose (second (some (4#u128, weak 2#u32 true 9#u32))) (fetch (some (weak 2#u32 true 9#u32)))
  (strength false) .PreferNonzero (some (3#u128, weak 1#u32 true 0#u32)) () () ())

theorem small : [(3#u128, weak 1#u32 true 0#u32), (4#u128, weak 2#u32 true 9#u32)].length ≤ Std.Usize.max := by
  have := Std.Usize.max_def; simp; scalar_tac

def rows : Slice Row := .from [(3#u128, weak 1#u32 true 0#u32), (4#u128, weak 2#u32 true 9#u32)] small

def WeakLast := owner (initial_choice_with_policy (strength false) rows .Last ())
def WeakSkip := owner (initial_choice_with_policy (strength false) rows .PreferNonzero ())

end WeakChoiceCases
