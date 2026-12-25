import Aeneas

/-! **Writes into the record that the cache keeps of an input.** The plan of a patch says what it writes ([PlanWrites](PlanWrites.lean)), and the reader of the cache says
what it finds after that ([RecordAfter](RecordAfter.lean)). Both are about the places and values here. -/
open Aeneas Aeneas.Std
namespace RecordValues

/-- A place in the cache and the bytes for it. -/
abbrev Write := Nat × List Std.U8
def le8 (v : Std.U64) : List Std.U8 := (core.num.U64.to_le_bytes v).val
def le4 (v : Std.U32) : List Std.U8 := (core.num.U32.to_le_bytes v).val

/-- Where the reader finds the values of each section and symbol, counted from the start of the record. Some sections have no hash or size there. -/
structure Places where
  hash : Nat → Option Nat
  windows : Nat → Option Nat
  size : Nat → Option Nat
  symbol : Nat → Option Nat

/-- The hash, the hash of the relocation windows and the size of each section, and the size of each symbol. -/
structure Values where
  hash : Nat → Option Std.U64
  windows : Nat → Option Std.U64
  size : Nat → Option Std.U32
  symbol : Nat → Option Std.U32

/-- A write that puts one of the new values in its place. The record starts at `blob`. -/
inductive Puts (p : Places) (new : Values) (blob : Nat) : Write → Prop
  | hash {k o v} (place : p.hash k = some o) (value : new.hash k = some v) : Puts p new blob (blob + o,le8 v)
  | windows {k o v} (place : p.windows k = some o) (value : new.windows k = some v) : Puts p new blob (blob + o,le8 v)
  | size {k o v} (place : p.size k = some o) (value : new.size k = some v) : Puts p new blob (blob + o,le4 v)
  | symbol {k o v} (place : p.symbol k = some o) (value : new.symbol k = some v) : Puts p new blob (blob + o,le4 v)

/-- Each value that changed and has a place is written. -/
structure Renews (p : Places) (old new : Values) (blob : Nat) (ws : List Write) : Prop where
  hash : ∀ {k o a b}, p.hash k = some o → old.hash k = some a → new.hash k = some b → a = b ∨ (blob + o,le8 b) ∈ ws
  windows : ∀ {k o a b}, p.windows k = some o → old.windows k = some a → new.windows k = some b → a = b ∨ (blob + o,le8 b) ∈ ws
  size : ∀ {k o a b}, p.size k = some o → old.size k = some a → new.size k = some b → a = b ∨ (blob + o,le4 b) ∈ ws
  symbol : ∀ {k o a b}, p.symbol k = some o → old.symbol k = some a → new.symbol k = some b → a = b ∨ (blob + o,le4 b) ∈ ws

end RecordValues
