/-! Values for the MIR projection of bin_finish from the prescan match
through the TLS branch. A failed projection means that the next operation
is outside the paths checked here. It is not a Rust error.

The borrowed section store and placement slices are opaque and retain
their complete types. Unit entries project collections used only for
their shape on these paths. The two observation columns are temporary
vectors, not fields added to Bin. -/
namespace DriverPcCombine

abbrev InputId := Nat × Nat

structure Stage (S P : Type) where
  outsecs : S
  placements : P
  merge : List InputId × List Unit
  many_merge_frags : Bool
  merge_writes : List Unit
  common_offsets : List (Nat × Nat)
  commons : List (Nat × Nat × Nat)
  tls_commons : List (Nat × Nat × Nat)
  common_sec : Option Nat
  tls_common_sec : Option Nat
  script_plans : List Unit
  nameOfOutput : List (Option Nat)
  sectionEnds : List Nat
deriving DecidableEq

/-- Live columns of PreDedupN. The scan, result storage, table ids and
radix flag are captured by callbacks which the empty iterators never
invoke. The per-shard write option is live even at zero input length. -/
structure Dedup where
  names : List Unit
  name_meta : List Unit
  name_align : List Nat
  sec_ni : List Nat
  representatives : List Nat
  frag_tables : List Unit
  frag_table_sections : List Nat
  deferred : List Bool
  shards : List (Option (List Unit))
  many_merge_frags : Bool

/-- Empty dedup is supplied at the content-deduplication boundary.
Even an empty scan has one shard result for each worker index. -/
def emptyDedup (n : Nat) : Dedup :=
  ⟨[],[],[],[],[],[],[],[],List.replicate n none,false⟩

structure Finished (S P : Type) where
  sections : S
  rows : P
  inputs : List InputId
  maps : List Unit
  many : Bool
  groups : List Unit
  names : List (Option Nat)
  ends : List Nat

/-- The None back edge in place_names and plan_writes skips the body.
This loop does execute, even when every merge input vector is empty. -/
def skipAbsent {α β : Type} (state : β) : List (Option α) → Option β
  | [] => some state
  | none :: tail => skipAbsent state tail
  | some _ :: _ => none

theorem absent {α β : Type} (s : β) (n : Nat) :
    skipAbsent s (List.replicate n (none : Option α)) = some s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,skipAbsent,ih]

/-- Stop at a live iterator body, including the first mutation or
callback which this projection does not implement. -/
def exhausted {α β : Type} (xs : List α) (ret : β) : Option β :=
  match xs with
  | [] => some ret
  | _ :: _ => none

#print axioms absent
end DriverPcCombine
