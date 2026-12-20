/-!
ELF output requests in command order. The history specification uses the
last GNU request, the presence of shared and partial requests, and the last
PIE toggle. It can be evaluated without a Rust parser or an object file.
-/
namespace CliMode

inductive Kind where
  | exe | pie | shared | reloc
  deriving Repr, DecidableEq

inductive Conflict where
  | relocShared | relocPie | sharedPie | relocDynamic
  deriving Repr, DecidableEq

inductive Summary where
  | gnu (current : Kind) (everShared : Bool)
  | lld (shared pie reloc : Bool)
  deriving Repr, DecidableEq

open Kind Conflict

/-- A GNU conflict is final at the second of two incompatible requests. -/
def incompatible : Kind → Kind → Option Conflict
  | .reloc, .shared | .shared, .reloc => some .relocShared
  | .reloc, .pie | .pie, .reloc => some .relocPie
  | _, _ => none

def initial (lld : Bool) : Summary :=
  if lld then .lld false false false else .gnu .exe false

def step : Summary → Kind → Except Conflict Summary
  | .gnu old seen, k =>
    match incompatible old k with
    | some e => .error e
    | none => .ok (.gnu k (seen || k == shared))
  | .lld s p r, k =>
    .ok (.lld (s || k == shared) (if k == exe then false else p || k == pie) (r || k == reloc))

def finish : Summary → Except Conflict Kind
  | .gnu k _ => .ok k
  | .lld s p r =>
    if s && p then .error sharedPie
    else if r && (s || p) then .error relocDynamic
    else .ok (if r then reloc else if s then shared else if p then pie else exe)

/-- Histories are newest first. Recomputing from all words is the reference
semantics, independent of the state retained by the implementation. -/
def describe (lld : Bool) (h : List Kind) : Summary :=
  if lld then
    .lld (h.contains shared) (h.find? (fun k => k == pie || k == exe) == some pie) (h.contains reloc)
  else .gnu (h.headD exe) (h.contains shared)

def check (lld : Bool) (h : List Kind) (k : Kind) : Option Conflict :=
  if lld then none else incompatible (h.headD exe) k

theorem next (lld : Bool) (h : List Kind) (k : Kind) :
    step (describe lld h) k =
      match check lld h k with
      | some e => .error e
      | none => .ok (describe lld (k :: h)) := by
  cases lld
  · cases h with
    | nil => cases k <;> rfl
    | cons a t =>
      cases a <;> cases k <;>
        simp [describe, step, check, incompatible, List.headD]
  · cases k <;> simp [describe, step, check, List.find?, show (shared == pie) = false by rfl,
      show (reloc == pie) = false by rfl] <;> rfl

def run (s : Summary) : List Kind → Except Conflict Summary
  | [] => .ok s
  | k :: ks => match step s k with
    | .error e => .error e
    | .ok t => run t ks

/-- First conflicting pair in the history, if any. -/
def firstConflict (lld : Bool) (h : List Kind) : List Kind → Option Conflict
  | [] => none
  | k :: ks => check lld h k <|> firstConflict lld (k :: h) ks

theorem run_history (lld : Bool) (h ks : List Kind) :
    run (describe lld h) ks =
      match firstConflict lld h ks with
      | some e => .error e
      | none => .ok (describe lld (ks.reverse ++ h)) := by
  induction ks generalizing h with
  | nil => rfl
  | cons k ks ih =>
    rw [run, next, firstConflict]
    cases check lld h k <;> simp [ih]

theorem from_requests (lld : Bool) (ks : List Kind) :
    run (initial lld) ks =
      match firstConflict lld [] ks with
      | some e => .error e
      | none => .ok (describe lld ks.reverse) := by
  rw [show initial lld = describe lld [] by cases lld <;> rfl, run_history, List.append_nil]

end CliMode
