import Std

/-! A text MIR checker for normal paths. The graph decoder reads the
terminators itself. A supplied instruction dictionary covers the supported
straight-line sequences within a block. Lookup has no default operation. -/
namespace Relr.Dynamic.Rust

inductive Edge where
  | done
  | trap
  | next (pc : Nat)
  | branch (localId : Nat) (cases : List (Nat × Nat)) (fallback : Nat)
  deriving DecidableEq, Repr

structure Block (α : Type) where
  cmd : α
  edge : Edge
  deriving DecidableEq, Repr

abbrev Code (α : Type) := List (Block α)
abbrev Dictionary (α : Type) := List (List String × α)

private def pc? (s : String) : Option Nat := do
  guard (s.startsWith "bb")
  (s.drop 2).toNat?

private def switch? (s : String) : Option Edge := do
  let [lhs,rhs] := s.splitOn ") -> [" | none
  guard (lhs.startsWith "switchInt(move _" || lhs.startsWith "switchInt(copy _")
  guard (rhs.endsWith "]")
  let id ← (lhs.drop "switchInt(move _".length).toNat?
  let last :: rev := ((rhs.dropEnd 1 |>.toString).splitOn ", ").reverse | none
  let ["otherwise",dst] := last.splitOn ": " | none
  let arms ← rev.reverse.mapM fun item => do
    let [key,d] := item.splitOn ": " | none
    return (← key.toNat?,← pc? d)
  return .branch id arms (← pc? dst)

def exit? (s : String) : Option (Option String × Edge) := do
  if s == "unreachable" then return (none,.trap)
  if s == "return" then return (none,.done)
  if s.startsWith "switchInt(" then return (none,← switch? s)
  if s.startsWith "goto -> " then return (none,.next (← pc? (s.drop 8).toString))
  if s.endsWith " -> unwind continue" then return (some s,.trap)
  let [cmd,rest] := s.splitOn " -> [" | none
  let [link,unwind] := rest.splitOn ", " | none
  guard (unwind == "unwind continue]" ||
    (unwind.startsWith "unwind: bb" && unwind.endsWith "]" &&
     (pc? ((unwind.drop 8).dropEnd 1 |>.toString)).isSome))
  let [kind,dst] := link.splitOn ": " | none
  guard (kind == "return" || kind == "success")
  return (some (cmd ++ " -> " ++ kind),.next (← pc? dst))

def decodeBlock {α : Type} (dict : Dictionary α) (lines : List String) : Option (Block α) := do
  let last :: rev := lines.reverse | none
  let (call,edge) ← exit? last
  let op ← dict.lookup (rev.reverse ++ call.toList)
  return ⟨op,edge⟩

/-- Require a unique body and contiguous normal labels, rejecting unexpected
lines among the blocks. Rust cleanup edges have a separate label syntax. -/
def extract (text signature : String) : Option (List (List String)) := do
  let chunks := text.splitOn ("\n" ++ signature ++ " {\n")
  let [_,tail] := chunks | none
  let body :: _ :: _ := tail.splitOn "\n}" | none
  let ls := (body.splitOn "\n").dropWhile (fun l => !l.startsWith "    bb")
  let mut rows := #[]
  let mut inside := false
  let mut cleanup := false
  let mut row := []
  for line in ls do
    if !inside then
      if line.isEmpty then continue
      let [label,"{"] := line.splitOn ": " | none
      cleanup := label.endsWith " (cleanup)"
      let name := if cleanup then label.dropEnd " (cleanup)".length |>.toString else label
      guard (name == "    bb" ++ toString rows.size)
      inside := true
      row := []
    else if line == "    }" then
      guard (!row.isEmpty)
      rows := rows.push (if cleanup then ["unreachable"] else row.reverse)
      inside := false
    else
      guard (line.startsWith "        " && line.endsWith ";")
      row := (line.drop 8 |>.dropEnd 1 |>.toString) :: row
  guard (!inside && !rows.isEmpty)
  return rows.toList

def decode {α : Type} (text signature : String) (dict : Dictionary α) : Option (Code α) := do
  let parts ← extract text signature
  parts.mapM (decodeBlock dict)

structure Machine (α σ : Type) where
  apply : α → σ → Option σ
  read : Nat → σ → Option Nat

inductive Result (σ : Type) where
  | stopped (s : σ)
  | fault
  | pending (pc : Nat) (s : σ)
  deriving DecidableEq, Repr

variable {α σ : Type}

def jump (m : Machine α σ) (s : σ) : Edge → Result σ
  | .done => .stopped s
  | .trap => .fault
  | .next pc => .pending pc s
  | .branch idx arms d =>
    match m.read idx s with
    | none => .fault
    | some n => .pending ((arms.lookup n).getD d) s

def tick (m : Machine α σ) (c : Code α) : Result σ → Result σ
  | .pending pc s =>
    match c[pc]? with
    | none => .fault
    | some b =>
      match m.apply b.cmd s with
      | none => .fault
      | some t => jump m t b.edge
  | r => r

def steps (m : Machine α σ) (c : Code α) : Nat → Result σ → Result σ
  | 0, r => r
  | n+1, r => steps m c n (tick m c r)

theorem compose (m : Machine α σ) (c : Code α) (a b : Nat) (r : Result σ) :
    steps m c (a+b) r = steps m c b (steps m c a r) := by
  induction a generalizing r with
  | zero => simp [steps]
  | succ a ih => rw [Nat.succ_add,steps,ih]; rfl

theorem finished (m : Machine α σ) (c : Code α) (a : Nat) (s : σ) :
    steps m c a (.stopped s) = .stopped s := by
  induction a with
  | zero => rfl
  | succ _ ih => exact ih

theorem stable {m : Machine α σ} {c : Code α} {a b : Nat} {s : σ} {r : Result σ}
    (h : steps m c a r = .stopped s) (enough : a ≤ b) :
    steps m c b r = .stopped s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le enough
  rw [compose,h,finished]

/-- Raw execution fetches and decodes one block at a time, including on
back edges. No code or block correspondence is supplied by the trace. -/
def rawTick (m : Machine α σ) (d : Dictionary α) (rows : List (List String)) :
    Result σ → Result σ
  | .pending pc s =>
    match rows[pc]?.bind (decodeBlock d) with
    | none => .fault
    | some b =>
      match m.apply b.cmd s with
      | none => .fault
      | some t => jump m t b.edge
  | r => r

def rawSteps (m : Machine α σ) (d : Dictionary α) (rows : List (List String)) :
    Nat → Result σ → Result σ
  | 0, r => r
  | n+1, r => rawSteps m d rows n (rawTick m d rows r)

private theorem fetch {d : Dictionary α} {rows : List (List String)} {c : Code α}
    (ok : rows.mapM (decodeBlock d) = some c) (i : Nat) :
    rows[i]?.bind (decodeBlock d) = c[i]? := by
  induction rows generalizing i c with
  | nil => simp at ok; cases ok; simp
  | cons x xs ih =>
    simp only [List.mapM_cons] at ok
    cases hx : decodeBlock d x <;> cases ht : xs.mapM (decodeBlock d) <;>
      simp [hx,ht] at ok
    subst c
    cases i
    · simpa using hx
    · simpa using ih ht ‹Nat›

theorem simulation (m : Machine α σ) {d : Dictionary α} {rows : List (List String)}
    {c : Code α} (ok : rows.mapM (decodeBlock d) = some c) (n : Nat) (r : Result σ) :
    rawSteps m d rows n r = steps m c n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [rawSteps,steps,ih]
    congr 1
    cases r <;> simp [rawTick,tick,fetch ok]

def execute (m : Machine α σ) (d : Dictionary α) (text signature : String)
    (n : Nat) (s : σ) : Result σ :=
  match extract text signature with
  | none => .fault
  | some rows => rawSteps m d rows n (.pending 0 s)

theorem verified (m : Machine α σ) {d : Dictionary α} {text signature : String} {c : Code α}
    (ok : decode text signature d = some c) (n : Nat) (s : σ) :
    execute m d text signature n s = steps m c n (.pending 0 s) := by
  unfold decode at ok
  unfold execute
  cases h : extract text signature with
  | none => simp [h] at ok
  | some rows => exact simulation m (by simpa [h] using ok) _ _

end Relr.Dynamic.Rust
