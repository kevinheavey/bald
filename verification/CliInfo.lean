import CliGroups

/-! Canonical help and version requests in ELF drivers. The scan describes
words that reached the driver after normalization. Continuation assumes
the rest of the parser succeeds, including any earlier diagnostics. -/
namespace CliInfo

inductive Notice where
  | help | version
  deriving DecidableEq, Repr

inductive Flag where
  | ask (notice : Notice)
  | banner
  | other
  deriving DecidableEq, Repr

def flag (w : String) : Flag :=
  if w = "--help" then .ask .help
  else if w = "--version" then .ask .version
  else if w = "-v" ∨ w = "-V" then .banner
  else .other

structure Pending where
  short : Bool := false
  long : Option Notice := none
  deriving DecidableEq, Repr

abbrev Decision := Sum Notice Pending

def step (lld : Bool) (s : Pending) : Flag → Decision
  | .other => .inr s
  | .banner => .inr { s with short := true }
  | .ask what =>
    if !lld then .inl what
    else if what = .help then .inr { s with long := some .help }
    else .inr { s with long := s.long.or (some .version) }

def scan (lld : Bool) (s : Pending) : List Flag → Decision
  | [] => .inr s
  | f :: fs =>
    match step lld s f with
    | .inl r => .inl r
    | .inr next => scan lld next fs

def notice : Flag → Option Notice
  | .ask n => some n
  | _ => none

/-- GNU answers the first long request, ignoring everything later.
LLD defers an answer with help taking precedence in either order.
Only the presence of a short flag matters for the banner. -/
def expected (lld : Bool) (s : Pending) (fs : List Flag) : Decision :=
  let requests := fs.filterMap notice
  let short := s.short || fs.contains .banner
  if lld then
    let long := if requests.contains .help then some .help
      else s.long.or (if requests.contains .version then some .version else none)
    .inr ⟨short, long⟩
  else
    match requests.head? with
    | some n => .inl n
    | none => .inr ⟨short, s.long⟩

theorem history (lld : Bool) (s : Pending) (fs : List Flag) :
    scan lld s fs = expected lld s fs := by
  induction fs generalizing s with
  | nil => cases lld <;> simp [scan, expected]
  | cons f fs ih =>
    rcases f with (_ | _) | _ | _ <;> cases lld <;>
      simp [scan, step, ih, expected, notice]
    all_goals rfl

/-- Neither the operands of a complete group nor anything past a
visible separator can introduce a request in the head projection. -/
def flags (arity : CliGroups.Arity) (ws : List String) :=
  (CliGroups.split arity ws).options.map (fun g => flag g.head)

theorem hidden (arity : CliGroups.Arity) (w : String) (values rest : List String)
    (head : w ≠ "--") (owns : arity w (values ++ rest).head? = values.length)
    (otherwise : flag w = .other) (lld : Bool) (s : Pending) :
    scan lld s (flags arity (w :: (values ++ rest))) = scan lld s (flags arity rest) := by
  simp [flags, CliGroups.owned _ _ _ _ head owns, otherwise, scan, step]

theorem stop (arity : CliGroups.Arity) (rest : List String) :
    flags arity ("--" :: rest) = [] := by simp [flags, CliGroups.stop]

inductive Banner where
  | silent | stderr | stop | proceed
  deriving DecidableEq, Repr

/-- Booleans here indicate direct positional files. A library alone
keeps GNU running on -v. ELF LLD requires a direct file. -/
def banner (asked ld64 elfLld : Bool) (direct : List Bool) : Banner :=
  if !asked then .silent
  else if ld64 then .stderr
  else if (if elfLld then direct.contains true else !direct.isEmpty) then .proceed
  else .stop

theorem continues (elfLld : Bool) (direct : List Bool) :
    banner true false elfLld direct = .proceed ↔
      if elfLld then true ∈ direct else direct ≠ [] := by
  cases elfLld <;> simp [banner]

theorem gnu_first (s : Pending) (before after : List Flag) (n : Notice)
    (noneBefore : before.filterMap notice = []) :
    scan false s (before ++ .ask n :: after) = .inl n := by
  rw [history]
  unfold expected
  rw [List.filterMap_append, noneBefore]
  rfl

theorem elf_help (s : Pending) (fs : List Flag) (present : Flag.ask .help ∈ fs) :
    ∃ b, scan true s fs = .inr ⟨b, some .help⟩ := by
  have mem : Notice.help ∈ fs.filterMap notice := List.mem_filterMap.mpr ⟨_, present, rfl⟩
  simp [history, expected, mem]

end CliInfo
