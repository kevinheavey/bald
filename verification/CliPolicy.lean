/-! Independent ELF policy for unresolved references and diagnostic flags.
Preferences distinguish inherited behavior from an explicit report request. -/
namespace CliPolicy

inductive Flag where
  | report (objects libraries : Bool)
  | defs (on : Bool)
  | allow (on : Bool)
  | warn (on : Bool)
  | forceOutput
  | fatal (on : Bool)
  | quiet
  deriving DecidableEq, Repr

structure Policy where
  objects : Option Bool := none
  libraries : Option Bool := none
  defs : Bool := false
  warning : Bool := false
  forceOutput : Bool := false
  fatal : Bool := false
  quiet : Bool := false
  deriving DecidableEq, Repr

def step (lld : Bool) (p : Policy) : Flag → Policy
  | .report obj lib =>
    {p with objects := some obj, libraries := some lib, defs := p.defs && obj}
  | .defs true => {p with objects := p.objects.map (fun _ => true), defs := true}
  | .defs false => {p with objects := some false, defs := false}
  | .allow b => {p with libraries := some (!b)}
  | .warn b => {p with warning := b}
  | .forceOutput => {p with forceOutput := true}
  | .fatal b => {p with fatal := b}
  | .quiet =>
    {p with quiet := true, fatal := lld && p.fatal, forceOutput := !lld || p.forceOutput}

def valid (p : Policy) : Prop := p.objects = some false → p.defs = false

theorem invariant (lld : Bool) (p : Policy) (f : Flag) (h : valid p) :
    valid (step lld p f) := by
  cases f with
  | report a b => cases a <;> simp [valid, step]
  | defs b => cases b <;> simp [valid, step]
  | _ => exact h

theorem history (lld : Bool) (fs : List Flag) (p : Policy) (h : valid p) :
    valid (fs.foldl (step lld) p) := by
  induction fs generalizing p with
  | nil => exact h
  | cons f fs ih => exact ih _ (invariant lld p f h)

/-- The GNU default after leaving shared mode is applied only to inherited
settings. In particular, explicit -z defs survives. -/
def resolve (left : Bool) (p : Policy) : Policy :=
  if left then
    {p with
      objects := if p.defs then p.objects else p.objects.or (some false)
      libraries := p.libraries.or (some false)}
  else p

def mode (p : Policy) : String :=
  match p.objects, p.libraries with
  | none, _ => "Default"
  | some true, some false => "IgnoreInSharedLibs"
  | some true, _ => "ReportAll"
  | some false, some false => "IgnoreAll"
  | some false, _ => "IgnoreInObjectFiles"

def action (lld : Bool) (p : Policy) : String :=
  if p.warning && !(lld && p.forceOutput) then "Warn"
  else if p.forceOutput then "ReportOnly" else "Fail"

/-- Which settings affect unresolved references, independently of how
the driver chooses to present a diagnostic. -/
def preferences (p : Policy) := (p.objects, p.libraries, p.defs)

def diagnostics (p : Policy) := (p.warning, p.forceOutput, p.fatal, p.quiet)

def reporting : Flag → Bool
  | .report .. | .defs .. | .allow .. => true
  | _ => false

theorem independent (lld : Bool) (p : Policy) (f : Flag) :
    if reporting f then diagnostics (step lld p f) = diagnostics p
    else preferences (step lld p f) = preferences p := by
  cases f with
  | defs b => cases b <;> rfl
  | _ => rfl

/-- Moving a diagnostic across a reporting choice cannot affect either
decision. The order within each family still matters. -/
theorem commute (lld : Bool) (p : Policy) (a b : Flag)
    (ha : reporting a = true) (hb : reporting b = false) :
    step lld (step lld p a) b = step lld (step lld p b) a := by
  cases a with
  | defs on => cases on <;> cases b <;> first | contradiction | rfl
  | _ => cases b <;> first | contradiction | rfl

def words : Flag → List String
  | .report true true => ["--unresolved-symbols=report-all"]
  | .report true false => ["--unresolved-symbols=ignore-in-shared-libs"]
  | .report false true => ["--unresolved-symbols=ignore-in-object-files"]
  | .report false false => ["--unresolved-symbols=ignore-all"]
  | .defs true => ["-z", "defs"]
  | .defs false => ["-z", "undefs"]
  | .allow true => ["--allow-shlib-undefined"]
  | .allow false => ["--no-allow-shlib-undefined"]
  | .warn true => ["--warn-unresolved-symbols"]
  | .warn false => ["--error-unresolved-symbols"]
  | .forceOutput => ["--noinhibit-exec"]
  | .fatal true => ["--fatal-warnings"]
  | .fatal false => ["--no-fatal-warnings"]
  | .quiet => ["-w"]

def render (lld left : Bool) (p : Policy) : String :=
  let r := resolve left p
  String.intercalate " " [mode r, toString r.defs, toString (r.libraries == some false),
    toString (r.libraries == some true), action lld r, toString r.forceOutput,
    toString r.fatal, toString r.quiet]

end CliPolicy
