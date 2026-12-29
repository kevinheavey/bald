/-! Normal control projected from finish_link_expanded. DriverLayoutExitCheck
checks the graph against both rustc profiles. Each edge skips only blocks
between Try sites. Branches other than the final-output and retry guards
are overapproximated. Calls and drops must return normally. -/
namespace LinkReference.Equivalence.DriverLayoutExit

inductive Point where
  | resolution | policy | dependencies | apply | stabs | common | options | sparse | compute
  deriving DecidableEq, Repr

open Point

/-- First possible fallible sites after Continue. The non-relocatable
edge of OutputKind::is_relocatable is selected on the way to sparse. -/
def next : Point → List Point
  | resolution => [policy]
  | policy => [dependencies,apply]
  | dependencies => [apply]
  | apply => [stabs,common,options,sparse,compute]
  | stabs => [common,options]
  | common => [options]
  | options => [sparse,compute]
  | sparse => [compute]
  | compute => []

/-- Observations after diagnosis, starting at the return of resolution::run.
Only success tags are needed until compute. A Break carries its own error
and ends the path without asking for the result of any later call. -/
inductive Path (ε : Type) : Point → Type where
  | stop (p : Point) (gate : p ≠ compute) (err : ε) : Path ε p
  | pass {p q : Point} (edge : q ∈ next p) (rest : Path ε q) : Path ε p
  | ready : Path ε compute

variable {ε L : Type}

/-- The first residual in the incoming part of the layout operation. -/
def Path.failure {p} : Path ε p → Option ε
  | .stop _ _ e => some e
  | .pass _ rest => rest.failure
  | .ready => none

/-- Results at the two cuts after the layout move and before Timer::phase.
Resolution converts a String error, unlike the identity anyhow residuals. -/
structure Checks (ε : Type) where
  debug : Except ε Unit
  required : Except String Unit
  resolutionError : String → ε

def Checks.resume (c : Checks ε) (tail : Except ε ByteArray) : Except ε ByteArray :=
  match c.debug with
  | .error e => .error e
  | .ok () => match c.required with
    | .error msg => .error (c.resolutionError msg)
    | .ok () => tail

/-- Success payloads prior to compute are hidden here. Later observations
are at the actual state reached on success, never demanded on Break.
On the ordinary arm (no COMMON storage, stabs edit or ICF alignment)
the caller keeps the original options. A missing optional result means
the call was skipped, not that a failed result was ignored. -/
structure Ordinary (ε : Type) where
  resolution : Except ε Unit
  policy : Except ε Unit
  dependencies : Option (Except ε Unit)
  apply : Except ε Unit
  sparse : Option (Except ε Unit)

private def test {p q : Point} (edge : q ∈ next p) (gate : p ≠ compute)
    (answer : Except ε Unit) (rest : Path ε q) : Path ε p :=
  match answer with
  | .error e => .stop p gate e
  | .ok () => .pass edge rest

def Ordinary.path (o : Ordinary ε) : Path ε .resolution :=
  let post : Path ε .apply := match o.sparse with
    | some v => test (by decide) (by decide) o.apply
        (test (p := .sparse) (by decide) (by decide) v .ready)
    | none => test (by decide) (by decide) o.apply .ready
  let validated : Path ε .policy := match o.dependencies with
    | some v => test (by decide) (by decide) o.policy
        (test (p := .dependencies) (by decide) (by decide) v post)
    | none => test (by decide) (by decide) o.policy post
  test (by decide) (by decide) o.resolution validated

/-- Ordered early exits, including the optional dependence report and
late sparse preparation. No answers after the first failure are fixed. -/
theorem Ordinary.failure (o : Ordinary ε) :
    o.path.failure = (match (do
      o.resolution
      o.policy
      o.dependencies.getD (.ok ())
      o.apply
      o.sparse.getD (.ok ()) : Except ε Unit) with | .ok _ => none | .error e => some e) := by
  rcases o with ⟨r,h,d,a,s⟩
  cases r <;> cases h <;> cases a <;> rcases d with _ | ⟨⟨_⟩ | ⟨_⟩⟩ <;>
    rcases s with _ | ⟨⟨_⟩ | ⟨_⟩⟩ <;> rfl

/-- First discriminant, guard, move to the Try operand, then Continue
or Break. A retry takes None in place of pre_core. The false guard and
the Ok arm both move the original result. -/
def dispatch (dropRoom : Bool) (initial retry : Except ε L)
    (checks : L → Checks ε) (tail : L → Except ε ByteArray) : Except ε ByteArray :=
  let operand := match initial with
    | .error _ => if dropRoom then retry else initial
    | .ok _ => initial
  match operand with
  | .error e => .error e
  | .ok l => (checks l).resume (tail l)

/-- Project the caller from its reached calls. This walks the prefix
independently of the layout observation. -/
def Path.run (dropRoom : Bool) (initial retry : Except ε L)
    (checks : L → Checks ε) (tail : L → Except ε ByteArray)
    {p} : Path ε p → Except ε ByteArray
  | .stop _ _ e => .error e
  | .pass _ rest => rest.run dropRoom initial retry checks tail
  | .ready => dispatch dropRoom initial retry checks tail

theorem Path.reduce (guard : Bool) (initial retry : Except ε L)
    (checks : L → Checks ε) (tail : L → Except ε ByteArray)
    {p} (path : Path ε p) :
    path.run guard initial retry checks tail =
      match path.failure with
      | some e => .error e
      | none => dispatch guard initial retry checks tail := by
  induction path with
  | stop | ready => rfl
  | pass _ _ ih => exact ih

#print axioms Ordinary.failure
#print axioms Path.reduce
end LinkReference.Equivalence.DriverLayoutExit
