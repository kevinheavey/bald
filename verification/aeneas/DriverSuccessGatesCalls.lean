import DriverSuccessGatesBinding
import DriverDiagnosedBinder
import DriverProductionObserveInput
import BaldDriver

/-! Shared call sites. Select entries by the actual fork arguments.
A missing entry leaves the previous route in place. The caller may
carry additional native state across both successful returns. -/
namespace LinkReference.Equivalence.DriverSuccessGates
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal DriverDiagnosedBinder DriverDiagnoseJoin
open DriverProductionObserve (Native)
open BaldStage (Inner Settings Parsed)

variable {δ α β ε G P R D L : Type} [Foreign δ] [SharedTypes.Foreign α]
  [bald_resolve_shard_state.Foreign β] {i : Inner}

/-- The bind reader has the drop mask and winners. The diagnostic
reader at LinkRoutes only has the returned program. Neither reader
supplies a resolution or an answer. -/
structure Readers (i : Inner) (α δ β : Type) [SharedTypes.Foreign α] [Foreign δ]
    [bald_resolve_shard_state.Foreign β] where
  convert : Names δ α
  masks : i.Dropped → Masks
  entry : Settings → List (Parsed α) → i.Dropped → i.Winners → Option (Entry δ β)
  pick : BaldStage.Program α → Option (Entry δ β)
  path : Job δ → Path δ

structure Carrier (δ ε P R D : Type) [Foreign δ] where
  settings : P → Settings
  pack : P → Job δ → R
  unpack : R → Option (Job δ)
  recover : ∀ pop j, unpack (pack pop j) = some j
  store : P → R → Res δ → (Res δ → Res δ) → D
  error : anyhow.Error → ε

/-- The actual WithoutGc closure, with the same captured arguments as
Entry.returned, before a Job exists. -/
def collect (e : Entry δ β) : Option (Job δ) := do
  let args := {e.args with require_defined := Slice.new String}
  let result ← DriverBinderResult.closure e.eh args e.pred e.keep e.capture e.symbols e.mid
    (DriverBinderResult.finish e.fields)
  let res ← DriverBinderResult.continueOk result
  return ⟨e.diagnostics,res,e.args⟩

/-- The aliases and reference checks run on the resolution delivered by
the closure. Only the diagnosis site observes the computed name slice. -/
def diagnostic (q : Path δ) (j : Job δ) : Option (Job δ) := do
  let r ← post q j j.res
  let .ok ns := (names q).match | none
  return {j with res := r, args := {j.args with require_defined := ns}}

variable (s : Readers i α δ β) (k : Carrier δ ε P R D)
  (r : Native (i.types α) ε G P R D L) (tail : LinkRoutes.Calls (i.types α))

def guardAt (p : BaldStage.Program α) (fallback : Option Unit) : Option Unit :=
  match s.pick p >>= Entry.read with
  | none => fallback
  | some j =>
    let q := s.path j
    letI : Calls δ := q.installed
    (route fallback (observe (diagnostic q j))).toOption

def table : LinkRoutes.Calls (i.types α) :=
  { tail with
    bind := fun x us d w => match s.entry x us d w with
      | none => tail.bind x us d w
      | some e => e.read.map (binding s.convert)
    kept := fun d => kept (s.masks d)
    undefined := fun x us b live =>
      guardAt s ⟨x,us,b,live⟩ (tail.undefined x us b live) }

def bindAt (pop : P) : Except ε R :=
  (r.comdat pop).bind fun d =>
    match s.entry (k.settings pop) (r.objects pop) d (r.winners pop) >>= collect with
    | none => r.bind pop
    | some j => .ok (k.pack pop j)

def diagnoseAt (pop : P) (a : R) : Except ε D :=
  match k.unpack a with
  | none => r.diagnose pop a
  | some j =>
    let q := s.path j
    letI : Calls δ := q.installed
    match diagnostic q j with
    | none => r.diagnose pop a
    | some current =>
      match current.call.match with
      | .ok (.Ok (),after,back) => .ok (k.store pop a after back)
      | .ok (.Err err,_,_) => .error (k.error err)
      | _ => r.diagnose pop a

private def rust {A : Type} : Except ε A → core.result.Result A ε
  | .ok x => .Ok x
  | .error err => .Err err

/-- Use the translated Try and FromResidual even when checked returns
an error. The unsupported projection is unreachable for either tag. -/
def branch {A B : Type} (value : Except ε A) (next : A → Except ε B)
    (fallback : Except ε B) : Except ε B :=
  match (attempt (rust value) (fun x => .ok (some (rust (next x))))).match with
  | .ok (some (.Ok y)) => .ok y
  | .ok (some (.Err err)) => .error err
  | _ => fallback

theorem routes {A B : Type} (value : Except ε A) (next : A → Except ε B)
    (fallback : Except ε B) : branch value next fallback = value.bind next := by
  cases value with
  | error err =>
    simp [branch,rust,attempt,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,Except.bind]
  | ok x =>
    change branch (.ok x) next fallback = next x
    simp only [branch,rust,attempt,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    cases next x <;> rfl

/-- One implementation across populations. No file or invocation
discriminator. Leave checked entirely to the caller. -/
def native : Native (i.types α) ε G P R D L :=
  let bound := fun pop a => branch (diagnoseAt s k r pop a) r.checked (r.bound pop a)
  { r with
    bind := bindAt s k r
    kept := fun a => match k.unpack a with
      | none => r.kept a
      | some j => kept j.args.discarded
    binding := fun a => match k.unpack a with
      | none => r.binding a
      | some j => binding s.convert j
    diagnose := diagnoseAt s k r
    bound := bound
    finish := fun pop => branch (bindAt s k r pop) (bound pop) (r.finish pop) }

#print axioms routes
#print axioms collect
#print axioms diagnostic
#print axioms native
end LinkReference.Equivalence.DriverSuccessGates
