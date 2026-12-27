import DriverDiagLiveUse
import DriverPositiveDiag

/-! Observe the serial diagnostic before projecting to the two-valued
driver guard. The extraction represents anyhow::Error by Unit. We preserve that
payload and the Rust discriminant, without claiming a diagnostic string. -/
open Aeneas Aeneas.Std Result
open bald_undefined_diagnose
namespace LinkReference.Equivalence.DriverProductionRefusal
open DriverDiagLive DriverDiagnosticRoom
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Arguments retained by the adapter at the diagnostic boundary. -/
structure Job (σ : Type) [Foreign σ] where
  diagnostics : bald_args_diagnostics.Diagnostics (σ := σ)
  res : bald_resolve_types.Resolution (σ := σ)
  args : UndefinedDiagnosticInputs (σ := σ)

def Job.call (j : Job σ) :=
  diagnose_live_undefined .alone j.diagnostics j.res j.args

/-- No branch or post-state is specified by this premise. -/
def Job.Returns (j : Job σ) : Prop := ∃ r after back, j.call = ok (r,after,back)

inductive Observation (ε : Type) where
  | outside
  | failed (error : Aeneas.Std.Error)
  | diverged
  | returned (answer : Except ε Unit)

/-- The driver consumes only the inner result. -/
def inspect {ε α β : Type} (r : Result (core.result.Result Unit ε × α × β)) : Observation ε :=
  match r.match with
  | .ok (.Ok (),_,_) => .returned (.ok ())
  | .ok (.Err e,_,_) => .returned (.error e)
  | .vis (.fail e) _ => .failed e
  | .div => .diverged

def observe : Option (Job σ) → Observation anyhow.Error
  | none => .outside
  | some j => inspect j.call

/-- The translation cannot report an inner error on a panic or a divergent run. -/
theorem error_iff (j : Job σ) (e) :
    observe (some j) = .returned (.error e) ↔ ∃ after back, j.call = ok (.Err e,after,back) := by
  simp only [observe,inspect]
  cases j.call with
  | ret t =>
    obtain ⟨r,after,back⟩ := t
    cases r <;> simp
  | vis eff k => cases eff; simp
  | div => simp

/-- All properties concern the same resolution, file occurrence and record.
The absence of a provider and the resolver consistency conditions are
separate obligations. No result of diagnosis occurs here. -/
structure Hit (j : Job σ) where
  strict : Strict j.args
  tables : Consistent j.res j.args
  id : bald_input_types.GlobalId
  ref : Reference j.res j.args id
  rows : bald_input_types.ObjectFile (σ := σ) → Nat → List bald_elf_abi.Rela
  site : PC32 ref rows
  host : Std.Usize.max = 2^64 - 1
  few : j.res.globals.val.length < 2^32
  files : j.args.files.val.length ≤ 2^32
  decoded : ∀ obj ∈ j.args.files.val, Decoded obj (rows obj)
  extra : Beyond ref.source.obj
  small : ∀ obj ∈ j.args.files.val, fileCount rows obj < 2^32
  prefixOK : checkedPrefix j.res = true

variable {j : Job σ}

/-- Check nondeferral in the actual post-binding table. This does not
establish how the resolver classifies a TLS spelling. -/
theorem Hit.nonDeferred (h : Hit j) :
    ∃ g, j.res.globals.val[(show Std.U32 from h.id).val]? = some g ∧
      g.rank = 0#u8 ∧ g.def = .WeakUndef ∧ g.def ≠ .DeferredUndef ∧ 3 ≤ g.strong.val := by
  obtain ⟨g,here,rank,weak,strong⟩ := flagged h.tables h.ref
  exact ⟨g,here,rank,weak,by simp [weak],strong⟩

theorem Hit.error (h : Hit j) (ran : j.Returns) :
    ∃ e, observe (some j) = .returned (.error e) := by
  obtain ⟨result,after,back,run⟩ := ran
  obtain ⟨e,rfl⟩ := serialPC32 h.strict h.tables h.site run h.host h.few h.files
    h.decoded h.extra h.small h.prefixOK
  exact ⟨e,(error_iff j e).mpr ⟨after,back,run⟩⟩

/-- Without outer completion, precisely the translation failures and
divergence remain possible alongside the genuine Rust error. -/
theorem Hit.outcomes (h : Hit j) :
    (∃ e, observe (some j) = .returned (.error e)) ∨
    (∃ e, observe (some j) = .failed e) ∨ observe (some j) = .diverged := by
  cases run : j.call with
  | ret t =>
    obtain ⟨result,after,back⟩ := t
    exact .inl (h.error ⟨result,after,back,run⟩)
  | vis eff k =>
    cases eff with
    | fail e => exact .inr (.inl ⟨e,by simp [observe,inspect,run]⟩)
  | div => exact .inr (.inr (by simp [observe,inspect,run]))

/-- Positive diagnosis needs neither an outer-run premise nor a site. -/
structure Clear (j : Job σ) : Prop where
  required : DriverPositiveDiag.EmptyRequired σ
  gnu : j.args.ld_lld = false
  fixed : j.args.pic = false
  exe : j.args.shared = false
  empty : j.args.require_defined.val = []
  ready : DriverPositiveDiag.ready j.res = true

theorem Clear.success (h : Clear j) : observe (some j) = .returned (.ok ()) := by
  have run := DriverPositiveDiag.serial h.required j.diagnostics j.res j.args
    h.gnu h.fixed h.exe h.empty h.ready
  simp [observe,inspect,Job.call,run]

/-- A Rust error carries its payload. A rejection by the fallback has no
such payload. The full observation is still available independently. -/
def route {ε : Type} (fallback : Option Unit) : Observation ε → Except (Option ε) Unit
  | .returned (.error e) => .error (some e)
  | .returned (.ok ()) => .ok ()
  | _ => match fallback with
    | some u => .ok u
    | none => .error none

theorem payload_iff {ε : Type} (fallback : Option Unit) (o : Observation ε) (e) :
    route fallback o = .error (some e) ↔ o = .returned (.error e) := by
  cases o with
  | returned r => cases r <;> simp [route]
  | _ => cases fallback <;> simp [route]

#print axioms payload_iff
#print axioms error_iff
#print axioms Hit.nonDeferred
#print axioms Hit.error
#print axioms Hit.outcomes
#print axioms Clear.success
end LinkReference.Equivalence.DriverProductionRefusal
