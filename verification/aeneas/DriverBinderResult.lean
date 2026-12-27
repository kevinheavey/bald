import DriverBinderQuiet
import DriverBinderInstall

/-! Successful WithoutGc projection of run's FnMut, closure #7.
The route hypotheses are those of DriverResolutionState.finishChoice
(no LTO IR, archive policy, DSO or wraps, GNU, late constraints off).
The partial operation below has no supplied BinderCalls and no fallback. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverBinderResult
open DriverResolutionState DriverPositiveDiag
open DriverBinderQuiet (Predicate Script bounds provides)
open DriverBinderInstall (Names rejected execute callee)
open bald_resolve_types (Resolution)
open Aeneas.Control Control_bald_elf_finish_resolution
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- In addition to captured, resolveFinish, loans and postBind, check the
incoming mid, the two borrows of the *same* captured symbol vector and
the two result moves. The outer Try::branch and Continue are in binder. -/
theorem operands :
    (instructions fn_bind.toList 0).take 2 =
      [.assign "_3" "noretag move _2.0",.assign "_4" "noretag move _2.1"] ∧
    (instructions fn_bind.toList 23).take 5 =
      [.assign "_31" "&(*_3)",.assign "_32" "&(*(*_1)._6)",.assign "_33" "move _4",
       .assign "_36" "&(*(*_1)._4)",.assign "_35" "&(*_36)"] ∧
    (instructions fn_bind.toList 30).drop 4 =
      [.assign "_74" "&(*(*_1)._3)",.assign "_73" "&(*_74)",
       .call "_72" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'4436, (&'4432 [u8], bool, bool), alloc::alloc::Global>(move _73)"] ∧
    (instructions fn_bind.toList 31).head? =
      some (.assign "_71" "&(*_72) with_metadata(read _72.metadata)") ∧
    (instructions fn_bind.toList 78).drop 2 =
      [.assign "_190" "&(*(*_1)._3)",.assign "_189" "&(*_190)",
       .call "_188" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'6308, (&'6304 [u8], bool, bool), alloc::alloc::Global>(move _189)"] ∧
    instructions fn_bind.toList 107 =
      [.assign "_227" "move _28",.assign "_0" "core::result::Result::Ok { _0: move _227 }"] := by
  simp only [fn_bind,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- resolveFinish and postBind pin the operations in the listed
blocks. On the whole reached path the only other non-drop operation
is the LTO discriminant mention. In particular there is no write
after the move into Ok. -/
theorem intervening :
    (finishPath.map fun pcs =>
      (pcs.filter fun pc => pc ∉ [32,33,35,55,56,63,78,79,80,86,94,99,100,107]).flatMap
        (instructions fn_bind.toList)) = some [.mention "_ = (*(*_1)._4).lto_ir"] := by
  rw [finishReached]
  simp only [fn_bind,Array.toList_append,List.append_assoc]
  rfl

/-- Resolve a call by its extracted name and complete operand suffix.
The install invocation uses DriverBinderInstall.callee separately. -/
def linkedBody (programs : List (String × Program)) (site : List Op)
    (place suffix : String) : Option Program := do
  let .call dst invoke ← site.getLast? | none
  guard (dst == place)
  let (_,body) ← programs.find? fun entry => invoke == entry.1 ++ suffix
  return body

def firstBody := linkedBody Control_bald_elf_common_policy.programs
  (instructions fn_bind.toList 55) "_109" "<'4560, '4561, '4562>(move _110, move _111, move _113)"

def secondBody := linkedBody Control_bald_resolve_dso_types.programs
  (instructions fn_bind.toList 79) "_184" "<'6369, '6370, '6371, '6372>(move _185, move _187, move _191)"

theorem linked :
    firstBody = some Control_bald_elf_common_policy.fn_bounds ∧
    secondBody = some Control_bald_resolve_dso_types.fn_provides := by
  unfold firstBody secondBody
  rw [postBind.1,postBind.2.2.2.2.1]
  exact ⟨rfl,rfl⟩

abbrev Symbol := Slice Std.U8 × Bool × Bool
abbrev Symbols := alloc.vec.Vec Symbol
variable {σ M E : Type} [Foreign σ]
  (eh : Bool) (inputs : UndefinedDiagnosticInputs (σ := σ)) (pred : Predicate σ)
  (keep : Script σ → Result Bool) (capture : Script σ → Result Names)

def defaultBounds (r : Resolution (σ := σ)) := do
  let p ← firstBody
  DriverBinderQuiet.short p (.bounds inputs.script pred) inputs.relocatable r 5 0

theorem defaultEq (r : Resolution (σ := σ)) :
    defaultBounds inputs pred r = bounds inputs.script pred inputs.relocatable r := by
  rw [defaultBounds,linked.1]
  rfl

/-- Argument two of apply_common_provides is untouched on its certified
short path. Return it alongside the heap to expose that borrow. -/
def provide (r : Resolution (σ := σ)) (symbols : Slice Symbol) (lld : Bool) := do
  let p ← secondBody
  let (_,out) ← DriverBinderQuiet.short p .provides lld r 3 0
  return (out,symbols)

theorem provideEq (r : Resolution (σ := σ)) (symbols : Slice Symbol) (lld : Bool) :
    provide r symbols lld = (do
      let (_,out) ← provides lld r
      return (out,symbols)) := by
  rw [provide,linked.2]
  rfl

def continueOk (value : core.result.Result (Resolution (σ := σ)) E) :
    Option (Resolution (σ := σ)) :=
  match (core.result.Result.Insts.CoreOpsTry.branch value).match with
  | .ok (.Continue r) => some r
  | _ => none

/-- Project the successful arm. resolve denotes the result at _30 as a
function of _33 and _71, with all other ResolveInputs and par/diag fixed.
The captured filter and map precede that call. An unsupported branch
(including an install lookup) has no certificate here. -/
def closure (symbols : Symbols) (mid : M)
    (resolve : M → Slice Symbol → Result (core.result.Result (Resolution (σ := σ)) E)) :
    Option (core.result.Result (Resolution (σ := σ)) E) := do
  let .ok names := (rejected inputs.script keep capture).match | none
  let .ok value := (resolve mid (alloc.vec.Vec.deref symbols)).match | none
  let r ← continueOk value
  let [.bounds,.provides,.install] ← finishRoute | none
  let (_,first) ← defaultBounds inputs pred r
  let (second,_) ← provide first (alloc.vec.Vec.deref symbols) inputs.ld_lld
  let body ← callee eh
  let .ok (some last) := (execute body names second).match | none
  return .Ok last

variable (symbols : Symbols) (mid : M)
  (resolve : M → Slice Symbol → Result (core.result.Result (Resolution (σ := σ)) E))
  (bound : Resolution (σ := σ))
  (ran : resolve mid (alloc.vec.Vec.deref symbols) = ok (.Ok bound))
  (gnu : inputs.ld_lld = false) (script : inputs.script = none)
  (clear : bound.has_common = false)

include ran gnu script clear in
theorem returned :
    closure eh inputs pred keep capture symbols mid resolve = some (.Ok bound) ∧
    (closure eh inputs pred keep capture symbols mid resolve).bind continueOk = some bound := by
  have h : closure eh inputs pred keep capture symbols mid resolve = some (.Ok bound) := by
    simp only [closure,defaultEq,script,DriverBinderInstall.absent,Result.match.ok,ran,finishSites,
      show continueOk (σ := σ) (E := E) (.Ok bound) = some bound from rfl,
      Option.bind_eq_bind,Option.bind_some,gnu,DriverBinderInstall.linked]
    cases inputs.relocatable <;>
      simp only [DriverBinderQuiet.noScript,DriverBinderQuiet.relocatable,provideEq,
        DriverBinderQuiet.gnu,clear,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,
        Option.bind_some,DriverBinderInstall.emptyBody,Result.match.ok] <;> rfl
  exact ⟨h,by rw [h]; rfl⟩

/-- Compatibility with the total interface. Only unsupported bounds
and provides paths need continuations. Quantify over both so changing
either continuation cannot affect the projected answer. -/
def calls (script : inputs.script = none)
    (coldBounds coldProvides : Resolution (σ := σ) → Resolution (σ := σ)) :=
  DriverBinderQuiet.specialize inputs pred
    (DriverBinderInstall.binder eh inputs script keep capture coldBounds coldProvides)

include ran gnu clear in
theorem agrees (script : inputs.script = none)
    (coldBounds coldProvides : Resolution (σ := σ) → Resolution (σ := σ)) :
    finishState (calls eh inputs pred keep capture script coldBounds coldProvides) bound =
      (closure eh inputs pred keep capture symbols mid resolve).bind continueOk := by
  rw [(returned eh inputs pred keep capture symbols mid resolve bound ran gnu script clear).2]
  exact DriverBinderQuiet.finishResult inputs pred _ bound gnu script clear
    (DriverBinderInstall.install eh inputs script keep capture coldBounds coldProvides bound)

#print axioms operands
#print axioms intervening
#print axioms linked
#print axioms defaultEq
#print axioms provideEq
#print axioms returned
#print axioms agrees
end bald_undefined_diagnose.DriverBinderResult
