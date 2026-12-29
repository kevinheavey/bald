import DriverDriveSitesOperands

/-! Same-error-type Try/FromResidual, Option::None script selection
and nonrelocatable append. Only the callee outcomes are parameters.
These are observations of normal returns, with infallible timing, cache
marks, borrow mechanics and destructor internals erased. -/
namespace LinkReference.Equivalence.DriverDriveSites
open Aeneas.Control Control_bald_elf_driver

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Flow Op

def dropSite : Bool := decide (fn_full[150]? = some (some
  ⟨[.drop "conditional_drop[core::option::Option::{impl core::marker::Destruct for core::option::Option<T>}::drop_glue<'1606, bald_output_prepopulate::LayoutPrepopulate>] _58 -> bb165 (unwind: bb175)"], .jump 165⟩))

theorem dropChecked : dropSite = true := by decide +kernel

def start := lower fn_start [(0,warm)] [] 4 0
def noScript := lower fn_scripts [(14,scripts),(57,residual)] [(3,flag false),(19,.other)] 48 0
def nonRel := lower fn_implied [(4,implied),(10,residual)] [(1,flag false)] 20 0
def rename := lower fn_scripts [(14,scripts),(23,cleanup),(26,enter),(31,residual),(57,residual)]
  [(3,flag false),(19,.arm "core::option::Option::Some"),(22,flag true)] 64 0

theorem startFlow : start = emit warm ret := by decide +kernel
theorem scriptFlow : noScript = emit scripts (branch ret (emit residual ret)) := by decide +kernel
theorem appendFlow : nonRel = emit implied (branch ret (emit residual ret)) := by decide +kernel
/-- Changing the script guard can clear layout and call discard,
which has a separate residual path. Not covered by noScript. -/
theorem renameFlow : rename = emit scripts
    (branch (emit cleanup (emit enter (branch ret (emit residual ret)))) (emit residual ret)) := by
  decide +kernel

variable {ε A : Type}

def passed : Except ε A → Option Bool
  | .ok _ => some true
  | .error _ => some false

def localStep (site : Op) (answer : Except ε A) (op : Op) (s : Except ε A) :
    Option (Except ε A) :=
  if op = site then some answer else
    match op, s with
    | .residual, .error e => some (.error e)
    | _, _ => none

def localRun (code : Flow Op) (site : Op) (initial : A) (answer : Except ε A) :=
  code.execute (localStep site answer) passed (.ok initial)

theorem startReturn (v : Except ε Unit) : localRun start warm () v = some v := by
  rw [localRun,startFlow]; rfl

theorem scriptsReturn (v : Except ε Unit) : localRun noScript scripts () v = some v := by
  rw [localRun,scriptFlow]; cases v <;> rfl

theorem memberReturn (g : A) (v : Except ε A) : localRun nonRel implied g v = some v := by
  rw [localRun,appendFlow]; cases v <;> rfl

/-- quotes reports the actual Option discriminant after filtering,
not merely absence of script files. Other errors can acquire context. -/
def mapped (quotes : ε → Bool) (context : ε → ε) (e : ε) : Option ε :=
  callback.execute (fun op x => if op = locate then
    if quotes x then some (context x)
    else ordinaryError.execute (fun a y => if a = original then some y else none) (fun _ => none) x
    else none) (fun _ => none) e

theorem mappedReturn (q : ε → Bool) (c : ε → ε) (e : ε) :
    mapped q c e = some (if q e then c e else e) := by
  rw [mapped,onError,unquoted]
  cases h : q e <;> simp [execute,h]

#print axioms dropChecked
#print axioms renameFlow
#print axioms startReturn
#print axioms scriptsReturn
#print axioms memberReturn
#print axioms mappedReturn
end LinkReference.Equivalence.DriverDriveSites
