import GlobalRecordCalls
import Control_bald_performance_policy

/-! Evaluate the compiled selector. A missing guard, unrecognized
operand, missing callback or nonexclusive dispatch rejects the run.
The external predicates describe the target, options and prepared
layout at the start of global value assignment. -/
open Aeneas.Control.Boolean Aeneas.Control.Data
open Control_bald_layout_assign Control_bald_layout_assign_symbols Control_bald_performance_policy
namespace GlobalRecords.Mode
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def threshold (limit large : Table) : Option Nat := do
  let .construct name none fields ← at? limit 0 "_0" | none
  guard (name == layout_policy.name && fields.length == layout_policy.fields.length)
  guard (layout_policy.fields[1]?.map Prod.fst == some "fast_global_records_min_symbols")
  let .int .usize (.ofNat n) ← fields[1]? | none
  guard (Observe.writes large [
    (0,"_3",.use (.copy "_2" .usize)),
    (0,"_4",.use (.copy "_1.fast_global_records_min_symbols" .usize)),
    (0,"_0",.binary .ge (.move "_3" .usize) (.move "_4" .usize))])
  return n

theorem large_eq : threshold data_fn_limit data_fn_large = some 262144 := by decide +kernel

structure Policy where
  emit : Expr
  origins : Expr
  relaxing : Expr
  plain : Expr
  fast : Expr
  useFast : Expr
  useGeneral : Expr
  useQuiet : Expr
  limit : Nat
  batching : Expr × Nat × Nat × Nat

def projectPolicy : Option Policy := do
  let g := bool_fn_assign
  guard (request data_fn_assign data_fn_prepare && tests data_fn_assign && source g)
  guard (directCall g && generalCall g && quietCall g)
  guard (direct fn_fast data_fn_fast && general data_fn_general && quiet data_fn_quiet)
  return ⟨← prep bool_fn_prepare "_623",← prep bool_fn_prepare "_625",← relaxing g,← plain g,← fast g,
    ← dispatch g false true false,← dispatch g true false false,← dispatch g false false true,
    ← threshold data_fn_limit data_fn_large,← sizes g⟩

def policy : Policy :=
  ⟨emitFlag,originFlag,relaxed,staticRecords,directRecords,routed false true false,
   routed true false false,routed false false true,262144,batchSize,128,128,1⟩

theorem projected : projectPolicy = some policy := by
  simp only [projectPolicy,prepared,identified,shared,fast_inputs,general_inputs,quiet_inputs,
    fast_args,general_args,quiet_args,emit_eq,origins_eq,relax_eq,static_eq,direct_eq,fast_route,
    general_route,quiet_route,large_eq,widths]
  rfl

structure Settings where
  strip : Bool
  incremental : Bool
  relocs : Bool
  riscv : Bool
  loongarch : Bool
  shared : Bool
  pie : Bool
  script : Bool
  versionScript : Bool
  dynamic : Bool
  moving : Bool

inductive Resolver where
  | fast (relaxing : Bool)
  | general
  | quiet
  deriving DecidableEq, Repr

structure Plan where
  resolver : Resolver
  requested : Nat
  deriving DecidableEq, Repr

private def flags (s : Settings) : String → Bool
  | "strip" => s.strip
  | "incremental" => s.incremental
  | "relocs" => s.relocs
  | "riscv" => s.riscv
  | "loongarch" => s.loongarch
  | "shared" => s.shared
  | "pie" => s.pie
  | "noScript" => !s.script
  | "noVersionScript" => !s.versionScript
  | "noDynamic" => !s.dynamic
  | _ => false

def meets (bound n : Nat) := decide (bound ≤ n)

def Policy.assign (p : Policy) (s : Settings) (count threads : Nat) : Option Plan := do
  let emit := p.emit.eval (flags s)
  let relax := p.relaxing.eval (flags s)
  let (batch,quota,many,one) := p.batching
  let inputs : String → Bool
    | "emit" => emit
    | "origins" => p.origins.eval (flags s)
    | "relax" => relax
    | "plain" => p.plain.eval (flags s)
    | "moving" => s.moving
    | "large" => meets p.limit count
    | "enough" => decide (quota ≤ count / threads)
    | _ => false
  let routes : String → Bool
    | "emit" => emit
    | "fast" => p.fast.eval inputs
    | _ => false
  let resolver ← match p.useFast.eval routes, p.useGeneral.eval routes, p.useQuiet.eval routes with
    | true,false,false => some (Resolver.fast relax)
    | false,true,false => some Resolver.general
    | false,false,true => some Resolver.quiet
    | _,_,_ => none
  return ⟨resolver,if batch.eval inputs then many else one⟩

def run (s : Settings) (count threads : Nat) :=
  if threads = 0 then none else projectPolicy.bind (·.assign s count threads)

def result (s : Settings) (count threads : Nat) : Plan :=
  let relax := s.riscv || s.loongarch
  let plain := !(s.shared || s.pie || s.script || s.versionScript || s.dynamic)
  let eligible := relax || ((plain || meets 262144 count) && !s.moving)
  let mode := if s.strip then Resolver.quiet
    else if !(s.incremental || s.relocs) && eligible then Resolver.fast relax
    else Resolver.general
  ⟨mode,if relax && decide (128 ≤ count / threads) then 128 else 1⟩

private theorem orGate (x y : Bool) : (if x then true else y) = (x || y) := by cases x <;> rfl
private theorem andGate (x y : Bool) : (if x then y else false) = (x && y) := by cases x <;> rfl
private theorem unlessGate (x y : Bool) : (if x then false else y) = (!x && y) := by cases x <;> rfl

private theorem allowedGate (x y z : Bool) :
    (if x then z else y && z) = ((x || y) && z) := by cases x <;> rfl

theorem chosen (s : Settings) (count threads : Nat) (workers : 0 < threads) :
    run s count threads = some (result s count threads) := by
  rw [run,ite_eq_right (Nat.ne_of_gt workers),projected]
  change policy.assign s count threads = _
  simp only [Policy.assign,policy,emitFlag,originFlag,relaxed,staticRecords,
    directRecords,routed,batchSize,Expr.eval,flags,result]
  simp only [ite_self,orGate,andGate,allowedGate,unlessGate,Bool.and_true]
  cases st : s.strip <;> simp only [Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,
    Bool.false_eq_true,ite_true,ite_false]
  · simp only [← Bool.not_or,Bool.or_assoc]
    generalize (!(s.incremental || s.relocs) && _) = allowed
    cases allowed <;> rfl
  · rfl

#print axioms projected
#print axioms chosen

end GlobalRecords.Mode
