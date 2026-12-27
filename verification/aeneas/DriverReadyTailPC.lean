import DriverReadyTail
import DriverPostOptionsControls

/-! Use the actual PC32 files and the concrete UTF-8 line, for either
strip setting. No successful read, native Ok or final projection is an
input. Stop before the first instruction of bb277. -/
namespace DriverReadyTail
open Aeneas Aeneas.Std Result bald_args
open LinkReference.Equivalence DriverGnuDomain
open DriverPositiveExample.PC (files)
open DriverFirstState (Leaves Returns leaves)
open DriverAfterOptions (before)
open DriverParsedState (FrontCalls Ops resumed)
open DriverOptionsFinish (PS Roots written)
open DriverPreFinish (Observe Env Reaches)
open BaldStageCommand (First)
open private pair from DriverOptionsFinishPC
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def line (strip : Bool) : Slice Str :=
  Slice.from ((argv strip ["a.o","b.o"]).map CommandWords.lit)
    (by cases strip <;> simp [argv] <;> scalar_tac)

theorem text (strip : Bool) :
    List.Forall₂ CommandWords.Text (line strip).val (argv strip ["a.o","b.o"]) := by
  have small : ∀ a ∈ argv strip ["a.o","b.o"], a.toByteArray.size ≤ 64 := by
    cases strip <;> simp [argv] <;> decide +kernel
  simp only [line,Slice.from_val]
  generalize argv strip ["a.o","b.o"] = args at small ⊢
  induction args with
  | nil => exact .nil
  | cons a xs ih =>
    exact .cons (CommandTaken.text_lit (small a List.mem_cons_self))
      (ih fun y h => small y (List.mem_cons_of_mem _ h))

section
variable {σ ε : Type} [Foreign σ] {v : Leaves σ}
  (front : FrontCalls σ) (ops : Ops) (loaded : UInt8)
  (roots : Roots) (error : PS σ → Bool → Bool → Str → ε)
  (obs : Observe σ) (env : Env) (strip : Bool)

theorem pc32 (calls : Returns v) (defs : Defaults obs v)
    (valid : env = none ∨ env = some [48] ∨ env = some [49]) :
    Domain files (argv strip ["a.o","b.o"]) ∧
    ∃ s n t, First s (before σ) ∧ leaves s = v ∧
      At277 front ops loaded roots error obs env strip ["a.o","b.o"] (line strip) s n t
        (written (resumed t)) :=
  ⟨pair strip,fromDefaults front ops loaded roots error obs env calls defs (pair strip) (text strip) valid⟩

/-- A substituted path or output mode cannot be the successor of this
call. At the earlier argument, the incompatible LLVM mode produces the
actual native Err instead. -/
theorem reject {s t final : PS σ} {n : Usize} (first : First s (before σ))
    (hit : At277 front ops loaded roots error obs env strip ["a.o","b.o"] (line strip) s n t final)
    (other : PS σ) (changed : other.common.args.output ≠ (CommandWords.lit "out").val ∨
      other.common.mode ≠ .Gnu (.Executable false)) :
    ¬ Reaches obs final env other ∧
    observe front ops loaded roots error obs env (argv strip ["a.o","b.o"]) (line strip) s ≠
      ok (some (.Ok (),other,some (.next (DriverPreFinish.project obs other)))) ∧
    let bad := {resumed t with common.mode := .Lld ⟨true,true,false⟩}
    DriverOptionsFinish.finishOptions roots error bad false true =
      ok (.Err (error bad false true (toStr "-shared and -pie may not be used together")),bad) := by
  have diff : other ≠ final := by
    rintro rfl
    exact changed.elim (· hit.output) (· hit.direct.mode)
  refine ⟨fun r => diff (hit.direct.exact.mp r).2,?_,
    DriverPostOptions.conflict (pair strip) first.fresh (text strip) hit.delivered⟩
  rw [hit.run]
  intro eq
  exact diff (Prod.mk.inj (Prod.mk.inj (Option.some.inj (CommandSteps.of_ok eq))).2).1.symm

end

/-- Joint nonvacuity under the actual CommandCases interpretation. -/
theorem possible {ε : Type} (front : FrontCalls Unit) (ops : Ops) (loaded : UInt8)
    (roots : Roots) (error : PS Unit → Bool → Bool → Str → ε) (strip : Bool) :
    ∃ s n t, First s (before Unit) ∧ leaves s = ⟨(),(),(),()⟩ ∧
      At277 front ops loaded roots error DriverPreFinish.Controls.defaults none strip ["a.o","b.o"]
        (line strip) s n t (written (resumed t)) :=
  (pc32 front ops loaded roots error DriverPreFinish.Controls.defaults none strip
    (v := ⟨(),(),(),()⟩) ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl⟩ (.inl rfl)).2

private def check (strip : Bool) (env : Env) : Bool :=
  let front : FrontCalls Unit := ⟨fun _ _ _ _ => none,fun _ _ => none⟩
  let ops : Ops := ⟨fun h _ => h,fun v _ => v,fun _ _ => ([],.error "unexpected package")⟩
  let roots : Roots := ⟨fun _ _ => false,fun _ => none⟩
  let obs := DriverPreFinish.Controls.defaults
  match (do
    let s ← bald_args_state.ParseState.Insts.CoreDefaultDefault.default
    observe front ops 15 roots (fun _ _ _ _ => ()) obs env (argv strip ["a.o","b.o"]) (line strip) s).match with
  | .ok (some (.Ok (),u,some reply)) =>
    let c := DriverPreFinish.project obs u
    u.input.inputs.val.length == 2 && u.common.args.strip_all == strip &&
      u.common.args.output_explicit && c == DriverPreFinish.direct c.hash &&
      reply == (if env == some [50] then .error .incremental else .next c)
  | _ => false

#guard check false none
#guard check true none
#guard check false (some [48])
#guard check true (some [49])
#guard check false (some [50])
#guard check true (some [50])

#print axioms text
#print axioms pc32
#print axioms reject
#print axioms possible
end DriverReadyTail
