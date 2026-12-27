import DriverFrontRootReader
import DriverCommandRootGNU
import DriverParseFrontRead

/-! Specialize the eager root to the two actual byte arrays. Keep the
two worker observations separate, even when the parser returns the
same object twice. The origin update receives the original file index. -/
namespace LinkReference.Equivalence.DriverFrontRoot
open Aeneas Aeneas.Std
open DriverPositiveExample DriverGnuDomain DriverProductionRoot
open DriverCommandRoot (source quiet)
open DriverOptionsFinish (PS written)
open DriverParsedState (resumed)
open BaldStageCommand (First parts settings)
open bald_output_apply_types.bald_input_origin (Origin)

variable {σ ρ : Type} [bald_args.Foreign σ] [bald_output_apply_types.Foreign ρ]
  {s t : PS σ} {first : First s (DriverAfterOptions.before σ)} {strip : Bool}
  {line : Slice Str} {n : Usize} {i : BaldStage.Inner}

abbrev output (strip : Bool) (t : PS σ) :=
  settings (parts (written (resumed t))) (argv strip names)

theorem Read.stamped (h : Read first strip line n t)
    (parse : Bald.Settings → Nat → String → ByteArray → Option (Bald.Object ρ))
    (origin : Nat → Origin → Origin) (tail : LinkRoutes.Calls (Bald.Types i ρ))
    {a b : Bald.Object ρ}
    (caller : parse (output strip t) 0 "a.o" PC.first = some a)
    (callee : parse (output strip t) 1 "b.o" LinkShared.second = some b) :
    let src := source (quiet (driver first)) parse origin
    let prod := Bald.production src tail
    let os := [Bald.stamp origin 0 a,Bald.stamp origin 1 b]
    src.command PC.files (argv strip names) = some (output strip t,names) ∧
    LinkRoutes.Ideal.objects prod PC.files (argv strip names) = some os ∧
    ∃ us : Inputs (Bald.Object ρ), us.map Raw.path = names ∧
      us.map Raw.bytes = [PC.first,LinkShared.second] ∧ us.map Raw.object = os ∧
      ∀ mix, LinkRoutes.Does prod mix PC.files (argv strip names) (LinkRoutes.start prod)
        [.call .openInputs true,.call .select true,.call .parse true]
        {LinkRoutes.start prod with
          command := some (output strip t,us)
          raw := some us
          objects := some os} := by
  intro src prod os
  have eq : output strip t = DriverProductionCommand.projected strip names := h.projection
  rw [eq] at caller callee
  obtain ⟨us,order,bytes,made,rows,events⟩ :=
    DriverCommandRoot.materialize (quiet (driver first)) parse origin tail fits
      (strip := strip) (paths := names) (DriverParseFrontRead.domain strip) (by
        intro j hj data found
        change j < 2 at hj
        interval_cases j
        · have e : PC.first = data := Option.some.inj found
          subst data
          exact ⟨a,caller⟩
        · have e : LinkShared.second = data := Option.some.inj found
          subst data
          exact ⟨b,callee⟩)
  have bs : us.map Raw.bytes = [PC.first,LinkShared.second] := Option.some.inj bytes.symm
  obtain ⟨x,u,dx,px,at0⟩ := rows 0 (by decide)
  obtain ⟨y,v,dy,py,at1⟩ := rows 1 (by decide)
  have ex : PC.first = x := Option.some.inj dx
  have ey : LinkShared.second = y := Option.some.inj dy
  subst x y
  have eu := Option.some.inj (caller.symm.trans px)
  have ev := Option.some.inj (callee.symm.trans py)
  subst u v
  have same : us.map Raw.object = os := by
    apply List.ext_getElem?
    intro j
    have len : (us.map Raw.object).length = 2 := by
      rw [List.length_map,← List.length_map (f := Raw.path),order]
      rfl
    rcases j with _ | _ | j
    · exact at0
    · exact at1
    rw [List.getElem?_eq_none (by omega)]
    rfl
  refine ⟨h.root,?_,us,order,bs,same,?_⟩
  · rw [← same]; exact made
  · rw [← same,eq]; exact events

#print axioms Read.stamped
end LinkReference.Equivalence.DriverFrontRoot
