import SystemLinkHash
import Lean

/-! `cbv` can't evaluate a match on an array of one element. Two functions that read ELF files have one. Here they get an equation with a match on a
list, and `cbv` uses that. -/
namespace EvaluateMatch
open Lean Elab Command Term Meta

theorem info_match {β : Type} (xs : Array Relr.Elf.Objects.Section) (f : Relr.Elf.Objects.Section → β) (g : Array Relr.Elf.Objects.Section → β) :
    Relr.Elf.Format.readInfo.match_6 (motive := fun _ => β) xs f g = match xs.toList with | [x] => f x | _ => g xs := by
  rcases xs with ⟨xs⟩
  rcases xs with _ | ⟨x,_ | ⟨y,ys⟩⟩ <;> rfl
theorem rows_match {β : Type} (xs : Array (Nat × Relr.Elf.Objects.Section)) (f : Nat → Relr.Elf.Objects.Section → β) (g : Array (Nat × Relr.Elf.Objects.Section) → β) :
    SystemLink.Hash.rows.match_4 (motive := fun _ => β) xs f g = match xs.toList with | [(i,s)] => f i s | _ => g xs := by
  rcases xs with ⟨xs⟩
  rcases xs with _ | ⟨x,_ | ⟨y,ys⟩⟩ <;> rfl

/-- `rewritten x := f with m by h` defines `x` as the function `f` with the right side of `h` in place of the match `m`, and `x_is` says that they are equal. -/
elab "rewritten " x:ident " := " f:ident " with " m:ident " by " h:ident : command => liftTermElabM do
  let name := (← getCurrNamespace) ++ x.getId
  let c ← realizeGlobalConstNoOverload f
  let m := m.getId
  let h ← realizeGlobalConstNoOverload h
  lambdaTelescope (← getConstInfo c).value! fun xs body => do
    let some whole := body.find? fun t => t.isApp && t.appFn!.isConstOf m | throwError "no such match"
    withLocalDeclD `m (← inferType whole) fun new => do
      let changed := body.replace fun t => if t == whole then some new else none
      -- All arguments of the match but its type.
      let same ← forallTelescope (← inferType whole) fun ys β => do mkLambdaFVars ys (← mkAppOptM h #[some β,some ys[0]!,some ys[1]!,some ys[2]!])
      let equal ← forallTelescope (← inferType whole) fun ys _ => do
        let mut p := (same.beta ys)
        for y in ys.reverse do p ← mkFunExt (← mkLambdaFVars #[y] p)
        return p
      let some (_,_,list) := (← inferType equal).eq? | throwError "not an equation"
      let e := mkAppN (mkConst c) xs
      let v ← mkLambdaFVars xs (← Core.betaReduce (changed.replaceFVar new list))
      addDecl (.defnDecl {name,levelParams := [],type := ← inferType v,value := v,hints := .abbrev,safety := .safe})
      enableRealizationsForConst name
      let p ← mkLambdaFVars xs (← mkExpectedTypeHint (← mkCongrArg (← mkLambdaFVars #[new] changed) equal) (← mkEq e (mkAppN (mkConst name) xs)))
      addDecl (.thmDecl {name := name.appendAfter "_is",levelParams := [],type := ← mkForallFVars xs (← mkEq e (mkAppN (mkConst name) xs)),value := p})
rewritten readInfo := Relr.Elf.Format.readInfo with Relr.Elf.Format.readInfo.match_6 by info_match
rewritten rows := SystemLink.Hash.rows with SystemLink.Hash.rows.match_4 by rows_match
attribute [cbv_eval] readInfo_is rows_is
end EvaluateMatch
