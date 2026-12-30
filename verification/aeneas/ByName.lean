import Aeneas
import Lean

/-! Instances for a translation whose foreign types and functions are arbitrary (`Foreign` and `Calls`), as an example needs them. -/
open Aeneas Aeneas.Std Result

open Lean Elab Command Meta in
/-- `by_name C Unit where | X := t … else d` is an instance of `C` for the translation. It fills in `t` for what the translation calls `X`, and `d` for all others,
so it doesn't depend on their numbers. -/
elab "by_name " cls:ident model:term " where " xs:(ppLine "| " ident " := " term)* " else " other:term : command => do
  let cname ← liftCoreM <| realizeGlobalConstNoOverload cls
  let ns := cname.getPrefix
  let mut given : Std.HashMap Name (TSyntax `term) := {}
  for x in xs do
    let id := x.raw[1]
    let some info := (← getEnv).find? (ns ++ id.getId) | throwErrorAt id "the translation has no {id}"
    let field ← liftTermElabM <| lambdaTelescope info.value! fun _ b => pure (b.getAppFn.constName?.getD .anonymous)
    if field.getPrefix != cname then throwErrorAt id "{id} is not arbitrary"
    given := given.insert (Name.mkSimple field.getString!) ⟨x.raw[3]⟩
  let fields := getStructureFields (← getEnv) cname
  let ids := fields.map fun f => mkIdent f
  let terms := fields.map fun f => given.getD f other
  elabCommand (← `(instance : $cls $model := { $[$ids:ident := $terms],* }))

/-- A value whose content doesn't matter. -/
syntax "blank" : tactic
macro_rules | `(tactic| blank) => `(tactic| first
  | exact none | exact "" | exact false | exact () | exact 0#u8 | exact 0#u16 | exact 0#u32 | exact 0#u64 | exact 0#usize | exact alloc.vec.Vec.new _
  | exact Slice.from [] (by simp) | exact ⟨[]⟩ | exact fun _ => none | (constructor! <;> blank))
