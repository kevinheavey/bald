module
public import ResolveTarget.Types
@[expose] public section
open Aeneas Aeneas.Std Result

def core.option.Option.Insts.CoreCloneClone.clone {T : Type _} (inst : core.clone.Clone T)
    (x : Option T) : Result (Option T) := do
  match x with
  | none => ok none
  | some y =>
    let value ← inst.clone y
    ok (some value)

def core.option.Option.impl.or {T : Type _} (x y : Option T) : Result (Option T) :=
  ok (x.or y)
