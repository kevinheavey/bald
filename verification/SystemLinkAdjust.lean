import SystemLinkResolve

/-! Options that change the outcome of symbol resolution. -/
namespace SystemLink.Resolved

/-- `--defsym` replaces any other definition. An alias becomes one more symbol
of the object that defines its target, so it moves with it. -/
def assign (r : Resolved) (d : Definition) : Result Resolved := do
  let (r,k) := match r.index[d.name]? with
    | some k => (r,k)
    | none => ({r with globals := r.globals.push {name := d.name}, index := r.index.insert d.name r.globals.size},r.globals.size)
  let (file,row) ← match d.target with
    | none => pure (r.files.size,(⟨d.name,1,0,0,.absolute,(d.value%2^64).toNat,0,0⟩ : InputSymbol))
    | some t =>
      let owner := (r.index[t]?).bind fun i => match r.globals[i]!.owner with
        | .regular f s => some (f,r.files[f]!.symbols[s]!)
        | _ => none
      let some (file,s) := owner | throw s!"--defsym {d.name}: no object defines {t}"
      pure (file,{s with name := d.name, binding := 1, visibility := 0, value := ((s.value+d.value)%2^64).toNat})
  let r := if file < r.files.size then r else
    {r with files := r.files.push ⟨"--defsym",r.machine,0,#[default],#[default],[],[],3,[],false,.empty,#[]⟩
            names := r.names.push #[none], dropped := r.dropped.push {}}
  let n := r.files[file]!.symbols.size
  return {r with
    files := r.files.modify file fun f => {f with symbols := f.symbols.push row}
    names := r.names.modify file (·.push (some k))
    globals := r.globals.modify k fun g => {g with owner := .regular file n, weak := false, regular := true}}

/-- Resolution with every option that concerns names. -/
def adjust (o : Options) (r : Resolved) : Result Resolved := do
  let r ← o.definitions.foldlM assign r
  for name in o.required do
    let found := (r.index[name]?).any fun k => r.globals[k]!.owner != .undefined
    require found s!"undefined reference to `{name}' named by --require-defined"
  let globals := r.globals.map fun g =>
    if g.owner == .undefined && (o.tolerant || o.ignored.contains g.name) then {g with strong := false} else g
  return {r with globals}

/-- The names that `adjust` turns into weak ones. -/
def overlooked (o : Options) (r : Resolved) : List String :=
  (r.globals.toList.filter fun g => g.owner == .undefined && g.strong && g.regular && o.tolerant).map (·.name)

/-- Without STB_GNU_UNIQUE, dlclose can unload the library. -/
def plain (o : Options) (f : ObjectFile) : ObjectFile :=
  if o.unique then f else
    {f with symbols := f.symbols.map fun s => if s.binding == 10 then {s with binding := 1} else s}

end SystemLink.Resolved
