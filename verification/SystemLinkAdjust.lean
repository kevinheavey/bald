import SystemLinkResolve

/-! Options that change the outcome of symbol resolution. -/
namespace SystemLink.Resolved

/-- The number of a name, which may be new. -/
def numbered (r : Resolved) (name : String) : Resolved × Nat :=
  match r.index[name]? with
  | some k => (r,k)
  | none => ({r with globals := r.globals.push {name}, index := r.index.insert name r.globals.size},r.globals.size)

/-- The symbol for a definition, and the object that gets it. A new file holds the constants. Another name for a symbol
is as visible as the symbol, but not for LLD, and has its type, but no size. -/
def meaning (lld : Bool) (r : Resolved) (d : Definition) : Result (Nat × InputSymbol) :=
  match d.target with
  | none => .ok (r.files.size,⟨d.name,1,0,0,.absolute,(d.value%2^64).toNat,0,0⟩)
  | some t =>
    let owner := (r.index[t]?).bind fun i => match r.globals[i]!.owner with
      | .regular f s => some (f,{r.files[f]!.symbols[s]! with visibility := if lld then 0 else r.globals[i]!.visibility, size := 0})
      | _ => none
    match owner with
    | none => .error s!"--defsym {d.name}: no object defines {t}"
    | some (file,s) => .ok (file,{s with name := d.name, binding := 1, value := ((s.value+d.value)%2^64).toNat})

/-- With a place for the symbol of a constant, which belongs to no object. -/
def housed (r : Resolved) (file : Nat) : Resolved :=
  if file < r.files.size then r else
    {r with files := r.files.push ⟨"--defsym",r.machine,0,#[default],#[default],[],[],3,[],false,.empty,#[],false⟩
            names := r.names.push #[none], dropped := r.dropped.push {}}

/-- Make a new symbol of a file the definition of a name. -/
def define (r : Resolved) (k file : Nat) (row : InputSymbol) : Resolved :=
  let n := r.files[file]!.symbols.size
  {r with
    files := r.files.modify file fun f => {f with symbols := f.symbols.push row}
    names := r.names.modify file (·.push (some k))
    globals := r.globals.modify k fun g => {g with owner := .regular file n, weak := false, regular := true, visibility := strict g.visibility row.visibility}}

/-- `--defsym` replaces any other definition. An alias becomes one more symbol
of the object that defines its target, so it moves with it. -/
def assign (lld : Bool) (r : Resolved) (d : Definition) : Result Resolved := do
  let (r,k) := r.numbered d.name
  let (file,row) ← meaning lld r d
  return (r.housed file).define k file row

/-- GNU ld's default script assigns these names, even if a file or --defsym defines them. It only provides the others. -/
def assignedNames : List String := ["_edata","__bss_start","_end"]

/-- Give the layout a name that files define but an assignment changes. -/
def overwrite (o : Options) (g : Global) : Global :=
  if !o.lazy && o.script.isNone && assignedNames.contains g.name && g.own then {g with owner := .layout true} else g

/-- Resolution with every option that concerns names. -/
def adjust (o : Options) (r : Resolved) : Result Resolved := do
  let r ← o.definitions.foldlM (assign o.lazy) r
  for name in o.required do
    let found := (r.index[name]?).any fun k => r.globals[k]!.owner != .undefined
    require found s!"undefined reference to `{name}' named by --require-defined"
  let globals := r.globals.map fun g =>
    -- No loader can supply a name that is hidden, so linkers don't excuse it.
    if g.owner == .undefined && (o.tolerant || o.ignored.contains g.name) && !(g.strong && g.visibility != 0) then {g with strong := false, excused := g.strong && g.regular} else overwrite o g
  return {r with globals}

/-- The names without a definition, for a message about each. -/
def overlooked (r : Resolved) : List String :=
  (r.globals.toList.filter fun g => g.owner == .undefined && g.strong && g.regular).map (·.name)

/-- Without STB_GNU_UNIQUE, dlclose can unload the library. -/
def plain (o : Options) (f : ObjectFile) : ObjectFile :=
  if o.unique then f else
    {f with symbols := f.symbols.map fun s => if s.binding == 10 then {s with binding := 1} else s}

end SystemLink.Resolved
