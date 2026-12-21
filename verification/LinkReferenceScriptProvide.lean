import LinkReferenceArchArchive
import LinkReferenceScriptSymbols

/-! Lower PROVIDE only after searching the actual ordered inputs.
A default may itself request another symbol. Recompute those requests
without ever letting an unused expression force an archive member. -/
namespace LinkReference.ScriptProvide
open LinkObjects LinkResolve Relr.Elf Relr.Dynamic Packing

inductive Fragment where
  | token (word : String)
  | binding (name : String) (rhs : Script.Words) (hidden conditional : Bool)

def keywords := ["HIDDEN","PROVIDE","PROVIDE_HIDDEN"]

/-- Preserve the original expression tokens. In particular a nested
ABSOLUTE or ALIGN need not end at the first closing parenthesis. -/
def pieces : Nat → Bool → Script.Words → Option (List Fragment)
  | _,false,[] => some []
  | _,true,[] | 0,_,_ => none
  | k+1,quoted,t::ts => do
    if !quoted && keywords.contains t && ts.head? == some "(" then
      let p ← Script.argument ts.tail
      let name::"="::rhs := p.left | none
      let ";"::rest := p.right | none
      guard (name != "." && name != "SIZEOF_HEADERS" && name.toList.all Script.ident &&
        (Script.literal false name).isNone && (Script.expression rhs).isSome)
      return .binding name rhs (t != "PROVIDE") (t != "HIDDEN") :: (← pieces k false rest)
    return .token t :: (← pieces k (if t == "\"" then !quoted else quoted) ts)

def offers (fs : List Fragment) := (fs.filterMap fun
  | .binding n _ _ true => some n
  | _ => none).eraseDups

/-- Only the first offer for a name can supply it. HIDDEN is unconditional.
GNU ld also localizes an existing definition named by PROVIDE_HIDDEN. -/
def render (base : LinkOptions) (fs : List Fragment) (active : List String) : LinkOptions := Id.run do
  let mut seen := []
  let mut words := #[]
  let mut hidden := base.hidden
  for f in fs do
    match f with
    | .token t => words := words.push t
    | .binding n rhs localize conditional =>
      if conditional && seen.contains n then continue
      if conditional then seen := n :: seen
      let emit := !conditional || active.contains n
      if localize && (emit || base.archiveMode == .gnu) then
        hidden := (n.toList.map Char.toNat) :: hidden
      if emit then words := ((words.push n).push "=" ++ rhs.toArray).push ";"
  return {base with script := some (String.intercalate " " words.toList),hidden}

abbrev NameReader := String → ResultOf SymbolName
structure Snapshot where
  input : Input
  files : List ByteArray

abbrev Inspect := LinkOptions → ResultOf Snapshot

def configure (symbol : NameReader) (opt : LinkOptions) (cs : List Script.Command) :
    ResultOf LinkOptions := do
  let requested ← (ScriptLayout.imports cs true).mapM symbol
  return {opt with forced := opt.forced ++ requested}

def ordinary (stages : List Sequence.Stage) (gc : Bool) (mode : ReadMode) : Inspect := fun opt => do
  let r ← Sequence.lower opt gc [] stages mode
  let members ← archiveGroup r.regular.length r.archives mode
  let (i,_,_) ← decodeWith r.regular members opt mode
  return ⟨i,r.regular ++ members⟩

def architecture (arch : Arch.Backend) (stages : List Sequence.Stage) : Inspect := fun opt => do
  let objects ← Arch.lower arch opt [] stages
  let units ← objects.indexed.mapM fun (idx,b) => Arch.reader arch opt idx b .reference
  let (i,_,_) ← assemble objects.length opt .reference units
  return ⟨i,objects⟩

def symbolKey (n : String) := key (n.toList.map Char.toNat)

def requested (i : Input) (cs : List Script.Command) (n : String) :=
  (select i).any (fun o => o.refs.any fun r => r.key == symbolKey n) ||
  (cs.flatMap ScriptLayout.expressions).any fun t => (ScriptLayout.references true t).contains n

def candidates (i : Input) (cs : List Script.Command) (fs : List Fragment) :=
  (offers fs).filter fun n => (lookup i (symbolKey n)).isNone && requested i cs n

/-- Closed archive groups are renumbered as required inputs. Keep their
bytes as well as the selected slots of the final lazy group. -/
def Snapshot.selection (s : Snapshot) :=
  (s.files,(select s.input).filter (·.fileSlot.isSome))

structure Trial where
  options : LinkOptions
  commands : List Script.Command
  snapshot : Snapshot

structure Context where
  symbol : NameReader
  base : LinkOptions
  inspect : Inspect
  fragments : List Fragment
  permanent : List Assignment

def Context.trial (ctx : Context) (active : List String) : ResultOf Trial := do
  let opt := render ctx.base ctx.fragments active
  let some cs := opt.script.bind Script.script | throw "invalid conditional script"
  let opt ← if opt.archiveMode == .gnu then pure opt else configure ctx.symbol opt cs
  let i ← ctx.inspect (ScriptSymbols.supply opt ctx.permanent)
  return ⟨opt,cs,i⟩

def Context.install (ctx : Context) (opt : LinkOptions) : ResultOf Snapshot := do
  let ds ← ScriptSymbols.declarations opt
  ctx.inspect (ScriptSymbols.supply opt (ds.map ScriptSymbols.placeholder))

/-- Installing the defaults may not change the selected physical objects.
A cycle or a change in selection is not a usable layout. -/
def settle (ctx : Context) : Nat → List String → ResultOf LinkOptions
  | 0,_ => throw "unstable script defaults"
  | fuel+1,active => do
    let t ← ctx.trial active
    let next := candidates t.snapshot.input t.commands ctx.fragments
    if active != next then return ← settle ctx fuel next
    let final ← ctx.install t.options
    need (decide (t.snapshot.selection = final.selection)) "defaults change input selection"
    return t.options

def prepare (symbol : NameReader) (base : LinkOptions) (inspect : Inspect) : ResultOf LinkOptions := do
  let some src := base.script | return base
  let some ts := Script.layoutTokens src | throw "unsupported script"
  if !ts.any keywords.contains then
    let some cs := Script.script src | throw "unsupported script"
    return ← configure symbol base cs
  let some fs := pieces (ts.length+1) false ts | throw "invalid script assignment"
  let names := offers fs
  -- Even dormant assignments must be valid in this position.
  let _ ← ScriptSymbols.declarations (render base fs names)
  let plain := render base fs []
  let ds ← ScriptSymbols.declarations plain
  -- GNU searches archives for the unconditional assignments only.
  -- A fallback expression runs after that search. It can use another
  -- default, but cannot introduce a new archive root on its own.
  let base ← if base.archiveMode == .gnu then do
      let some cs := plain.script.bind Script.script | throw "unsupported script"
      let names := (ScriptLayout.imports cs true).filter fun s => !names.contains s
      let roots ← names.mapM symbol
      pure {base with forced := base.forced ++ roots}
    else pure base
  let ctx := Context.mk symbol base inspect fs (ds.map ScriptSymbols.placeholder)
  settle ctx (names.length+2) []

end LinkReference.ScriptProvide
