module
public meta import Lean
meta import all Lean.Meta.Match.Match
meta import all Lean.Meta.Constructions.SparseCasesOn

/-!
Check several Lean files in one process, each as if it imported the ones before it.
Importing Aeneas takes about a second, which this spends once.

`#check_files "A" "B?" "C~" #unused "C:theorem"` checks `A.lean`, `B.lean` and
`C.lean`. Each has its own options, namespaces and local attributes, but not
its own private names. `A!` is instead an imported module. `?` keeps the declarations of a file from the ones after
it, and `~` lets a file have warnings. Checking stops at the first file with
an error, with the message `stopped at NAME`.

Without an error, it then prints a line `unused C:theorem FILE FIRST LAST` for every
theorem of these files that the named one uses neither directly nor through
another one, with the lines of its declaration. With `#unused`, a file may also
use only declarations of the files that it imports.

`#returns "Gen" #models "f"` after that is about the translations `Gen` with models of foreign functions. A model can say that
its function always fails, for one that no proved call reaches. If one reaches it after all, then a theorem about the caller
that assumes that it returns says nothing. This prints `never FILE:THEOREM FUNCTION MODEL` for each theorem of the files whose
statement mentions a function that fails on every path because of a model, and `partly` for one that can reach such a model, or
a function that Aeneas's library leaves out. It prints `unfinished FUNCTION` if it takes too long to find out.
-/

open Lean Elab Command

public meta section
namespace AeneasChain

/-- The constants that `info` mentions, with those of its proof. -/
def mentioned (info : ConstantInfo) : Array Name :=
  info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

/-- The lines of each theorem that `root` does not rest on. -/
def unusedBy (env : Environment) (home : NameMap Name) (own : Array (Name × Name)) (root : Name) :
    CommandElabM (Array (Name × Nat × Nat)) := do
  let mut used : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if used.contains n || !home.contains n then continue
    used := used.insert n
    if let some info := env.find? n then todo := todo ++ mentioned info
  let mut needed : Array (Name × Nat × Nat) := #[]
  let mut unused : Array (Name × Nat × Nat) := #[]
  for (n, file) in own do
    let some r ← findDeclarationRanges? n | continue
    let entry := (file, r.range.pos.line, r.range.endPos.line)
    if used.contains n || !(env.find? n matches some (.thmInfo _)) then
      needed := needed.push entry
    else if !unused.contains entry then
      unused := unused.push entry
  -- One command can declare several constants.
  return unused.filter fun (file, first, last) =>
    !needed.any fun (m, a, b) => m == file && a ≤ last && first ≤ b

/-- Forget what Lean reuses inside a file and builds again in the next one. A proof can
depend on whether the `match` of its statement is the one of the code. -/
def forget (env : Environment) : Environment :=
  let env := Meta.Match.matcherExt.setState env {}
  let env := Meta.sparseCasesOnCacheExt.setState (log := .unlogged) env {}
  Meta.auxLemmasExt.setState env {}

section Returns
open Meta

/-- The translations, the models by name, and for each constant that was looked at the model for which it always fails.
A function that always panics by itself has the anonymous name. -/
structure Known where
  translated : NameSet
  models : NameSet
  seen : NameMap (Option Name) := {}

abbrev M := StateT Known MetaM

/-- The field of an instance that a method call names. -/
def field? (e : Expr) : MetaM (Option Expr) := do
  let e := e.headBeta
  let get (struct : Expr) (i : Nat) (rest : Array Expr) : MetaM (Option Expr) := do
    let s ← whnf struct
    let .const c _ := s.getAppFn | return none
    let some (.ctorInfo info) := (← getEnv).find? c | return none
    let some value := s.getAppArgs[info.numParams + i]? | return none
    return some (value.beta rest)
  match e.getAppFn with
  | .proj _ i s => get s i e.getAppArgs
  | .const c _ =>
    let some info ← getProjectionFnInfo? c | return none
    let args := e.getAppArgs
    let some s := args[info.numParams]? | return none
    get s info.i (args.extract (info.numParams + 1) args.size)
  | _ => return none

/-- The first model among the reasons, if there is one for each branch. -/
def every (found : Array (Option Name)) : Option Name :=
  if found.isEmpty || found.any (·.isNone) then none else
    some ((found.filterMap id |>.find? (!·.isAnonymous)).getD .anonymous)

mutual
/-- Why this computation never returns a value. -/
partial def fails (e : Expr) : M (Option Name) := do
  let e := e.consumeMData.headBeta
  match e with
  | .lam .. => lambdaTelescope e fun _ b => fails b
  | .letE _ _ v b _ => fails (b.instantiate1 v)
  | _ =>
  let args := e.getAppArgs
  let at_ (i : Nat) : M (Option Name) := match args[i]? with
    | some a => fails a
    | none => return none
  if let .const c _ := e.getAppFn then
    match c with
    | `Aeneas.Std.Result.fail | `Aeneas.Std.Result.div => return some .anonymous
    | `Bind.bind => return (← at_ 4) <|> (← at_ 5)
    | `Aeneas.Std.bind => return (← at_ 2) <|> (← at_ 3)
    | `Aeneas.Std.uncurry => return ← at_ 3
    | `Aeneas.Std.loop => return ← at_ 2
    | `ite | `dite => return every #[← at_ 3,← at_ 4]
    | _ => pure ()
    if let some m ← matchMatcherApp? e (alsoCasesOn := true) then
      return every (← m.alts.mapM fails)
  if let some value ← field? e then return ← fails value
  if let .const c _ := e.getAppFn then if (← get).translated.contains c then return ← never c
  return none

/-- The same for a function of a translation. -/
partial def never (c : Name) : M (Option Name) := do
  if let some known := (← get).seen.find? c then return known
  modify fun s => { s with seen := s.seen.insert c none }
  let some info := (← getEnv).find? c | return none
  let some value := info.value? | return none
  let value ← if value.getUsedConstants.any (`Lean.Order).isPrefixOf then
      match ← getUnfoldEqnFor? c (nonRec := true) with
      | some eqn => pure <| (← forallTelescope (← getConstInfo eqn).type fun xs t => do
          let some (_,_,r) := t.eq? | return value
          mkLambdaFVars xs r)
      | none => pure value
    else pure value
  let mut why ← try fails value catch _ => pure none
  if why.isSome && (← get).models.contains c then why := some c
  modify fun s => { s with seen := s.seen.insert c why }
  return why
end

/-- The constants of `home` that a statement rests on, through the definitions of the proofs. -/
partial def mentions (env : Environment) (translated : NameSet) (home : NameSet) (type : Expr) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := type.getUsedConstants
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || !(translated.contains n || home.contains n) then continue
    seen := seen.insert n
    if translated.contains n then continue
    match env.find? n with
    | some (.inductInfo i) =>
      todo := todo ++ i.type.getUsedConstants
      for c in i.ctors do if let some info := env.find? c then todo := todo ++ info.type.getUsedConstants
    | some (.defnInfo d) => todo := todo ++ d.type.getUsedConstants ++ d.value.getUsedConstants
    | _ => pure ()
  return seen

/-- The functions of `lacking` that this one can run. This also follows the instances and closures that it hands on. -/
partial def reached (env : Environment) (translated lacking : NameSet) (from_ : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  let mut todo := #[from_]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || !translated.contains n then continue
    seen := seen.insert n
    if lacking.contains n then found := found.insert n
    if let some value := (env.find? n).bind (·.value?) then todo := todo ++ value.getUsedConstants
  return found

/-! Aeneas's library can also leave out what a function does. It then fails with `undef`, always. A trait method can do so for some types only:
an iterator that has no `size_hint` in the library gets one that fails. No name tells such a method from others, so this resolves each
call to its instance, also inside functions that get the instance from their caller. -/

/-- Whether this value is `undef` for all arguments. -/
partial def undefined (e : Expr) : MetaM Bool := do
  let e := e.consumeMData.headBeta
  if e.isLambda then return ← lambdaTelescope e fun _ b => undefined b
  let some error := e.getAppArgs[1]? | return false
  return e.isAppOf `Aeneas.Std.Result.fail && error.isConstOf `Aeneas.Std.Error.undef

/-- What the library leaves out: functions, and methods of some instances. -/
structure Gaps where
  functions : NameSet := {}
  methods : NameSet := {}
  /-- The traits with such a method, and those that lead to one of them. -/
  traits : NameSet := {}
  /-- The constants that lead to one of these functions or methods. -/
  leads : NameMap Bool := {}
  /-- What was found in functions with given instances. -/
  found : Std.HashMap Expr NameSet := {}

abbrev GapM := StateT Gaps MetaM

/-- Whether this constant can call something that the library leaves out for some type. -/
partial def leadsTo (c : Name) : GapM Bool := do
  let s ← get
  if s.functions.contains c || s.methods.contains c then return true
  if let some known := s.leads.find? c then return known
  modify fun s => { s with leads := s.leads.insert c false }
  let some value := (← getEnv).find? c |>.bind (·.value?) | return false
  let mut leads := false
  for used in value.getUsedConstants do if ← leadsTo used then leads := true
  modify fun s => { s with leads := s.leads.insert c leads }
  return leads

/-- Look through the library and the translation, where `models` always fail. -/
def findGaps (translated : Array Name) (models : NameSet) : MetaM Gaps := do
  let env ← getEnv
  let mut gaps : Gaps := { functions := models }
  let mut structures := #[]
  let mut defined := #[]
  for h : i in [0:env.header.moduleNames.size] do
    unless `Aeneas.Std |>.isPrefixOf env.header.moduleNames[i] do continue
    for c in env.header.moduleData[i]!.constNames do
      if c.isInternalDetail then continue
      match env.find? c with
      | some (.inductInfo _) => if isStructure env c then structures := structures.push c
      | some (.defnInfo d) =>
        defined := defined.push d.value
        if d.value.getUsedConstants.contains `Aeneas.Std.Error.undef then
          if ← undefined d.value then gaps := { gaps with functions := gaps.functions.insert c }
      | _ => pure ()
  for n in translated do
    if n.isInternalDetail then continue
    if let some (.defnInfo d) := env.find? n then defined := defined.push d.value
  for value in defined do
    unless value.getUsedConstants.any fun c => c == `Aeneas.Std.Error.undef || gaps.functions.contains c do continue
    let functions := gaps.functions
    let methods ← lambdaTelescope value fun _ b => do
      let .const f _ := b.getAppFn | return #[]
      let some (.ctorInfo info) := env.find? f | return #[]
      unless isStructure env info.induct do return #[]
      let names := getStructureFields env info.induct
      let mut found := #[]
      for h : k in [0:names.size] do
        let some value := b.getAppArgs[info.numParams + k]? | continue
        if value.getAppFn.constName?.any functions.contains || (← undefined value) then found := found.push (info.induct,info.induct ++ names[k])
      return found
    for (trait_,method) in methods do
      gaps := { gaps with methods := gaps.methods.insert method, traits := gaps.traits.insert trait_ }
  structures := structures ++ translated.filter (isStructure env ·)
  repeat
    let before := gaps.traits
    for c in structures do
      if gaps.traits.contains c then continue
      let some (.inductInfo i) := env.find? c | continue
      for f in i.ctors do
        if ((env.find? f).map (·.type.getUsedConstants)).getD #[] |>.any gaps.traits.contains then
          gaps := { gaps with traits := gaps.traits.insert c }
    if gaps.traits.size == before.size then break
  return gaps

/-- Whether `e` mentions a constant that leads to a gap. Most code does not. -/
def mayLack (e : Expr) : GapM Bool := do
  for c in e.getUsedConstants do if ← leadsTo c then return true
  return false

/-- What the library leaves out of the calls in `e`. -/
partial def gapsOf (e : Expr) : GapM NameSet := do
  let join (a b : NameSet) := b.foldl (·.insert ·) a
  unless ← mayLack e do return {}
  let e := e.consumeMData.headBeta
  let isInstance (type : Expr) : GapM Bool := do
    return (← whnfR type).getAppFn.constName?.any (← get).traits.contains
  match e with
  | .lam .. => return ← lambdaTelescope e fun _ b => gapsOf b
  | .letE x t v b _ =>
    if ← isInstance t then return ← gapsOf (b.instantiate1 v)
    return join (← gapsOf v) (← withLetDecl x t v fun y => gapsOf (b.instantiate1 y))
  | .proj .. | .app .. | .const .. => pure ()
  | _ => return {}
  let mut found : NameSet := {}
  let s ← get
  -- An instance only matters where one of its methods is called.
  for a in e.getAppArgs do
    if ← mayLack a then
      unless ← isInstance (← inferType a) do found := join found (← gapsOf a)
  let .const c _ := e.getAppFn | do
    if let some value ← field? e then return join found (← gapsOf value)
    return found
  if s.functions.contains c then return found.insert c
  if s.methods.contains c then
    let some value ← field? e | return found
    if value.getAppFn.constName?.any s.functions.contains || (← undefined value) then
      let some info ← getProjectionFnInfo? c | return found
      let owner := e.getAppArgs[info.numParams]!.getAppFn.constName?
      return found.insert <| (owner.getD .anonymous) ++ .mkSimple c.getString!
    return join found (← gapsOf value)
  unless ← leadsTo c do return found
  if (← getProjectionFnInfo? c).isSome then
    let some value ← field? e | return found
    return join found (← gapsOf value)
  -- Only what the instances say can differ from what the function has by itself.
  let mut known := #[]
  for a in e.getAppArgs do
    let type ← whnfR (← inferType a)
    if type.isSort then known := known.push a
    else if let .const t _ := type.getAppFn then
      if s.traits.contains t && !a.isFVar then known := known.push a
  if known.all fun a => a.isSort || !(a.getAppFn.isConst) then return found
  let key := mkAppN (.const c []) known
  if let some old := s.found[key]? then return join found old
  let some value ← delta? e.consumeMData | return found
  let inner ← gapsOf value.headBeta
  modify fun s => { s with found := s.found.insert key inner }
  return join found inner

/-- Print the theorems of `proofs` that mention a function of `translated` which never returns because of one of these models. -/
def reportReturns (translated : Array Name) (proofs : Array (Name × Name)) (items : Array String) : MetaM Unit := do
  let env ← getEnv
  let items := NameSet.ofArray (items.map String.toName)
  -- The first part of a name is the namespace of the translated crate.
  let models := translated.filter fun n => items.contains (n.components.drop 1 |>.foldl (· ++ ·) .anonymous)
  let isTranslated := NameSet.ofArray translated
  let mut known : Known := { translated := isTranslated, models := NameSet.ofArray models }
  let mut bad : NameMap Name := {}
  for n in translated do
    if n.isInternalDetail || !(env.find? n matches some (.defnInfo _)) then continue
    let (why, next) ← (never n).run known
    known := next
    if let some m := why then unless m.isAnonymous do bad := bad.insert n m
  -- Nothing calls a hash function: the models of hash maps are lists.
  let stop := NameSet.ofArray <| models.filter fun m => bad.contains m && !(m.toString.splitOn "Hash").length > 1 && !(m.toString.splitOn "Fmt").length > 1
  let mut gaps ← withCurrHeartbeats <| tryCatchRuntimeEx (findGaps translated stop) fun _ => do
    IO.println "unfinished all"
    return { functions := stop }
  let mut left : NameMap NameSet := {}
  for n in translated do
    if n.isInternalDetail then continue
    let some (.defnInfo d) := env.find? n | continue
    -- Whoever calls a method of an instance counts, not the instance.
    if stop.contains n || (← forallTelescope d.type fun _ t => return t.getAppFn.constName?.any gaps.traits.contains) then continue
    let look : MetaM (Option (NameSet × Gaps)) := do return some (← (gapsOf d.value).run gaps)
    let some (found,next) ← withCurrHeartbeats <| tryCatchRuntimeEx look fun _ => pure none
      | IO.println s!"unfinished {n}"
    gaps := next
    unless found.isEmpty do left := left.insert n found
  let home := NameSet.ofArray (proofs.map (·.1))
  for (n, file) in proofs do
    let some (.thmInfo t) := env.find? n | continue
    if n.isInternalDetail then continue
    for f in mentions env isTranslated home t.type do
      if let some m := bad.find? f then IO.println s!"never {file}:{privateToUserName n} {f} {m}"
      else
        for g in reached env isTranslated (NameSet.ofList (left.toList.map (·.1))) f do
          for m in (left.find? g).getD {} do IO.println s!"partly {file}:{privateToUserName n} {g} {m}"

def libraries : List Name := [`Init,`Std,`Lean,`Mathlib,`Batteries,`Aeneas,`Aesop,`Qq]

/-- What the size of a pointer decides. -/
def platforms : List Name := [`System.Platform.numBits,`Aeneas.Std.Usize.max,`Aeneas.Std.Usize.numBits,`Aeneas.Std.UScalar.max]

/-- Hypotheses that an example may keep, since Lean can neither prove nor refute them. A theorem that assumes nothing else counts as
one without hypotheses. Each needs a reason here:
- `Different` says that some types are not the same one, such as `Ehdr` and `Shdr`. They are declared separately, but Lean allows that two types with
  equally many values are equal. The example needs it because its made-up `cast` reads bytes in a way that depends on the type.
  Stream 121 replaces it after the next pin of Aeneas. -/
def accepted : List Name := [`bald_dynamic.Different,`bald_input_parse.Sample.Different]

/-- Whether values of this type carry proofs: then there may be none. -/
def carries (env : Environment) (n : Name) : MetaM Bool := do
  let some (.inductInfo i) := env.find? n | return false
  let [c] := i.ctors | return false
  forallTelescope (← getConstInfo c).type fun xs _ => xs.anyM fun x => do isProp (← inferType x)

/-- Why a hypothesis is more than a run that returns, a range or a comparison of numbers: a word for each such part. -/
partial def reasons (ours : Name → Bool) (type : Expr) : MetaM (Array String) := do
  let type := type.consumeMData.headBeta
  if type.isForall then return #["quantifier"]
  let .const c _ := type.getAppFn | return #["other"]
  let args := type.getAppArgs
  let numbers := [`Nat,`Int,`Aeneas.Std.UScalar,`Aeneas.Std.IScalar,`Aeneas.Std.Usize]
  let number (e : Expr) : MetaM Bool := do
    let t ← whnfR (← inferType e)
    return numbers.any (t.getAppFn.isConstOf ·)
  match c, args with
  | `And, #[a,b] => return (← reasons ours a) ++ (← reasons ours b)
  | `Eq, #[_,a,b] =>
    if a.isAppOf `Aeneas.Std.Result.ok || b.isAppOf `Aeneas.Std.Result.ok then return #[]
    if ← number a then return #[]
    return #["equation"]
  | `Ne, #[_,a,_] => if ← number a then return #[] else return #["equation"]
  | `Not, #[a] => reasons ours a
  | `LT.lt, #[_,_,a,_] | `LE.le, #[_,_,a,_] | `GT.gt, #[_,_,a,_] | `GE.ge, #[_,_,a,_] =>
    if ← number a then return #[] else return #["order"]
  | `Exists, _ => return #["quantifier"]
  | _, _ => return #[(if ours c then "own:" else "library:") ++ (privateToUserName c).toString]

/-- Whether a hypothesis says that a function returns for fixed values, `f 1 [2] = ok y`. An example has to prove that, since the function may fail
there: one with a model of its own does if that model has no answer. The threads of a pool may vary. -/
partial def assumesRun (type : Expr) : MetaM Bool := do
  let type := type.consumeMData.headBeta
  let args := type.getAppArgs
  let fixed (e : Expr) : MetaM Bool := do
    if e.isAppOf `Aeneas.Std.Result.ok || !(← whnfR (← inferType e)).isAppOf `Aeneas.Std.Result then return false
    (collectFVars {} (← instantiateMVars e)).fvarIds.allM fun x => return (← x.getType).isAppOf `bald_par.Par
  match type.getAppFn.constName?, args with
  | some `And, #[a,b] => assumesRun a <||> assumesRun b
  | some `Exists, #[_,p] => lambdaTelescope p fun _ b => assumesRun b
  | some `Eq, #[_,a,b] =>
    if b.isAppOf `Aeneas.Std.Result.ok then fixed a else if a.isAppOf `Aeneas.Std.Result.ok then fixed b else return false
  | _, _ => return false

/-- Whether this says something only under a condition, also inside our own definitions and structures: `∀ x, P x → Q x`.
A theorem that proves it may use another one under that condition only, which does not show that anything meets it. -/
partial def conditional (ours : Name → Bool) (e : Expr) (depth : Nat := 8) : MetaM Bool := do
  let depth + 1 := depth | return true
  forallTelescope e fun xs e => do
    for x in xs do
      if (← x.fvarId!.getBinderInfo) != .instImplicit && (← isProp (← inferType x)) then return true
    let e := e.consumeMData.headBeta
    let .const c us := e.getAppFn | return false
    let args := e.getAppArgs
    if [`And,`Or,`Iff].contains c then return ← args.anyM (conditional ours · depth)
    if c == `Exists then return ← lambdaTelescope args[1]! fun _ b => conditional ours b depth
    unless ours c do return false
    match (← getEnv).find? c with
    | some (.defnInfo _) => match ← delta? e with
      | some e => conditional ours e depth
      | none => return false
    | some (.inductInfo i) => i.ctors.anyM fun c => do
      let type ← instantiateForall ((← getConstInfo c).instantiateTypeLevelParams us) (args.extract 0 i.numParams)
      forallTelescope type fun xs _ => xs.anyM fun x => do
        let type ← inferType x
        return i.ctors.length > 1 || ((← isProp type) && (← conditional ours type depth))
    | _ => return false

/-- What a theorem assumes: `closed` without a hypothesis, `inner` if what it proves has a condition inside, and otherwise `open` with the reasons why its hypotheses could contradict
each other. `shared` says that two of them are about one value, and `run` that one is a run of fixed values. A value of a type of ours that carries proofs is a hypothesis too. -/
def assumptions (ours : Name → Bool) (type : Expr) : MetaM (String × Array String × String) :=
  forallTelescope type fun xs result => do
    let env ← getEnv
    let mut found := #[]
    let mut count := 0
    let mut about : Array Expr := #[]
    let mut shared := false
    for x in xs do
      let type ← inferType x
      let head := type.getForallBody.getAppFn.constName?.getD .anonymous
      if ← isProp type then
        -- Assuming that the platform has 64 bits is no hypothesis: nothing proves or refutes it.
        if !type.hasFVar && type.getUsedConstants.any (platforms.contains ·) then continue
        if type.isConst && accepted.contains type.constName! then continue
        if (← x.fvarId!.getBinderInfo) == .instImplicit && !ours head then continue
        count := count + 1
        found := found ++ (← reasons ours type)
        if ← assumesRun type then found := found.push "run"
        for y in xs do
          if type.containsFVar y.fvarId! then
            let t ← inferType y
            if t.isForall || t.isSort || (← isProp t) || (← y.fvarId!.getBinderInfo) == .instImplicit then continue
            if about.contains y then shared := true else about := about.push y
      else if ours head then
        if ← carries env head then
          count := count + 1
          found := found.push s!"data:{privateToUserName head}"
    if shared then found := found.push "shared"
    let inner ← if count == 0 then conditional ours result else pure false
    let result := (result.getAppFn.constName?.map privateToUserName).getD .anonymous
    return (if count == 0 then if inner then "inner" else "closed" else "open",found.toList.eraseDups.toArray,result.toString)

/-- How many arguments of a theorem supply its hypotheses: all up to the last proposition. -/
def supplied (c : Name) : MetaM Nat := do
  let some info := (← getEnv).find? c | return 0
  forallTelescope info.type fun xs _ => do
    let mut last := 0
    for h : i in [0:xs.size] do if ← isProp (← inferType xs[i]) then last := i + 1
    return last

/-- How many hypotheses each constant needs, those to look for, whether an expression has one of these, the expressions seen below which
last variable, and the constants found. -/
structure Applied where
  needs : NameMap Nat := {}
  wanted : NameSet := {}
  has : Std.HashMap Expr Bool := {}
  seen : Std.HashSet (Option FVarId × Expr) := {}
  names : NameSet := {}

abbrev AppliedM := StateRefT Applied MetaM

partial def Applied.mentions (e : Expr) : AppliedM Bool := do
  match e with
  | .const c _ => return (← get).wanted.contains c
  | .app .. | .lam .. | .forallE .. | .letE .. | .mdata .. | .proj .. =>
    if let some known := (← get).has[e]? then return known
    let found ← match e with
      | .app f a => mentions f <||> mentions a
      | .lam _ t b _ | .forallE _ t b _ => mentions t <||> mentions b
      | .letE _ t v b _ => mentions t <||> mentions v <||> mentions b
      | .mdata _ b | .proj _ _ b => mentions b
      | _ => pure false
    modify fun s => { s with has := s.has.insert e found }
    return found
  | _ => return false

/-- Find the constants to which a proof hands all hypotheses, none of which rests on something that the proof itself assumes, as `h` in
`fun h => ...`. `vars` are the variables around `e`, each with whether it is such an assumption. The theorem's own hypotheses are not, and
neither is what the proof takes apart, as in `obtain ⟨x,h⟩ := there`, or has shown, as with `have`, unless that rests on an assumption. -/
partial def applied (vars : Array (Expr × Bool)) (e : Expr) : AppliedM Unit := do
  unless ← Applied.mentions e do return
  let place := (if e.hasLooseBVars then vars.back?.map (·.1.fvarId!) else none,e)
  if (← get).seen.contains place then return
  modify fun s => { s with seen := s.seen.insert place }
  let rests (e : Expr) : Bool := e.hasLooseBVars && (List.range vars.size).any fun i => vars[vars.size-1-i]!.2 && e.hasLooseBVar i
  let take (c : Name) (args : Array Expr) : AppliedM Unit := do
    let s ← get
    if s.wanted.contains c && !s.names.contains c && (s.needs.find? c).getD 0 ≤ args.size && !args.any rests then
      modify fun s => { s with names := s.names.insert c }
  -- Go below binders. Something supplies the first `values.length`, and all of them if `taken` says whether that rests on an assumption.
  let rec under (vars : Array (Expr × Bool)) (e : Expr) (values : List Bool) (taken : Option Bool) : AppliedM Unit := do
    match e with
    | .lam x t b i =>
      let t := t.instantiateRev (vars.map (·.1))
      withLocalDecl x i t fun y => do
        let rest ← match values.head? <|> taken with
          | some rest => pure rest
          | none => if i == .instImplicit then pure false else isProp t
        under (vars.push (y,rest)) b values.tail taken
    | .mdata _ e => under vars e values taken
    | _ => applied vars e
  match e with
  | .lam .. => under vars e [] none
  | .letE x t v b _ =>
    applied vars v
    let all := vars.map (·.1)
    withLetDecl x (t.instantiateRev all) (v.instantiateRev all) fun y => applied (vars.push (y,rests v)) b
  | .mdata _ e | .proj _ _ e => applied vars e
  | .const c _ => take c #[]
  | .app .. =>
    let args := e.getAppArgs
    let f := e.getAppFn
    if f.isLambda then
      args.forM (applied vars)
      return ← under vars f (args.toList.map rests) none
    let mut single : Option Nat := none
    if let .const c _ := f then
      take c args
      if let some m ← getMatcherInfo? c then
        if m.numAlts == 1 then single := some m.getFirstAltPos
      else if c.isStr && ["casesOn","rec","recOn"].contains c.getString! then
        if let some (.inductInfo i) := (← getEnv).find? c.getPrefix then
          if i.ctors.length == 1 && !i.isRec then
            single := some (i.numParams + 1 + (if c.getString! == "rec" then 0 else i.numIndices + 1))
      else if c == `Exists.elim then single := some 4
    else applied vars f
    for h : k in [0:args.size] do
      if single == some k then under vars args[k] [] (some ((args.eraseIdx! k).any rests)) else applied vars args[k]
  | _ => return

/-- The constants among `used` that need no hypotheses, or that this theorem or definition hands all of them. -/
def appliedBy (info : ConstantInfo) (used : Array Name) (needs : NameMap Nat) : MetaM (Array Name × NameMap Nat) := do
  let mut needs := needs
  for c in used do unless needs.contains c do needs := needs.insert c (← supplied c)
  let wanted := used.filter fun c => (needs.find? c).getD 0 > 0
  let some value := info.value? (allowOpaque := true) | return (used,needs)
  let ((),found) ← (forallBoundedTelescope info.type info.type.getNumHeadForalls fun xs _ => do
    applied #[] (value.beta xs) : AppliedM Unit).run { needs, wanted := NameSet.ofArray wanted }
  return (used.filter fun c => (needs.find? c).getD 0 == 0 || found.names.contains c,needs)

/-- One line for each theorem and definition of the proofs, for the graph of what rests on what: its name and file, `closed` or `open`
for a theorem and `def` otherwise, the constants of the proofs that its proof or value uses, what it assumes and the predicate that it proves. -/
def writeGraph (home : NameMap Name) (own : Array (Name × Name)) (path : String) : MetaM Unit := do
  let env ← getEnv
  let mut lines := #[]
  let mut needs : NameMap Nat := {}
  -- The modules of this repository have simple names, unlike nearly all of the libraries.
  let source? (m : Name) : Option Name := home.find? m <|> do
    let module := env.header.moduleNames[(← env.getModuleIdxFor? m)]!
    if module.isAtomic && !libraries.contains module then some module else none
  for (n, file) in own do
    let some info := env.find? n | continue
    let (kind,why,result) ← match info with
      | .thmInfo t => assumptions (fun m => (source? m).isSome) t.type
      | .defnInfo _ | .opaqueInfo _ => pure ("def",#[],"")
      | _ => continue
    let value := ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    let used := value.filter fun m => m != n && (source? m).isSome
    let (direct,known) ← appliedBy info used needs
    needs := known
    lines := lines.push <| "\t".intercalate [(privateToUserName n).toString,file.toString,kind,
      " ".intercalate (used.toList.map fun m => s!"{(source? m).getD .anonymous}:{privateToUserName m}"),
      " ".intercalate why.toList,result," ".intercalate (direct.toList.map fun m => s!"{(source? m).getD .anonymous}:{privateToUserName m}")]
  IO.FS.writeFile path ("\n".intercalate lines.toList ++ "\n")

end Returns

syntax (name := checkFiles) "#check_files " str+ (" #unused " str*)? (" #returns " str+ " #models " str*)? (" #graph " str)? : command

@[command_elab checkFiles]
def elabCheckFiles : CommandElab := fun stx => do
  let strings (stx : Syntax) := stx.getArgs.filterMap (·.isStrLit?)
  let report := !stx[2].isNone
  let extensions ← scopedEnvExtensionsRef.get
  let mut env ← getEnv
  let mut home : NameMap Name := {}
  let mut own : Array (Name × Name) := #[]
  let mut visible : NameMap NameSet := {}
  for arg in strings stx[1] do
    if arg.endsWith "!" then
      let name := (arg.dropEnd 1).toName
      let some i := env.getModuleIdx? name | throwError "{name} is not imported"
      for n in env.header.moduleData[i]!.constNames do
        home := home.insert n name
        own := own.push (n, name)
      continue
    let name := (arg.dropEndWhile fun c => c == '?' || c == '~').toString
    let path := s!"{name}.lean"
    let input := Parser.mkInputContext (← IO.FS.readFile path) path
    let (header, state, _) ← Parser.parseHeader input
    -- This linter finds declarations by line, and so also those of the files before.
    let options := ({} : Options).setBool `warningAsError (!arg.endsWith "~") |>.setBool `linter.dupNamespace false
    let start := mkState (extensions.foldl (fun env ext => ext.pushScope env) env) {} options
    let done := (← IO.processCommands input state start).commandState
    for message in done.messages.toList do
      IO.print (← message.toString)
    if done.messages.hasErrors then throwError "stopped at {name}"
    if arg.endsWith "?" then continue
    env := forget <| extensions.foldl (fun env ext => ext.popScope env) done.env
    unless report do continue
    visible := visible.insert name.toName <| (headerToImports header).foldl (init := {name.toName}) fun all i =>
      (visible.find? i.module).getD {} |>.foldl (·.insert ·) all
    let new := env.constants.foldStage2 (fun new n _ => if home.contains n then new else new.push n) #[]
    for n in new do
      home := home.insert n name.toName
      own := own.push (n, name.toName)
  for (n, file) in own do
    unless visible.contains file do continue
    let some info := env.find? n | continue
    for used in mentioned info do
      -- Lean keeps lemmas such as `_simp_2` for whoever needs the same one next.
      if used.isInternalDetail then continue
      if let some source := home.find? used then
        unless ((visible.find? file).getD {}).contains source do
          throwError "{file} uses {used} of {source}, which it does not import"
  setEnv env
  for spec in strings stx[2][1] do
    let [file, name] := spec.splitOn ":" | throwError "expected FILE:THEOREM, not {spec}"
    let #[(root, _)] := own.filter fun (n, m) =>
      let n := (privateToUserName n).toString
      m == file.toName && (n == name || n.endsWith s!".{name}")
      | throwError "expected one theorem {spec}"
    for (m, first, last) in ← unusedBy env home own root do
      IO.println s!"unused {spec} {m} {first} {last}"
  unless stx[3].isNone do
    let generated := NameSet.ofArray ((strings stx[3][1]).map String.toName)
    let mut translated := own.filterMap fun (n, file) => if generated.contains file then some n else none
    for name in generated do
      if let some i := env.getModuleIdx? name then translated := translated ++ env.header.moduleData[i]!.constNames
    let proofs := own.filter fun (_, file) => !generated.contains file
    liftTermElabM <| reportReturns translated proofs (strings stx[3][3])
  if let some path := stx[4][1].isStrLit? then
    liftTermElabM <| withTheReader Core.Context ({· with maxHeartbeats := 0}) <| writeGraph home own path

end AeneasChain
end
