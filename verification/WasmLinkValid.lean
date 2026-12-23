import Std.Data.HashSet
import WasmLinkValidSpec

/-! The checker for `Valid`. `WasmLinkValidProofs` proves that it accepts
exactly the valid modules. -/
namespace WasmLink
open CoreLink

/-- What is known of the stack, top first. When `loose`, any operands may
lie below `top`, because the code cannot be reached. -/
structure Stack where
  top : List Ty
  loose : Bool := false
  deriving Repr, Inhabited

/-- The `n` top operands and what remains. Unknown operands have any type. -/
def take (loose : Bool) : Nat → List Ty → Option (List Ty × List Ty)
  | 0, top => some ([],top)
  | n+1, t::top => (take loose n top).map fun (ts,rest) => (t::ts,rest)
  | n+1, [] => if loose then some (List.replicate (n+1) .bot,[]) else none

/-- How many operands an instruction takes, and what it does with them: it
fails, never continues, or leaves the results. -/
abbrev Plan := Nat × (List Ty → Option (Option (List Ty)))

def fixedPlan (C : Context) (ins : List ValType) (outs : Option (List ValType)) : Plan :=
  let wanted := ins.reverse
  (ins.length,fun ts => if allFit C ts wanted then some (outs.map stack) else none)

/-- `select` on two values gives the one whose type is known. -/
def choose (a b : Ty) : Option Ty :=
  if a.isPlain && b.isPlain && (a == b || a == .bot || b == .bot) then
    some (if a == .bot then b else a) else none

def selectPlan (C : Context) : Plan :=
  (3,fun
    | [c,b,a] => if c.fits C .i32 then (choose a b).map (some [·]) else none
    | _ => none)

/-- An instruction that takes one reference. -/
def refPlan (out : Ty → Ty) : Plan :=
  (1,fun
    | [t] => if t.isRef then some (some [out t]) else none
    | _ => none)

def onNullPlan (C : Context) (goal : List ValType) : Plan :=
  (goal.length+1,fun
    | t::ts => if t.isRef && allFit C ts goal.reverse then some (some (t.nonNull::stack goal)) else none
    | [] => none)

/-- `last` is the type at the top of the label's operands. -/
def onNonNullPlan (C : Context) (last : ValType) (others : List ValType) : Plan :=
  (others.length+1,fun
    | t::ts => if t.isRef && t.nonNull.fits C last && last.isRef && allFit C ts others then
        some (some (others.map .val)) else none
    | [] => none)

def tablePlan (C : Context) (labels : List Nat) (count : Nat) : Plan :=
  (count+1,fun
    | c::ts => if c.fits C .i32 && labels.all fun l =>
          (C.labels[l]?.map fun goal => allFit C ts goal.types.reverse).getD false then
        some none else none
    | [] => none)

def plan (C : Context) (known : List Nat) (op : Op) : Option Plan :=
  match op with
  | .drop => some (1,fun _ => some (some []))
  | .select => some (selectPlan C)
  | .refIsNull => some (refPlan fun _ => .val .i32)
  | .refAsNonNull => some (refPlan Ty.nonNull)
  | .brOnNull l => C.labels[l]?.map fun goal => onNullPlan C goal.types
  | .brOnNonNull l => C.labels[l]?.bind fun goal =>
    match goal.types.reverse with
    | [] => none
    | last::others => some (onNonNullPlan C last others)
  | .brTable ls l => C.labels[l]?.map fun goal => tablePlan C (l::ls) goal.types.length
  | op =>
    match finalSignature C op with
    | some ins => some (fixedPlan C ins none)
    | none => (signature C known op).map fun (ins,outs) => fixedPlan C ins (some outs)

def step (C : Context) (known : List Nat) (op : Op) (s : Stack) : Option Stack := do
  let (n,act) ← plan C known op
  let (ts,rest) ← take s.loose n s.top
  match ← act ts with
  | some outs => return {top := outs ++ rest, loose := s.loose}
  | none => return {top := [], loose := true}

/-- Take the operands of a block. -/
def enter (C : Context) (t : BlockType) (extra : List ValType) (s : Stack) : Option (Sig × Stack) := do
  let (ps,rs) ← blockSig C t
  let ins := ps ++ extra
  let (ts,rest) ← take s.loose ins.length s.top
  if allFit C ts ins.reverse then return ((ps,rs),{s with top := rest}) else none

def Stack.push (s : Stack) (ts : List ValType) : Stack := {s with top := stack ts ++ s.top}

/-- The stack must hold exactly the results at the end. -/
def finish (C : Context) (s : Stack) (outs : List ValType) : Bool :=
  match take s.loose outs.length s.top with
  | some (ts,[]) => allFit C ts outs.reverse
  | _ => false

mutual

def check (C : Context) (known : List Nat) : Code → Stack → List ValType → Result Unit
  | .nil, s, outs =>
    if finish C s outs then .ok ()
    else .error s!"expected {repr outs} at the end, found {repr s.top.reverse}"
  | .op op rest, s, outs =>
    match step C known op s with
    | none =>
      .error s!"cannot apply {repr op} to {if s.loose then "unreachable " else ""}{repr (s.top.take 4).reverse}"
    | some s => check C (nowKnown C known op) rest s outs
  | .block t body rest, s, outs =>
    match enter C t [] s with
    | none => .error "wrong block operands"
    | some ((ps,rs),s) =>
      match check (C.enter rs) known body {top := stack ps} rs with
      | .error e => .error e
      | .ok () => check C known rest (s.push rs) outs
  | .loop t body rest, s, outs =>
    match enter C t [] s with
    | none => .error "wrong loop operands"
    | some ((ps,rs),s) =>
      match check (C.enter ps) known body {top := stack ps} rs with
      | .error e => .error e
      | .ok () => check C known rest (s.push rs) outs
  | .cond t yes no rest, s, outs =>
    match enter C t [.i32] s with
    | none => .error "wrong if operands"
    | some ((ps,rs),s) =>
      match check (C.enter rs) known yes {top := stack ps} rs with
      | .error e => .error e
      | .ok () =>
        match check (C.enter rs) known no {top := stack ps} rs with
        | .error e => .error e
        | .ok () => check C known rest (s.push rs) outs
  | .tryTable t catches body rest, s, outs =>
    match enter C t [] s with
    | none => .error "wrong try_table operands"
    | some ((ps,rs),s) =>
      if catches.all (·.valid C) then
        match check (C.enter rs) known body {top := stack ps} rs with
        | .error e => .error e
        | .ok () => check C known rest (s.push rs) outs
      else .error "wrong try_table clause"
  | .tryCatch t body handlers rest, s, outs =>
    match enter C t [] s with
    | none => .error "wrong try operands"
    | some ((ps,rs),s) =>
      match check (C.enter rs) known body {top := stack ps} rs with
      | .error e => .error e
      | .ok () =>
        match checkHandlers C known handlers rs with
        | .error e => .error e
        | .ok () => check C known rest (s.push rs) outs
  | .tryDelegate t body l rest, s, outs =>
    match enter C t [] s with
    | none => .error "wrong try operands"
    | some ((ps,rs),s) =>
      if l < C.labels.length then
        match check (C.enter rs) known body {top := stack ps} rs with
        | .error e => .error e
        | .ok () => check C known rest (s.push rs) outs
      else .error "delegate to an unknown label"

def checkHandlers (C : Context) (known : List Nat) : Handlers → List ValType → Result Unit
  | .nil, _ => .ok ()
  | .on tag body rest, rs =>
    match caught C tag with
    | none => .error "catch of an unknown tag"
    | some ps =>
      match check (C.enter rs true) known body {top := stack ps} rs with
      | .error e => .error e
      | .ok () => checkHandlers C known rest rs

end

/-- Check every item, and name the first bad one. -/
def every (what : String) (f : α → Result Unit) : List α → (from_ : Nat := 0) → Result Unit
  | [], _ => .ok ()
  | x::xs, i =>
    match f x with
    | .error e => .error s!"{what} {i}: {e}"
    | .ok () => every what f xs (i+1)

def checkConst (C : Context) (globals : Nat) (e : Expr) (t : ValType) : Result Unit := do
  let code ← decodeExpr e
  require (code.constant C globals) "expression is not constant"
  check C [] code {top := []} [t]

def checkFunction (C : Context) (f : Function) : Result Unit :=
  match C.types[f.type]? with
  | none => .error "unknown type"
  | some t => do
    let (locals,code) ← decodeBody f.body
    require (locals.all (·.within C.types.size)) "local of an unknown type"
    check ({C with locals := t.params.toArray ++ locals, results := t.results}.enter t.results)
      (List.range t.params.length) code {top := []} t.results

def checkGlobal (C : Context) (p : Global × Nat) : Result Unit := do
  require (p.1.type.type.within C.types.size) "unknown type"
  checkConst C p.2 p.1.init p.1.type.type

def checkElement (C : Context) (e : Element) : Result Unit := do
  require (e.type.isRef && e.type.within C.types.size) "wrong type"
  every "entry" (checkConst C C.globals.size · e.type) e.items.toList
  match e.placement with
  | .active i offset =>
    match C.tables[i]? with
    | none => .error "unknown table"
    | some t => do
      require (e.type.fits C t.element) "wrong type for the table"
      checkConst C C.globals.size offset t.limits.address
  | _ => .ok ()

def checkData (C : Context) (d : Data) : Result Unit :=
  match d.placement with
  | .active i offset =>
    match C.memories[i]? with
    | none => .error "unknown memory"
    | some m => checkConst C C.globals.size offset m.address
  | .passive => .ok ()
  | .declared => .error "data cannot be declared"

def checkStart (C : Context) : Option Nat → Result Unit
  | none => .ok ()
  | some f => require (C.funcType f = some {params := [], results := []}) "wrong start function"

/-- Whether the names differ from each other and from those `seen`. -/
def distinct : List String → Std.HashSet String → Bool
  | [], _ => true
  | n::names, seen => !seen.contains n && distinct names (seen.insert n)

def validate (m : Module) (counted : Bool) : Result Unit := do
  let C := m.context counted
  every "name" (fun n => require (utf8 (letters n)) "not UTF-8") m.names
  every "type" (fun p => require (p.1.within (p.2+1)) "refers to a later type") m.types.toList.zipIdx
  every "import" (fun i => require (i.item.valid C) "wrong type") m.imports.toList
  every "table" (fun t => require (t.valid C && t.element.hasDefault) "wrong type") m.tables.toList
  every "memory" (fun l => require l.memoryValid "wrong limits") m.memories.toList
  every "tag" (fun t => require (tagValid C t) "wrong type") m.tags.toList
  every "global" (checkGlobal C) (m.globals.toList.zipIdx (C.globals.size-m.globals.size))
  every "export" (fun e => require (e.valid C) "unknown index") m.exports.toList
  require (distinct (m.exports.toList.map (·.name)) {}) "two exports have one name"
  checkStart C m.start
  every "element segment" (checkElement C) m.elements.toList
  every "data segment" (checkData C) m.data.toList
  every "function" (checkFunction C) m.functions.toList

end WasmLink
