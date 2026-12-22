import WasmLinkValidCode

/-! What it means for a module to be valid, after the validation chapter of
the WebAssembly 3.0 specification. `WasmLinkValidCode` lists what is left
out. Stacks are written with the top first, and the types of instructions
in the usual order, with the top last. -/
namespace WasmLink
open CoreLink

/-- An operand on the stack. In unreachable code an instruction may take
operands that nothing pushed. Those have any type (`bot`), or any
reference type that is not null (`botRef`). -/
inductive Ty where
  | bot
  | botRef
  | val (type : ValType)
  deriving DecidableEq, Repr, Inhabited

/-- What a branch to an enclosing block needs on the stack. -/
structure Label where
  types : List ValType
  /-- The block is a `catch` clause, so `rethrow` can name it. -/
  handler : Bool := false
  deriving Repr, Inhabited

/-- Everything that an instruction can refer to. Each index space starts
with the imports. -/
structure Context where
  types : Array FuncType
  /-- The type index of each function, and likewise of each tag. -/
  funcs : Array Nat
  tables : Array TableType
  memories : Array Limits
  tags : Array Nat
  globals : Array GlobalType
  /-- The type of each element segment. -/
  elements : Array ValType
  /-- How many data segments code can name. -/
  data : Nat
  /-- Whether `ref.func` may name each function. -/
  declared : Array Bool
  locals : Array ValType := #[]
  labels : List Label := []
  results : List ValType := []
  deriving Inhabited

def Context.enter (C : Context) (types : List ValType) (handler := false) : Context :=
  {C with labels := {types, handler}::C.labels}

/-! ## Types -/

def ValType.isRef : ValType → Bool
  | .ref _ _ => true
  | _ => false

/-- A local of a type without a default value must be set before it is read. -/
def ValType.hasDefault : ValType → Bool
  | .ref nullable _ => nullable
  | _ => true

/-- Every type index in a type is below `n`. -/
def ValType.within (n : Nat) : ValType → Bool
  | .ref _ heap => heap < n
  | _ => true

/-- Compare the types in functions `a` and `b`, given `same` for the types
that they refer to. -/
def sameValTypes (same : Nat → Nat → Bool) (a b : Nat) (s t : List ValType) : Bool :=
  s.length == t.length && (s.zip t).all fun
    | (.ref m x,.ref n y) => m == n &&
      if x < 0 || y < 0 then x == y
      else if x == a || y == b then x == a && y == b
      else same x.toNat y.toNat
    | (x,y) => x == y

/-- Whether two function types are the same once type indices are replaced
by what they stand for. A type may refer to earlier types and to itself.
`depth` bounds the chain of references. -/
def sameType (types : Array FuncType) : (depth : Nat) → Nat → Nat → Bool
  | 0, a, b => a == b
  | depth+1, a, b => a == b ||
    match types[a]?, types[b]? with
    | some s, some t =>
      sameValTypes (sameType types depth) a b s.params t.params
      && sameValTypes (sameType types depth) a b s.results t.results
    | _, _ => false

/-- The types directly and indirectly above each abstract heap type. -/
def heapAbove : Int → List Int
  | -12 => [-23]                  -- noexn: exn
  | -13 => [-16]                  -- nofunc: func
  | -14 => [-17]                  -- noextern: extern
  | -15 => [-18,-19,-20,-21,-22]  -- none: any, eq, i31, struct, array
  | -19 => [-18]                  -- eq: any
  | -20 | -21 | -22 => [-18,-19]  -- i31, struct, array: any, eq
  | _ => []

/-- Heap subtyping. All types that have an index are function types. -/
def heapFits (C : Context) (a b : Int) : Bool :=
  if a < 0 then
    if b < 0 then a == b || (heapAbove a).contains b else a == -13
  else if b < 0 then b == -16
  else sameType C.types C.types.size a.toNat b.toNat

/-- Whether a value of type `a` may be used as a `b`. -/
def ValType.fits (C : Context) : ValType → ValType → Bool
  | .ref m x, .ref n y => (n || !m) && heapFits C x y
  | a, b => a == b

def Ty.fits (C : Context) : Ty → ValType → Bool
  | .bot, _ => true
  | .botRef, t => t.isRef
  | .val a, t => a.fits C t

/-- Operands that fit the wanted types, one for one. -/
def allFit (C : Context) : List Ty → List ValType → Bool
  | [], [] => true
  | a::as, t::ts => a.fits C t && allFit C as ts
  | _, _ => false

def Ty.isRef : Ty → Bool
  | .val t => t.isRef
  | _ => true

/-- The same reference, known not to be null. -/
def Ty.nonNull : Ty → Ty
  | .val (.ref _ heap) => .val (.ref false heap)
  | .bot => .botRef
  | t => t

/-- A stack that holds values of the given types. -/
def stack (types : List ValType) : List Ty := (types.map .val).reverse

/-- The type of a table index or memory address. -/
def Limits.address (l : Limits) : ValType := if l.wide then .i64 else .i32

/-- The type of a length that must fit two address types. -/
def shorter (a b : Limits) : ValType := if a.wide && b.wide then .i64 else .i32

/-! ## Instructions -/

/-- What an instruction takes and gives. -/
abbrev Sig := List ValType × List ValType

/-- `some ()` if the condition holds. -/
def when (test : Bool) : Option Unit := if test then some () else none

def Context.funcType (C : Context) (f : Nat) : Option FuncType := do C.types[← C.funcs[f]?]?

def Context.tagType (C : Context) (t : Nat) : Option FuncType := do C.types[← C.tags[t]?]?

/-- A table that indirect calls can use, and the type they expect in it. -/
def Context.callee (C : Context) (type table : Nat) : Option (FuncType × ValType) := do
  let t ← C.tables[table]?
  when (t.element.fits C (.ref true (-16)))
  return (← C.types[type]?,t.limits.address)

/-- Instructions that take and give fixed types, and continue. `known`
lists the locals without a default value that have been set. -/
def signature (C : Context) (known : List Nat) : Op → Option Sig
  | .plain ins outs => some (ins,outs)
  | .const t => some ([],[t])
  | .arith t => some ([t,t],[t])
  | .access ins outs natural atomic arg => do
    let m ← C.memories[arg.memory]?
    when (if atomic then arg.align == natural else arg.align ≤ natural)
    when (m.wide || arg.offset < 2^32)
    return (m.address::ins,outs)
  | .selectAs [t] => do
    when (t.within C.types.size)
    return ([t,t,.i32],[t])
  | .brIf l => do
    let label ← C.labels[l]?
    return (label.types ++ [.i32],label.types)
  | .call f => do
    let t ← C.funcType f
    return (t.params,t.results)
  | .callIndirect type table => do
    let (t,address) ← C.callee type table
    return (t.params ++ [address],t.results)
  | .callRef type => do
    let t ← C.types[type]?
    return (t.params ++ [.ref true type],t.results)
  | .localGet i => do
    let t ← C.locals[i]?
    when (t.hasDefault || known.contains i)
    return ([],[t])
  | .localSet i => do return ([← C.locals[i]?],[])
  | .localTee i => do
    let t ← C.locals[i]?
    return ([t],[t])
  | .globalGet i => do return ([],[(← C.globals[i]?).type])
  | .globalSet i => do
    let g ← C.globals[i]?
    when g.mutable
    return ([g.type],[])
  | .tableGet i => do
    let t ← C.tables[i]?
    return ([t.limits.address],[t.element])
  | .tableSet i => do
    let t ← C.tables[i]?
    return ([t.limits.address,t.element],[])
  | .tableSize i => do return ([],[(← C.tables[i]?).limits.address])
  | .tableGrow i => do
    let t ← C.tables[i]?
    return ([t.element,t.limits.address],[t.limits.address])
  | .tableFill i => do
    let t ← C.tables[i]?
    return ([t.limits.address,t.element,t.limits.address],[])
  | .tableCopy i j => do
    let s ← C.tables[i]?
    let t ← C.tables[j]?
    when (t.element.fits C s.element)
    return ([s.limits.address,t.limits.address,shorter s.limits t.limits],[])
  | .tableInit e i => do
    let t ← C.tables[i]?
    when ((← C.elements[e]?).fits C t.element)
    return ([t.limits.address,.i32,.i32],[])
  | .elemDrop e => do
    when (e < C.elements.size)
    return ([],[])
  | .memorySize i => do return ([],[(← C.memories[i]?).address])
  | .memoryGrow i => do
    let m ← C.memories[i]?
    return ([m.address],[m.address])
  | .memoryFill i => do
    let m ← C.memories[i]?
    return ([m.address,.i32,m.address],[])
  | .memoryCopy i j => do
    let m ← C.memories[i]?
    let n ← C.memories[j]?
    return ([m.address,n.address,shorter m n],[])
  | .memoryInit d i => do
    let m ← C.memories[i]?
    when (d < C.data)
    return ([m.address,.i32,.i32],[])
  | .dataDrop d => do
    when (d < C.data)
    return ([],[])
  | .refNull heap => do
    when (heap < C.types.size)
    return ([],[.ref true heap])
  | .refFunc f => do
    when (C.declared[f]?.getD false)
    return ([],[.ref false (← C.funcs[f]?)])
  | _ => none

/-- Instructions that take fixed types and never continue. -/
def finalSignature (C : Context) : Op → Option (List ValType)
  | .unreachable => some []
  | .br l => do return (← C.labels[l]?).types
  | .ret => some C.results
  | .returnCall f => do
    let t ← C.funcType f
    when (allFit C (t.results.map .val) C.results)
    return t.params
  | .returnCallIndirect type table => do
    let (t,address) ← C.callee type table
    when (allFit C (t.results.map .val) C.results)
    return t.params ++ [address]
  | .returnCallRef type => do
    let t ← C.types[type]?
    when (allFit C (t.results.map .val) C.results)
    return t.params ++ [.ref true type]
  | .throw x => do return (← C.tagType x).params
  | .throwRef => some [.ref true (-23)]
  | .rethrow l => do
    when (← C.labels[l]?).handler
    return []
  | _ => none

/-- Number and vector types, which `select` accepts without being told. -/
def Ty.isPlain : Ty → Bool
  | .val t => !t.isRef
  | .bot => true
  | .botRef => false

/-- `Effect C known op ins outs`: the instruction replaces the operands
`ins` on top of the stack by `outs`. -/
inductive Effect (C : Context) (known : List Nat) : Op → List Ty → List Ty → Prop
  | fixed : signature C known op = some (ins,outs) → allFit C taken ins.reverse →
      Effect C known op taken (stack outs)
  | drop : Effect C known .drop [t] []
  | select : c.fits C .i32 → t.isPlain → (a = .bot ∨ a = t) → (b = .bot ∨ b = t) →
      Effect C known .select [c,b,a] [t]
  | isNull : t.isRef → Effect C known .refIsNull [t] [.val .i32]
  | asNonNull : t.isRef → Effect C known .refAsNonNull [t] [t.nonNull]
  /-- Without a null the reference stays. A null is dropped at the branch. -/
  | brOnNull : t.isRef → C.labels[l]? = some goal → allFit C taken goal.types.reverse →
      Effect C known (.brOnNull l) (t::taken) (t.nonNull::stack goal.types)
  /-- The branch passes the reference. A null is dropped here. -/
  | brOnNonNull : t.isRef → C.labels[l]? = some goal → goal.types.reverse = last::others →
      t.nonNull.fits C last → last.isRef → allFit C taken others →
      Effect C known (.brOnNonNull l) (t::taken) (others.map .val)

/-- `Final C op ins`: the instruction takes `ins` and never continues. -/
inductive Final (C : Context) : Op → List Ty → Prop
  | fixed : finalSignature C op = some ins → allFit C taken ins.reverse → Final C op taken
  | brTable : c.fits C .i32 →
      (∀ l ∈ last::ls, ∃ goal, C.labels[l]? = some goal ∧ allFit C taken goal.types.reverse) →
      Final C (.brTable ls last) (c::taken)

/-- The locals without a default value that are set after an instruction. -/
def nowKnown (C : Context) (known : List Nat) : Op → List Nat
  | .localSet i | .localTee i =>
    if (C.locals[i]?.map ValType.hasDefault).getD true then known else i::known
  | _ => known

def blockSig (C : Context) : BlockType → Option Sig
  | .empty => some ([],[])
  | .result t => do
    when (t.within C.types.size)
    return ([],[t])
  | .type i => do
    let t ← C.types[i]?
    return (t.params,t.results)

/-- The types that a `try_table` clause passes to its label. -/
def Catch.passes (C : Context) (c : Catch) : Option (List ValType) := do
  let values ← match c.tag with
    | some x => (← C.tagType x).params
    | none => some []
  return values ++ if c.ref then [.ref false (-23)] else []

def Catch.valid (C : Context) (c : Catch) : Bool :=
  match c.passes C, C.labels[c.label]? with
  | some ts, some label => allFit C (ts.map .val) label.types
  | _, _ => false

/-- What a `catch` clause finds on the stack. -/
def caught (C : Context) : Option Nat → Option (List ValType)
  | some x => do return (← C.tagType x).params
  | none => some []

mutual

/-- `Typed C known code s outs`: started on the stack `s`, which is all
that the enclosing block has, the code is well typed and leaves `outs`.
Every instruction leaves what lies below its operands alone. After one that
never continues, the stack may be anything. -/
inductive Typed : Context → List Nat → Code → List Ty → List ValType → Prop
  | nil : allFit C s outs.reverse → Typed C known .nil s outs
  | op : Effect C known op ins mid → Typed C (nowKnown C known op) rest (mid ++ below) outs →
      Typed C known (.op op rest) (ins ++ below) outs
  | final : Final C op ins → Typed C (nowKnown C known op) rest any outs →
      Typed C known (.op op rest) (ins ++ below) outs
  | block : blockSig C t = some (ps,rs) → allFit C ins ps.reverse →
      Typed (C.enter rs) known body (stack ps) rs →
      Typed C known rest (stack rs ++ below) outs →
      Typed C known (.block t body rest) (ins ++ below) outs
  /-- A branch to a loop goes to its start. -/
  | loop : blockSig C t = some (ps,rs) → allFit C ins ps.reverse →
      Typed (C.enter ps) known body (stack ps) rs →
      Typed C known rest (stack rs ++ below) outs →
      Typed C known (.loop t body rest) (ins ++ below) outs
  | cond : blockSig C t = some (ps,rs) → allFit C ins (ps ++ [ValType.i32]).reverse →
      Typed (C.enter rs) known yes (stack ps) rs →
      Typed (C.enter rs) known no (stack ps) rs →
      Typed C known rest (stack rs ++ below) outs →
      Typed C known (.cond t yes no rest) (ins ++ below) outs
  | tryTable : blockSig C t = some (ps,rs) → allFit C ins ps.reverse →
      (∀ c ∈ catches, c.valid C) →
      Typed (C.enter rs) known body (stack ps) rs →
      Typed C known rest (stack rs ++ below) outs →
      Typed C known (.tryTable t catches body rest) (ins ++ below) outs
  | tryCatch : blockSig C t = some (ps,rs) → allFit C ins ps.reverse →
      Typed (C.enter rs) known body (stack ps) rs →
      Handled C known handlers rs →
      Typed C known rest (stack rs ++ below) outs →
      Typed C known (.tryCatch t body handlers rest) (ins ++ below) outs
  /-- The label is counted outside the `try`. The function itself is one. -/
  | tryDelegate : blockSig C t = some (ps,rs) → allFit C ins ps.reverse →
      Typed (C.enter rs) known body (stack ps) rs → l < C.labels.length →
      Typed C known rest (stack rs ++ below) outs →
      Typed C known (.tryDelegate t body l rest) (ins ++ below) outs

/-- Every clause of a `try` ends with the results of the `try`. -/
inductive Handled : Context → List Nat → Handlers → List ValType → Prop
  | nil : Handled C known .nil rs
  | on : caught C tag = some ps → Typed (C.enter rs true) known body (stack ps) rs →
      Handled C known rest rs → Handled C known (.on tag body rest) rs

end

/-! ## Modules -/

/-- Instructions that a constant expression may use. It may read immutable
globals with an index below `globals`. -/
def Op.constant (C : Context) (globals : Nat) : Op → Bool
  | .const _ | .arith _ | .refNull _ | .refFunc _ => true
  | .globalGet i => i < globals && !((C.globals[i]?.map GlobalType.mutable).getD true)
  | _ => false

def Code.constant (C : Context) (globals : Nat) : Code → Bool
  | .nil => true
  | .op x rest => x.constant C globals && rest.constant C globals
  | _ => false

/-- An expression that gives one value of type `t` before the module runs. -/
def ConstExpr (C : Context) (globals : Nat) (e : Expr) (t : ValType) : Prop :=
  ∃ code, decodeExpr e = .ok code ∧ code.constant C globals ∧ Typed C [] code [] [t]

/-- The functions that an expression names. -/
def Code.funcs : Code → List Nat
  | .op (.refFunc f) rest => f::rest.funcs
  | .op _ rest => rest.funcs
  | _ => []

def Expr.funcs (e : Expr) : List Nat :=
  match decodeExpr e with
  | .ok code => code.funcs
  | .error _ => []

/-- The functions named outside function bodies, which `ref.func` may use. -/
def Module.declares (m : Module) : List Nat :=
  m.exports.toList.filterMap (fun e => if e.space = .func then some e.index else none)
  ++ m.globals.toList.flatMap (·.init.funcs)
  ++ m.elements.toList.flatMap (fun e => e.items.toList.flatMap Expr.funcs)

/-- What the whole module offers to its code. Only a module with a data
count section (`counted`) lets code name data segments. -/
def Module.context (m : Module) (counted : Bool) : Context :=
  let imports := m.imports.map (·.item)
  let funcs := imports.filterMap (fun | .func t => some t | _ => none) ++ m.functions.map (·.type)
  { types := m.types
    funcs
    tables := imports.filterMap (fun | .table t => some t | _ => none) ++ m.tables
    memories := imports.filterMap (fun | .memory l => some l | _ => none) ++ m.memories
    tags := imports.filterMap (fun | .tag t => some t | _ => none) ++ m.tags
    globals := imports.filterMap (fun | .global t => some t | _ => none) ++ m.globals.map (·.type)
    elements := m.elements.map (·.type)
    data := if counted then m.data.size else 0
    declared := m.declares.foldl (fun row f => row.setIfInBounds f true) (Array.replicate funcs.size false) }

def FuncType.within (n : Nat) (t : FuncType) : Bool := (t.params ++ t.results).all (·.within n)

/-- `bound` is the largest size. A shared item needs a maximum. -/
def Limits.valid (l : Limits) (bound : Nat) : Bool :=
  l.min ≤ bound && (l.max.map fun n => l.min ≤ n && n ≤ bound).getD (!l.shared)

def TableType.valid (C : Context) (t : TableType) : Bool :=
  t.element.isRef && t.element.within C.types.size && !t.limits.shared &&
  t.limits.page.isNone && t.limits.valid (if t.limits.wide then 2^64-1 else 2^32-1)

/-- A 32-bit memory has up to 2^16 pages of 64 KiB and a 64-bit one up to
2^48. Custom page sizes are not supported. -/
def Limits.memoryValid (l : Limits) : Bool :=
  l.page.isNone && l.valid (if l.wide then 2^48 else 2^16)

/-- Tags have no results. -/
def tagValid (C : Context) (t : Nat) : Bool := (C.types[t]?.map fun t => t.results.isEmpty).getD false

def External.valid (C : Context) : External → Bool
  | .func t => t < C.types.size
  | .table t => t.valid C
  | .memory l => l.memoryValid
  | .global g => g.type.within C.types.size
  | .tag t => tagValid C t

def Export.valid (C : Context) (e : Export) : Bool :=
  e.index < match e.space with
    | .func => C.funcs.size
    | .table => C.tables.size
    | .memory => C.memories.size
    | .global => C.globals.size
    | .tag => C.tags.size

/-- The declared locals follow the parameters, which are all set. -/
def Function.Valid (C : Context) (f : Function) : Prop :=
  ∃ t locals code, C.types[f.type]? = some t ∧ decodeBody f.body = .ok (locals,code) ∧
    locals.all (·.within C.types.size) ∧
    Typed ({C with locals := t.params.toArray ++ locals, results := t.results}.enter t.results)
      (List.range t.params.length) code [] t.results

/-- The initializer of global `i` may read the globals before it. -/
def Global.Valid (C : Context) (i : Nat) (g : Global) : Prop :=
  g.type.type.within C.types.size ∧ ConstExpr C i g.init g.type.type

def Element.Valid (C : Context) (e : Element) : Prop :=
  e.type.isRef ∧ e.type.within C.types.size ∧
  (∀ item ∈ e.items.toList, ConstExpr C C.globals.size item e.type) ∧
  match e.placement with
  | .active i offset => ∃ t, C.tables[i]? = some t ∧ e.type.fits C t.element ∧
      ConstExpr C C.globals.size offset t.limits.address
  | _ => True

def Data.Valid (C : Context) (d : Data) : Prop :=
  match d.placement with
  | .active i offset => ∃ m, C.memories[i]? = some m ∧ ConstExpr C C.globals.size offset m.address
  | .passive => True
  | .declared => False

/-- Unicode's well-formed UTF-8, without overlong forms or surrogates. -/
def utf8 : List Nat → Bool
  | [] => true
  | a::rest =>
    if a < 0x80 then utf8 rest else match rest with
    | [] => false
    | b::rest =>
      if 0xc2 ≤ a && a < 0xe0 then tail b && utf8 rest else match rest with
      | [] => false
      | c::rest =>
        if 0xe0 ≤ a && a < 0xf0 then
          tail b && tail c && (a != 0xe0 || 0xa0 ≤ b) && (a != 0xed || b < 0xa0) && utf8 rest
        else match rest with
        | [] => false
        | d::rest =>
          0xf0 ≤ a && a < 0xf5 && tail b && tail c && tail d && (a != 0xf0 || 0x90 ≤ b)
          && (a != 0xf4 || b < 0x90) && utf8 rest
where
  tail (x : Nat) : Bool := 0x80 ≤ x && x < 0xc0

/-- Every name in the module, spelled as its bytes. -/
def Module.names (m : Module) : List String :=
  m.imports.toList.flatMap (fun i => [i.module,i.name]) ++ m.exports.toList.map (·.name)
  ++ m.customs.toList.map (·.name)

structure Valid (m : Module) (counted : Bool) : Prop where
  names : ∀ n ∈ m.names, utf8 (letters n)
  /-- A type may refer to earlier types and to itself. -/
  types : ∀ p ∈ m.types.toList.zipIdx, p.1.within (p.2+1)
  imports : ∀ i ∈ m.imports.toList, i.item.valid (m.context counted)
  functions : ∀ f ∈ m.functions.toList, f.Valid (m.context counted)
  /-- A table of references that cannot be null needs an initial value,
  which `TableType` cannot express. An import may be one. -/
  tables : ∀ t ∈ m.tables.toList, t.valid (m.context counted) && t.element.hasDefault
  memories : ∀ l ∈ m.memories.toList, l.memoryValid
  tags : ∀ t ∈ m.tags.toList, tagValid (m.context counted) t
  globals : ∀ p ∈ m.globals.toList.zipIdx ((m.context counted).globals.size-m.globals.size),
    p.1.Valid (m.context counted) p.2
  exports : ∀ e ∈ m.exports.toList, e.valid (m.context counted)
  exportNames : (m.exports.toList.map (·.name)).Nodup
  start : ∀ f ∈ m.start, (m.context counted).funcType f = some {params := [], results := []}
  elements : ∀ e ∈ m.elements.toList, e.Valid (m.context counted)
  data : ∀ d ∈ m.data.toList, d.Valid (m.context counted)

end WasmLink
