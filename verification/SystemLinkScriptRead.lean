import CoreLink
import DynScriptAlignment
import DynScriptAssign
import DynScriptFill
import DynScriptPlan
import DynRegionImage

/-! Placement scripts for links with a C library, a loader or load
addresses of their own. Expressions, selectors and memory banks have the
same reader as in the static stages. Statements keep PROVIDE, segment
names, constraints and messages, which the default scripts of GNU ld need. -/
namespace SystemLink.Scripted
open CoreLink (Result require)
open Relr.Dynamic
open Relr.Dynamic.Script (Tree Words Selector)

deriving instance Inhabited for Tree

structure Assign where
  name : String
  value : Tree
  /-- Only for a name that is used and not defined by an input. -/
  provide : Bool := false
  hidden : Bool := false
  deriving Inhabited

inductive Item where
  | assign (a : Assign)
  | check (test : Tree) (message : String)
  | fill (pattern : Tree)
  | bytes (count : Nat) (value : Tree)
  | select (s : Selector)
  deriving Inhabited

inductive Storage where
  | ordinary
  /-- Takes address space, without contents in the file. -/
  | reserved
  /-- Takes no address space at all. -/
  | unloaded
  deriving DecidableEq, Repr, Inhabited

structure Output where
  name : String
  address : Option Tree := none
  storage : Storage := .ordinary
  /-- Skip the output unless its inputs are writable, or read-only. -/
  only : Option Bool := none
  load : Option Tree := none
  align : Option Tree := none
  subalign : Option Tree := none
  bank : Option String := none
  loadBank : Option String := none
  /-- Program headers named after the closing brace. -/
  segments : List String := []
  items : List Item := []
  deriving Inhabited

def Output.discards (o : Output) : Bool := o.name == "/DISCARD/"

inductive Statement where
  | assign (a : Assign)
  | check (test : Tree) (message : String)
  | output (o : Output)
  /-- The statements up to `moved` go to a place next to this output, once
  all outputs have claimed their inputs. -/
  | insert (anchor : String) (before : Bool)
  | moved
  deriving Inhabited

/-- A PHDRS row. Without FLAGS its members decide the permissions. -/
structure Header where
  name : String
  kind : Nat
  file : Bool := false
  table : Bool := false
  load : Option Nat := none
  flags : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

structure Source where
  banks : List Region.Memory := []
  headers : Option (List Header) := none
  statements : List Statement := []
  /-- The script is one of the linker, perhaps with additions by INSERT. -/
  adds : Bool := false
  deriving Inhabited

private def want (x : Option α) (what : String) : Result α :=
  match x with
  | some v => .ok v
  | none => .error s!"linker script: {what}"

private def shown (ts : Words) : String := " ".intercalate (ts.take 12)

private def expression (ts : Words) : Result Tree :=
  want (Script.expression ts) s!"invalid expression {shown ts}"

private def argument (fn : String) (ts : Words) : Result (Words × Words) := do
  let p ← want (Script.argument ts) s!"unterminated {fn}"
  return (p.left,p.right)

/-- `name = expression` as an argument of PROVIDE and the like. -/
private def definition (provide hidden : Bool) : Words → Result Assign
  | name::"="::ts => do return ⟨name,← expression ts,provide,hidden⟩
  | ts => .error s!"linker script: expected an assignment, found {shown ts}"

private def markers := [("PROVIDE",(true,false)),("PROVIDE_HIDDEN",(true,true)),("HIDDEN",(false,true))]

private def assertion (ts : Words) : Result (Tree × String) := do
  let i ← want (Script.inspect ts).comma "ASSERT needs a condition and a message"
  let p ← want (Script.cut ts i) "invalid ASSERT"
  return (← expression p.left,Script.unquote (String.join p.right))

private def sorts := ["SORT","SORT_BY_NAME","SORT_BY_ALIGNMENT","SORT_BY_INIT_PRIORITY","REVERSE","SORT_NONE"]

/-- Split a section list at its sorted groups. Neighbors with the same
order, as for .init_array.* and .ctors.*, are sorted together. -/
private def groups : Nat → Words → Option (List (String × Words))
  | _,[] => some []
  | 0,_ => none
  | k+1,t::ts => do
    if sorts.contains t && ts.head? == some "(" then
      let p ← Script.argument ts.tail
      let rest ← groups k p.right
      match rest with
      | (fn,xs)::more => return if fn == t then (t,p.left ++ xs)::more else (t,p.left)::rest
      | [] => return [(t,p.left)]
    let (here,ts) ← if t == "EXCLUDE_FILE" && ts.head? == some "(" then do
        let p ← Script.argument ts.tail
        pure (t :: "(" :: (p.left ++ [")"]),p.right)
      else some ([t],ts)
    let rest ← groups k ts
    match rest with
    | ("",xs)::more => return ("",here ++ xs)::more
    | _ => return ("",here)::rest

/-- One input description, such as `*crt?.o(.ctors SORT(.ctors.*))`. -/
private def selectors (keep : Bool) (ts : Words) : Result (List Item × Words) := do
  let bad := s!"invalid input description {shown ts}"
  let (excluded,rest) ← want (Script.exclusions ts) bad
  let file::"("::body := rest | throw s!"linker script: {bad}"
  let (list,rest) ← argument file body
  let gs ← want (groups (list.length+1) list) bad
  let items ← gs.mapM fun (fn,ts) => do
    let ts := if fn.isEmpty then ts else fn :: "(" :: (ts ++ [")"])
    let s ← want (Script.selector file excluded (ts.length+1) ts) bad
    return Item.select {s with keep}
  return (items,rest)

private def body : Nat → Words → Result (List Item)
  | _,[] => .ok []
  | 0,_ => .error "linker script: invalid section body"
  | k+1,t::ts => do
    -- The linker's own version note and a.out constructor lists.
    if [";","CONSTRUCTORS","LINKER_VERSION","CREATE_OBJECT_SYMBOLS"].contains t then return ← body k ts
    if ts.head? == some "(" then
      if sorts.contains t && ts.take 3 == ["(","CONSTRUCTORS",")"] then return ← body k (ts.drop 3)
      if let some (provide,hidden) := markers.lookup t then
        let (inside,rest) ← argument t ts.tail
        return .assign (← definition provide hidden inside) :: (← body k rest)
      if let some n := Script.storeWidth t then
        let (inside,rest) ← argument t ts.tail
        return .bytes n (← expression inside) :: (← body k rest)
      match t with
      | "ASSERT" =>
        let (inside,rest) ← argument t ts.tail
        let (test,message) ← assertion inside
        return .check test message :: (← body k rest)
      | "FILL" =>
        let (inside,rest) ← argument t ts.tail
        return .fill (← expression inside) :: (← body k rest)
      | "KEEP" =>
        let (inside,rest) ← argument t ts.tail
        let (items,[]) ← selectors true inside | throw "linker script: invalid KEEP"
        return items ++ (← body k rest)
      | _ =>
        let (items,rest) ← selectors false (t::ts)
        return items ++ (← body k rest)
    let op := ts.headD ""
    require (Script.assignmentToken op) s!"linker script: unsupported statement {shown (t::ts)}"
    let p ← want (Script.splitOn ts.tail ";") s!"missing ; after {t}"
    return .assign {name := t, value := Script.assignmentValue t op (← expression p.left)} :: (← body k p.right)

private def storageOf : String → Option Storage
  | "NOLOAD" => some .reserved
  | "INFO" | "COPY" | "DSECT" => some .unloaded
  | "READONLY" => some .ordinary
  | _ => none

/-- The part of an output description between its name and brace. -/
private def front (name : String) (ts : Words) : Result Output := do
  let only := if ts.contains "ONLY_IF_RO" then some false else if ts.contains "ONLY_IF_RW" then some true else none
  let ts := ts.filter fun t => t != "ONLY_IF_RO" && t != "ONLY_IF_RW"
  let bad := s!"unsupported attributes of section {name}: {shown ts}"
  let (rev,load,align,subalign) ← want (Script.outputPrefix ts) bad
  let (storage,rev) := match rev with
    | ")"::t::"("::rest => match storageOf t with
      | some s => (s,rest)
      | none => (.ordinary,rev)
    | _ => (.ordinary,rev)
  let address ← if rev.isEmpty then pure none else some <$> expression rev.reverse
  return {name, address, storage, only, load, align, subalign}

private def statements (banks : Script.Banks) : Nat → Words → Result (List Statement)
  | _,[] => .ok []
  | 0,_ => .error "linker script: invalid SECTIONS"
  | k+1,";"::ts => statements banks k ts
  | _,["}"] => .ok []
  | k+1,t::ts => do
    if ts.head? == some "(" then
      if let some (provide,hidden) := markers.lookup t then
        let (inside,rest) ← argument t ts.tail
        return .assign (← definition provide hidden inside) :: (← statements banks k rest)
      if t == "ASSERT" then
        let (inside,rest) ← argument t ts.tail
        let (test,message) ← assertion inside
        return .check test message :: (← statements banks k rest)
    if t == "INSERT" then
      match ts with
      | ";"::rest => return .moved :: (← statements banks k rest)
      | place::anchor::";"::rest => return .insert (Script.unquote anchor) (place == "BEFORE") :: (← statements banks k rest)
      | _ => throw "linker script: invalid INSERT"
    let op := ts.headD ""
    if Script.assignmentToken op then
      let p ← want (Script.splitOn ts.tail ";") s!"missing ; after {t}"
      -- Linux writes its assertions as assignments to dot.
      if t == "." && op == "=" && p.left.take 2 == ["ASSERT","("] then
        let (inside,[]) ← argument "ASSERT" (p.left.drop 2) | throw "linker script: invalid ASSERT"
        let (test,message) ← assertion inside
        return .check test message :: (← statements banks k p.right)
      return .assign {name := t, value := Script.assignmentValue t op (← expression p.left)} ::
        (← statements banks k p.right)
    require (t != "OVERLAY")
      "linker script: OVERLAY needs a freestanding static executable, since a loader would map its members over each other"
    let p ← want (Script.splitOn ts "{") s!"unsupported statement {shown (t::ts)}"
    require (!p.left.contains ";") s!"linker script: unsupported statement {shown (t::ts)}"
    let name := Script.unquote t
    let o ← front name p.left
    let q ← want (Script.splitOn p.right "}") s!"unterminated section {name}"
    let items ← body (q.left.length+1) q.left
    let (bank,rest) := Region.suffixBank q.right
    let (loadBank,rest) := Script.loadSuffix rest
    let (segments,rest) := Region.tags rest
    let (fill,rest) ← want (Script.Fill.trailer rest) s!"invalid fill of {name}"
    let fill := fill.filterMap fun | Script.Action.fill t => some (Item.fill t) | _ => none
    let rest := if rest.head? == some "," then rest.tail else rest
    for b in bank.toList ++ loadBank.toList do
      require (banks.real (banks.bank b)) s!"linker script: unknown memory region {b}"
    require (o.load.isNone || loadBank.isNone) s!"linker script: section {name} has two load addresses"
    return .output {o with bank := bank.map banks.bank, loadBank := loadBank.map banks.bank, segments
                           items := fill ++ items} :: (← statements banks k rest)

private def kinds := [("PT_NULL",0),("PT_LOAD",1),("PT_DYNAMIC",2),("PT_INTERP",3),("PT_NOTE",4),("PT_SHLIB",5),("PT_PHDR",6),
  ("PT_TLS",7),("PT_GNU_EH_FRAME",0x6474e550),("PT_GNU_STACK",0x6474e551),("PT_GNU_RELRO",0x6474e552),
  ("PT_GNU_PROPERTY",0x6474e553)]

/-- The value of an expression without addresses. -/
private def constant (ts : Words) : Result Nat := do
  let v ← want (Script.eval {lld := false} (← expression ts)) s!"expected a constant, found {shown ts}"
  return v.n

private def attributes : Nat → Header → Words → Result Header
  | _,h,[] => .ok h
  | 0,_,_ => .error "linker script: invalid PHDRS"
  | k+1,h,"FILEHDR"::ts => attributes k {h with file := true} ts
  | k+1,h,"PHDRS"::ts => attributes k {h with table := true} ts
  | k+1,h,"AT"::"("::ts => do
    let (inside,rest) ← argument "AT" ts
    attributes k {h with load := some (← constant inside)} rest
  | k+1,h,"FLAGS"::"("::ts => do
    let (inside,rest) ← argument "FLAGS" ts
    let flags ← constant inside
    require (flags < 2^32) s!"linker script: invalid FLAGS of {h.name}"
    attributes k {h with flags := some flags} rest
  | _,h,ts => .error s!"linker script: unsupported attributes of segment {h.name}: {shown ts}"

private def headers : Nat → Words → Result (List Header)
  | _,[] => .ok []
  | 0,_ => .error "linker script: invalid PHDRS"
  | k+1,";"::ts => headers k ts
  | k+1,ts => do
    let p ← want (Script.splitOn ts ";") "missing ; in PHDRS"
    let name::kind::rest := p.left | throw "linker script: invalid PHDRS"
    let kind ← match kinds.lookup kind with
      | some n => pure n
      | none => constant [kind]
    return (← attributes (rest.length+1) {name, kind} rest) :: (← headers k p.right)

/-- Read a script that `ScriptSource.combine` has brought into the order
declarations, then one SECTIONS block. -/
def read (text : String) : Result Source := do
  let ts ← want (Script.layoutTokens text) "unsupported syntax"
  let declared := (ts.takeWhile (· != "SECTIONS")).findIdx? (· == "PHDRS")
  let (rows,ts) ← match declared with
    | none => pure (none,ts)
    | some i =>
      let "{"::tail := ts.drop (i+1) | throw "linker script: invalid PHDRS"
      let p ← want (Script.splitOn tail "}") "unterminated PHDRS"
      let rows ← headers (p.left.length+1) p.left
      require ((rows.map (·.name)).eraseDups.length == rows.length) "linker script: repeated segment name"
      pure (some rows,ts.take i ++ p.right)
  let (banks,ts) ← want (Script.preamble ts) "unsupported declarations before SECTIONS"
  let ss ← statements banks (ts.length+1) ts
  for s in ss do
    if let .insert anchor _ := s then
      require (ss.any fun | .output o => o.name == anchor | _ => false)
        s!"linker script: INSERT refers to missing section {anchor}"
  if let some rows := rows then
    for s in ss do
      if let .output o := s then
        for n in o.segments do
          require (n == "NONE" || rows.any (·.name == n)) s!"linker script: section {o.name} names unknown segment {n}"
  return {banks := banks.entries, headers := rows, statements := ss.map fun
    | .assign a => .assign {a with value := banks.expression a.value}
    | .check t m => .check (banks.expression t) m
    | .output o => .output {o with
        address := o.address.map banks.expression, load := o.load.map banks.expression
        align := o.align.map banks.expression, subalign := o.subalign.map banks.expression
        items := o.items.map fun
          | .assign a => .assign {a with value := banks.expression a.value}
          | .check t m => .check (banks.expression t) m
          | .fill t => .fill (banks.expression t)
          | .bytes n t => .bytes n (banks.expression t)
          | .select s => .select s}
    | s => s}

/-- Every assignment, with whether it lies in an output section. -/
def Source.assignments (s : Source) : List (Assign × Bool) :=
  s.statements.flatMap fun
    | .assign a => [(a,false)]
    | .output o => o.items.filterMap fun | .assign a => some (a,true) | _ => none
    | _ => []

/-- Each expression that a link evaluates. -/
def Source.expressions (s : Source) : List Tree :=
  s.statements.flatMap fun
    | .assign a => [a.value]
    | .check t _ => [t]
    | .output o => o.address.toList ++ o.load.toList ++ o.align.toList ++ o.items.filterMap fun
      | .assign a => some a.value
      | .check t _ | .bytes _ t => some t
      | _ => none
    | _ => []

/-- Whether the script leaves room for the headers. GNU ld loads them then. -/
def Source.countsHeaders (s : Source) : Bool := s.expressions.any (·.render.contains "SIZEOF_HEADERS")

/-- The symbols that an expression reads. DEFINED only looks. -/
def references : Tree → List String
  | .atom s =>
    if s == "." || s == "SIZEOF_HEADERS" || Script.quoted s || (Script.literal false s).isSome then [] else [s]
  | .unary _ a => references a
  | .infixOp _ a b => references a ++ references b
  | .branch c a b => references c ++ references a ++ references b
  | .pair fn a b => (if fn == "SEGMENT_START" then [] else references a) ++ references b
  | .call fn a =>
    if ["DEFINED","CONSTANT","ADDR","LOADADDR","SIZEOF","ALIGNOF","ORIGIN","LENGTH"].contains fn then [] else references a

/-- Keep the PROVIDE assignments of these names and drop the others. -/
def Source.activate (s : Source) (used : String → Bool) : Source :=
  let live := fun (a : Assign) => !a.provide || used a.name
  {s with statements := s.statements.filterMap fun
    | .assign a => if live a then some (.assign a) else none
    | .output o => some (.output {o with items := o.items.filter fun | .assign a => live a | _ => true})
    | s => some s}

/-- How often the load address of the image counts in a value. The
difference of two addresses does not move, and neither does ABSOLUTE. -/
def weight (symbol : String → Int) : Tree → Int
  | .atom s => if s == "." then 1 else if (references (.atom s)).isEmpty then 0 else symbol s
  | .unary op a => if op == "+" then weight symbol a else if op == "-" then -weight symbol a else 0
  | .infixOp op a b =>
    match op with
    | "+" | "|" => weight symbol a + weight symbol b
    | "-" => weight symbol a - weight symbol b
    -- Rounding down keeps an address, while a mask takes its low bits.
    | "&" => match b with
      | .unary "~" _ | .unary "-" _ | .call "" (.unary _ _) => weight symbol a
      | _ => 0
    | _ => 0
  | .branch _ a b => max (weight symbol a) (weight symbol b)
  | .pair fn a b =>
    match fn with
    | "SEGMENT_START" | "DATA_SEGMENT_ALIGN" | "DATA_SEGMENT_RELRO_END" => 1
    | "ALIGN" => weight symbol a
    | _ => max (weight symbol a) (weight symbol b)
  | .call fn a =>
    match fn with
    | "ADDR" | "LOADADDR" | "ALIGN" | "BLOCK" | "ORIGIN" => 1
    | "" | "DATA_SEGMENT_END" => weight symbol a
    | _ => 0

/-- Whether a symbol follows the load address of a movable image. Inside
an output section GNU ld takes a plain number as an offset from its start. -/
def Source.moving (s : Source) (input : String → Int) (name : String) : Bool :=
  let all := s.assignments
  let rec go : Nat → String → Int
    | 0,_ => 0
    | k+1,n =>
      match all.reverse.find? (·.1.name == n) with
      | none => input n
      | some (a,inside) =>
        match a.value with
        | .call "ABSOLUTE" _ => 0
        | t => if inside then 1 else weight (go k) t
  go (all.length+1) name == 1

end SystemLink.Scripted
