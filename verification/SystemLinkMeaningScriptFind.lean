import SystemLinkMeaningScript

/-! Find how a file runs the script, for the check in SystemLinkMeaningScript. Section headers have the output sections, and the symbol table has some
of the names. Nothing here has to be right: the check goes through the result. -/
namespace SystemLink.Meaning
open Relr.Dynamic Scripted
open Relr.Dynamic.Script (Tree Later)

/-- An output section of the file. -/
structure Row where
  name : String
  addr : Nat
  size : Nat
  align : Nat
  deriving Repr, Inhabited

structure Seen where
  rows : List Row
  names : Std.HashMap String Nat

def Seen.read (b : ByteArray) : Seen :=
  let number := Relr.Elf.number b
  let head := fun i => number 40 8+64*i
  let strings := number (head (number 62 2)+24) 8
  let text := fun at_ => ofLetters ((List.range 200).map (fun n => Relr.Elf.bytes b (at_+n)) |>.takeWhile (· != 0))
  let rows := (List.range (number 60 2)).filterMap fun i =>
    let h := head i
    if number (h+8) 8 &&& 2 == 0 then none else
      some (⟨text (strings+number h 4),number (h+16) 8,number (h+32) 8,max 1 (number (h+48) 8)⟩ : Row)
  let names := match Relr.Elf.Objects.readInfoAs 8 (number 16 2) b with
    | .error _ => {}
    | .ok i => i.symbols.foldl (init := ({} : Std.HashMap String Nat)) fun m s => if s.sect != 0 then m.insertIfNew (ofLetters s.name) s.value else m
  ⟨rows,names⟩

namespace Case
variable (c : Case)

/-- The location counters that a description can leave behind, first the likely ones. -/
def guesses (seen : Seen) (stop last most : Nat) (rest : List Scripted.Part) : List Nat :=
  if most ≤ last then [last] else
    let names := rest.filterMap fun | .item (.assign a) => if a.name == "." then none else seen.names[a.name]? | _ => none
    let next := (rest.flatMap fun | .members ms => ms | _ => []).findSome? c.fixed
    (names.take 1 ++ next.toList ++ [last,stop,stop-24,most] ++
      -- Statements for data check that the counter is right.
      if rest.any (· matches .item (.bytes ..)) then (List.range (min 512 (most-last))).map (last+·) else [(last+most)/2]).eraseDups.filter fun d => last ≤ d && d ≤ most

/-- The location counters in an output section. -/
def counters (x : Context) (seen : Seen) (sub : Option Nat) (joined stop : Nat) (done : Relr.Dynamic.Script.Env → Bool) :
    Relr.Dynamic.Script.Env → List (Item × Scripted.Part) → Option (List Nat)
  | e, [] => if done e then some [] else none
  | e, (s,p)::rest => match p with
    | .members ms =>
      let slack := if ms.any fun m => (c.fixed m).isNone then joined else 0
      match ms.foldlM (c.packed sub (c.opened s)) (e.dot,slack) with
      | none => none
      | some (last,slack) => (c.guesses seen stop last (if c.opened s last stop then stop else min stop (last+slack)) (rest.map (·.2))).findSome? fun d => do
        let (e,_) ← c.inside x sub joined e [d] (s,p)
        return d :: (← counters x seen sub joined stop done e rest)
    | .item _ => do
      let (e,_) ← c.inside x sub joined e [] (s,p)
      counters x seen sub joined stop done e rest

/-- A room for an output section, if the file has one that fits. -/
def roomed (x : Context) (seen : Seen) (e : Relr.Dynamic.Script.Env) (stray : Option String) (o : Scripted.Output) (parts : List Scripted.Part) (more : List Member)
    (row : Option Row) (next : Option Row) : Option Room := do
  let number := fun (t : Option Tree) => t.bind fun t => (value x e 1 t).map (·.1)
  let sub := number o.subalign
  let ms := (parts.flatMap fun | .members ms => ms | _ => []) ++ more
  let least := (ms.filter fun m => (c.fixed m).isSome).foldl (fun n m => max n (sub.getD m.align)) ((number o.align).getD 1)
  ([least]++(match row with | some r => [r.align] | none => [least,4,8,16].filter (least ≤ ·))).eraseDups.findSome? fun align => do
    let target ← berth x e (request o ms) align
    let addr := target.vma
    let stops := match row with | none => [addr] | some r => match next with
      | none => [addr+r.size]
      -- GNU ld can count more for a table than it writes.
      | some n => if o.name == ".sframe" && alignUp (addr+r.size) n.align != n.addr && n.addr < addr+r.size+128 then [n.addr,addr+r.size] else [addr+r.size,n.addr]
    if row.any fun r => r.size != 0 && r.addr != addr then none
    let made : Relr.Dynamic.Script.Section := ⟨addr,target.lma,0,align⟩
    let start := {e with dot := addr, body := some o.name, sections := (o.name,made)::e.sections}
    stops.findSome? fun stop => do
    let ends := fun (e : Relr.Dynamic.Script.Env) => c.packedTo sub (fun a b => linkerMade.contains o.name && c.made o.name a b) (c.roomFor ms) e.dot stop more
    let dots ← c.counters x seen sub (c.roomFor ms) stop ends start (o.items.zip parts)
    let r : Room := {stray, addr, align, dots, more, stop}
    let _ ← c.output x e r o parts
    return r

/-- Follow the script once. The text says where it stops. -/
def retrace (x : Context) (seen : Seen) (left : List Member) (known : List String) : Nat → Relr.Dynamic.Script.Env → List Step → List Row → List Room →
    Except String (List Room × Relr.Dynamic.Script.Env)
  | 0, _, _, _, _ => .error "too long"
  | fuel+1, e, steps, rows, rooms => do
    -- The next section that the script does not name goes first if the statement would pass it.
    let stray := rows.head?.filter fun r => !known.contains r.name
    let first := fun (at_ : Nat) => stray.any fun r => r.addr < at_ || r.size == 0 && r.addr == at_
    let place : Row → Except String (List Room × Relr.Dynamic.Script.Env) := fun (r : Row) => do
      let more := left.filter fun m => (if m.name == "COMMON" then ".bss" else m.name) == r.name
      let some room := c.roomed x seen e (some r.name) {name := r.name} [] more (some r) rows[1]? | Except.error s!"section {r.name} at {r.addr}, not named, from {e.dot}"
      let some e := c.aside x e room r.name | Except.error "internal"
      retrace x seen left known fuel e steps rows.tail (rooms ++ [room])
    match steps with
    | [] => match rows with
      | [] => return (rooms,e)
      | r::_ => place r
    | s::rest =>
      let go : Room → List Row → String → Except String (List Room × Relr.Dynamic.Script.Env) := fun room rows what => match c.statement x e room s with
        | some e => retrace x seen left known fuel e rest rows (rooms ++ [room])
        | none => Except.error what
      match s with
      | .assign a =>
        if a.name == "." && mentions ["DATA_SEGMENT_ALIGN","DATA_SEGMENT_RELRO_END"] a.value then
          let least := if mentions ["DATA_SEGMENT_ALIGN"] a.value then alignUp e.dot x.page else e.dot
          -- A section that the script does not name can be on the page before.
          if stray.any (·.addr < least) then place rows.head! else
          let named := rest.head?.bind fun | .assign a => seen.names[a.name]? | _ => none
          let next := (rows.find? fun r => r.size != 0 && least ≤ r.addr).map (·.addr)
          let all := (named.toList ++ [least+e.dot%x.page] ++ next.toList ++ [least]).eraseDups.filter fun d => least ≤ d && next.all (d ≤ ·)
          let out := all.foldl (init := Except.error "the start of the data") fun out d => match out with
            | .ok x => .ok x
            | .error text => match go {addr := d} rows "the start of the data" with | .ok x => .ok x | .error other => .error (if d == all.headD 0 then other else text)
          match out, stray with
            | .error text, some r => if r.addr == least then (match place r with | .ok x => .ok x | .error _ => .error text) else out
            | _, _ => out
        else
          let v := (value x e 1 a.value).map (·.1)
          -- Several places before the next section can be right for a section that the script does not name.
          if a.name == "." && stray.any (fun r => e.dot ≤ r.addr) && !first (v.getD 0) then
            match go {} rows "." with | .ok x => .ok x | .error text => match place rows.head! with | .ok x => .ok x | .error _ => .error text
          else if first (if a.name == "." then v.getD 0 else (((c.places.edge[a.name]?).or seen.names[a.name]?)).getD 0) then place rows.head! else go {} rows s!"{a.name} is {v}, not {c.places.edge[a.name]?}"
      | .check .. => go {} rows "ASSERT"
      | .output o parts =>
        let mine := rows.find? (·.name == o.name)
        if mine.any fun r => first (r.addr+1) then place rows.head! else
        let more := left.filter fun m => mergesInto o (if m.name == "COMMON" then ".bss" else m.name)
        match c.roomed x seen e none o parts more mine (rows.dropWhile (·.name != o.name))[1]? with
        | none =>
          let text := s!"section {o.name} at {mine.map (·.addr)}, from {e.dot}"
          match stray with
          | some r => place r
          | none => .error text
        | some room => go room (rows.eraseP (·.name == o.name)) s!"section {o.name}"

/-- How the file runs the script, with headers of this size. The values that expressions read early come from the run before. -/
def courseFrom (src : Scripted.Source) (b : ByteArray) (headers : Nat) : Except String Course := do
  let seen := Seen.read b
  let (steps,left) := c.shares src
  let inputs := imports c.plan src
  let x : Context := {steps, banks := src.banks, page := c.options.pageSize, relro := c.options.relro, inputs, tlsAlign := 1}
  let values := inputs.filterMap fun (n,v) => match v with
    | .inl v => some (n,v,none)
    | .inr (i,off) => (c.home (c.program.atoms[i]!.file,(c.data i).index) off).map fun a => (n,a,none)
  let known := steps.filterMap fun | .output o _ => some o.name | _ => none
  let mut final : Later := ⟨seen.names.toList.map (fun (n,v) => (n,v,none)) ++ values,seen.rows.map fun r => (r.name,⟨r.addr,r.addr,r.size,r.align⟩)⟩
  let mut out : Except String Course := .error "no run"
  for _ in [0,1,2,3,4,5] do
    let start := {Script.initial false src.banks with page := x.page, headers, later := some final, declared := inputs.map (·.1)}
    let (rooms,e) ← (c.retrace x seen left known 10000 start steps seen.rows [] : Except String (List Room × Relr.Dynamic.Script.Env))
    let next : Later := ⟨e.symbols ++ values,e.sections⟩
    if next == final then return ⟨rooms,final,headers⟩
    final := next
    out := .error "the values do not settle"
  out

def courseOf (src : Scripted.Source) (b : ByteArray) : Except String Course :=
  match c.courseFrom src b c.headersEnd with
  | .ok w => .ok w
  | .error e => if !c.options.lazy then .error e else match c.courseFrom src b (c.headersEnd+56) with | .ok w => .ok w | .error _ => .error e

end Case
end SystemLink.Meaning
