import DynScriptPlan
import DynRegionImage
import LinkObjects

/-! Several script files may contribute to the same SECTIONS list.
Keep assignments in source order and keep memory and program header
declarations outside that list. -/
namespace LinkReference.ScriptSource
open Relr.Dynamic LinkObjects

def brace (acc : Nat × Option Nat) (t : Nat × String) : Nat × Option Nat :=
  if acc.2.isSome then acc
  else if t.2 == "}" then (acc.1 - 1,if acc.1 == 0 then some t.1 else none)
  else if t.2 == "{" then (acc.1+1,none) else acc

def block (ts : Script.Words) : Option Script.Slice := do
  let i ← (ts.indexed.foldl brace (0,none)).2
  let p ← Script.cut ts i
  guard (p.op == "}")
  return p

theorem block_exact {ts p} (ok : block ts = some p) :
    p.left ++ "}" :: p.right = ts := by
  obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
  obtain ⟨s,hit,ok⟩ := Script.bind_ok.mp ok
  obtain ⟨_,test,eq⟩ := Script.bind_ok.mp ok
  cases eq
  have close := beq_iff_eq.mp (Script.guard_ok test)
  simpa [close] using Script.cut_join hit

/-- INSERT names a consecutive block of output descriptions.
Assignments inside a body move with their containing output. -/
def outputNames : Nat → Script.Words → Option (List String)
  | _,[] => some []
  | 0,_ => none
  | k+1,";"::ts => outputNames k ts
  | k+1,n::ts => do
    let start ← Script.splitOn ts "{"
    guard (!start.left.contains ";" && !start.left.contains "=")
    let body ← block start.right
    let (_,tail) := Region.suffixBank body.right
    let (_,tail) := Script.loadSuffix tail
    let (_,tail) := Region.tags tail
    let (_,tail) ← Script.Fill.trailer tail
    return Script.unquote n :: (← outputNames k tail)

/-- For an augmenting script alone, expose the usual allocated anchors.
Keep permission changes page-separated and callback vectors typed. -/
def standard : String := "
  SECTIONS {
    . = ALIGN(0x400000 + SIZEOF_HEADERS, 4096);
    .init : { KEEP(*(.init)) }
    .text : { *(.text .text.*) }
    .fini : { KEEP(*(.fini)) }
    . = ALIGN(4096);
    .rodata : { *(.rodata .rodata.*) }
    .eh_frame_hdr : { *(.eh_frame_hdr) }
    .eh_frame : { *(.eh_frame) }
    . = ALIGN(4096);
    .tdata : { *(.tdata .tdata.*) }
    .tbss : { *(.tbss .tbss.*) }
    . = ALIGN(4096);
    .preinit_array : { KEEP(*(.preinit_array)) }
    .init_array : { KEEP(*(SORT_BY_INIT_PRIORITY(.init_array.*))) KEEP(*(.init_array)) }
    .fini_array : { KEEP(*(SORT_BY_INIT_PRIORITY(.fini_array.*))) KEEP(*(.fini_array)) }
    .data : { *(.data .data.*) }
    .bss : { *(.bss .bss.* COMMON) }
  }"

structure Parts where
  headers : Array String := #[]
  body : Array String := #[]
  sections : Bool := false
  moves : Array Script.Insert.Move := #[]
  /-- Leave each INSERT in the text, in front of the statements that it moves. -/
  marked : Bool := false

def collect : Nat → Script.Words → Parts → Option Parts
  | _,[],s => some s
  | 0,_,_ => none
  | k+1,";"::ts,s => collect k ts s
  | k+1,t::"{"::ts,s => do
    let p ← block ts
    if t == "SECTIONS" then
      let body := s.body ++ p.left.toArray
      if let "INSERT"::op::name::rest := p.right then
        guard (op == "BEFORE" || op == "AFTER")
        if s.marked then
          let body := s.body ++ #["INSERT",op,name,";"] ++ p.left.toArray ++ #["INSERT",";"]
          let moves := s.moves.push ⟨[],Script.unquote name,op == "BEFORE"⟩
          return ← collect k rest {s with body,moves}
        let ns ← outputNames (p.left.length+1) p.left
        guard (!ns.isEmpty)
        let moves := s.moves.push ⟨ns,Script.unquote name,op == "BEFORE"⟩
        return ← collect k rest {s with body,moves}
      collect k p.right {s with body,sections := true}
    else
      guard (t == "MEMORY" || t == "PHDRS")
      let hs := s.headers ++ #[t,"{"] ++ p.left.toArray ++ #["}"]
      collect k p.right {s with headers := hs}
  | k+1,"REGION_ALIAS"::"("::ts,s => do
    let p ← Script.argument ts
    let headers := s.headers ++ #["REGION_ALIAS","("] ++ p.left.toArray ++ #[")"]
    collect k p.right {s with headers}
  | k+1,"ASSERT"::"("::ts,s => do
    let p ← Script.argument ts
    let body := s.body ++ #["ASSERT","("] ++ p.left.toArray ++ #[")"]
    collect k p.right {s with body}
  | k+1,ts,s => do
    let p ← Script.splitOn ts ";"
    let body := s.body ++ p.left.toArray ++ #[";"]
    collect k p.right {s with body}

def combine (src : Option String) (fallback : String := standard) (marked : Bool := false) : ResultOf (Option String × List Script.Insert.Move) := do
  let some text := src | return (none,[])
  let some ts := Script.layoutTokens text | throw "unsupported script"
  if ts.all (· == ";") then return (none,[])
  let some s := collect (ts.length+1) ts {marked} | throw "unsupported script structure"
  let s ← if s.sections then pure s else do
    if s.moves.isEmpty then throw "unsupported script without SECTIONS"
    let some fallback := Script.layoutTokens fallback | throw "invalid implicit script"
    let some all := collect (fallback.length+1) fallback s | throw "invalid implicit sections"
    pure all
  let words := s.headers.toList ++ ["SECTIONS","{"] ++ s.body.toList ++ ["}"]
  return (some (String.intercalate " " words),s.moves.toList)

/-- Whether the script has a SECTIONS command of its own. One with INSERT adds to the script of the linker. -/
def whole (src : Option String) : Bool :=
  ((src.bind Script.layoutTokens).bind fun ts => collect (ts.length+1) ts {marked := true}).any (·.sections)

end LinkReference.ScriptSource
