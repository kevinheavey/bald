import MachoLinkReadCommands
import Std.Data.HashSet.Basic

/-! What a dylib exports. The names come from its export trie, or from the
symbol table of a dylib that is too old to have one. -/
namespace MachoLink
open CoreLink Read

namespace Read

/-- A name in an export trie. -/
structure Exported where
  name : ByteArray
  /-- EXPORT_SYMBOL_FLAGS_*. -/
  flags : Nat
  /-- The address, or the position of a library if the name comes from there. -/
  value : Nat
  /-- The address of the resolver, if the flags say there is one. -/
  resolver : Nat := 0
  /-- The name to look for in that library, if it differs. -/
  original : ByteArray := .empty
  deriving Inhabited

/-- What the node at `p` exports, and where its list of children is. -/
def readTerminal (b : ByteArray) (p : Nat) (name : ByteArray) : Result (Option Exported × Nat) := do
  let (size,start) ← getUnsigned 64 b p
  if size == 0 then return (none,start)
  let (flags,p) ← getUnsigned 64 b start
  let (value,p) ← getUnsigned 64 b p
  let (found,p) ←
    if flags.testBit 3 then
      let last := findZero b p b.size
      require (last < b.size) "unterminated name in export trie"
      pure (({ name, flags, value, original := b.extract p last } : Exported),last+1)
    else if flags.testBit 4 then
      let (resolver,p) ← getUnsigned 64 b p
      pure ({ name, flags, value, resolver },p)
    else pure ({ name, flags, value },p)
  require (p == start+size) "export trie node has the wrong size"
  return (some found,start+size)

/-- Every name in an export trie. A tree has at most one node for each byte,
so a longer walk means that the trie refers back to itself. -/
def readTrie (b : ByteArray) : Result (Array Exported) := do
  if b.isEmpty then return #[]
  let mut work := [(0,ByteArray.empty)]
  let mut seen : Std.HashSet Nat := {}
  let mut out := #[]
  for _ in [:b.size+1] do
    let (p,name) :: rest := work | return out
    work := rest
    require (!seen.contains p) "export trie is not a tree"
    seen := seen.insert p
    let (found,start) ← readTerminal b p name
    if let some e := found then out := out.push e
    let mut q := start+1
    for _ in [:← field b start 1] do
      let last := findZero b q b.size
      require (last < b.size) "unterminated edge in export trie"
      let (child,next) ← getUnsigned 64 b (last+1)
      require (child < b.size) "export trie refers past its end"
      work := (child,name++b.extract q last) :: work
      q := next
  throw "export trie is not a tree"

/-- EXPORT_SYMBOL_FLAGS_KIND_THREAD_LOCAL and EXPORT_SYMBOL_FLAGS_WEAK_DEFINITION. -/
def Exported.library (e : Exported) : LibraryExport := ⟨spell e.name,e.flags.testBit 2,e.flags % 4 == 1⟩

/-- Names in a load command follow its fixed part, whose size is `fixed`. -/
def Command.text (c : Command) (fixed : Nat) : Result String := do
  let p ← field c.data 8 4
  require (fixed ≤ p) "name overlaps its load command"
  name c.data p c.data.size

def rowExports (h : Header) (b : ByteArray) : Result (Array LibraryExport) := do
  let sections := (← h.sections b).map (·.1)
  return (← h.rows b).filterMap fun r =>
    if r.stab || !r.external || !(r.kind == 0xe || r.kind == 0x2) then none
    else
      let local_ := r.kind == 0xe && r.sect != 0 && (sections[r.sect-1]?.any fun s => s.flags % 256 == 0x13)
      some ⟨r.name,r.desc.testBit 7,local_⟩

end Read

def Library.readImage (path : String) (b : ByteArray) : Result Library := label path do
  let h ← readHeader b
  -- MH_DYLIB, or MH_DYLIB_STUB without its contents.
  require (h.kind == 6 || h.kind == 9) s!"expected a dylib, not a file of type {h.kind}"
  let some id ← h.only 0xd | throw "dylib has no install name"
  let find := fun code => (h.commands.filter (·.code == code)).toList
  let tries := (find 0x22++find 0x80000022).map (·,40)++(find 0x80000033).map (·,8)
  let exports ← match tries with
    | [] => rowExports h b
    | tries => do
      let mut out := #[]
      for (c,p) in tries do
        out := out++(← readTrie (← slice b (← field c.data p 4) (← field c.data (p+4) 4))).map Exported.library
      pure out
  -- MH_NO_REEXPORTED_DYLIBS promises that there are none.
  let reexports ← if h.flags.testBit 20 then pure [] else (find 0x8000001f).mapM (·.text 24)
  return {
    path, installName := ← id.text 24, current := ← field id.data 16 4, compatibility := ← field id.data 20 4
    platforms := ← h.platforms, exports, reexports
    runpaths := ← (find 0x8000001c).mapM (·.text 12), clients := ← (find 0x14).mapM (·.text 12)
    umbrella := ← (find 0x12).getLast?.mapM (·.text 12), deadStrippable := h.flags.testBit 22 }

end MachoLink
