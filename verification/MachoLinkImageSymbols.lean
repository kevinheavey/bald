import MachoLinkImageHeader
import MachoLinkImageChain

/-! The symbol table and the indirect symbol table. -/
namespace MachoLink.Image
open CoreLink

/-- A row that is not a debugging stab. -/
private def symbol (b : ByteArray) (v : View) (names stop p : Nat) : Result OutputSymbol := do
  let type ← field b (p+4) 1
  let number ← field b (p+5) 1
  let desc ← field b (p+6) 2
  let value ← field b (p+8) 8
  let name ← name b stop (names+(← field b p 4))
  let external := bit type 0
  let place ← match type &&& 0xe with
    | 0 =>
      require (external ∧ number = 0 ∧ value = 0) s!"undefined symbol {name} has a section or a value"
      let library := desc/256
      -- MH_TWOLEVEL. Without it, names have no library.
      let origin ← if bit v.flags 7 then origin (if library ≥ 253 then (library : Int)-256 else library)
        else pure .flat
      pure (.undefined origin (bit desc 6))
    | 0x2 =>
      require (number = 0) s!"absolute symbol {name} has a section"
      pure (.absolute value)
    | 0xe =>
      require (1 ≤ number ∧ number ≤ v.sections.size) s!"symbol {name} names section {number}"
      pure (.inside (number-1) value)
    | 0xa => pure (.indirect (← Image.name b stop (names+value)))
    | n => throw s!"symbol {name} has unknown type {n}"
  return { name, place, external, hidden := bit type 4, desc }

/-- The rows and, for each one in the file, its position without stabs. -/
def symbols (b : ByteArray) (v : View) (s : Sources) : Result (Array OutputSymbol × Array (Option Nat)) := do
  let some (rows,count,names,size) := s.symtab | return (#[],#[])
  require (rows+16*count ≤ b.size ∧ names+size ≤ b.size) "truncated symbol table"
  let mut out := #[]
  let mut places := #[]
  for i in [:count] do
    let p := rows+16*i
    if (← field b (p+4) 1) ≥ 32 then
      discard (name b (names+size) (names+(← field b p 4)))
      places := places.push none
    else
      places := places.push (some out.size)
      out := out.push (← symbol b v names (names+size) p)
  return (out,places)

/-- LC_DYSYMTAB says that local symbols come first, then definitions that
others can see, then undefined symbols. -/
private def grouped (ns : Array Nat) (rows : Array OutputSymbol) (places : Array (Option Nat)) : Result Unit := do
  let row := fun i => (places[i]?.join).bind (rows[·]?)
  let mut start := 0
  for (first,count,kind) in [(ns[0]!,ns[1]!,0),(ns[2]!,ns[3]!,1),(ns[4]!,ns[5]!,2)] do
    require (count = 0 ∨ first = start) "the symbol groups are not in order"
    require (start+count ≤ places.size) "the symbol groups are longer than the table"
    for i in [start:start+count] do
      match row i with
      | none => require (kind == 0) "a stab among external symbols"
      | some s =>
        let undefined := match s.place with | .undefined .. => true | _ => false
        require (s.external == (kind != 0) && undefined == (kind == 2)) s!"symbol {s.name} is in the wrong group"
    start := start+count
  require (start = places.size) "the symbol groups leave out symbols"

def indirect (b : ByteArray) (s : Sources) (rows : Array OutputSymbol) (places : Array (Option Nat)) :
    Result (Array Indirect) := do
  let some ns := s.dysymtab | return #[]
  grouped ns rows places
  let mut out := #[]
  for i in [:ns[13]!] do
    let n ← field b (ns[12]!+4*i) 4
    -- INDIRECT_SYMBOL_LOCAL and INDIRECT_SYMBOL_ABS
    if n ∈ [0x80000000,0x40000000,0xc0000000] then out := out.push .unnamed
    else match places[n]? with
      | some (some k) => out := out.push (.symbol k)
      | _ => throw s!"indirect symbol {i} names row {n}"
  return out

end MachoLink.Image
