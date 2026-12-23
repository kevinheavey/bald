import MachoLinkImageChain

/-! The opcode streams that dyld read before chained fixups. Offsets wrap
at 64 bits, which is how the streams step backwards. -/
namespace MachoLink.Image
open CoreLink

/-- The place that the next opcode acts on. -/
structure Cursor where
  segment : Option Segment := none
  offset : Nat := 0
  deriving Inhabited

def Cursor.move (c : Cursor) (n : Nat) : Cursor := { c with offset := (c.offset+n) % 2^64 }

/-- The address of the pointer here. -/
def Cursor.address (c : Cursor) : Result Nat := do
  let some s := c.segment | throw "an opcode acts before it sets a segment"
  require (c.offset+8 ≤ s.region.size) s!"an opcode acts at {c.offset} past the end of {s.region.name}"
  return s.region.address+c.offset

/-- `count` addresses, with `skip` bytes between one pointer and the next. -/
def Cursor.run (c : Cursor) (count skip : Nat) : Result (List Nat × Cursor) := do
  let some s := c.segment | throw "an opcode acts before it sets a segment"
  require (count*8 ≤ s.region.size) s!"an opcode repeats {count} times"
  go count c []
where
  go : Nat → Cursor → List Nat → Result (List Nat × Cursor)
    | 0, c, out => .ok (out.reverse,c)
    | n+1, c, out => do go n (c.move (8+skip)) ((← c.address) :: out)

def seek (v : View) (index offset : Nat) : Result Cursor := do
  let some s := v.segments[index]? | throw s!"an opcode names segment {index}"
  return ⟨some s,offset⟩

/-- Only padding follows the opcode that ends a stream. -/
def finished (b : ByteArray) (p stop : Nat) : Result Unit :=
  require ((List.range' p (stop-p)).all fun i => b.get! i == 0) s!"opcodes after the end at {p}"

def rebaseFrom (b : ByteArray) (v : View) (stop : Nat) : Nat → Nat → Cursor → Result (List Nat)
  | 0, _, _ => .ok []
  | fuel+1, p, c => do
    if p ≥ stop then return []
    let op ← byte b stop p
    let low := op%16
    let p := p+1
    let act := fun (count skip p : Nat) => do
      let (found,c) ← c.run count skip
      return found ++ (← rebaseFrom b v stop fuel p c)
    match op/16 with
    | 0 =>
      finished b p stop
      return []
    | 1 =>
      require (low = 1) s!"unknown rebase type {low}"
      rebaseFrom b v stop fuel p c
    | 2 =>
      let (offset,p) ← uleb b stop p
      rebaseFrom b v stop fuel p (← seek v low offset)
    | 3 =>
      let (n,p) ← uleb b stop p
      rebaseFrom b v stop fuel p (c.move n)
    | 4 => rebaseFrom b v stop fuel p (c.move (8*low))
    | 5 => act low 0 p
    | 6 =>
      let (count,p) ← uleb b stop p
      act count 0 p
    | 7 =>
      let (skip,p) ← uleb b stop p
      act 1 skip p
    | 8 =>
      let (count,p) ← uleb b stop p
      let (skip,p) ← uleb b stop p
      act count skip p
    | _ => throw s!"unknown rebase opcode {op}"

/-- The file holds the unslid address at each place to rebase. -/
def rebases (b : ByteArray) (v : View) (t : Table) : Result (Array Pointer) := do
  require (t.offset+t.size ≤ b.size) "truncated rebase opcodes"
  let found ← rebaseFrom b v (t.offset+t.size) (t.size+1) t.offset {}
  let pointers ← found.mapM fun address => do
    let some p := v.position address 8 | throw s!"no stored pointer to rebase at {address}"
    let word ← field b p 8
    return { address, word := .rebase (word%2^56), high := word/2^56 }
  return pointers.toArray

/-- The registers of a binding stream. -/
structure Binder where
  cursor : Cursor := {}
  symbol : Option (String × Bool) := none
  origin : Option Origin := none
  addend : Int := 0
  /-- Where this lazy pointer's instructions start. -/
  entry : Nat := 0
  deriving Inhabited

inductive Stream where
  | plain | weak | lazy
  deriving DecidableEq, Repr, Inhabited

def Binder.pointer (s : Stream) (r : Binder) (address : Nat) : Result Pointer := do
  let some (name,optional) := r.symbol | throw "an opcode binds before it sets a name"
  match s, r.origin with
  | .weak, _ => return { address, word := .bind .weak name r.addend optional, stage := .shared }
  | _, none => throw s!"an opcode binds {name} before it sets a library"
  | .plain, some o => return { address, word := .bind o name r.addend optional }
  | .lazy, some o => return { address, word := .bind o name r.addend optional, stage := .call r.entry }

/-- Pointers to bind, and names of the strong definitions in this image. -/
abbrev Bindings := List Pointer × List String

def bindFrom (b : ByteArray) (v : View) (s : Stream) (start stop : Nat) :
    Nat → Nat → Binder → Result Bindings
  | 0, _, _ => .ok ([],[])
  | fuel+1, p, r => do
    if p ≥ stop then return ([],[])
    let op ← byte b stop p
    let low := op%16
    let p := p+1
    let next := bindFrom b v s start stop fuel
    let act := fun (count skip p : Nat) => do
      let (found,cursor) ← r.cursor.run count skip
      let found ← found.mapM (r.pointer s)
      let (ps,ns) ← next p { r with cursor }
      return (found ++ ps,ns)
    let library := fun (n : Int) p => do
      require (s ≠ .weak) "a weak binding names a library"
      next p { r with origin := some (← origin n) }
    match op/16 with
    | 0 =>
      -- The stub helper starts an entry with nothing set, so each one has to stand alone.
      if s = .lazy then return ← next p { entry := p-start }
      finished b p stop
      return ([],[])
    | 1 => library low p
    | 2 =>
      let (n,p) ← uleb b stop p
      library n p
    | 3 =>
      require (low = 0 ∨ 13 ≤ low) s!"unknown special library {low}"
      library (if low = 0 then 0 else (low : Int)-16) p
    | 4 =>
      let (name,p) ← string b stop p
      let name := letters name
      require (low ∈ [0,1,8] ∧ (low = 8 → s = .weak)) s!"{name} has unknown flags {low}"
      if low = 8 then
        -- Opcodes after such a name bind to it, as after any other name.
        let (ps,ns) ← next p { r with symbol := some (name,false) }
        return (ps,name :: ns)
      next p { r with symbol := some (name,low = 1) }
    | 5 =>
      require (low = 1) s!"unknown binding type {low}"
      next p r
    | 6 =>
      let (addend,p) ← sleb b stop p
      next p { r with addend }
    | 7 =>
      let (offset,p) ← uleb b stop p
      next p { r with cursor := ← seek v low offset }
    | 8 =>
      let (n,p) ← uleb b stop p
      next p { r with cursor := r.cursor.move n }
    | 9 => act 1 0 p
    | 10 =>
      let (skip,p) ← uleb b stop p
      act 1 skip p
    | 11 => act 1 (8*low) p
    | 12 =>
      let (count,p) ← uleb b stop p
      let (skip,p) ← uleb b stop p
      act count skip p
    | _ => throw s!"unknown binding opcode {op}"

def bindings (b : ByteArray) (v : View) (s : Stream) (t : Table) : Result Bindings := do
  require (t.offset+t.size ≤ b.size) "truncated binding opcodes"
  bindFrom b v s t.offset (t.offset+t.size) (t.size+1) t.offset {}

end MachoLink.Image
