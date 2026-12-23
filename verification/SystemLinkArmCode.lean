import SystemLinkLower

/-! Branches between the two instruction sets of 32-bit ARM. BL has a form that
switches, BLX, so a call is right for any target. Other branches cannot
switch, and SystemLinkThunk gives them code that does. -/
namespace SystemLink.Arm

/-- What a branch needs to know about its target. -/
structure Target where
  /-- The set of the target, for a function. Code without a symbol for a
  function has the set that the branch was assembled for. -/
  thumb : Option Bool
  /-- The branch goes to a PLT entry. These start in the ARM set, and other
  code in them, at `Machine.stubThumb`, starts in the Thumb set. -/
  entry : Bool

/-- Bytes between a branch and the address that it counts from. -/
def ahead (code : Nat) : Nat := if [10,30,51,102,103].contains code then 4 else 8

/-- Branches that stay in their instruction set. -/
def jumps : List Nat := [1,27,29,30,51]
def thumbJumps : List Nat := [30,51,102,103]

/-- Choose BL or BLX for one call, and the right entry for one jump. -/
def branch (c : Contribution) (target : Nat → Target) (r : Reloc) : Result (Option Lower.Change) := do
  let t := target r.symbol
  let byte := fun i => Relr.Elf.bytes c.data (r.offset+i)
  match r.code with
  | 28 =>
    let now := byte 3 == 0xfa || byte 3 == 0xfb
    let want := t.thumb.getD now
    -- A call under a condition cannot become BLX, but then it is not of this type.
    require (now || byte 3 == 0xeb) s!"unrecognized call in {c.name}"
    let top := if want then 0xfa else 0xeb
    return some ⟨r.offset+3,[top],[if want then {r with code := exchange+28} else r]⟩
  | 10 =>
    let now := byte 3 &&& 0x10 != 0
    let want := t.thumb.getD now
    if want then return some ⟨r.offset+3,[byte 3 ||| 0x10],[r]⟩
    -- The lowest bit of BLX is always zero.
    return some ⟨r.offset+2,[byte 2 - byte 2 % 2,byte 3 - (byte 3 &&& 0x10)],[{r with code := exchange+10}]⟩
  | code =>
    if !jumps.contains code && !thumbJumps.contains code then return none
    let thumb := thumbJumps.contains code
    if thumb && t.entry then return some ⟨r.offset,[],[{r with addend := r.addend+Machine.stubThumb}]⟩
    require (t.thumb.all (· == thumb)) s!"branch in {c.name} cannot switch the instruction set"
    return none

end SystemLink.Arm
