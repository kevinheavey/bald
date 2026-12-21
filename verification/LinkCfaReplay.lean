import LinkReferenceFrameStream

/-! Replay the PCs and register/stack snapshots from the native
call-frame probe. Only the program headers and loaded bytes of the
executable supply the rule for each snapshot. -/
open LinkReference.Frames Relr.Elf

private def replay (image trace : ByteArray) (i : Nat) (index : List LinkObjects.Unwind.Row) :
    IO Unit := do
  let word := fun j => number trace (56*i+8*j) 8
  let pc := word 0
  let sp := word 4
  let regs : Cfa.Words := fun
    | 7 => some (word 1)
    | 6 => some (word 2)
    | 13 => some (word 3)
    | 16 => some pc
    | _ => none
  -- With RIP in r13, deliberately withhold the stack copy.
  let stack : Cfa.Words := fun a =>
    if a+16 == sp then some (word 6)
    else if a+8 == sp && word 3 == 0 then some (word 5)
    else none
  let some row := Stream.rules image index pc | throw (IO.userError s!"no CFA rule at {pc}")
  unless row.caller regs stack == some (sp,word 5) do
    throw (IO.userError s!"wrong caller at {pc}")
  unless Cfa.recover regs stack sp 6 (row.rule 6) == some 0x2ff1 do
    throw (IO.userError s!"wrong saved frame pointer at {pc}")

private def expressions : IO Unit := do
  let regs : Cfa.Words := fun i => if i == 7 then some 0x400 else none
  let mem : Cfa.Words := fun a => if a == 0x408 then some 0x2aff else none
  let vectors : List (List Nat × Option Nat) := [
    ([0x77,8,0x06],some 0x2aff), ([0x77,8,0x94,1],some 255),
    ([0x77,0,0x06],none), ([0x7c,0],none),
    ([0x09,248,0x33,0x1b,0x19],some 2), ([0x11,0x78,0x32,0x26,0x1f],some 2),
    ([0x32,0x33,0x34,0x17,0x1c,0x1e],some (2^64-4)),
    ([0x34,0x33,0x15,1,0x22,0x16,0x1d],some 3),
    ([0x39,0x30,0x1b],none), ([0x38,0x30,0x1d],none),
    ([0x31,0x08,64,0x24],none), ([0x30,0x20,0x31,0x22],some 0),
    ([0x31,0x31,0x28,0xfc,0xff],none), -- loop with a possible exit
    ([0x33,0x31,0x1c,0x12,0x28,0xfa,0xff],some 0)]
  for (bs,expected) in vectors do
    let some code := Cfa.Dwarf.decode false bs | throw (IO.userError s!"bad expression {bs}")
    let value := Cfa.Dwarf.eval code ⟨regs,mem,none⟩
    unless value == expected do throw (IO.userError s!"wrong expression {bs} gave {value}")
  for bs in [[],[0x13],[0x31,0x14],[0x31,0x13],[0x9c],[0x31,0x2f,0xfd,0xff],
      [0x31,0x28,1,0,0x30],[0x10,128],[0x11,128],[0x31,0x94,9],
      [0x10] ++ List.replicate 9 255 ++ [2], List.replicate 65 0x31] do
    unless (Cfa.Dwarf.decode false bs).isNone do throw (IO.userError s!"accepted {bs}")
  for op in [[13,7],[14,8],[19,0]] do
    let some ops := Cfa.decode ([15,2,0x77,8] ++ op) | throw (IO.userError "invalid CFA test")
    unless (Cfa.interpret ops 1).isNone do throw (IO.userError "modified an expression as a register")

def main (args : List String) : IO Unit := do
  if args == ["--expressions"] then return ← expressions
  let [file,log] := args | throw (IO.userError "usage: LinkCfaReplay IMAGE TRACE")
  let image ← IO.FS.readBinFile file
  let trace ← IO.FS.readBinFile log
  unless trace.size == 6*56 do throw (IO.userError "expected six stack snapshots")
  let frame ← IO.ofExcept (Stream.read image 1)
  for i in [:6] do replay image trace i frame.tables.index
