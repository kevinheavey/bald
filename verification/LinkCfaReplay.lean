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

def main (args : List String) : IO Unit := do
  let [file,log] := args | throw (IO.userError "usage: LinkCfaReplay IMAGE TRACE")
  let image ← IO.FS.readBinFile file
  let trace ← IO.FS.readBinFile log
  unless trace.size == 6*56 do throw (IO.userError "expected six stack snapshots")
  let frame ← IO.ofExcept (Stream.read image 1)
  for i in [:6] do replay image trace i frame.tables.index
