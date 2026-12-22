import LinkPicWriter

/-! Freestanding x86-64 relative relocation bootstrap. It needs
neither an interpreter nor a relocated pointer to find either table.
The original stack and the ABI's %rdx are left alone. All variable
operands go through the same field writer as user relocations. -/
namespace LinkReference.Pic
open LinkLayout LinkPlan

def literals (b : Base) (off : Nat) (xs : List Nat) : List Field :=
  xs.indexed.map fun (i,v) => ⟨.literal,b.file+off+i,b.address+off+i,0,v⟩

private def pc (b : Base) (off addr : Nat) :=
  Field.mk .pc32 (b.file+off) (b.address+off) addr (-4)

private def relrLoop := [
  -- %rsi = next word, %rdi = end. Shift the tag into CF.
  0x48,0x39,0xfe,0x74,0x32,0x48,0x8b,0x0e,0x48,0x83,0xc6,8,0x48,0xd1,0xe9,0x72,0x0d,
  -- Direct: %r8 = bias + 2 * payload. Add bias and advance.
  0x4c,0x8d,0x04,0x48,0x49,0x01,0,0x49,0x83,0xc0,8,0xeb,0xe2,
  -- Bitmap: advance %r8 once per bit, including trailing zeros.
  0x41,0xb9,63,0,0,0,0x48,0xd1,0xe9,0x73,3,0x49,0x01,0,
  0x49,0x83,0xc0,8,0x41,0xff,0xc9,0x75,0xef,0xeb,0xc9]

private def relaLoop := [
  -- Read r_offset and r_addend from an Elf64_Rela.
  0x48,0x39,0xfe,0x74,0x14,0x48,0x8b,0x0e,0x4c,0x8b,0x46,0x10,
  -- Install bias + addend at bias + offset, then advance 24 bytes.
  0x49,0x01,0xc0,0x4c,0x89,0x04,0x08,0x48,0x83,0xc6,0x18,0xeb,0xe7]

private def loopSize (size : Nat) (body : List Nat) :=
  if size == 0 then 0 else 14 + body.length

private def walk (b : Base) (off table size : Nat) (body : List Nat) : List Field :=
  if size == 0 then [] else
  -- Two RIP-relative LEAs set %rsi and %rdi to the bounds.
  literals b off [0x48,0x8d,0x35] ++ [pc b (off+3) table] ++
  literals b (off+7) [0x48,0x8d,0x3d] ++ [pc b (off+10) (table+size)] ++
  literals b (off+14) body

def startupSize (relrSize relaSize : Nat) :=
  20 + loopSize relrSize relrLoop + loopSize relaSize relaLoop + 5

def startup (b : Base) (relr relrSize rela relaSize entry : Nat) : List Field :=
  let second := 20 + loopSize relrSize relrLoop
  let finish := second + loopSize relaSize relaLoop
  -- lea 0(%rip),%rax; movabs $link_time_rip,%rcx; sub %rcx,%rax
  literals b 0 [0x48,0x8d,0x05,0,0,0,0,0x48,0xb9] ++
  [⟨.abs64,b.file+9,b.address+9,b.address+7,0⟩] ++ literals b 17 [0x48,0x29,0xc8] ++
  walk b 20 relr relrSize relrLoop ++ walk b second rela relaSize relaLoop ++
  literals b finish [0xe9] ++ [pc b (finish+1) entry]

end LinkReference.Pic
