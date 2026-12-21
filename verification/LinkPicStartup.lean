import LinkPicWriter

/-! Freestanding x86-64 RELR bootstrap. It needs neither an interpreter
nor a relocated address to find the table. The original stack and the
ABI's %rdx are left alone. All four variable operands are checked by
the same field writer as user relocations. -/
namespace LinkReference.Pic
open LinkLayout LinkPlan

def literals (b : Base) (off : Nat) (xs : List Nat) : List Field :=
  xs.indexed.map fun (i,v) => ⟨.literal,b.file+off+i,b.address+off+i,0,v⟩

def startupSize := 94

def startup (b : Base) (table size entry : Nat) : List Field :=
  let pc := fun off addr => Field.mk .pc32 (b.file+off) (b.address+off) addr (-4)
  -- lea 0(%rip),%rax; movabs $link_time_rip,%rcx; sub %rcx,%rax
  literals b 0 [0x48,0x8d,0x05,0,0,0,0,0x48,0xb9] ++
  [⟨.abs64,b.file+9,b.address+9,b.address+7,0⟩] ++
  literals b 17 [0x48,0x29,0xc8,0x48,0x8d,0x35] ++ [pc 23 table] ++
  literals b 27 [0x48,0x8d,0x3d] ++ [pc 30 (table+size)] ++
  literals b 34 [
    -- %rsi = next word, %rdi = end. Shift the tag into CF.
    0x48,0x39,0xfe,0x74,0x32,0x48,0x8b,0x0e,0x48,0x83,0xc6,8,0x48,0xd1,0xe9,0x72,0x0d,
    -- Direct: %r8 = bias + 2 * payload. Add bias and advance.
    0x4c,0x8d,0x04,0x48,0x49,0x01,0,0x49,0x83,0xc0,8,0xeb,0xe2,
    -- Bitmap: advance %r8 once per bit, including trailing zeros.
    0x41,0xb9,63,0,0,0,0x48,0xd1,0xe9,0x73,3,0x49,0x01,0,
    0x49,0x83,0xc0,8,0x41,0xff,0xc9,0x75,0xef,0xeb,0xc9,
    0xe9] ++ [pc 90 entry]

end LinkReference.Pic
