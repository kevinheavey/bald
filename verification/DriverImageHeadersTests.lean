import DriverImageHeaders

/-! Boundary and overwrite controls. No replacement image or placement
for the production theorem. -/
namespace LinkReference.Equivalence.DriverImageHeaders.Tests
open SystemLink Relr.Elf LinkRoutes

-- Check the writer's address arithmetic with a nonzero segment offset.
private def load (size : Nat) : Segment :=
  ⟨1,4,16,0x600010,size,size,4096,0x600010⟩

private def phdr (addr : Nat) : Segment :=
  ⟨6,4,64,addr,224,224,8,addr⟩

example : TableRow [load 272] 4 (phdr 0x600040) := by
  simp [TableRow,load,phdr]

example : ¬ TableRow [load 271] 4 (phdr 0x600040) := by
  simp [TableRow,load,phdr]

example : ¬ TableRow [load 272] 4 (phdr 0x600041) := by
  simp [TableRow,load,phdr]

example : ¬ TableRow [load 328] 5 (phdr 0x600040) := by
  simp [TableRow,load,phdr]

-- The GNU proof counts occurrences, even if the stack is not last.
example (ro rx rw stack : Segment) (r : ro.kind = 1) (x : rx.kind = 1) (w : rw.kind = 1)
    (rf : ro.flags = 4) (xf : rx.flags = 5) (wf : rw.flags = 6)
    (k : stack.kind = 0x6474e551) (f : stack.flags = 6)
    (off : ro.offset = 0) (fit : 288 ≤ ro.filesz)
    (width : ∀ s ∈ [stack,ro,rx,rw], DriverReadPages.Fits s) :
    Placement [ro,rx,rw] [stack,ro,rx,rw] :=
  Placement.gnu width (by simp [r,x,w,k]) (by simp [rf,xf,wf]) rfl
    ⟨ro,List.mem_cons_self,off,fit⟩ ⟨stack,List.mem_cons_self,k,f⟩

-- A write beyond the table and an earlier bad locator are harmless.
example (elf table : List UInt8) (len : elf.length = 64) :
    Writes ([(32,0)] ++ DriverWriters.emit 0 elf ++ DriverWriters.emit 64 table ++
      [(64+table.length,1)]) (elf ++ table) :=
  Writes.copies _ _ _ _ len (by simp)

-- Agreement with an earlier store does not hide a final overwrite.
example : ¬ Writes [(0,64),(0,65)] [64] := by
  intro h
  obtain ⟨rest,e⟩ := h.installed (zeros 1) (by decide)
  have bad := congrArg (fun xs => xs.head?) e
  change some (65 : UInt8) = some 64 at bad
  contradiction

end LinkReference.Equivalence.DriverImageHeaders.Tests
