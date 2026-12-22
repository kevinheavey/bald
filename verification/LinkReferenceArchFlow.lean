import LinkReferenceArch

/-! Capture neighbouring file-backed code in packed order before
instruction edits. Scripts can reorder contributions and output
sections can raise the alignment of their first member. -/
namespace LinkReference.Arch.Flow
open LinkObjects LinkPlan

def neighbours (j : Job) :=
  let xs := (slots j).filter fun s => s.part.size > 0
  xs.zip xs.tail

/-- A new output section aligns to the maximum of its inputs. -/
def alignment (a b : Slot) :=
  if a.index == b.index then max 1 b.part.alignment else b.output.placed.group.align

def adjacent (a b : Slot) :=
  partPermissions a.part == 5 && partPermissions b.part == 5 && !a.part.zeroFill && !b.part.zeroFill &&
    a.piece.addr + a.part.size == b.piece.addr

end LinkReference.Arch.Flow
