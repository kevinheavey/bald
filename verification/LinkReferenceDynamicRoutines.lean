import LinkReferenceDynamicPack

/-! Fold the call fragments of each startup routine into one text range.
Use the normal text relocation and symbol machinery, including interposition
in a shared object. Only the entry and return sequences are synthesized. -/
namespace LinkReference.Dynamic.Batch
open Relr.Elf Relr.Elf.Objects

def prologue : List Nat := [0xf3,0x0f,0x1e,0xfa,0x48,0x83,0xec,8]
def epilogue : List Nat := [0x48,0x83,0xc4,8,0xc3]

def fieldsOf (p : Packing.Piece) :=
  (List.range (p.part.size / 5)).map fun i => p.addr + 5*i + 1

structure Text where
  group : Group
  routines : List (Nat × Routine) := []

/-- Entry is a valid indirect call target even when the resulting
object requires IBT. Stack alignment covers every contribution, and
alignment holes are executable NOPs. -/
def appendRoutine (files : List ObjectFile) (t : Text) (tag : Nat)
    (parts : List LinkObjects.Part) : Except String Text := do
  if parts.isEmpty then return t
  let p := t.group.piece
  let start := p.sec.size + prologue.length
  let slots := Packing.place start parts []
  let n := Packing.finish start parts []
  let align := parts.foldl (fun a x => max a x.alignment) p.align
  let all := t.group.slots ++ slots
  need (all.all fun x => align % max 1 x.part.alignment == 0) "incompatible startup alignment"
  let writes ← slots.mapM (copy files)
  let base := p.content ++ prologue ++ List.replicate (n-start) 0x90 ++ epilogue
  let piece :=
    {p with
      sec := {p.sec with size := n+epilogue.length}, align
      content := patched base writes}
  let routine : Routine := ⟨p.sec.size,slots.flatMap fieldsOf⟩
  return ⟨⟨piece,all⟩,t.routines ++ [(tag,routine)]⟩

end LinkReference.Dynamic.Batch
