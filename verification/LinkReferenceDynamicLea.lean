import LinkReferenceDynamicFixups

/-! GCC -fPIE can materialize the address of an imported type with
a RIP-relative LEA. Load its address from a GLOB_DAT slot instead.
Both instructions are seven bytes and use the same destination. -/
namespace LinkReference.Dynamic.Lea
open Relr.Elf

def read (b : ByteArray) (s : Objects.Section) (row base sym : Nat) : Except String Access :=
  let off := number b row 8
  let p := s.start+off
  let rex := bytes b (p-3)
  let modrm := bytes b (p-1)
  if number b (row+8) 4 == 2 && number b (row+16) 8 == 2^64-4 &&
      3 ≤ off && off+4 ≤ s.size && number b p 4 == 0 &&
      [0x48,0x4c].contains rex && bytes b (p-2) == 0x8d && modrm &&& 0xc7 == 5 then
    .ok ⟨base+off,sym,.load rex modrm⟩
  else
    .error "expected RIP-relative LEA for imported address"

/-- Change only the opcode. The containing action reserves the REX
and ModR/M bytes too. Ordinary GOT fixups supply the displacement. -/
def patch (loads : List Access) (p : Piece) :=
  if p.label != ".text" || loads.isEmpty then p else
    let ws := loads.map fun a => Relr.FileHistory.word 1 false (a.offset-2) 0x8b
    let data := Relr.Store.queue (fun i => p.content.getD i 0) ws
    {p with content := Relr.Store.read data 0 p.content.length}

end LinkReference.Dynamic.Lea
