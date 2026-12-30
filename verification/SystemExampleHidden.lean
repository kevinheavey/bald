import SystemExampleReadSecond

/-! The second object with a hidden `f`, as both readers see it. -/
namespace SystemExample.Hidden
open LinkShared Relr.Elf.Objects
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The byte with the visibility of `f` is 2 instead of 0. -/
def bytes : ByteArray := second.set! 477 2
def info : FileInfo := ⟨#[⟨0,0,0,0,0,0,0,0⟩,⟨1,1,6,0x1f0,1,0,0,0⟩,⟨2,1,3,0x1f1,1,0,0,0⟩,⟨3,8,3,0x1f2,0,0,0,0⟩,⟨4,2,0,0x1c0,48,5,1,24⟩,⟨5,3,0,0x1f2,36,0,0,0⟩],4,
  #[⟨[],0,0,0,0,0⟩,⟨[102],1,0x10,2,0,0⟩]⟩

theorem old : readInfoAs 8 1 bytes = .ok info := by kernel_rfl

noncomputable def c : SystemLink.ObjectFile :=
  {b0 with path := "c.o", bytes := bytes, symbols := #[⟨"",0,0,0,.undefined,0,0,0⟩,⟨"f",1,0,2,.inside 1,0,0,0⟩]}
/-- What the Lean linker reads. -/
theorem read : SystemLink.ObjectFile.read "c.o" bytes = .ok c := (plain_is "c.o" bytes).trans (by unfold c; kernel_rfl)

#print axioms read
end SystemExample.Hidden
