import SystemLinkResolve

/-! The ELFv2 ABI lets compilers save registers by calls to functions that
the linker provides, which GCC does with -Os. The functions of one family
share their code: an entry handles its register and falls into the next. -/
namespace SystemLink.PowerSave

/-- A family is a name without its register number, the first number, the
code for each register and the code at the end. The save area ends at the
stack pointer, or at r12 or r0 where the name says so. -/
structure Family where
  name : String
  first : Nat
  each : Nat → List Nat
  finish : List Nat

/-- An instruction with a register, a base register and a displacement of
`8*(n-32)`. The low bits of the displacement are zero as in a DS form. -/
private def slot (op base n : Nat) : List Nat := [op + n*2^21 + base*2^16 + (0x10000-8*(32-n))]

/-- li r12, 16*(n-32), then an indexed access from r0. -/
private def vector (op n : Nat) : List Nat := [0x39800000 + (0x10000-16*(32-n)),op + n*2^21 + 12*2^16]

private def blr := 0x4e800020
/-- std r0, 16(r1) -/
private def saveReturn := [0xf8010010,blr]
/-- ld r0, 16(r1) and mtlr r0 -/
private def restoreReturn := [0xe8010010,0x7c0803a6,blr]

private def std := 0xf8000000
private def ld := 0xe8000000
private def stfd := 0xd8000000
private def lfd := 0xc8000000
private def stvx := 0x7c0001ce
private def lvx := 0x7c0000ce

def families : List Family := [
  ⟨"_savegpr0_",14,slot std 1,saveReturn⟩,⟨"_restgpr0_",14,slot ld 1,restoreReturn⟩,
  ⟨"_savegpr1_",14,slot std 12,[blr]⟩,⟨"_restgpr1_",14,slot ld 12,[blr]⟩,
  ⟨"_savefpr_",14,slot stfd 1,saveReturn⟩,⟨"_restfpr_",14,slot lfd 1,restoreReturn⟩,
  ⟨"_savevr_",20,vector stvx,[blr]⟩,⟨"_restvr_",20,vector lvx,[blr]⟩]

/-- An object with one family, whose names stay inside the output. -/
def Family.object (f : Family) : ObjectFile :=
  let count := 32-f.first
  let code := (List.range count).map fun i => f.each (f.first+i)
  let data := join ((code.flatten ++ f.finish).map (le 4))
  let step := 4*(f.each 31).length
  let symbols := (List.range count).map fun i =>
    ⟨f.name ++ toString (f.first+i),1,2,2,.inside 1,step*i,data.size-step*i,0⟩
  { path := "<register save functions>", machine := .power, flags := 2
    sections := #[default,⟨1,".text",1,6,4,data.size,0,0,data,#[]⟩]
    symbols := (⟨"",0,0,0,.undefined,0,0,0⟩ :: symbols).toArray
    comdats := [], groups := [], features := 0, markers := [], execStack := false, bytes := .empty, cuts := #[] }

/-- Like a library after all inputs, so that other definitions win. -/
def library : Input := .archive (families.map Family.object).toArray false

end SystemLink.PowerSave
