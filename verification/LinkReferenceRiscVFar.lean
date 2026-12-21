import LinkReferenceRiscVRelax

/-! The final fallback for an RV64 transfer outside AUIPC range. Jump
over an aligned absolute pointer, then load it through a PC-relative
pair. Keeping JALR last gives the requested register the address of
the original continuation. No data can execute by falling through. -/
namespace LinkReference.RiscV.Far
open Arch LinkPlan LinkObjects Relr.Elf

/-- Internal only. Input relocation decoding never accepts this code. -/
def code : Nat := 0x10000

def slot (pc : Nat) := 4 + needed (pc+4) 8

def head (temp : Nat) := 0x17 + temp*128

def load (temp whereAt : Nat) :=
  0x3003 + temp*32896 + (4096 + whereAt - 20)*1048576

def jump (temp rd : Nat) := 0x67 + rd*128 + temp*32768

def emit (align : Nat) (j : Job) (r : Fixup) (l : Layout) : ResultOf (List Site) := do
  let pc := r.place j l
  let dest := r.destination j l
  let off := slot pc
  let temp := r.original / 32
  let rd := r.original % 32
  need (r.width == 32 && 0 < temp && temp < 32 && !unresolvedWeak j r &&
    decide (0 ≤ dest ∧ dest < 2^64) && dest % ↑align == 0) "invalid RV64 far transfer"
  let put := fun n => word r.owner (r.offset+n)
  let pointer : Site := ⟨r.owner,r.offset+off,.abs64,r.key,r.addend,false⟩
  let fill := ((List.range 16).filter fun i => i+4 < off || off+8 ≤ i+4).map fun i =>
    (⟨r.owner,r.offset+4+i,.literal,none,0,false⟩ : Site)
  return [put 0 0x0140006f,pointer,put 20 (head temp),put 24 (load temp off),
          put 28 (jump temp rd)] ++ fill

end LinkReference.RiscV.Far
