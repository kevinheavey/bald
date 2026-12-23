import SystemLinkX86
import SystemLinkAArch64
import SystemLinkRiscV
import SystemLinkLoongArch
import SystemLinkPower
import SystemLinkI386
import SystemLinkArm
import SystemLinkS390
import SystemLinkM68k
import SystemLinkSh
import SystemLinkPpc32
import SystemLinkSparc

/-! The meaning of a relocation type on each machine. -/
namespace SystemLink

/-- Assemblers for RISC-V and LoongArch write the distance between two
labels as a chain of additions and subtractions. Joined into one, it gets
one of these numbers plus the width of the field. -/
def differenceCode (width : Nat) : Nat := 0x20000000+width
/-- The same when the second label is the field itself. -/
def relativeCode (width : Nat) : Nat := 0x30000000+width

private def shared (code : Nat) : Option Rule :=
  match code/0x10000000, code%0x10000000 with
  | 2, 8 => some (.whole .difference 8 .wrap)
  | 2, w => if [1,2,4].contains w then some (.whole .difference w .either) else none
  | 3, 8 => some (.whole .relative 8 .wrap)
  | 3, 4 => some (.whole .relative 4 .signed)
  | _, _ => none

namespace Machine

def rule (m : Machine) (code : Nat) : Option Rule :=
  if code ≥ 0x20000000 then shared code else
  match m with
  | .x86 | .x32 => X86.rule code
  | .i386 => I386.rule code
  | .arm => Arm.rule code
  | .s390 => S390.rule code
  | .m68k => M68k.rule code
  | .sh => Sh.rule code
  | .ppc32 => Ppc32.rule code
  | .sparc => Sparc.rule code
  | .aarch64 => AArch64.rule code
  | .riscv => RiscV.rule code
  | .loongarch => LoongArch.rule code
  | .power => Power.rule code

/-- The addend that a field holds, on machines without room for it in the
relocation. -/
def implicit (m : Machine) (code : Nat) (r : Rule) (word : Nat) : Int :=
  if m == .arm then Arm.implicit code r word else r.implicit word

/-- A note about an instruction, which changes no bytes. -/
def marker : Machine → Nat → Bool
  | .x86 | .x32 => X86.marker
  | .i386 => I386.marker
  | .arm => Arm.marker
  | .s390 => S390.marker
  | .m68k => M68k.marker
  | .sh => Sh.marker
  | .ppc32 => Ppc32.marker
  | .sparc => Sparc.marker
  | .aarch64 => AArch64.marker
  | .riscv => RiscV.marker
  | .loongarch => LoongArch.marker
  | .power => Power.marker

/-- Code reaches this function by a short call at this distance from its
address. Only PowerPC functions have a second entry. -/
def entryOffset : Machine → Nat → Nat
  | .power, other => Power.entryOffset other
  | _, _ => 0

/-- The address of the code of a function, without the bit for its set. -/
def codeAddress (m : Machine) (a : Nat) : Nat := if m == .arm then a/2*2 else a

/-- Thumb code enters a PLT entry of ARM here. -/
def stubThumb : Nat := 16

/-- The caller must not assume the usual register use, so the loader has to
bind the function before the first call. -/
def variant (m : Machine) (other : Nat) : Bool := (m == .aarch64 || m == .riscv) && other &&& 0x80 != 0

end Machine
end SystemLink
