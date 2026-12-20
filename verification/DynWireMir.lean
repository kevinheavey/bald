-- ELF relocation contract checked against the Aeneas extraction.
import DynTargets

namespace Relr.Dynamic.Wire

inductive Arch where
  | X86_64 | X86 | Aarch64 | Aarch64Be | Arm | ArmBe | Riscv64 | Riscv64Be | Riscv32 | Riscv32Be | Sh4 | Sh4Be | S390x | LoongArch64 | LoongArch32 | Ppc64 | Ppc64Be | Ppc64V1 | Ppc32 | Sparc64 | M68k
  deriving DecidableEq, Repr

def all : List Arch := [.X86_64,.X86,.Aarch64,.Aarch64Be,.Arm,.ArmBe,.Riscv64,.Riscv64Be,.Riscv32,.Riscv32Be,.Sh4,.Sh4Be,.S390x,.LoongArch64,.LoongArch32,.Ppc64,.Ppc64Be,.Ppc64V1,.Ppc32,.Sparc64,.M68k]

structure Layout where
  machine : Nat
  flags : Nat
  t : Abi.Target
  codes : Parity.Codes
  step : Nat

/-- The device ABI has no PLT. Keep it out of the host loader corpus. -/
def device : Layout := ⟨224,0,⟨8,false,false,13,3,3,0,false⟩,⟨0,0,0,0,0,0,0⟩,24⟩

/-- x32 uses ELF32 RELA records, but each GOT slot still occupies eight bytes. -/
def x32 : Layout := ⟨62,0,⟨4,false,false,8,10,6,7,false⟩,⟨5,37,18,36,16,17,0⟩,12⟩

def layout : Arch → Layout
  | .X86_64 => ⟨62,0,⟨8,false,false,8,1,6,7,true⟩,⟨5,37,18,36,16,17,0⟩,24⟩
  | .X86 => ⟨3,0,⟨4,false,true,8,1,6,7,true⟩,⟨5,42,14,41,35,36,0⟩,8⟩
  | .Aarch64 => ⟨183,0,⟨8,false,false,1027,257,1025,1026,true⟩,⟨1024,1032,1030,1031,1028,1029,0⟩,24⟩
  | .Aarch64Be => ⟨183,0,⟨8,true,false,1027,257,1025,1026,true⟩,⟨1024,1032,1030,1031,1028,1029,0⟩,24⟩
  | .Arm => ⟨40,83886080,⟨4,false,true,23,2,21,22,true⟩,⟨20,160,19,13,17,18,0⟩,8⟩
  | .ArmBe => ⟨40,83886080,⟨4,true,true,23,2,21,22,true⟩,⟨20,160,19,13,17,18,0⟩,8⟩
  | .Riscv64 => ⟨243,0,⟨8,false,false,3,2,2,5,true⟩,⟨4,58,11,12,7,9,2048⟩,24⟩
  | .Riscv64Be => ⟨243,0,⟨8,true,false,3,2,2,5,true⟩,⟨4,58,11,12,7,9,2048⟩,24⟩
  | .Riscv32 => ⟨243,0,⟨4,false,false,3,1,1,5,true⟩,⟨4,58,10,12,6,8,2048⟩,12⟩
  | .Riscv32Be => ⟨243,0,⟨4,true,false,3,1,1,5,true⟩,⟨4,58,10,12,6,8,2048⟩,12⟩
  | .Sh4 => ⟨42,9,⟨4,false,false,165,1,163,164,true⟩,⟨162,0,151,0,149,150,0⟩,12⟩
  | .Sh4Be => ⟨42,9,⟨4,true,false,165,1,163,164,true⟩,⟨162,0,151,0,149,150,0⟩,12⟩
  | .S390x => ⟨22,0,⟨8,true,false,12,22,10,11,true⟩,⟨9,61,56,0,54,55,0⟩,24⟩
  | .LoongArch64 => ⟨258,67,⟨8,false,false,3,2,2,5,true⟩,⟨4,12,11,14,7,9,0⟩,24⟩
  | .LoongArch32 => ⟨258,67,⟨4,false,false,3,1,1,5,true⟩,⟨4,12,10,13,6,8,0⟩,12⟩
  | .Ppc64 => ⟨21,2,⟨8,false,false,22,38,20,21,true⟩,⟨19,248,73,0,68,78,32768⟩,24⟩
  | .Ppc64Be => ⟨21,2,⟨8,true,false,22,38,20,21,true⟩,⟨19,248,73,0,68,78,32768⟩,24⟩
  | .Ppc64V1 => ⟨21,1,⟨8,true,false,22,38,20,21,false⟩,⟨19,247,73,0,68,78,32768⟩,24⟩
  | .Ppc32 => ⟨20,0,⟨4,true,false,22,1,20,21,true⟩,⟨19,248,73,0,68,78,32768⟩,12⟩
  | .Sparc64 => ⟨43,0,⟨8,true,false,22,32,20,21,false⟩,⟨19,249,79,0,75,77,0⟩,24⟩
  | .M68k => ⟨4,0,⟨4,true,false,22,1,20,21,true⟩,⟨19,0,42,0,40,41,32768⟩,12⟩

structure Record where
  site : Nat
  info : Nat
  addend : Int
  deriving Repr

inductive Issue where
  | symbol | kind | offset | addend | capacity | cursor
  deriving DecidableEq, Repr

namespace Mir

def sym (r : Record) := r.info / 2^32
def kind (r : Record) := r.info % 2^32

def jumpSlot (a : Arch) (site symbol : Nat) (addend : Int) : Record :=
  ⟨site,symbol <<< 32 ||| (layout a).t.jump,addend⟩

def issue (t : Abi.Target) (r : Record) : Option Issue :=
  if t.width != 4 then none
  else if sym r > 16777215 then some .symbol
  else if kind r > 255 then some .kind
  else if r.site ≥ 2^32 then some .offset
  else if !t.rel && !(decide (-(2^(32-1)) ≤ r.addend ∧ r.addend ≤ 2^32-1)) then some .addend
  else none

def words (t : Abi.Target) (r : Record) :=
  if t.width != 4 then [r.site,r.info,(r.addend % 2^64).toNat]
  else
    let i := sym r <<< 8 ||| kind r
    if t.rel then [r.site,i] else [r.site,i,(r.addend % 2^32).toNat]

def delayed (a : Arch) (r : Record) (mapped : Option Nat) : Option (Nat × Nat) :=
  if (layout a).t.rel && (r.addend != 0 || a == .X86 && kind r == 2) then
    mapped.map fun p => (p + 4 * (if a == .X86 && kind r == 41 then 1 else 0),
      (r.addend % 2^32).toNat)
  else none

end Mir
end Relr.Dynamic.Wire
