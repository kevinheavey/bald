import CoreLink
import ElfFormat

/-! The processors that a program can be linked for, and what their ABIs
fix apart from instructions: the numbers of dynamic relocations and the
place of thread-local storage. -/
namespace SystemLink

export CoreLink (Result require label named ofLetters letters spell plain le join)

inductive Machine where
  | x86 | aarch64 | riscv | loongarch
  /-- 64-bit little-endian PowerPC with the ELFv2 ABI. -/
  | power
  /-- x86-64 with addresses of four bytes. -/
  | x32
  | i386
  /-- 32-bit little-endian ARM with the EABI, in both instruction sets. -/
  | arm
  /-- 64-bit z/Architecture. -/
  | s390
  | m68k
  /-- Little-endian SH-4. -/
  | sh
  /-- 32-bit big-endian PowerPC with read-only PLT code. -/
  | ppc32
  /-- 64-bit SPARC V9. -/
  | sparc
  deriving DecidableEq, Repr, Inhabited

/-- What a dynamic relocation asks of the loader. -/
inductive LoaderRequest where
  /-- The address of a symbol plus the addend. -/
  | pointer
  /-- The address of a symbol, for a GOT entry. -/
  | slot
  /-- The address of a function, possibly at its first call. -/
  | jump
  /-- The load address plus the addend. -/
  | relative
  | copy
  /-- The TLS module of a symbol. -/
  | module
  /-- Its offset in the TLS block of that module. -/
  | block
  /-- Its offset from the thread pointer. -/
  | thread
  /-- A resolver and its argument for a TLS descriptor. -/
  | descriptor
  /-- The result of calling the function at the load address plus the addend. -/
  | indirect
  deriving DecidableEq, Repr, Inhabited

def LoaderRequest.all : List LoaderRequest :=
  [.pointer,.slot,.jump,.relative,.copy,.module,.block,.thread,.descriptor,.indirect]

namespace Machine

/-- e_machine -/
def code : Machine → Nat
  | .x86 | .x32 => 62 | .aarch64 => 183 | .riscv => 243 | .loongarch => 258 | .power => 21 | .i386 => 3 | .arm => 40
  | .s390 => 22 | .m68k => 4 | .sh => 42 | .ppc32 => 20 | .sparc => 43

def all : List Machine := [x86,aarch64,riscv,loongarch,power,x32,i386,arm,s390,m68k,sh,ppc32,sparc]

/-- Machines that the stages for freestanding static programs know as well. -/
def older : List Machine := [x86,aarch64,riscv,loongarch,power]

/-- The size of an address and the order of bytes. -/
def format : Machine → Relr.Elf.Format
  | .x86 | .aarch64 | .riscv | .loongarch | .power => {}
  | .x32 | .i386 | .arm | .sh => {word := 4}
  | .m68k | .ppc32 => {word := 4, big := true}
  | .s390 | .sparc => {big := true}

/-- Bytes in an address. -/
def word (m : Machine) : Nat := m.format.word

/-- One more than the largest address. Sums of addresses wrap there. -/
def space (m : Machine) : Nat := m.format.space

theorem space_cases (m : Machine) : m.space = 2^32 ∨ m.space = 2^64 := by cases m <;> decide

/-- Read `n` bytes of a file. -/
def read (m : Machine) (b : ByteArray) (p n : Nat) : Nat := m.format.number b p n

/-- Bytes in an entry of `.hash`. -/
def hashWord : Machine → Nat
  | .s390 => 8
  | _ => 4

/-- Bytes in an entry of the GOT. The code of x32 reads entries with the
instructions of x86-64. -/
def slot (m : Machine) : Nat := if m == .x32 then 8 else m.word

/-- Bytes that a dynamic relocation writes, apart from copies. -/
def written (m : Machine) : LoaderRequest → Nat
  | .descriptor => 2*m.slot
  | .module | .block | .thread => m.slot
  | _ => m.word

/-- Relocations have no addend of their own. It is in the field instead. -/
def inPlace : Machine → Bool
  | .i386 | .arm => true
  | _ => false

/-- Where the addend of a TLS descriptor lies in its two words then. -/
def descriptorAddend (m : Machine) : Nat := if m == .arm then 0 else m.slot

/-- The type of the section with the unwind table of ARM. The number has another
use on x86-64. -/
def unwindTable (m : Machine) : Option Nat := if m == .arm then some 0x70000001 else none

/-- The name of a section that the linker makes. Everything else here calls the
relocation tables `.rela`. -/
def spell (m : Machine) (name : String) : String :=
  if m.inPlace && name.startsWith ".rela." then ".rel." ++ (name.drop 6).toString else name

/-- `n` bytes for a file. -/
def store (m : Machine) (n v : Nat) : ByteArray := m.format.encode n v

/-- Bytes in a relocation. -/
def relocation (m : Machine) : Nat := m.format.relocation !m.inPlace

/-- Bytes in the file header and this many program headers. -/
def headers (m : Machine) (count : Nat) : Nat := m.format.header+m.format.program*count

/-- The number by which `-m` and scripts choose a machine: e_machine, plus a bit
for the second format of a processor. -/
def key (m : Machine) : Nat := m.code + if m == .x32 then 0x10000 else 0

def ofCode (n : Nat) : Option Machine := all.find? (·.key == n)

/-- The machine of a file, which must also have the format of that machine. -/
def ofFile (b : ByteArray) : Option Machine :=
  let f := Relr.Elf.Format.of b
  all.find? fun m => m.format == f && m.code == f.number b 18 2

def describe : Machine → String
  | .x86 => "x86-64" | .aarch64 => "AArch64" | .riscv => "RISC-V" | .loongarch => "LoongArch" | .power => "PowerPC"
  | .x32 => "x32" | .i386 => "i386" | .arm => "ARM"
  | .s390 => "s390x" | .m68k => "m68k" | .sh => "SH-4" | .ppc32 => "32-bit PowerPC" | .sparc => "SPARC V9"

/-- The relocation type of each request. RISC-V and LoongArch fill GOT
entries with their ordinary pointer relocation. Zero stands for a missing
type: some machines have no TLS descriptors or indirect functions. -/
def number : Machine → LoaderRequest → Nat
  | .x86, r => match r with
    | .pointer => 1 | .copy => 5 | .slot => 6 | .jump => 7 | .relative => 8 | .module => 16 | .block => 17
    | .thread => 18 | .descriptor => 36 | .indirect => 37
  | .aarch64, r => match r with
    | .pointer => 257 | .copy => 1024 | .slot => 1025 | .jump => 1026 | .relative => 1027 | .module => 1028
    | .block => 1029 | .thread => 1030 | .descriptor => 1031 | .indirect => 1032
  | .riscv, r => match r with
    | .pointer | .slot => 2 | .relative => 3 | .copy => 4 | .jump => 5 | .module => 7 | .block => 9 | .thread => 11
    | .descriptor => 12 | .indirect => 58
  | .loongarch, r => match r with
    | .pointer | .slot => 2 | .relative => 3 | .copy => 4 | .jump => 5 | .module => 7 | .block => 9 | .thread => 11
    | .descriptor => 14 | .indirect => 12
  | .power, r => match r with
    | .pointer => 38 | .copy => 19 | .slot => 20 | .jump => 21 | .relative => 22 | .module => 68 | .thread => 73
    | .block => 78 | .indirect => 248 | .descriptor => 0
  | .x32, r => match r with
    | .pointer => 10 | .copy => 5 | .slot => 6 | .jump => 7 | .relative => 8 | .module => 16 | .block => 17
    | .thread => 18 | .descriptor => 36 | .indirect => 37
  | .i386, r => match r with
    | .pointer => 1 | .copy => 5 | .slot => 6 | .jump => 7 | .relative => 8 | .thread => 14 | .module => 35
    | .block => 36 | .descriptor => 41 | .indirect => 42
  | .arm, r => match r with
    | .pointer => 2 | .descriptor => 13 | .module => 17 | .block => 18 | .thread => 19 | .copy => 20
    | .slot => 21 | .jump => 22 | .relative => 23 | .indirect => 160
  | .s390, r => match r with
    | .copy => 9 | .slot => 10 | .jump => 11 | .relative => 12 | .pointer => 22 | .module => 54 | .block => 55
    | .thread => 56 | .indirect => 61 | .descriptor => 0
  | .m68k, r => match r with
    | .pointer => 1 | .copy => 19 | .slot => 20 | .jump => 21 | .relative => 22 | .module => 40 | .block => 41
    | .thread => 42 | .descriptor | .indirect => 0
  | .sh, r => match r with
    | .pointer => 1 | .module => 149 | .block => 150 | .thread => 151 | .copy => 162 | .slot => 163 | .jump => 164
    | .relative => 165 | .descriptor | .indirect => 0
  | .ppc32, r => match r with
    | .pointer => 1 | .copy => 19 | .slot => 20 | .jump => 21 | .relative => 22 | .module => 68 | .thread => 73
    | .block => 78 | .indirect => 248 | .descriptor => 0
  | .sparc, r => match r with
    | .copy => 19 | .slot => 20 | .jump => 21 | .relative => 22 | .pointer => 32 | .module => 75 | .block => 77
    | .thread => 79 | .indirect => 249 | .descriptor => 0

/-- What a relocation type in a finished file asks for. -/
def request (m : Machine) (code : Nat) : Option LoaderRequest :=
  if code == 0 then none else LoaderRequest.all.find? fun r => m.number r == code

/-- The functions of the PLT are bound when the file is loaded, whatever the
options say. To bind them later, SH-4 needs the registers of a caller, and
the loader of SPARC changes the code. -/
def eager : Machine → Bool
  | .sh | .sparc => true
  | _ => false

/-- The slot of an imported function can hold its distance from the PLT code instead of its address. This
is the only kind of jump slot for which the loader of SPARC leaves the code alone. -/
def distant (m : Machine) : Bool := m == .sparc

/-- Reading a type back gives the request it was written for, except that
a GOT entry can look like a pointer with a zero addend. -/
theorem request_number (m : Machine) (r : LoaderRequest) (known : m.number r ≠ 0) :
    m.request (m.number r) = some r ∨ (r = .slot ∧ m.request (m.number r) = some .pointer) := by
  cases m <;> cases r <;> first | exact absurd rfl known | decide

/-- The thread pointer of the executable, relative to the TLS template at
`start`. On x86-64 the template ends there. On AArch64 a control block of
two words comes before it, padded to the alignment of the template. -/
def threadPointer (m : Machine) (start size align : Nat) : Nat :=
  match m with
  | .x86 | .x32 | .i386 | .s390 | .sparc => (start+size+align-1)/align*align
  | .aarch64 => start - (16+align-1)/align*align
  | .arm | .sh => start - (8+align-1)/align*align
  | .riscv | .loongarch => start
  | .power | .ppc32 | .m68k => start+0x7000

/-- `__tls_get_addr` adds this to the offset that it is given, so that
signed displacements reach more of a block. -/
def blockBias : Machine → Nat
  | .riscv => 0x800 | .power | .ppc32 | .m68k => 0x8000 | _ => 0

/-- The largest page that the usual kernels choose. -/
def pageSize : Machine → Nat
  | .x86 | .riscv | .x32 | .i386 | .s390 => 4096
  | .m68k => 8192
  | _ => 65536

/-- The words at the start of `.got.plt` that belong to the loader. -/
def slotHeader : Machine → Nat
  | .riscv | .loongarch | .power => 2
  | _ => 3

/-- The GNU property that is the intersection of all inputs, such as
support for shadow stacks or branch targets. -/
def property : Machine → Option Nat
  | .x86 | .x32 | .i386 => some 0xc0000002
  | .aarch64 => some 0xc0000000
  | _ => none

/-- An instruction without effect, for the gaps in code. RISC-V has a
shorter one, which its code can also need. -/
def nop : Machine → List Nat
  | .x86 | .x32 | .i386 => [0x90]
  | .aarch64 => [0x1f,0x20,0x03,0xd5]
  | .riscv => [0x01,0x00]
  | .loongarch => [0x00,0x00,0x40,0x03]
  | .power => [0x00,0x00,0x00,0x60]
  | .arm => [0x00,0x00,0xa0,0xe1]
  | .s390 => [0x07,0x07]
  | .m68k => [0x4e,0x71]
  | .sh => [0x09,0x00]
  | .ppc32 => [0x60,0x00,0x00,0x00]
  | .sparc => [0x01,0x00,0x00,0x00]

/-- The directory name of Debian's libraries. -/
def triple : Machine → String
  | .x86 => "x86_64-linux-gnu" | .aarch64 => "aarch64-linux-gnu" | .riscv => "riscv64-linux-gnu"
  | .loongarch => "loongarch64-linux-gnu" | .power => "powerpc64le-linux-gnu"
  | .x32 => "x86_64-linux-gnux32" | .i386 => "i386-linux-gnu" | .arm => "arm-linux-gnueabihf"
  | .s390 => "s390x-linux-gnu" | .m68k => "m68k-linux-gnu" | .sh => "sh4-linux-gnu"
  | .ppc32 => "powerpc-linux-gnu" | .sparc => "sparc64-linux-gnu"

/-- Combine the ABI flags of two objects. Extensions add up, and the
calling conventions have to agree. -/
def joinFlags (m : Machine) (a b : Nat) : Result Nat := do
  match m with
  | .riscv =>
    -- Compressed code and total store order, against the float and base ABI.
    require (a &&& 0x1e == b &&& 0x1e) "incompatible floating-point ABI"
    return a ||| b
  | .loongarch =>
    require (a &&& 7 == b &&& 7) "incompatible floating-point ABI"
    return a ||| b
  -- The processor that code needs.
  | .m68k => return a ||| b
  | .sh => return max a b
  | .sparc =>
    -- The last two bits are the memory model, where zero is the strictest.
    return (a ||| b)/4*4 + min (a%4) (b%4)
  | .arm =>
    -- The version of the EABI, and the registers of floating-point arguments.
    require (a/2^24 == 5 && b/2^24 == 5) "expected version 5 of the ARM EABI"
    require (a &&& 0x800000 == 0 && b &&& 0x800000 == 0) "big-endian ARM code is not supported"
    require ((a ||| b) &&& 0x600 != 0x600) "incompatible floating-point ABI"
    return a ||| b
  | .power =>
    require (a ≤ 2 && b ≤ 2 && a != 1 && b != 1) "expected the ELFv2 ABI"
    return 2
  | _ => return 0

end Machine
end SystemLink
