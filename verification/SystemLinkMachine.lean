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
  | .x86 => 62 | .aarch64 => 183 | .riscv => 243 | .loongarch => 258 | .power => 21

def all : List Machine := [x86,aarch64,riscv,loongarch,power]

/-- The size of an address and the order of bytes. -/
def format : Machine → Relr.Elf.Format
  | _ => {}

/-- Bytes in an address. -/
def word (m : Machine) : Nat := m.format.word

/-- One more than the largest address. Sums of addresses wrap there. -/
def space (m : Machine) : Nat := m.format.space

theorem space_cases (m : Machine) : m.space = 2^32 ∨ m.space = 2^64 := by cases m <;> decide

/-- Read `n` bytes of a file. -/
def read (m : Machine) (b : ByteArray) (p n : Nat) : Nat := m.format.number b p n

/-- Bytes in an entry of `.hash`. -/
def hashWord : Machine → Nat
  | _ => 4

/-- Bytes in an entry of the GOT. -/
def slot (m : Machine) : Nat := m.word

/-- Bytes that a dynamic relocation writes, apart from copies. -/
def written (m : Machine) : LoaderRequest → Nat
  | .descriptor => 2*m.slot
  | _ => m.word

/-- Relocations have no addend of their own. It is in the field instead. -/
def inPlace : Machine → Bool
  | _ => false

/-- Where the addend of a TLS descriptor lies in its two words then. -/
def descriptorAddend (m : Machine) : Nat := m.slot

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

def ofCode (n : Nat) : Option Machine := all.find? (·.code == n)

/-- The machine of a file, which must also have the format of that machine. -/
def ofFile (b : ByteArray) : Option Machine :=
  let f := Relr.Elf.Format.of b
  all.find? fun m => m.format == f && m.code == f.number b 18 2

def describe : Machine → String
  | .x86 => "x86-64" | .aarch64 => "AArch64" | .riscv => "RISC-V" | .loongarch => "LoongArch" | .power => "PowerPC"

/-- The relocation type of each request. RISC-V and LoongArch fill GOT
entries with their ordinary pointer relocation. PowerPC has no TLS
descriptors, and zero stands for the missing type. -/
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

/-- What a relocation type in a finished file asks for. -/
def request (m : Machine) (code : Nat) : Option LoaderRequest :=
  if code == 0 then none else LoaderRequest.all.find? fun r => m.number r == code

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
  | .x86 => (start+size+align-1)/align*align
  | .aarch64 => start - (16+align-1)/align*align
  | .riscv | .loongarch => start
  | .power => start+0x7000

/-- `__tls_get_addr` adds this to the offset that it is given, so that
signed displacements reach more of a block. -/
def blockBias : Machine → Nat
  | .riscv => 0x800 | .power => 0x8000 | _ => 0

/-- The largest page that the usual kernels choose. -/
def pageSize : Machine → Nat
  | .x86 | .riscv => 4096
  | _ => 65536

/-- The words at the start of `.got.plt` that belong to the loader. -/
def slotHeader : Machine → Nat
  | .x86 | .aarch64 => 3
  | _ => 2

/-- The GNU property that is the intersection of all inputs, such as
support for shadow stacks or branch targets. -/
def property : Machine → Option Nat
  | .x86 => some 0xc0000002
  | .aarch64 => some 0xc0000000
  | _ => none

/-- An instruction without effect, for the gaps in code. RISC-V has a
shorter one, which its code can also need. -/
def nop : Machine → List Nat
  | .x86 => [0x90]
  | .aarch64 => [0x1f,0x20,0x03,0xd5]
  | .riscv => [0x01,0x00]
  | .loongarch => [0x00,0x00,0x40,0x03]
  | .power => [0x00,0x00,0x00,0x60]

/-- The directory name of Debian's libraries. -/
def triple : Machine → String
  | .x86 => "x86_64-linux-gnu" | .aarch64 => "aarch64-linux-gnu" | .riscv => "riscv64-linux-gnu"
  | .loongarch => "loongarch64-linux-gnu" | .power => "powerpc64le-linux-gnu"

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
  | .power =>
    require (a ≤ 2 && b ≤ 2 && a != 1 && b != 1) "expected the ELFv2 ABI"
    return 2
  | _ => return 0

end Machine
end SystemLink
