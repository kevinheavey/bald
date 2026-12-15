import DynRuntimeEffects
import DynConcurrent

/-! x86-64 instruction forms used by glibc _dl_fixup. Each constructor
pairs an instruction encoding with its transition. Execution checks
the bytes at the actual program counter before taking each step. -/
namespace Relr.Dynamic.Glibc
open Store Elf

abbrev modulus : Nat := 2^64
abbrev Reg := Nat
abbrev ax : Reg := 0
abbrev cx : Reg := 1
abbrev dx : Reg := 2
abbrev bx : Reg := 3
abbrev sp : Reg := 4
abbrev bp : Reg := 5
abbrev si : Reg := 6
abbrev di : Reg := 7

structure Args where
  name : Nat
  object : Nat
  ref : Nat
  scope : Nat
  version : Nat
  kind : Nat
  flags : Nat
  skip : Nat
  deriving DecidableEq, Repr

structure Found where
  owner : Nat
  symbol : Nat
  waiter : Bool

structure Hooks where
  lookup : Args → Found
  resolve : Nat → Nat
  audit : Nat → Nat → Nat

inductive Event where
  | enter
  | lookup (a : Args)
  | exchange (old : Nat)
  | system (nr address op count timeout : Nat)
  | invoke (addr : Nat)
  | audit (index target : Nat)
  | write (address width value : Nat)
  deriving DecidableEq, Repr

/-- FS:0x10, FS:0x18 and FS:0x1c are the TCB self pointer,
multiple_threads and gscope_flag. They are disjoint from the stack,
object images and loader globals. RIP addresses are relative to ld.so. -/
structure State where
  reg : Reg → Nat
  mem : File
  pc : Nat
  zf : Bool
  tp : Nat
  multi : Nat
  flag : Nat
  done : Bool := false
  events : List Event := []

def State.put (s : State) (r v : Nat) : State :=
  {s with reg := fun k => if k == r then v else s.reg k}

def wordWrite (m : File) (p w v : Nat) :=
  applyWrite m ⟨p,order false (octets w (v % (256^w)))⟩

def State.save (s : State) (p w v : Nat) (stack := false) : State :=
  {s with
    mem := wordWrite s.mem p w v
    events := if stack then s.events else .write p w (v % (256^w)) :: s.events}

def State.log (s : State) (e : Event) := {s with events := e::s.events}

inductive Address where
  | base (r offset : Nat)
  | indexed (r i scale : Nat)
  | rip (offset : Nat)
  deriving Repr, DecidableEq

def Address.ptr (a : Address) (s : State) := match a with
  | .base r n => (s.reg r+n)%modulus
  | .indexed r i scale => (s.reg r+s.reg i*2^scale)%modulus
  | .rip n => (s.pc+n)%modulus

def Address.stack (a : Address) := match a with
  | .base r _ => r == sp
  | _ => false

def rex (wide : Bool) (r b : Nat) (i := 0) :=
  let x := (if wide then 8 else 0) + r/8*4 + i/8*2 + b/8
  if x == 0 then [] else [0x40+x]

def Address.prefixBytes (a : Address) (wide : Bool) (r : Reg) := match a with
  | .base b _ => rex wide r b
  | .indexed b i _ => rex wide r b i
  | .rip _ => rex wide r 0

def modrm (r b : Reg) := (r%8)*8 + b%8

def Address.encode (a : Address) (r : Reg) := match a with
  | .base b n =>
    let sib := b%8 == 4
    let sz := if n == 0 && b%8 != 5 then 0 else if n < 128 then 1 else 4
    let m := if sz == 0 then 0 else if sz == 1 then 64 else 128
    [m+modrm r b] ++ (if sib then [0x24] else []) ++ octets sz n
  | .indexed b i k =>
    let disp := b%8 == 5
    [(if disp then 64 else 0)+modrm r 4,k*64+modrm i b] ++ (if disp then [0] else [])
  | .rip n => [modrm r 5] ++ octets 4 n

/-- The instruction transition observes the *next* PC, as required
for relative control flow and RIP-relative addressing. -/
structure Insn where
  code : List Nat
  act : Hooks → State → State

def simple (code : List Nat) (f : State → State) : Insn := ⟨code,fun _ => f⟩

def push (r : Reg) : Insn :=
  simple (rex false 0 r ++ [0x50+r%8]) fun s =>
    let p := s.reg sp - 8
    (s.put sp p).save p 8 (s.reg r) true

def pushConst (v : Nat) : Insn :=
  simple [0x6a,v] fun s =>
    let p := s.reg sp - 8
    (s.put sp p).save p 8 v true

def pop (r : Reg) : Insn :=
  simple (rex false 0 r ++ [0x58+r%8]) fun s =>
    (s.put r (peek 8 s.mem (s.reg sp))).put sp (s.reg sp+8)

def ret : Insn := simple [0xc3] fun s =>
  {s.put sp (s.reg sp + 8) with done := true, pc := peek 8 s.mem (s.reg sp)}

def move (dest src : Reg) (wide := true) : Insn :=
  simple (rex wide src dest ++ [0x89,192+modrm src dest]) fun s =>
    s.put dest (if wide then s.reg src else s.reg src % 2^32)

def clear (r : Reg) : Insn :=
  simple (rex false r r ++ [0x31,192+modrm r r]) fun s => {s.put r 0 with zf := true}

def constant (r v : Nat) : Insn :=
  simple (rex false 0 r ++ [0xb8+r%8] ++ octets 4 v) fun s => s.put r v

def addrCode (a : Address) (r : Reg) (wide : Bool) (op : List Nat) :=
  a.prefixBytes wide r ++ op ++ a.encode r

def load (r : Reg) (a : Address) (w := 8) : Insn :=
  let op := if w == 1 then [0x0f,0xb6] else if w == 2 then [0x0f,0xb7] else [0x8b]
  simple (addrCode a r (w==8) op) fun s => s.put r (peek w s.mem (a.ptr s))

def store (a : Address) (r : Reg) : Insn :=
  simple (addrCode a r true [0x89]) fun s => s.save (a.ptr s) 8 (s.reg r) a.stack

def storeConst (a : Address) (n w : Nat) : Insn :=
  simple (addrCode a 0 (w==8) [0xc7] ++ octets 4 n) fun s => s.save (a.ptr s) w n a.stack

def lea (r : Reg) (a : Address) : Insn :=
  simple (addrCode a r true [0x8d]) fun s => s.put r (a.ptr s)

def alu (s : State) (r v : Nat) :=
  let x := v % modulus
  {s.put r x with zf := x == 0}

def add (dest src : Reg) : Insn :=
  simple (rex true src dest ++ [1,192+modrm src dest]) fun s =>
    alu s dest (s.reg dest+s.reg src)

def addMem (dest : Reg) (a : Address) : Insn :=
  simple (addrCode a dest true [3]) fun s => alu s dest (s.reg dest + peek 8 s.mem (a.ptr s))

def adjust (up : Bool) (n : Nat) : Insn :=
  simple [0x48,0x83,if up then 0xc4 else 0xec,n] fun s =>
    alu s sp (if up then s.reg sp+n else s.reg sp+modulus-n)

def shift (left : Bool) (r k : Nat) : Insn :=
  simple (rex true 0 r ++ [0xc1,(if left then 0xe0 else 0xe8)+r%8,k]) fun s =>
    alu s r (if left then s.reg r * 2^k else s.reg r / 2^k)

def mask (r n : Nat) : Insn :=
  let w := if n < 128 then 1 else 4
  simple (rex false 0 r ++ [if w == 1 then 0x83 else 0x81,0xe0+r%8] ++ octets w n)
    fun s => alu s r (s.reg r &&& n)

def test (r : Reg) (wide := true) : Insn :=
  simple (rex wide r r ++ [0x85,192+modrm r r]) fun s =>
    {s with zf := (if wide then s.reg r else s.reg r % 2^32) == 0}

def testMem (a : Address) (n : Nat) : Insn :=
  simple (addrCode a 0 false [0xf6] ++ [n]) fun s => {s with zf := (s.mem (a.ptr s) &&& n) == 0}

def compareReg (r v : Nat) : Insn :=
  simple (rex false 0 r ++ [0x83,0xf8+r%8,v]) fun s => {s with zf := s.reg r % 2^32 == v}

def cmpAL (v : Nat) : Insn := simple [0x3c,v] fun s => {s with zf := s.reg ax % 256 == v}

def cmpAbs : Insn :=
  simple [0x66,0x83,0x78,6,0xf1] fun s => {s with zf := peek 2 s.mem (s.reg ax+6) == 0xfff1}

def rel (d : Int) (w : Nat) := octets w (d % ((256:Int)^w)).toNat

def branch (eq short : Bool) (d : Int) : Insn :=
  let op := if short then [if eq then 0x74 else 0x75] else [0x0f,if eq then 0x84 else 0x85]
  simple (op ++ rel d (if short then 1 else 4)) fun s =>
    if s.zf == eq then {s with pc := ((s.pc:Int)+d).toNat} else s

def jump (short : Bool) (d : Int) : Insn :=
  simple ([if short then 0xeb else 0xe9] ++ rel d (if short then 1 else 4)) fun s =>
    {s with pc := ((s.pc:Int)+d).toNat}

/-- glibc uses FS loads on the fast path and an implicitly locked
32-bit exchange followed by FUTEX_WAKE_PRIVATE when the old flag is 2. -/
def multi (r : Reg) : Insn :=
  simple [0x64,0x8b,modrm r 4,0x25,0x18,0,0,0] fun s => s.put r s.multi

def enter : Insn := simple [0x64,0xc7,4,0x25,0x1c,0,0,0,1,0,0,0]
  fun s => {s.log .enter with flag := 1}

def exchange : Insn := simple [0x64,0x87,4,0x25,0x1c,0,0,0]
  fun s => {(s.put ax s.flag).log (.exchange s.flag) with flag := s.reg ax % 2^32}

def selfPtr : Insn := simple [0x64,0x48,0x8b,4,0x25,0x10,0,0,0] fun s => s.put ax s.tp

def syscall : Insn := simple [0x0f,0x05] fun s =>
  s.log (.system (s.reg ax) (s.reg di) (s.reg si) (s.reg dx) (s.reg 10))

/-- Calls are cut at returning ABI boundaries. The caller immediately
overwrites or discards the volatile registers omitted by these summaries. -/
def arguments (s : State) : Args :=
  ⟨s.reg di,s.reg si,peek 8 s.mem (s.reg dx),s.reg cx,s.reg 8,s.reg 9,
    peek 8 s.mem (s.reg sp),peek 8 s.mem (s.reg sp+8)⟩

def lookup : Insn :=
  ⟨[0xe8] ++ rel (0xae90-0x111d4) 4,fun h s =>
    let a := arguments s
    let res := h.lookup a
    let out := ((s.put ax res.owner).save (s.reg dx) 8 res.symbol true).log (.lookup a)
    {out with flag := if res.waiter && s.flag == 1 then 2 else s.flag}⟩

def invoke : Insn := ⟨[0xff,0xd2],fun h s =>
  (s.put ax (h.resolve (s.reg dx))).log (.invoke (s.reg dx))⟩

def audit : Insn :=
  ⟨[0xe8] ++ rel (0x18a00-0x11311) 4,fun h s =>
    let target := peek 8 s.mem (s.reg 8)
    let v := h.audit (s.reg si) target
    (s.save (s.reg 8) 8 v true).log (.audit (s.reg si) target)⟩

end Relr.Dynamic.Glibc
