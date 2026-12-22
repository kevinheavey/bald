import LinkPicStartup

/-! An independent decoder for the x86-64 instructions in the two
relocation loops. The PC is a byte offset in the current block.
Keep unbounded representatives of addresses, observing their low 64
bits at comparisons, memory accesses and transfer of control. CF and
ZF are tracked at the instructions that feed conditional branches.
The store log is interpreted by Bootstrap.store. -/
namespace LinkReference.Pic.X86
open Relr Relr.Elf

inductive Op where
  | compare
  | je (target : Nat)
  | offset
  | advance (stride : Nat)
  | shift
  | jc (target : Nat)
  | direct
  | addWord
  | bump
  | jump (target : Nat)
  | count (value : Nat)
  | jnc (target : Nat)
  | dec
  | jne (target : Nat)
  | addend
  | addBias
  | storeWord
  deriving DecidableEq, Repr

/-- Branch targets are block offsets. Reject a jump before the block
instead of letting natural subtraction turn it into a jump to zero. -/
private def short (op : Nat → Op) (pc byte : Nat) : Option (Op × Nat) :=
  if byte < 128 then some (op (pc + 2 + byte),2)
  else if byte < 256 && 256 ≤ pc + 2 + byte then some (op (pc + 2 + byte - 256),2)
  else none

/-- Only the actual ModRM and SIB operands of this subset are accepted.
Conditional targets are computed from the signed byte following the
opcode and the address immediately after that byte. -/
def decode (code : List Nat) (pc : Nat) : Option (Op × Nat) :=
  match code.drop pc with
  | 0x48::0x39::0xfe::_ => some (.compare,3)
  | 0x74::d::_ => short .je pc d
  | 0x48::0x8b::0x0e::_ => some (.offset,3)
  | 0x48::0x83::0xc6::8::_ => some (.advance 8,4)
  | 0x48::0x83::0xc6::24::_ => some (.advance 24,4)
  | 0x48::0xd1::0xe9::_ => some (.shift,3)
  | 0x72::d::_ => short .jc pc d
  | 0x4c::0x8d::4::0x48::_ => some (.direct,4)
  | 0x49::1::0::_ => some (.addWord,3)
  | 0x49::0x83::0xc0::8::_ => some (.bump,4)
  | 0xeb::d::_ => short .jump pc d
  | 0x41::0xb9::n::0::0::0::_ => some (.count n,6)
  | 0x73::d::_ => short .jnc pc d
  | 0x41::0xff::0xc9::_ => some (.dec,3)
  | 0x75::d::_ => short .jne pc d
  | 0x4c::0x8b::0x46::16::_ => some (.addend,4)
  | 0x49::1::0xc0::_ => some (.addBias,3)
  | 0x4c::0x89::4::8::_ => some (.storeWord,4)
  | _ => none

example : decode [0xeb,0xfe] 0 = some (.jump 0,2) := rfl
example : decode [0xeb,0xfd] 0 = none := rfl

structure Reg where
  ax : Nat
  cx : Nat
  dx : Nat
  sp : Nat
  si : Nat
  di : Nat
  r8 : Nat
  r9 : Nat
  cf : Bool
  zf : Bool
  log : List Mixed.Action

def next (op : Op) (pc len : Nat) (s : Reg) : Nat :=
  match op with
  | .je t => if s.zf then t else pc + len
  | .jne t => if s.zf then pc + len else t
  | .jc t => if s.cf then t else pc + len
  | .jnc t => if s.cf then pc + len else t
  | .jump t => t
  | _ => pc + len

def incWord (p : Nat) : Mixed.Action := ⟨p % 2^64,none⟩

/-- A table load uses RSI or RSI+16. A RELR memory add records an
implicit addend. A RELA memory store records the computed sum. -/
def exec (read : Nat → Nat) (op : Op) (s : Reg) : Reg :=
  match op with
  | .compare => {s with zf := s.si % 2^64 == s.di % 2^64}
  | .offset => {s with cx := read s.si}
  | .advance n => {s with si := s.si+n}
  | .shift => {s with cf := s.cx.testBit 0, cx := s.cx >>> 1}
  | .direct => {s with r8 := s.ax + 2*s.cx}
  | .addWord => {s with log := s.log ++ [incWord s.r8]}
  | .bump => {s with r8 := s.r8+8}
  | .count n => {s with r9 := n}
  | .dec =>
    let v := if s.r9 == 0 then 2^32-1 else s.r9-1
    {s with r9 := v, zf := v == 0}
  | .addend => {s with r8 := read (s.si+16)}
  | .addBias => {s with r8 := s.r8 + s.ax}
  | .storeWord => {s with log := s.log ++ [⟨(s.ax+s.cx) % 2^64,some (s.r8 % 2^64)⟩]}
  | _ => s

inductive Steps (code : List Nat) (read : Nat → Nat) : Nat → Reg → Nat → Reg → Prop where
  | done (pc s) : Steps code read pc s pc s
  | step (op : Op) (len : Nat) {pc s stop t}
      (fetched : decode code pc = some (op,len))
      (tail : Steps code read (next op pc len s) (exec read op s) stop t) :
      Steps code read pc s stop t

theorem Steps.trans {code read i s j t k u} (first : Steps code read i s j t)
    (rest : Steps code read j t k u) : Steps code read i s k u := by
  induction first with
  | done => exact rest
  | step op len fetch _ ih => exact .step op len fetch (ih rest)

theorem Steps.preserved {code read i s j t} (path : Steps code read i s j t) :
    t.ax = s.ax ∧ t.dx = s.dx ∧ t.sp = s.sp := by
  induction path with
  | done => exact ⟨rfl,rfl,rfl⟩
  | step op _ _ _ ih =>
    cases op <;> simpa only [exec] using ih

/-- Decode a signed disp32 using the next RIP. -/
def target (b : ByteArray) (file pc : Nat) :=
  (((pc : Int) + 4 + LinkLayout.Form.signed.extend (number b file 4)) %
    LinkLayout.modulus).toNat

def span (loop : List Nat) (table : Option Table) :=
  if table.isSome then 14 + loop.length else 0

def finish (e : Parsed) := 20 + span relrLoop e.relr + span relaLoop e.other

def LoopBytes (b : ByteArray) (file pc stride : Nat) (loop : List Nat) (table : Option Table) : Prop :=
  ∀ t ∈ table.toList, t.size < 2^64 ∧ t.size % stride = 0 ∧
    Store.read (bytes b) file 3 = [0x48,0x8d,0x35] ∧
    target b (file+3) (pc+3) = t.address ∧
    Store.read (bytes b) (file+7) 3 = [0x48,0x8d,0x3d] ∧
    target b (file+10) (pc+10) = t.address + t.size ∧
    Store.read (bytes b) (file+14) loop.length = loop

instance (b file pc stride loop table) : Decidable (LoopBytes b file pc stride loop table) := by
  unfold LoopBytes
  infer_instance

def prologue := [0x48,0x8d,0x05,0,0,0,0,0x48,0xb9]
def subtract := [0x48,0x29,0xc8]

/-- Byte ranges fetched as instructions or read as relocation data. -/
def sources (b : ByteArray) (e : Parsed) :=
  (number b 24 8,finish e + 5) ::
    (e.relr.toList ++ e.other.toList).map (fun t => (t.address,t.size))

def Separate (b : ByteArray) (e : Parsed) : Prop :=
  ∀ r ∈ sources b e, r.1 + r.2 ≤ 2^64 ∧ ∀ a ∈ e.ops,
    a.site + 8 ≤ 2^64 ∧ (a.site + 8 ≤ r.1 ∨ r.1 + r.2 ≤ a.site)

instance (b e) : Decidable (Separate b e) := by
  unfold Separate
  infer_instance

def Code (b : ByteArray) (e : Parsed) (entry : Nat) : Prop :=
  let start := number b 24 8
  let second := 20 + span relrLoop e.relr
  let stop := finish e
  if e.relr.isNone && e.other.isNone then start = entry else
    ∃ f ∈ (Mapping.mapRange e.segments b.size start (stop+5)).toList,
      Store.read (bytes b) f 9 = prologue ∧ number b (f+9) 8 = start+7 ∧
      Store.read (bytes b) (f+17) 3 = subtract ∧
      LoopBytes b (f+20) (start+20) 8 relrLoop e.relr ∧
      LoopBytes b (f+second) (start+second) 24 relaLoop e.other ∧
      bytes b (f+stop) = 0xe9 ∧ target b (f+stop+1) (start+stop+1) = entry ∧
      Separate b e

instance (b e entry) : Decidable (Code b e entry) := by
  unfold Code
  infer_instance

def check (b : ByteArray) (entry : Nat) : Bool :=
  match Relr.Elf.parse b with
  | .ok e => decide (Code b e entry)
  | .error _ => false

end LinkReference.Pic.X86
