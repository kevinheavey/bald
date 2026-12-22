import DynRuntimeElf

/-! Checked x86-64 execution over an absolute-address runtime image.
Instruction fetch is tied to file-backed executable bytes. Register
inputs and flags are partial, so no path can consume an unknown value.
Private CALL/RET storage is abstracted by a stack of return PCs. -/
namespace Relr.Dynamic.Machine

open Store Elf Relr.Dynamic.Mixed Mapping

abbrev modulus : Nat := 0x10000000000000000

structure Domain where
  images : List Image
  cells : List Runtime.Cell
  /-- Address and length of each range whose live value is unknown,
  for example a host relocation outside the group being loaded. -/
  unavailable : List (Nat × Nat) := []

def permits (d : Domain) (bit p n : Nat) : Bool :=
  p+n ≤ 2^47 && (d.unavailable.all (fun (a,k) => p+n ≤ a || a+k ≤ p) && d.images.any fun o =>
    o.src.bias ≤ p && Runtime.permission o (p-o.src.bias) n bit)

/-- Keep resolver and callback stores clear of GNU_RELRO ranges and
the first three words of the loader's GOT, even during eager binding. -/
def unsealed (d : Domain) (p : Nat) : Bool :=
  d.images.all fun o =>
    Runtime.outsideRelro o p 8 &&
    (o.dir.ts.lookup 3).all (fun got =>
      p+8 ≤ o.src.bias+got || o.src.bias+got+24 ≤ p) &&
    o.dir.ss.all fun s =>
      s.kind != 0x6474e552 || p+8 ≤ o.src.bias+s.vaddr || o.src.bias+s.vaddr+s.memsz ≤ p

def writable (d : Domain) (p : Nat) : Bool :=
  p % 8 == 0 && permits d 1 p 8 && unsealed d p && d.cells.all fun c =>
    p+8 ≤ c.site || c.site + Runtime.reservation c ≤ p

def source (o : Image) (m : File) (pc n : Nat) : Bool :=
  o.src.bias ≤ pc && Runtime.permission o (pc-o.src.bias) n 0 &&
  match mapRange o.dir.ss o.src.bytes.size (pc-o.src.bias) n with
  | none => false
  | some off => read m pc n == read (bytes o.src.bytes) off n

def executable (d : Domain) (m : File) (pc n : Nat) :=
  0 < n && n ≤ 15 && pc+n ≤ 2^47 && d.images.any (fun o => source o m pc n)

def signed (n x : Nat) :=
  if x < 2^(n-1) then x else modulus - 2^n + x

def add (x y : Nat) := (x+y) % modulus

inductive Address
  | absolute (p : Nat)
  | based (reg displacement : Nat)
  deriving DecidableEq, Repr

inductive Input
  | reg (i : Nat)
  | imm (value : Nat)
  deriving DecidableEq, Repr

inductive Binary
  | move | plus | minus | compare | mask | xor | test
  deriving DecidableEq, Repr

inductive Condition
  | always | zero | nonzero | below | aboveEq
  deriving DecidableEq, Repr

inductive Op
  | binary (fn : Binary) (dst : Nat) (arg : Input)
  | lea (dst : Nat) (addr : Address)
  | readOp (fn : Binary) (dst : Nat) (addr : Address)
  | read32 (dst : Nat) (addr : Address)
  | test32 (dst src : Nat)
  | compareMem (addr : Address) (width imm : Nat)
  | cmov (cond : Condition) (dst src : Nat)
  | store (addr : Address) (src : Nat)
  | xadd (addr : Address) (src : Nat)
  | branch (cond : Condition) (target : Nat)
  | call (target : Nat)
  | ret
  | nop
  deriving DecidableEq, Repr

structure Instruction where
  size : Nat
  op : Op
  deriving DecidableEq, Repr

private def condition : Nat → Option Condition
  | 2 => some .below
  | 3 => some .aboveEq
  | 4 => some .zero
  | 5 => some .nonzero
  | _ => none

/-- Memory ModRM without SIB. For RIP-relative addressing the displacement
is relative to the end of the instruction, including any immediate. -/
private def address (m : File) (pc pos modrm base : Nat) (trailing := 0) :
    Option (Nat × Address) := do
  let mode := modrm / 64
  let rm := modrm % 8
  if mode == 3 || rm == 4 then none
  else if mode == 0 && rm == 5 then
    return (pos+4,.absolute (add (pc+pos+4+trailing) (signed 32 (peek 4 m (pc+pos)))))
  else if mode == 0 then return (pos,.based base 0)
  else if mode == 1 then return (pos+1,.based base (signed 8 (m (pc+pos))))
  else return (pos+4,.based base (signed 32 (peek 4 m (pc+pos))))

private def registerOp : Nat → Option Binary
  | 0x89 => some .move
  | 0x01 => some .plus
  | 0x29 => some .minus
  | 0x39 => some .compare
  | 0x21 => some .mask
  | 0x31 => some .xor
  | 0x85 => some .test
  | _ => none

private def immediateOp : Nat → Option Binary
  | 0 => some .plus
  | 4 => some .mask
  | 5 => some .minus
  | 6 => some .xor
  | 7 => some .compare
  | _ => none

/-- Decode a single instruction from dynamic bytes, without a supplied
instruction list, target address or branch direction. -/
def decode (m : File) (pc : Nat) : Option Instruction := do
  let b := m pc
  -- A zero-extended byte mask gives the same ZF and CF for TEST AL,imm8.
  if b == 0xa8 then return ⟨2,.binary .test 0 (.imm (m (pc+1)))⟩
  if b == 0xc3 then return ⟨1,.ret⟩
  if b == 0x90 then return ⟨1,.nop⟩
  if b == 0xf3 && peek 4 m pc == 0xfa1e0ff3 then return ⟨4,.nop⟩
  if b == 0xf3 && m (pc+1) == 0x90 then return ⟨2,.nop⟩
  if b == 0xe8 then return ⟨5,.call (add (pc+5) (signed 32 (peek 4 m (pc+1))))⟩
  if b == 0xe9 then return ⟨5,.branch .always (add (pc+5) (signed 32 (peek 4 m (pc+1))))⟩
  if b == 0xeb then return ⟨2,.branch .always (add (pc+2) (signed 8 (m (pc+1))))⟩
  if 0x70 ≤ b && b < 0x80 then
    let cond ← condition (b-0x70)
    return ⟨2,.branch cond (add (pc+2) (signed 8 (m (pc+1))))⟩
  if b == 0x0f && 0x80 ≤ m (pc+1) && m (pc+1) < 0x90 then
    let cond ← condition (m (pc+1)-0x80)
    return ⟨6,.branch cond (add (pc+6) (signed 32 (peek 4 m (pc+2))))⟩
  if 0xb8 ≤ b && b < 0xc0 then
    return ⟨5,.binary .move (b-0xb8) (.imm (peek 4 m (pc+1)))⟩
  if b == 0x8b then
    let md := m (pc+1)
    let (n,a) ← address m pc 2 md (md%8)
    return ⟨n,.read32 (md/8%8) a⟩
  if b == 0x85 then
    let md := m (pc+1)
    guard (md/64 = 3)
    return ⟨2,.test32 (md%8) (md/8%8)⟩
  if b == 0x83 || b == 0x80 then
    let md := m (pc+1)
    guard (md/8%8 = 7)
    let (n,a) ← address m pc 2 md (md%8) 1
    let w := if b == 0x80 then 1 else 4
    return ⟨n+1,.compareMem a w ((signed 8 (m (pc+n))) % 256^w)⟩
  let lock := b == 0xf0
  let pos := if lock then 1 else 0
  let rex := m (pc+pos)
  guard (0x48 ≤ rex ∧ rex < 0x50)
  let bump := (rex%2)*8
  let op := m (pc+pos+1)
  if lock then
    guard (op = 0x0f ∧ m (pc+3) = 0xc1)
    let md := m (pc+4)
    let (n,a) ← address m pc 5 md (md%8+bump)
    return ⟨n,.xadd a (md/8%8 + (rex/4%2)*8)⟩
  if op == 0x0f then
    let sub := m (pc+2)
    guard (0x40 ≤ sub ∧ sub < 0x50)
    let c ← condition (sub-0x40)
    let md := m (pc+3)
    guard (md/64 = 3)
    return ⟨4,.cmov c (md/8%8 + (rex/4%2)*8) (md%8+bump)⟩
  if 0xb8 ≤ op && op < 0xc0 then
    return ⟨10,.binary .move (op-0xb8+bump) (.imm (peek 8 m (pc+2)))⟩
  if op == 0xa9 then
    return ⟨6,.binary .test 0 (.imm (signed 32 (peek 4 m (pc+2))))⟩
  let md := m (pc+2)
  let r := md/8%8 + (rex/4%2)*8
  let base := md%8+bump
  if md/64 == 3 then
    if op == 0x83 || op == 0x81 then
      let fn ← immediateOp (md/8%8)
      let n := if op == 0x83 then 1 else 4
      return ⟨3+n,.binary fn base (.imm (signed (8*n) (peek n m (pc+3))))⟩
    if op == 0xc7 && md/8%8 == 0 then
      return ⟨7,.binary .move base (.imm (signed 32 (peek 4 m (pc+3))))⟩
    if op == 0xf7 && md/8%8 == 0 then
      return ⟨7,.binary .test base (.imm (signed 32 (peek 4 m (pc+3))))⟩
    let fn ← registerOp op
    return ⟨3,.binary fn base (.reg r)⟩
  if op == 0x83 && md/8%8 == 7 then
    let (n,a) ← address m pc 3 md base 1
    return ⟨n+1,.compareMem a 8 (signed 8 (m (pc+n)))⟩
  let (n,a) ← address m pc 3 md base
  match op with
  | 0x8d => return ⟨n,.lea r a⟩
  | 0x8b => return ⟨n,.readOp .move r a⟩
  | 0x03 => return ⟨n,.readOp .plus r a⟩
  | 0x33 => return ⟨n,.readOp .xor r a⟩
  | 0x89 => return ⟨n,.store a r⟩
  | _ => none

structure Registers where
  get : Nat → Option Nat
  zero : Option Bool := none
  carry : Option Bool := none

def Registers.set (f : Registers) (i x : Nat) : Option Registers :=
  if [0,1,2,6,7,8,9,10,11].contains i then
    some {f with get := fun j => if j == i then some (x % modulus) else f.get j}
  else none

def Registers.load (f : Registers) : Input → Option Nat
  | .reg i => f.get i
  | .imm x => some x

def Registers.location (f : Registers) : Address → Option Nat
  | .absolute p => some p
  | .based i disp => (f.get i).map (fun x => add x disp)

def Registers.taken (f : Registers) : Condition → Option Bool
  | .always => some true
  | .zero => f.zero
  | .nonzero => f.zero.map (!·)
  | .below => f.carry
  | .aboveEq => f.carry.map (!·)

def Registers.flags (f : Registers) (x : Nat) (carry : Bool) :=
  {f with zero := some (x == 0), carry := some carry}

def Registers.alu (f : Registers) (fn : Binary) (dst : Nat) (arg : Input) : Option Registers := do
  let y ← f.load arg
  if fn == .move then return ← f.set dst y
  let x ← f.get dst
  let (v,c) := match fn with
    | .plus => (add x y,decide (modulus ≤ x+y))
    | .minus | .compare => (add x (modulus-y),decide (x < y))
    | .test | .mask => (x &&& y,false)
    | .xor => (x ^^^ y,false)
    | .move => (y,false)
  let flags := f.flags v c
  if fn == .test || fn == .compare then return flags
  flags.set dst v

structure State where
  pc : Option Nat
  regs : Registers
  stack : List Nat
  mem : File

inductive Flow
  | continueAt (pc : Nat)
  | enter (pc back : Nat)
  | leave
  deriving DecidableEq, Repr

structure Change where
  regs : Registers
  flow : Flow
  put : Option (Nat × Nat) := none

def evaluate (d : Domain) (s : State) (next : Nat) (op : Op) : Option Change := do
  let f := s.regs
  let advance := Flow.continueAt next
  match op with
  | .ret => return ⟨f,.leave,none⟩
  | .nop => return ⟨f,advance,none⟩
  | .call p => return ⟨f,.enter p next,none⟩
  | .branch c p => return ⟨f,.continueAt (if ← f.taken c then p else next),none⟩
  | .binary fn i x => return ⟨← f.alu fn i x,advance,none⟩
  | .lea i a => return ⟨← f.set i (← f.location a),advance,none⟩
  | .read32 i a =>
    let p ← f.location a
    guard (p % 4 = 0 ∧ permits d 2 p 4 = true)
    return ⟨← f.set i (peek 4 s.mem p),advance,none⟩
  | .test32 dst src =>
    let x ← f.get dst
    let y ← f.get src
    return ⟨f.flags ((x &&& y) % 2^32) false,advance,none⟩
  | .compareMem a w imm =>
    let p ← f.location a
    guard (w ∈ [1,4,8] ∧ p % w = 0 ∧ permits d 2 p w = true)
    let x := peek w s.mem p
    return ⟨f.flags ((256^w+x-imm) % 256^w) (decide (x < imm)),advance,none⟩
  | .cmov c dst src =>
    if ← f.taken c then return ⟨← f.set dst (← f.get src),advance,none⟩
    return ⟨f,advance,none⟩
  | .readOp fn i a =>
    let p ← f.location a
    guard (p % 8 = 0 ∧ permits d 2 p 8 = true)
    return ⟨← f.alu fn i (.imm (peek 8 s.mem p)),advance,none⟩
  | .store a i =>
    let p ← f.location a
    return ⟨f,advance,some (p,← f.get i)⟩
  | .xadd a i =>
    let p ← f.location a
    guard (p % 8 = 0 ∧ permits d 2 p 8 = true)
    let old := peek 8 s.mem p
    let inc ← f.get i
    let sum := add old inc
    let flags := f.flags sum (decide (modulus ≤ old+inc))
    return ⟨← flags.set i old,advance,some (p,sum)⟩

def writes (e : Change) : List Write :=
  e.put.toList.map fun (p,v) => ⟨p,Runtime.word v⟩

def commit (s : State) (e : Change) : State :=
  let m := queue s.mem (writes e)
  match e.flow with
  | .continueAt p => ⟨some p,e.regs,s.stack,m⟩
  | .enter p back => ⟨some p,e.regs,back::s.stack,m⟩
  | .leave => ⟨s.stack.head?,e.regs,s.stack.tail,m⟩

structure Event where
  pc : Nat
  ins : Instruction
  flow : Flow
  put : Option (Nat × Nat)
  deriving DecidableEq, Repr

def eventOf (pc : Nat) (ins : Instruction) (e : Change) : Event := ⟨pc,ins,e.flow,e.put⟩

def step (d : Domain) (s : State) : Option (Event × State) := do
  let pc ← s.pc
  let ins ← decode s.mem pc
  guard (executable d s.mem pc ins.size = true)
  let e ← evaluate d s (pc+ins.size) ins.op
  guard (e.put.all (fun w => writable d w.1) = true)
  return (eventOf pc ins e,commit s e)

def execute (d : Domain) : Nat → State → Option (List Event × State)
  | 0, _ => none
  | fuel+1, s => do
    let (e,t) ← step d s
    if t.pc.isNone then return ([e],t)
    let (es,u) ← execute d fuel t
    return (e::es,u)


/-- A transition requires both code provenance and a decoded effect.
The event has no free next-PC, memory, register or branch-choice input. -/
def Transition (d : Domain) (s : State) (e : Event) (t : State) : Prop :=
  s.pc = some e.pc ∧ decode s.mem e.pc = some e.ins ∧
  executable d s.mem e.pc e.ins.size ∧
  ∃ f, evaluate d s (e.pc+e.ins.size) e.ins.op = some f ∧
    f.put.all (fun w => writable d w.1) ∧ f.flow = e.flow ∧
    f.put = e.put ∧ t = commit s f

inductive Path (d : Domain) : State → List Event → State → Prop
  | stop {s : State} (halt : s.pc = none) : Path d s [] s
  | step {s t u : State} {e : Event} {es : List Event}
      (first : Transition d s e t) (tail : Path d t es u) : Path d s (e::es) u

variable {d : Domain} {s t u : State} {e : Event} {es : List Event} {fuel : Nat}

private theorem bound {α β : Type} {x : Option α} {k : α → Option β} {y : β}
    (ok : (x >>= k) = some y) : ∃ a, x = some a ∧ k a = some y := by
  cases x with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

private theorem guarded {b : Bool} {r : Unit}
    (ok : (guard (b = true) : Option Unit) = some r) : b := by
  cases b
  · cases ok
  · rfl

theorem step_iff : step d s = some (e,t) ↔ Transition d s e t := by
  constructor
  · intro ok
    unfold step at ok
    obtain ⟨pc,hpc,ok⟩ := bound ok
    obtain ⟨i,hi,ok⟩ := bound ok
    obtain ⟨_,hx,ok⟩ := bound ok
    obtain ⟨f,hf,ok⟩ := bound ok
    obtain ⟨_,hw,ok⟩ := bound ok
    cases ok
    exact ⟨hpc,hi,guarded hx,f,hf,guarded hw,rfl,rfl,rfl⟩
  · rintro ⟨hpc,hi,hx,f,hf,hw,flow,w,rfl⟩
    rw [w] at hw
    simp [step,guard,hpc,hi,hx,hf,hw,eventOf,flow,w]

theorem fetch {e : Event} (ok : Transition d s e t) :
    0 < e.ins.size ∧ e.ins.size ≤ 15 ∧ e.pc+e.ins.size ≤ 2^47 ∧
    ∃ o ∈ d.images, ∃ off, o.src.bias ≤ e.pc ∧
      Runtime.permission o (e.pc-o.src.bias) e.ins.size 0 ∧
      mapRange o.dir.ss o.src.bytes.size (e.pc-o.src.bias) e.ins.size = some off ∧
      read s.mem e.pc e.ins.size = read (bytes o.src.bytes) off e.ins.size := by
  have h := ok.2.2.1
  simp only [executable,source,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,o,mem,⟨lo,perm⟩,row⟩ := h
  split at row
  · contradiction
  · exact ⟨a,b,c,o,mem,_,lo,perm,by assumption,eq_of_beq row⟩

theorem trace_iff (start : s.pc ≠ none) :
    execute d fuel s = some (es,t) ↔ Path d s es t ∧ es.length ≤ fuel := by
  induction fuel generalizing s es with
  | zero =>
    simp [execute]
    intro h
    intro heq; subst es
    cases h with
    | stop halt => exact start halt
  | succ f ih =>
    constructor
    · intro ok
      rw [execute] at ok
      obtain ⟨⟨x,y⟩,first,ok⟩ := bound ok
      have tr := step_iff.mp first
      simp only at ok
      split at ok
      · rename_i last
        cases ok
        exact ⟨.step tr (.stop (by simpa using last)),by simp⟩
      · rename_i more
        obtain ⟨⟨xs,z⟩,tail,ok⟩ := bound ok
        cases ok
        obtain ⟨path,len⟩ := (ih (s := y) (by simpa using more)).mp tail
        exact ⟨.step tr path,by simpa using len⟩
    · rintro ⟨path,len⟩
      cases path with
      | stop halt => exact absurd halt start
      | @step _ y _ x xs first tail =>
        have h := step_iff.mpr first
        rw [execute]
        simp only [h,Option.bind_eq_bind,Option.bind_some]
        cases eq : y.pc with
        | none =>
          cases tail with
          | stop => simp
          | step k _ => exact absurd k.1 (by simp [eq])
        | some a =>
          have done := (ih (s := y) (by simp [eq])).mpr ⟨tail,by simpa using len⟩
          simp [done]


theorem deterministic {ys : List Event} (a : Path d s es t) (b : Path d s ys u) :
    es = ys ∧ t = u := by
  induction a generalizing ys with
  | stop halt =>
    cases b with
    | stop => exact ⟨rfl,rfl⟩
    | step k _ => exact absurd k.1 (by simp [halt])
  | step first _ ih =>
    cases b with
    | stop h => exact absurd first.1 (by simp [h])
    | step k rest =>
      have eq := Option.some.inj ((step_iff.mpr first).symm.trans (step_iff.mpr k))
      cases eq
      obtain ⟨h,q⟩ := ih rest
      exact ⟨by rw [h],q⟩

def Event.stores (e : Event) : List Write :=
  e.put.toList.map fun (p,v) => ⟨p,Runtime.word v⟩

def Event.transfer (e : Event) (stack : List Nat) : Option Nat × List Nat :=
  match e.flow with
  | .continueAt p => (some p,stack)
  | .enter p back => (some p,back::stack)
  | .leave => (stack.head?,stack.tail)

theorem next (ok : Transition d s e t) :
    (t.pc,t.stack) = e.transfer s.stack ∧ t.mem = queue s.mem e.stores ∧
    ∀ w ∈ e.stores, w.bytes.length = 8 ∧ writable d w.offset := by
  obtain ⟨_,_,_,f,_,h,flow,put,rfl⟩ := ok
  constructor
  · unfold commit Event.transfer
    rw [← flow]
    cases f.flow <;> rfl
  constructor
  · unfold commit writes Event.stores
    rw [← put]
    cases f.flow <;> rfl
  · intro w hw
    unfold Event.stores at hw
    rw [← put] at hw
    cases he : f.put with
    | none => simp [he] at hw
    | some pair =>
      obtain ⟨p,v⟩ := pair
      simp [he] at hw
      subst w
      simp [he] at h
      exact ⟨Runtime.width _,h⟩

def control : Option Nat × List Nat → List Event → Option (List Nat)
  | (pc,stack), [] => if pc.isNone then some stack else none
  | (pc,stack), e :: es =>
    if pc == some e.pc then control (e.transfer stack) es else none

/-- A trace determines the complete sequence of returns and all stores,
including the order when a callback writes the same address repeatedly. -/
theorem effects (path : Path d s es t) :
    control (s.pc,s.stack) es = some t.stack ∧
    t.mem = queue s.mem (es.flatMap Event.stores) ∧
    ∀ w ∈ es.flatMap Event.stores, w.bytes.length = 8 ∧ writable d w.offset := by
  induction path with
  | stop halt => simp [control,halt]
  | @step s t u e rest first _ ih =>
    obtain ⟨transfer,stores,ok⟩ := next first
    rw [control,first.1,ite_eq_left (by simp),← transfer,List.flatMap_cons]
    refine ⟨ih.1,?_,?_⟩
    · rw [queue_append,← stores,ih.2.1]
    · intro w hw
      rcases List.mem_append.mp hw with h|h
      · exact ok _ h
      · exact ih.2.2 _ h

theorem outside (path : Path d s es t) (p : Nat)
    (h : ∀ w ∈ es.flatMap Event.stores, p < w.offset ∨ w.offset+8 ≤ p) : t.mem p = s.mem p := by
  rw [(effects path).2.1]
  apply Store.frame
  intro w hw
  rw [((effects path).2.2 _ hw).1]
  exact h w hw

theorem reserved (path : Path d s es t) (c : Runtime.Cell) (mem : c ∈ d.cells) :
    read t.mem c.site (Runtime.reservation c) =
      read s.mem c.site (Runtime.reservation c) := by
  rw [(effects path).2.1]
  apply read_frame
  intro w hw
  obtain ⟨len,good⟩ := (effects path).2.2 _ hw
  rw [len]
  have h := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp good).2 c mem
  simpa using h

/-- Neither a resolver nor a lifecycle callback can change the bytes
of a complete protected page. -/
theorem relro (path : Path d s es t) {o : Image} (image : o ∈ d.images)
    {seg : Segment} (mem : seg ∈ o.dir.ss) (kind : seg.kind = 0x6474e552) :
    let (p,n) := Lazy.protectedPages o.src.bias seg
    read t.mem (o.src.bias+p) n = read s.mem (o.src.bias+p) n := by
  rw [(effects path).2.1]
  generalize h : Lazy.protectedPages o.src.bias seg = r
  obtain ⟨p,n⟩ := r
  by_cases empty : n = 0
  · simp [empty,Store.read]
  apply read_frame
  intro w hw
  obtain ⟨len,good⟩ := (effects path).2.2 _ hw
  rw [len]
  have safe := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp good).1).2
  have check := List.all_eq_true.mp safe o image
  have openPage := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp check).1).1
  have gap := Runtime.unprotected openPage mem kind
  rw [h] at gap
  exact gap.resolve_left empty

/-- Recover the exact instruction at any step of a completed trace
from the entry memory and the writes before this step. -/
theorem prefix_fetch {pre post : List Event} (path : Path d s (pre ++ e::post) t) :
    let m := queue s.mem (pre.flatMap Event.stores)
    decode m e.pc = some e.ins ∧ executable d m e.pc e.ins.size := by
  induction pre generalizing s with
  | nil =>
    cases path with
    | step first _ => exact ⟨first.2.1,first.2.2.1⟩
  | cons x xs ih =>
    cases path with
    | step first tail =>
      simp only [List.flatMap_cons,queue_append,← (next first).2.1]
      exact ih tail

end Relr.Dynamic.Machine
