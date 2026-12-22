import PeLinkRuntimeMemory

/-! ARM64 unwind records. See "ARM64 exception handling" in Microsoft's
documentation of the ARM64 ABI. -/
namespace PeLink.Arm64
open CoreLink

/-- What an instruction did, for the unwinder to undo. -/
inductive Step where
  | allocate (size : Nat)
  /-- `count` general or vector registers from `register` were stored at an
  offset. With `move`, the stack pointer first went down by that much. -/
  | save (vector : Bool) (register count offset : Nat) (move : Bool)
  /-- A register and the return address. -/
  | saveReturn (register offset : Nat)
  /-- The frame pointer was set to this far above the stack pointer. -/
  | frame (offset : Nat)
  | skip
  /-- The next pair of registers, after the pair of the operation below. -/
  | saveNext
  /-- The two bytes that say which register was stored, and how. -/
  | saveAny (detail : Nat)
  | signReturn
  /-- The prologue of the function that this fragment belongs to follows. -/
  | endChained
  /-- A frame that the system built: 0xe8 to 0xec. -/
  | system (code : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Decode operations up to the end mark. -/
def steps : List Nat → Result (List Step)
  | [] => .error "unterminated unwind operations"
  | c::rest =>
    if c < 0x20 then do return .allocate (16*c) :: (← steps rest)
    else if c < 0x40 then do return .save false 19 2 (8*(c%32)) true :: (← steps rest)
    else if c < 0x80 then do return .save false 29 2 (8*(c%64)) false :: (← steps rest)
    else if c < 0xc0 then do return .save false 29 2 (8*(c%64)+8) true :: (← steps rest)
    else if c < 0xe0 then match rest with
      | [] => .error "truncated unwind operation"
      | d::rest =>
        let x := (256*c+d)/64
        let z := d%64
        do
          let s ← if c < 0xc8 then pure (Step.allocate (16*(256*(c%8)+d)))
            else if c < 0xcc then pure (.save false (19+x%16) 2 (8*z) false)
            else if c < 0xd0 then pure (.save false (19+x%16) 2 (8*z+8) true)
            else if c < 0xd4 then pure (.save false (19+x%16) 1 (8*z) false)
            else if c < 0xd6 then pure (.save false (19+(256*c+d)/32%16) 1 (8*(d%32)+8) true)
            else if c < 0xd8 then pure (.saveReturn (19+2*(x%8)) (8*z))
            else if c < 0xda then pure (.save true (8+x%8) 2 (8*z) false)
            else if c < 0xdc then pure (.save true (8+x%8) 2 (8*z+8) true)
            else if c < 0xde then pure (.save true (8+x%8) 1 (8*z) false)
            else if c = 0xde then pure (.save true (8+d/32) 1 (8*(d%32)+8) true)
            else throw "unsupported unwind operation 223"
          return s :: (← steps rest)
    else match c, rest with
      | 0xe0, a::b::d::rest => do return .allocate (16*(65536*a+256*b+d)) :: (← steps rest)
      | 0xe1, rest => do return .frame 0 :: (← steps rest)
      | 0xe2, a::rest => do return .frame (8*a) :: (← steps rest)
      | 0xe3, rest => do return .skip :: (← steps rest)
      | 0xe4, _ => .ok []
      | 0xe5, rest => do return .endChained :: (← steps rest)
      | 0xe6, rest => do return .saveNext :: (← steps rest)
      | 0xe7, a::b::rest => do return .saveAny (256*a+b) :: (← steps rest)
      | 0xfc, rest => do return .signReturn :: (← steps rest)
      | c, rest =>
        if 0xe8 ≤ c ∧ c ≤ 0xec then do return .system c :: (← steps rest)
        else .error s!"unsupported unwind operation {c}"

/-- The number of instructions that the operations certainly stand for. -/
def instructions (s : List Step) : Nat :=
  (s.takeWhile (· != .endChained)).countP fun
    | .system _ => false
    | _ => true

structure Record where
  /-- Size of the function, or of this fragment of it. -/
  length : Nat
  /-- The last instruction of the prologue first. -/
  prologue : List Step
  /-- Where each epilogue starts in the function, and what it undoes. -/
  epilogues : List (Nat × List Step)
  /-- The exception handler and the address of its data. -/
  handler : Option (Nat × Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A record packed into the row itself. -/
structure Packed where
  length : Nat
  /-- Part of a function, without the prologue. -/
  fragment : Bool
  /-- Numbers of vector and general registers saved. -/
  vectors : Nat
  registers : Nat
  /-- Whether the argument registers were stored. -/
  home : Bool
  /-- How the frame pointer and return address were stored. -/
  link : Nat
  /-- Size of the frame. -/
  frame : Nat
  deriving DecidableEq, Repr, Inhabited

def packed (w : Nat) : Packed where
  length := 4*(w/4%2048)
  fragment := w%4 == 2
  -- A lone vector register is never saved, so 1 stands for two of them.
  vectors := if w/2^13%8 = 0 then 0 else w/2^13%8+1
  registers := w/2^16%16
  home := w.testBit 20
  link := w/2^21%4
  frame := 16*(w/2^23)

/-- The bytes of registers that a packed frame has to hold. The links 2
and 3 store the frame pointer, and link 1 stores only the return address. -/
def Packed.saved (p : Packed) : Nat :=
  let own := 8*p.registers + (if p.link = 1 then 8 else 0) + 8*p.vectors + (if p.home then 64 else 0)
  (own+15)/16*16 + if p.link ≥ 2 then 16 else 0

/-- The size in the first word of a record. -/
def length (m : Memory) (a : Nat) : Result Nat := return 4*((← m.number a 4)%2^18)

def record (m : Memory) (a : Nat) : Result Record := do
  let head ← m.number a 4
  require (head/2^18%4 == 0) "unsupported unwind record version"
  let single := head.testBit 21
  let long := head/2^22 == 0
  let next ← if long then m.number (a+4) 4 else pure 0
  let epilogues := if long then next%65536 else head/2^22%32
  let words := if long then next/65536%256 else head/2^27
  require (next < 2^24) "invalid unwind record"
  let scopes := a+if long then 8 else 4
  let count := if single then 0 else epilogues
  let codes := scopes+4*count
  let after := codes+4*words
  let bytes ← (List.range (4*words)).mapM fun i => m.number (codes+i) 1
  let sequence := fun i => do
    require (i < bytes.length) "epilogue without unwind operations"
    steps (bytes.drop i)
  let size := 4*(head%2^18)
  let prologue ← steps bytes
  let epilogues ← if single then do
      -- Its only epilogue ends the function.
      let s ← sequence epilogues
      require (4*(instructions s) ≤ size) "epilogue is longer than its function"
      pure [(size-4*(instructions s+1),s)]
    else (List.range count).mapM fun i => do
      let w ← m.number (scopes+4*i) 4
      require (w/2^18%16 == 0) "invalid epilogue"
      return (4*(w%2^18),← sequence (w/2^22))
  let handler ← if head.testBit 20 then pure (some (← m.number after 4,after+4)) else pure none
  return ⟨size,prologue,epilogues,handler⟩

/-- Offsets rise from one epilogue to the next. -/
def rises : List (Nat × List Step) → Bool
  | a::b::rest => a.1 < b.1 && rises (b::rest)
  | _ => true

/-- What the unwinder relies on in a record. -/
structure Record.Sound (m : Memory) (a : Nat) (r : Record) : Prop where
  aligned : a % 4 = 0
  prologue : 4*instructions r.prologue ≤ r.length
  epilogues : ∀ e ∈ r.epilogues, e.1+4*instructions e.2 ≤ r.length ∧ e.1 < r.length
  order : rises r.epilogues = true
  handler : ∀ h ∈ r.handler, m.runs h.1 4 = true ∧ h.1 % 4 = 0

def Record.check (m : Memory) (a : Nat) (r : Record) : Result Unit := audit [
  (a % 4 == 0,s!"misaligned unwind record at {a}"),
  (4*instructions r.prologue ≤ r.length,s!"prologue is longer than its function, in the record at {a}"),
  (r.epilogues.all fun e => e.1+4*instructions e.2 ≤ r.length && e.1 < r.length,s!"epilogue outside its function, in the record at {a}"),
  (rises r.epilogues,s!"unordered epilogues in the record at {a}"),
  (r.handler.all fun h => m.runs h.1 4 && h.1 % 4 == 0,s!"handler in the record at {a} is not code")]

theorem Record.check_sound {m : Memory} {a : Nat} {r : Record} (h : r.check m a = .ok ()) : r.Sound m a := by
  have h := audit_ok h
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,Bool.and_eq_true] at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  exact ⟨h1,h2,h3,h4,by intro x e; simp only [Option.mem_def] at e; simpa [e] using h5⟩

/-- What the unwinder relies on in a packed record. -/
structure Packed.Sound (p : Packed) : Prop where
  registers : p.registers ≤ 10
  frame : p.saved ≤ p.frame
  length : p.length ≠ 0

def Packed.check (p : Packed) : Result Unit := audit [
  (p.registers ≤ 10,"too many registers in a packed unwind record"),
  (p.saved ≤ p.frame,"frame of a packed unwind record is too small"),
  (p.length != 0,"empty function in a packed unwind record")]

theorem Packed.check_sound {p : Packed} (h : p.check = .ok ()) : p.Sound := by
  have h := audit_ok h
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,bne_iff_ne,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,h.2.2⟩

end PeLink.Arm64
