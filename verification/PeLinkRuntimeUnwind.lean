import PeLinkRuntimeMemory
import PeLinkRuntimeSearch

/-! x64 unwind records. See "x64 exception handling" in Microsoft's
documentation of the x64 ABI. -/
namespace PeLink.X64
open CoreLink

/-- What an instruction of the prologue did, for the unwinder to undo. -/
inductive Step where
  | push (register : Nat)
  | allocate (size : Nat)
  /-- The frame register was set. -/
  | frame
  | save (register offset : Nat)
  | saveVector (register offset : Nat)
  /-- The processor pushed an interrupt frame, maybe with an error code. -/
  | machine (error : Bool)
  /-- A version 2 description of an epilogue. -/
  | epilogue (info : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Tail where
  | none
  /-- The routine to call in an exception (1), in an unwind (2) or both (3),
  and the address of the data that only it understands. -/
  | handler (uses address data : Nat)
  /-- The function row whose record continues this one. -/
  | chain (row : Unwind)
  deriving DecidableEq, Repr, Inhabited

structure Record where
  version : Nat
  /-- Size of the prologue. -/
  prologue : Nat
  /-- Frame register, or zero, and its offset from the stack pointer. -/
  frame : Nat × Nat
  /-- The offset after each instruction, and what it did. Last one first. -/
  steps : List (Nat × Step)
  tail : Tail
  deriving DecidableEq, Repr, Inhabited

/-- Decode 16-bit slots. An operation takes up to three. -/
def steps (version : Nat) : List Nat → Result (List (Nat × Step))
  | [] => .ok []
  | slot::rest =>
    let at_ := slot%256
    let info := slot/4096
    match slot/256%16, rest with
    | 0, rest => do return (at_,.push info) :: (← steps version rest)
    | 1, a::b::rest =>
      if info = 0 then do return (at_,.allocate (8*a)) :: (← steps version (b::rest))
      else do
        require (info == 1) "invalid large stack allocation"
        return (at_,.allocate (a+65536*b)) :: (← steps version rest)
    | 1, [a] => do
      require (info == 0) "truncated unwind operation"
      return [(at_,.allocate (8*a))]
    | 2, rest => do return (at_,.allocate (8*info+8)) :: (← steps version rest)
    | 3, rest => do return (at_,.frame) :: (← steps version rest)
    | 4, a::rest => do return (at_,.save info (8*a)) :: (← steps version rest)
    | 5, a::b::rest => do return (at_,.save info (a+65536*b)) :: (← steps version rest)
    | 6, rest => do
      require (version == 2) "epilogue in a version 1 unwind record"
      return (at_,.epilogue info) :: (← steps version rest)
    | 8, a::rest => do return (at_,.saveVector info (16*a)) :: (← steps version rest)
    | 9, a::b::rest => do return (at_,.saveVector info (a+65536*b)) :: (← steps version rest)
    | 10, rest => do
      require (info ≤ 1) "invalid interrupt frame"
      return (at_,.machine (info == 1)) :: (← steps version rest)
    | _, _ => .error "invalid or truncated unwind operation"

def row (m : Memory) (a : Nat) : Result Unwind := do
  return ⟨← m.number a 4,← m.number (a+4) 4,← m.number (a+8) 4,false⟩

/-- The record at an address. -/
def record (m : Memory) (a : Nat) : Result Record := do
  let head ← m.number a 1
  let count ← m.number (a+2) 1
  let frame ← m.number (a+3) 1
  let slots ← (List.range count).mapM fun i => m.number (a+4+2*i) 2
  require (head%8 == 1 || head%8 == 2) s!"unsupported unwind record version {head%8}"
  -- The operations are padded to an even number of slots.
  let after := a+4+4*((count+1)/2)
  let tail ← match head/8 with
    | 0 => pure Tail.none
    | 1 | 2 | 3 => pure (.handler (head/8) (← m.number after 4) (after+4))
    | 4 => pure (.chain (← row m after))
    | n => throw s!"invalid unwind flags {n}"
  return ⟨head%8,← m.number (a+1) 1,(frame%16,16*(frame/16)),← steps (head%8) slots,tail⟩

def Step.isEpilogue : Step → Bool
  | .epilogue _ => true
  | _ => false

/-- Offsets fall from the end of the prologue. -/
def falls : Nat → List (Nat × Step) → Bool
  | _, [] => true
  | top, (n,_)::rest => n ≤ top && falls n rest

/-- What the unwinder relies on in a record that describes `f`. -/
structure Record.Sound (m : Memory) (rows : Array Unwind) (f : Unwind) (r : Record) : Prop where
  aligned : f.data % 4 = 0
  prologue : f.start+r.prologue ≤ f.stop
  /-- Undoing the operations in order retraces the prologue. -/
  order : falls r.prologue (r.steps.filter (!·.2.isEpilogue)) = true
  frame : (r.steps.any (·.2 == .frame)) = true → r.frame.1 ≠ 0
  handler : ∀ uses address data, r.tail = .handler uses address data → m.runs address 1 = true
  /-- The other record belongs to a function in the table. -/
  chain : ∀ g, r.tail = .chain g → g ∈ rows

def Record.check (m : Memory) (rows : Array Unwind) (f : Unwind) (r : Record) : Result Unit :=
  audit [
    (f.data % 4 == 0,s!"misaligned unwind record at {f.data}"),
    (f.start+r.prologue ≤ f.stop,s!"prologue at {f.start} is longer than its function"),
    (falls r.prologue (r.steps.filter (!·.2.isEpilogue)),s!"unordered unwind operations at {f.data}"),
    (!(r.steps.any (·.2 == .frame)) || r.frame.1 != 0,s!"missing frame register at {f.data}"),
    (match r.tail with | .handler _ a _ => m.runs a 1 | _ => true,s!"handler of the function at {f.start} is not code"),
    (match r.tail with | .chain g => lookup rows g.start == some g | _ => true,s!"unwind record at {f.data} continues no function")]

theorem Record.check_sound {m : Memory} {rows : Array Unwind} {f : Unwind} {r : Record}
    (h : r.check m rows f = .ok ()) : r.Sound m rows f := by
  have h := audit_ok h
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨h1,h2,h3,?_,?_,?_⟩
  · intro any; simpa [any] using h4
  · intro uses address data e; simpa [e] using h5
  · intro g e; simp only [e,beq_iff_eq] at h6; exact lookup_mem h6

/-- The records that describe one function, up to the one that
continues no further. The unwinder reads them in this order. -/
inductive Chain (m : Memory) : Unwind → List Record → Prop where
  | last {f r} : record m f.data = .ok r → (∀ g, r.tail ≠ .chain g) → Chain m f [r]
  | more {f g r rs} : record m f.data = .ok r → r.tail = .chain g → Chain m g rs → Chain m f (r::rs)

/-- Follow at most `limit` records. Windows stops after 32. -/
def chain (m : Memory) : Nat → Unwind → Result (List Record)
  | 0, f => .error s!"endless chain of unwind records at {f.data}"
  | limit+1, f => do
    let r ← record m f.data
    match r.tail with
    | .chain g => return r :: (← chain m limit g)
    | _ => return [r]

theorem chain_sound {m : Memory} {limit : Nat} {f : Unwind} {rs : List Record} (h : chain m limit f = .ok rs) :
    Chain m f rs ∧ rs.length ≤ limit := by
  induction limit generalizing f rs with
  | zero => cases h
  | succ limit ih =>
    obtain ⟨r,hr,h⟩ := bind_ok.mp h
    split at h
    · rename_i g e
      obtain ⟨rest,hs,h⟩ := bind_ok.mp h
      cases h
      obtain ⟨c,len⟩ := ih hs
      exact ⟨.more hr e c,by simp only [List.length_cons]; omega⟩
    · rename_i none_
      cases h
      exact ⟨.last hr none_,by simp⟩

end PeLink.X64
