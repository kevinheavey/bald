import SystemLinkUnwindCheck

/-! Instructions of the inputs that load an address from the GOT: calls, plain and conditional loads, and comparisons
with a constant, such as a test whether a weak function is there. Any linker's file either keeps the instruction, with an
entry that holds the address, or makes `lea` of a `mov`. The result in the register is the same. -/
namespace SystemLink.Operands
open Relr.Elf Relr.Dynamic.PltX86
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Call)
open Unwinding (sight)

variable {x : Image} {m : Atoms x} {b : ByteArray}

/-- The input bytes of a section. -/
def input (x : Image) (i : Nat) : File := bytes (Compare.origin x i).data

/-- The bytes of the instruction before its field: a prefix with two bytes for a conditional move, none
for a call or a jump that can be relaxed, and otherwise a prefix with one byte. -/
def before (x : Image) (i : Nat) (r : Reloc) : Nat :=
  if r.code == 41 then 2 else
  if r.offset ≥ 4 && input x i (r.offset-3) == 0x0f && [0x44,0x45].contains (input x i (r.offset-2)) then 4 else 3

/-- How far the instruction goes on after the field, for its constant. The addend counts from the end. -/
def after (r : Reloc) : Nat := (-r.addend).toNat-4

/-- The symbol that the instruction refers to. -/
def key (x : Image) (i : Nat) (r : Reloc) : Key := x.plan.link.key x.plan.atoms[i]!.file r.symbol

/-- The section at `base` has the instruction of the inputs, and `site` is the entry. -/
structure Kept (s : Sight m b) (i base : Nat) (r : Reloc) (site p : Nat) : Prop where
  place : s.base i = some base
  shape : before x i r ≤ r.offset ∧ r.addend = -(4+after r : Int) ∧ 4+after r ≤ site
  still : s.Still (base+(r.offset-before x i r)) (before x i r) p ∧ read (bytes b) p (before x i r) = read (input x i) (r.offset-before x i r) (before x i r)
  leads : s.Leads (base+r.offset) (site-(4+after r))
  points : s.Points site (key x i r) 0

/-- The section has `lea` in the place of `mov`. -/
structure Direct (s : Sight m b) (i base : Nat) (r : Reloc) (target p : Nat) : Prop where
  place : s.base i = some base
  shape : 3 ≤ r.offset ∧ r.addend = -4 ∧ 4 ≤ target
  load : input x i (r.offset-2) = 0x8b
  still : s.Still (base+(r.offset-3)) 3 p ∧ read (bytes b) p 3 = [input x i (r.offset-3),0x8d,input x i (r.offset-1)]
  leads : s.Leads (base+r.offset) (target-4)
  stands : s.Stands (key x i r) target

instance (s : Sight m b) (i base r site p) : Decidable (Kept s i base r site p) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

instance (s : Sight m b) (i base r target p) : Decidable (Direct s i base r target p) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩⟩

inductive Found (s : Sight m b) (i base : Nat) (r : Reloc) where
  | kept (site p : Nat) (h : Kept s i base r site p)
  | direct (target p : Nat) (h : Direct s i base r target p)
  /-- A call, comparison or calculation with the address in the instruction itself. -/
  | other

/-- Look at one instruction. -/
def find (s : Sight m b) (i base : Nat) (r : Reloc) : Result (Found s i base r) := do
  let n := before x i r
  let some q := s.view.offset b (base+r.offset) 4 | throw "unmapped instruction"
  let d := number b q 4
  let k := key x i r
  -- Other names have no place in an input section, and the loader calls the resolver of an indirect function.
  let known := (x.plan.dynamic k || (m.find k).isSome) && x.plan.kind k != 10
  let target := rip (base+r.offset+4+after r) d
  if let some p := s.view.offset b (base+(r.offset-n)) n then
    if h : Kept s i base r target p then return .kept target p h
    if known && read (bytes b) p n == read (input x i) (r.offset-n) n then throw s!"an instruction loads another address than that of {x.plan.label k}"
  if let some p := s.view.offset b (base+(r.offset-3)) 3 then
    if h : Direct s i base r target p then return .direct target p h
    if known && input x i (r.offset-2) == 0x8b && bytes b (p+1) == 0x8d then throw s!"an instruction computes another address than that of {x.plan.label k}"
  require (!known || n != 4 && after r == 0) "a conditional load or comparison has changed"
  return .other

/-! ## What the instructions do -/

/-- The value that the instruction at a field takes, from memory by address in the file: that of the word for a load, and
the address itself for `lea`. -/
def operand (mem : File) (bias a trail : Nat) (lea : Bool) : Nat :=
  let place := rip (bias+(a+4+trail)) (peek 4 mem a)
  if lea then place else peek 8 mem (place-bias)

variable {s : Sight m b} {l : View.Loader} {history : List Call} {address : Key → Nat} {i base site p : Nat} {r : Reloc}

private theorem reaches {f target n : Nat} (h : s.Leads f (target-n)) (low : n ≤ target) :
    rip (l.bias+(f+n)) (peek 4 (s.mem l history) f) = l.bias+target := by
  obtain ⟨p,off,quiet,fit,eq⟩ := h
  have still : s.Still f 4 p := ⟨off,quiet⟩
  have word : peek 4 (s.mem l history) f = number b p 4 := still.word (i := 0) (Nat.le_refl _)
  rw [word,eq]
  clear word eq still
  unfold fits at fit
  unfold rip disp
  split <;> omega

/-- The instruction in memory is that of the inputs, and it takes the address that the loader finds for the symbol. If
that is a missing weak function, the address is zero. -/
theorem Kept.loaded (h : Kept s i base r site p) (ok : s.Meets l address) :
    let mem := s.mem l history
    read mem (base+r.offset-before x i r) (before x i r) = read (input x i) (r.offset-before x i r) (before x i r) ∧
      operand mem l.bias (base+r.offset) (after r) false = address (key x i r) % 2^64 := by
  obtain ⟨low,_,far⟩ := h.shape
  constructor
  · rw [Nat.add_sub_assoc low]
    have same := Sight.Still.part (l := l) (history := history) (i := 0) h.still.1 (Nat.le_of_eq (Nat.zero_add _))
    rw [Nat.add_zero,Nat.add_zero] at same
    exact same.trans h.still.2
  · have value := h.points.loaded (history := history) ok
    have place := reaches (l := l) (history := history) h.leads far
    unfold operand
    rw [Nat.add_assoc (base+r.offset),place]
    simp only [Bool.false_eq_true,ite_false,Nat.add_sub_cancel_left]
    omega

/-- `lea` gives the same address, and writes the same register. -/
theorem Direct.loaded {target : Nat} (h : Direct s i base r target p) (ok : s.Meets l address) :
    let mem := s.mem l history
    read mem (base+r.offset-3) 3 = [input x i (r.offset-3),0x8d,input x i (r.offset-1)] ∧
      operand mem l.bias (base+r.offset) (after r) true = address (key x i r) := by
  obtain ⟨low,addend,far⟩ := h.shape
  constructor
  · rw [Nat.add_sub_assoc low]
    exact (Sight.Still.part (i := 0) h.still.1 (Nat.le_of_eq (Nat.zero_add _))).trans h.still.2
  · have trail : after r = 0 := by simp [after,addend]
    unfold operand
    rw [trail,Nat.add_zero,reaches (l := l) (history := history) h.leads far,h.stands.found ok]
    rfl

/-! ## Conditional moves -/

/-- What `cmove` or `cmovne` with its field at `a` leaves in the register that held `old`. -/
def move (mem : File) (bias a : Nat) (zero : Bool) (old : Nat) : Option Nat :=
  if mem (a-3) = 0x0f then
    if mem (a-2) = 0x44 then some (if zero then operand mem bias a 0 false else old)
    else if mem (a-2) = 0x45 then some (if zero then old else operand mem bias a 0 false)
    else none
  else none

/-- A conditional load keeps its condition: the register gets the address of the symbol, or keeps its value. -/
theorem Kept.moves (h : Kept s i base r site p) (ok : s.Meets l address) (four : before x i r = 4) (last : r.addend = -4)
    {whenZero : Bool} (code : input x i (r.offset-3) = 0x0f ∧ input x i (r.offset-2) = if whenZero then 0x44 else 0x45) (zero : Bool) (old : Nat) :
    move (s.mem l history) l.bias (base+r.offset) zero old = some (if zero = whenZero then address (key x i r) % 2^64 else old) := by
  obtain ⟨bytes,value⟩ := h.loaded (history := history) ok
  obtain ⟨low,_,_⟩ := h.shape
  rw [four] at bytes low
  rw [show after r = 0 by simp [after,last]] at value
  have at_ : ∀ j < 4, s.mem l history (base+r.offset-4+j) = input x i (r.offset-4+j) := fun j lt => by
    have := congrArg (·[j]?) bytes
    simpa [Relr.Store.read,lt] using this
  have one : s.mem l history (base+r.offset-3) = 0x0f := by
    rw [show base+r.offset-3 = base+r.offset-4+1 by omega,at_ 1 (by decide),show r.offset-4+1 = r.offset-3 by omega]; exact code.1
  have two : s.mem l history (base+r.offset-2) = if whenZero then 0x44 else 0x45 := by
    rw [show base+r.offset-2 = base+r.offset-4+2 by omega,at_ 2 (by decide),show r.offset-4+2 = r.offset-2 by omega]; exact code.2
  unfold move
  rw [one,two,value]
  cases whenZero <;> cases zero <;> simp

/-- Two conditional loads with opposite conditions choose between two symbols, whatever the register held. -/
theorem selected {q : Reloc} {there p' : Nat} (h : Kept s i base r site p) (h' : Kept s i base q there p') (ok : s.Meets l address)
    (four : before x i r = 4 ∧ before x i q = 4) (last : r.addend = -4 ∧ q.addend = -4) {whenZero : Bool}
    (first : input x i (r.offset-3) = 0x0f ∧ input x i (r.offset-2) = if whenZero then 0x44 else 0x45)
    (second : input x i (q.offset-3) = 0x0f ∧ input x i (q.offset-2) = if !whenZero then 0x44 else 0x45) (zero : Bool) (old : Nat) :
    (move (s.mem l history) l.bias (base+r.offset) zero old).bind (move (s.mem l history) l.bias (base+q.offset) zero) =
      some (address (key x i (if zero = whenZero then r else q)) % 2^64) := by
  rw [h.moves ok four.1 last.1 first,Option.bind_some,h'.moves ok four.2 last.2 second]
  cases whenZero <;> cases zero <;> simp

/-! ## The check -/

def Found.isKept {s : Sight m b} {i base r} : Found s i base r → Bool
  | .kept .. => true
  | _ => false

def Found.isDirect {s : Sight m b} {i base r} : Found s i base r → Bool
  | .direct .. => true
  | _ => false

/-- All instructions of the inputs with such a field, where the file has their section. -/
def all (s : Sight m b) : Result (List (Σ i base r, Found s i base r)) := do
  let mut out := []
  for i in [:x.plan.atoms.size] do
    let some base := s.base i | continue
    if !x.plan.atoms[i]!.data.code then continue
    for r in (Compare.origin x i).relocs do
      if [9,41,42].contains r.code then
        out := ⟨i,base,r,← find s i base r⟩ :: out
  return out

end SystemLink.Operands
