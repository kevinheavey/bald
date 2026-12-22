import PeLinkImage

/-! Import tables, for DLLs loaded at startup and for delayed ones. -/
namespace PeLink
open CoreLink Relr

/-- The lookup table entry at an address asks for `x`. The top bit
chooses between an ordinal and the address of a hint and a name. -/
def Wants (m : Mapped) (w a : Nat) (x : ImportName) : Prop :=
  m.Covers a w ∧ match x with
  | .ordinal n => n < 65536 ∧ m.number a w = 2^(8*w-1)+n
  | .named s hint => m.number a w < 2^(8*w-1) ∧ m.Covers (m.number a w) 2 ∧
      hint = m.number (m.number a w) 2 ∧ m.Text (m.number a w+2) s

def wants (m : Mapped) (w a : Nat) : Result {x // Wants m w a x} := do
  let covered ← rule (m.Covers a w) "an import lookup table is outside every section"
  let t := m.number a w
  if large : 2^(8*w-1) ≤ t then
    let small ← rule (t-2^(8*w-1) < 65536) "an import ordinal has stray bits"
    return ⟨.ordinal (t-2^(8*w-1)),covered.down,small.down,by omega⟩
  else
    let hint ← rule (m.Covers t 2) "an import name is outside every section"
    let ⟨s,ok⟩ ← m.text (t+2) "an import name"
    return ⟨.named s (m.number t 2),covered.down,by omega,hint.down,rfl,ok⟩

/-- A NUL entry ends a lookup table. -/
def Ended (m : Mapped) (n a : Nat) : Prop := m.Covers a n ∧ m.number a n = 0

instance (m : Mapped) (n : Nat) : DecidablePred (Ended m n) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Slot `i` of the address table goes with entry `i` of the lookup
table. `ready` is what its memory must allow. -/
def Slot (m : Mapped) (w lookup table : Nat) (ready : Nat → Prop) (a : Nat)
    (s : Nat × ImportName) : Prop :=
  s.1 = table+(a-lookup) ∧ ready s.1 ∧ Wants m w a s.2

def slots (m : Mapped) (w lookup table : Nat) (ready : Nat → Prop) [DecidablePred ready]
    (reason : String) :
    Result {xs // Rows (Slot m w lookup table ready) (Ended m w) w lookup xs} :=
  rows w "import lookup table" (fun a => do
    let ok ← rule (ready (table+(a-lookup))) reason
    let ⟨x,hx⟩ ← wants m w a
    return ⟨(table+(a-lookup),x),rfl,ok.down,hx⟩) (m.file.size+1) lookup

/-- The loader makes the range of the address table directory writable.
Without that directory, slots must be writable already. -/
def Fillable (m : Mapped) (table : Nat × Nat) (w a : Nat) : Prop :=
  m.Allows (·.write) a w ∨ m.Covers a w ∧ table.1 ≤ a ∧ a+w ≤ table.1+table.2

instance (m : Mapped) (t : Nat × Nat) (w : Nat) : DecidablePred (Fillable m t w) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The lookup table, or the address table if there is no separate one. -/
def lookupOf (m : Mapped) (a : Nat) : Nat :=
  if m.number a 4 = 0 then m.number (a+16) 4 else m.number a 4

/-- A row of the import directory, for a DLL loaded at startup. -/
structure Startup (m : Mapped) (w : Nat) (table : Nat × Nat) (a : Nat) (x : Import) : Prop where
  row : m.Covers a 20
  now : x.delayed = false
  /-- No address was filled in ahead of time. -/
  unbound : m.number (a+4) 4 = 0
  library : m.Text (m.number (a+12) 4) x.library
  slots : Rows (Slot m w (lookupOf m a) (m.number (a+16) 4) (Fillable m table w)) (Ended m w) w
    (lookupOf m a) x.slots.toList

def startup (m : Mapped) (w : Nat) (table : Nat × Nat) (a : Nat) : Result {x // Startup m w table a x} := do
  let row ← rule (m.Covers a 20) "the import directory leaves its section"
  let unbound ← rule (m.number (a+4) 4 = 0) "an import is bound ahead of time"
  let ⟨s,hs⟩ ← m.text (m.number (a+12) 4) "a library name"
  let ⟨xs,hx⟩ ← slots m w (lookupOf m a) (m.number (a+16) 4) (Fillable m table w)
    "the loader cannot write an import address"
  return ⟨⟨s,false,xs.toArray⟩,row.down,rfl,unbound.down,hs,hx⟩

/-- Until the first call, a delayed slot holds the run-time address of
code that loads the DLL. The slot is written while the program runs. -/
def Stubbed (m : Mapped) (base w a : Nat) : Prop :=
  m.Allows (·.write) a w ∧ base ≤ m.number a w ∧ m.Allows (·.execute) (m.number a w-base) 1

instance (m : Mapped) (base w : Nat) : DecidablePred (Stubbed m base w) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- A row of the delayed import directory, for a DLL and the place of its
handle. The first field says that the others are relative to the image base. -/
structure Delayed (m : Mapped) (base w a : Nat) (x : Import × Nat) : Prop where
  row : m.Covers a 32
  relative : m.number a 4 = 1
  later : x.1.delayed = true
  library : m.Text (m.number (a+4) 4) x.1.library
  handle : x.2 = m.number (a+8) 4
  /-- The handle is zero until the DLL is loaded. -/
  unloaded : m.Allows (·.write) (m.number (a+8) 4) w ∧ m.number (m.number (a+8) 4) w = 0
  unbound : m.number (a+28) 4 = 0
  slots : Rows (Slot m w (m.number (a+16) 4) (m.number (a+12) 4) (Stubbed m base w)) (Ended m w) w
    (m.number (a+16) 4) x.1.slots.toList

def delayed (m : Mapped) (base w a : Nat) : Result {x // Delayed m base w a x} := do
  let row ← rule (m.Covers a 32) "the delayed import directory leaves its section"
  let relative ← rule (m.number a 4 = 1) "a delayed import does not use relative addresses"
  let ⟨s,hs⟩ ← m.text (m.number (a+4) 4) "a delayed library name"
  let handle ← rule (m.Allows (·.write) (m.number (a+8) 4) w ∧ m.number (m.number (a+8) 4) w = 0)
    "a delayed library's handle is not writable zeros"
  let unbound ← rule (m.number (a+28) 4 = 0) "a delayed import is bound ahead of time"
  let ⟨xs,hx⟩ ← slots m w (m.number (a+16) 4) (m.number (a+12) 4) (Stubbed m base w)
    "a delayed import address is not a writable pointer to code"
  return ⟨(⟨s,true,xs.toArray⟩,m.number (a+8) 4),row.down,relative.down,rfl,hs,rfl,handle.down,unbound.down,hx⟩

/-- The rows of a directory, which end with a row of zeros inside it. -/
def Listed (m : Mapped) (one : Nat → α → Prop) (stride : Nat) (d : Nat × Nat) (xs : List α) : Prop :=
  if d = (0,0) then xs = [] else
    Rows one (fun a => Ended m stride a ∧ a+stride ≤ d.1+d.2) stride d.1 xs

def importList (m : Mapped) {one : Nat → α → Prop} (stride : Nat) (d : Nat × Nat) (what : String)
    (read : (a : Nat) → Result {x // one a x}) : Result {xs // Listed m one stride d xs} := do
  if h : d = (0,0) then return ⟨[],by simp [Listed,h]⟩ else
    let ⟨xs,hx⟩ ← rows (last := fun a => Ended m stride a ∧ a+stride ≤ d.1+d.2) stride what read (d.2/stride+1) d.1
    return ⟨xs,by simpa [Listed,h] using hx⟩

/-- Both import directories, with startup imports first. -/
def Imports (m : Mapped) (v : View) : Prop :=
  ∃ now later, v.imports.toList = now ++ later.map (·.1) ∧ v.handles.toList = later.map (·.2) ∧
    Listed m (Startup m v.machine.width (v.directory 12)) 20 (v.directory 1) now ∧
    Listed m (Delayed m v.base v.machine.width) 32 (v.directory 13) later

end PeLink
