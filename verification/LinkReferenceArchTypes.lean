import LinkReferenceArchGot

/-! Static ELF64 targets with instruction relocations. Keep the original
instruction and RELA operand until the final placement is known. Markers
supply the dependency edges during symbol selection and section GC. -/
namespace LinkReference.Arch
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects

/-- Arithmetic groups and instruction patches retain input order.
All operands participate in selection and GC. -/
structure Term where
  code : Nat
  operand : Option Ref
  addend : Int

def Term.winner (t : Term) (j : Job) :=
  (t.operand.map Ref.key).bind (lookup j.source.input)

def Term.destination (t : Term) (j : Job) (l : Layout := layout j) : Int :=
  (((t.winner j).map (target l)).getD 0 : Int) + t.addend

/-- Original sequential edges must survive a leading AArch64
reservation as well as growth at the other end of the input. -/
structure Leading where
  stop : Nat
  edges : List (Nat × Nat)

structure Fixup where
  owner : Nat
  offset : Nat
  code : Nat
  operand : Option Ref
  addend : Int
  original : Nat
  width : Nat
  relax : Bool := false
  flags : Nat := 0
  more : List Term := []
  relativeTo : Option (Term × Bool) := none
  leading : Option Leading := none
  -- Only private island transfers can name another host. All offsets
  -- remain contribution-relative until the final placement.
  islandOwner : Option Nat := none

def Fixup.leadingEnd (r : Fixup) := r.leading.map Leading.stop

def Fixup.terms (r : Fixup) : List Term := ⟨r.code,r.operand,r.addend⟩ :: r.more

def Fixup.key (r : Fixup) := r.operand.map Ref.key

def Fixup.winner (r : Fixup) (j : Job) := r.key.bind (lookup j.source.input)

def Fixup.field (r : Fixup) (kind : LinkLayout.Kind) : Site :=
  ⟨r.owner,r.offset,kind,r.key,r.addend,r.operand.any Ref.weak⟩

def Fixup.destination (r : Fixup) (j : Job) (l : Layout := layout j) : Int :=
  let winner := r.winner j
  ((winner.map (target l)).getD 0 : Int) + r.addend

def Fixup.gotKey (r : Fixup) : ResultOf Nat := do
  let some k := r.key | throw "expected symbol for GOT relocation"
  return k

def Fixup.slot (r : Fixup) (j : Job) (l : Layout := layout j) : ResultOf Nat := do
  Got.address j (← r.gotKey) l

def Fixup.place (r : Fixup) (j : Job) (l : Layout := layout j) :=
  (atId l r.owner).address + r.offset

/-- A static PLT reference to a defined function uses the function itself.
A resolved slot or a place-relative weak symbol can supply a different
base, without changing the addend or the field location. -/
def Fixup.withBase (r : Fixup) (addr : Nat) : Fixup :=
  {r with operand := none, addend := (addr : Int) + r.addend}

def Fixup.relative32 (r : Fixup) (j : Job) (l : Layout) : ResultOf (List Site) := do
  let delta := r.destination j l - r.place j l
  need (decide (-2147483648 ≤ delta ∧ delta < 2147483648)) "signed PC-relative word out of range"
  return [r.field .pc32]

/-- Both ABIs have a signed word for G(S) + A - P. The addend
adjusts the slot address and never changes the pointer stored in it. -/
def Fixup.slotRelative (r : Fixup) (j : Job) (l : Layout) : ResultOf (List Site) := do
  (r.withBase (← r.slot j l)).relative32 j l

/-- Lower already encoded instructions to checked, non-overlapping
word writes. The common writer still owns serialization and file bounds. -/
def word (owner offset value : Nat) : Site :=
  ⟨owner,offset,.abs32,none,value,false⟩

/-- The shared writer has byte, word and doubleword fields. A halfword
is exactly two checked byte writes, in ELF little-endian order. -/
def half (owner offset value : Nat) : List Site :=
  [⟨owner,offset,.literal,none,value % 256,false⟩,
   ⟨owner,offset+1,.literal,none,value / 256,false⟩]

structure Backend where
  machine : Nat
  attributes : List Nat := []
  flags : Nat := 0
  acceptsFlags : Nat → Bool := (· == flags)
  siteFlags : List Relr.Elf.Objects.Symbol → Nat → Nat → Nat := fun _ _ f => f
  -- ABI-specific bits in st_other belong to the instruction backend.
  -- Keep the original labels for branch selection and publication.
  declarations : FileInfo → ResultOf FileInfo := pure
  initial : List Fixup → Bool → LinkOptions → Input → List Part → List Absolute → ResultOf Job :=
    fun _ => Got.initial
  ialign : Nat := 4
  mayRelax : Bool := false
  mayUseGP : Bool := false
  width : Nat → ResultOf Nat
  -- The flag says whether the relocation names a symbol. LoongArch ALIGN
  -- encodes its addend differently in that case.
  span : Nat → Bool → Int → ByteArray → Nat → Nat → ResultOf Nat := fun c _ _ _ _ _ => width c
  original : Nat → ByteArray → Nat → Nat → Nat := fun _ => number
  marker : Nat → Bool := (· == 0)
  compose : Nat → Nat → Bool := fun _ _ => false
  patch : Nat → Bool := fun _ => false
  -- During script sizing some symbol values are provisional.
  selectRows : Job → List Fixup → Bool → ResultOf (List Fixup) := fun _ rs _ => pure rs
  relaxHint : Nat → Nat → Bool := fun _ _ => false
  extend : Nat → Bool := fun _ => false
  -- Adjacent executable inputs whose sequential path crosses an edit.
  continuations : List (Nat × Nat) := []
  got : Nat → Bool := fun _ => false
  gotBase : Nat → Bool := fun _ => false
  gotAddend : Nat → Bool := fun _ => false
  relocate : Job → List Fixup → ResultOf Job

end LinkReference.Arch
