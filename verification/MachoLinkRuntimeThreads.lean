import MachoLinkRuntimeHeader

/-! Thread-local variables. Code calls the function that a variable's
descriptor names and passes the descriptor. dyld replaces that function
and copies the template for each thread. -/
namespace MachoLink.Runtime
open CoreLink
open Relr.Elf hiding need

/-- Three words: `__tlv_bootstrap`, a key for dyld to fill in, and the
variable's offset in the template. -/
structure Descriptor where
  address : Nat
  offset : Nat
  deriving Repr, Inhabited, DecidableEq

structure Threads where
  descriptors : List Descriptor
  /-- The range that dyld copies for each thread. -/
  start : Nat
  stop : Nat
  deriving Repr, Inhabited, DecidableEq

/-- S_THREAD_LOCAL_REGULAR or S_THREAD_LOCAL_ZEROFILL. -/
def isTemplate (s : OutputSection) : Bool := sectionType s == 0x11 || sectionType s == 0x12

def Header.templates (h : Header) : List OutputSection := h.sections.toList.filter isTemplate

/-- dyld starts at the first such section and stops at the end of the last. -/
def Header.template (h : Header) : Nat × Nat :=
  match h.templates with
  | [] => (0,0)
  | s :: rest => (s.address,let l := (s :: rest).getLast (by simp); l.address+l.size)

/-- Whether dyld fills in the pointer at an address. If not, the place is
spare: the linker keeps it for a later variable, or its variable is gone.
dyld also prepares spare descriptors, which harms nothing. -/
def Header.filled (h : Header) (b : ByteArray) (pointers : List Pointer) (a : Nat) : Bool :=
  match h.pointer b pointers a with
  | none | some (.rebase 0) => false
  | _ => true

/-- Each row of `n` bytes in the sections of one type. -/
def Header.rows (h : Header) (type n : Nat) : List Nat :=
  (h.sections.toList.filter fun s => sectionType s == type).flatMap fun s =>
    (List.range (s.size/n)).map fun i => s.address+n*i

/-- The descriptors in S_THREAD_LOCAL_VARIABLES sections. -/
def Header.descriptors (h : Header) (b : ByteArray) (pointers : List Pointer) : List Descriptor :=
  ((h.rows 0x13 24).filter (h.filled b pointers)).map fun a => ⟨a,((h.position (a+16) 8).map (number b · 8)).getD 0⟩

/-- Pointers to descriptors, possibly in other images. -/
def Header.variablePointers (h : Header) (b : ByteArray) (pointers : List Pointer) : List Nat :=
  (h.rows 0x14 8).filter (h.filled b pointers)

def bootstraps : Option Word → Bool
  | some (.bind _ name addend _) => name == "__tlv_bootstrap" && addend == 0
  | _ => false

structure Threads.Valid (t : Threads) (b : ByteArray) (h : Header) (pointers : List Pointer) : Prop where
  descriptors : t.descriptors = h.descriptors b pointers
  template : (t.start,t.stop) = h.template
  /-- dyld looks for descriptors only in images with this flag. -/
  flagged : t.descriptors = [] ∨ bit h.flags Header.threadLocals = true
  whole : ∀ s ∈ h.sections.toList, sectionType s = 0x13 → s.size%24 = 0 ∧ s.address%8 = 0
  /-- The copy has all of the initial contents. -/
  copied : ∀ s ∈ h.templates, t.start ≤ s.address ∧ s.address+s.size ≤ t.stop
  /-- An aligned copy aligns every section in it. -/
  aligned : ∀ s ∈ h.templates, t.start%s.align = 0 ∧ s.address%s.align = 0
  /-- The first call goes through dyld, and it finds the key unset. -/
  ready : ∀ d ∈ t.descriptors, bootstraps (h.pointer b pointers d.address) = true ∧
    (h.position d.address 24).any (fun p => number b (p+8) 8 == 0) = true
  /-- The variable is in the template. An empty one can be at the end. -/
  placed : ∀ d ∈ t.descriptors, ∃ s ∈ h.templates, s.address ≤ t.start+d.offset ∧ t.start+d.offset ≤ s.address+s.size
  /-- No symbol names a spare descriptor. -/
  unnamed : ∀ a ∈ h.rows 0x13 24, h.filled b pointers a = true ∨ ∀ v ∈ h.named, v < a ∨ a+24 ≤ v
  /-- A pointer leads to a descriptor here, or to another image's. It can
  be spare itself, and then lead to a spare descriptor. -/
  referenced : ∀ a ∈ h.variablePointers b pointers, match h.pointer b pointers a with
    | some (.rebase v) => v ∈ h.rows 0x13 24
    | some (.bind _ _ addend _) => addend = 0
    | none => False

def Threads.check (b : ByteArray) (h : Header) (pointers : List Pointer) :
    Result {t : Threads // t.Valid b h pointers} := do
  let t : Threads := ⟨h.descriptors b pointers,h.template.1,h.template.2⟩
  let ⟨flagged⟩ ← need (t.descriptors = [] ∨ bit h.flags Header.threadLocals = true)
    "thread-local variables without MH_HAS_TLV_DESCRIPTORS"
  let ⟨whole⟩ ← needAll h.sections.toList (fun s => sectionType s = 0x13 → s.size%24 = 0 ∧ s.address%8 = 0)
    fun s => s!"{s.segment},{s.name}: invalid size or alignment"
  let ⟨copied⟩ ← needAll h.templates (fun s => t.start ≤ s.address ∧ s.address+s.size ≤ t.stop)
    fun s => s!"{s.segment},{s.name}: outside the thread-local template"
  let ⟨aligned⟩ ← needAll h.templates (fun s => t.start%s.align = 0 ∧ s.address%s.align = 0)
    fun s => s!"{s.segment},{s.name}: misaligned in each thread's copy"
  let ⟨ready⟩ ← needAll t.descriptors (fun d => bootstraps (h.pointer b pointers d.address) = true ∧
      (h.position d.address 24).any (fun p => number b (p+8) 8 == 0) = true)
    fun d => s!"the thread-local descriptor at {d.address} is not ready for dyld"
  let ⟨placed⟩ ← needAll t.descriptors
    (fun d => ∃ s ∈ h.templates, s.address ≤ t.start+d.offset ∧ t.start+d.offset ≤ s.address+s.size)
    fun d => s!"the thread-local variable at {d.address} has no initial contents"
  let ⟨unnamed⟩ ← needAll (h.rows 0x13 24)
    (fun a => h.filled b pointers a = true ∨ ∀ v ∈ h.named, v < a ∨ a+24 ≤ v)
    fun a => s!"the thread-local descriptor at {a} names no function"
  let ⟨referenced⟩ ← needAll (h.variablePointers b pointers) (fun a => (match h.pointer b pointers a with
      | some (.rebase v) => (h.rows 0x13 24).contains v
      | some (.bind _ _ addend _) => decide (addend = 0)
      | none => false) = true)
    fun a => s!"the pointer at {a} leads to no thread-local descriptor"
  return ⟨t,rfl,rfl,flagged,whole,copied,aligned,ready,placed,unnamed,fun a mem => by
    have := referenced a mem
    split at this <;> simp_all⟩

end MachoLink.Runtime
