import PeLinkView

/-! The memory that the Windows loader makes from a PE file, and what the
headers say. Tables are read from this memory and not from file positions,
so that a table which the loader would not find is not found here. -/
namespace PeLink
open CoreLink Relr

/-- IMAGE_FILE_MACHINE_*. -/
def Machine.code : Machine → Nat
  | .i386 => 0x14c
  | .x64 => 0x8664
  | .arm64 => 0xaa64

/-- The IMAGE_REL_BASED_* type that rebases a pointer. -/
def Machine.rebase : Machine → Nat
  | .i386 => 3
  | .x64 | .arm64 => 10

/-- `n` rounded up to a multiple of `a`. -/
def up (a n : Nat) : Nat := (n+a-1)/a*a

/-- An evidence-carrying `require`. -/
def rule (p : Prop) [Decidable p] (reason : String) : Result (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error reason

/-- The sections once mapped, before the loader changes anything.
Addresses are relative to the image base. -/
structure Mapped where
  file : ByteArray
  regions : List Region

namespace Mapped

/-- The section that holds all of a range. -/
def region (m : Mapped) (a n : Nat) : Option Region :=
  m.regions.find? fun r => decide (r.address ≤ a ∧ a+n ≤ r.address+r.size)

def Covers (m : Mapped) (a n : Nat) : Prop := (m.region a n).isSome

instance (m : Mapped) (a n : Nat) : Decidable (m.Covers a n) := inferInstanceAs (Decidable (_ = true))

/-- Storage that the file does not fill is zero. -/
def byte (m : Mapped) (a : Nat) : Nat :=
  match (m.region a 1).bind (·.position a 1) with
  | some p => Elf.bytes m.file p
  | none => 0

def number (m : Mapped) (a n : Nat) : Nat := value (Store.read m.byte a n)

/-- The range is in a section and the section's flags pass the test. -/
def Allows (m : Mapped) (test : Region → Bool) (a n : Nat) : Prop := (m.region a n).any test

instance (m : Mapped) (t : Region → Bool) (a n : Nat) : Decidable (m.Allows t a n) :=
  inferInstanceAs (Decidable (_ = true))

/-- The NUL-terminated name at an address is `s`. -/
def Text (m : Mapped) (a : Nat) (s : String) : Prop :=
  m.Covers a (s.length+1) ∧ s ≠ "" ∧ 0 ∉ s.toList.map Char.toNat ∧
    Store.read m.byte a (s.length+1) = s.toList.map Char.toNat ++ [0]

instance (m : Mapped) (a : Nat) (s : String) : Decidable (m.Text a s) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def scan (m : Mapped) (a : Nat) : Nat → List Char
  | 0 => []
  | n+1 => match m.byte a with
    | 0 => []
    | c => Char.ofNat c :: scan m (a+1) n

def text (m : Mapped) (a : Nat) (what : String) : Result {s // m.Text a s} := do
  let some r := m.region a 1 | throw s!"{what} at {a} is outside every section"
  let s := String.ofList (m.scan a (r.address+r.size-a))
  let ok ← rule (m.Text a s) s!"{what} at {a} is empty or unterminated"
  return ⟨s,ok.down⟩

end Mapped

/-- An array in memory with rows of `stride` bytes. `one` relates the
address of a row to its meaning, and `last` recognizes the end. -/
def Rows (one : Nat → α → Prop) (last : Nat → Prop) (stride : Nat) : Nat → List α → Prop
  | a, [] => last a
  | a, x :: xs => ¬last a ∧ one a x ∧ Rows one last stride (a+stride) xs

/-- Read rows until the end, but at most `fuel` of them. -/
def rows {one : Nat → α → Prop} {last : Nat → Prop} [DecidablePred last] (stride : Nat)
    (what : String) (read : (a : Nat) → Result {x // one a x}) :
    Nat → (a : Nat) → Result {xs // Rows one last stride a xs}
  | 0, _ => .error s!"unterminated {what}"
  | fuel+1, a => if h : last a then .ok ⟨[],h⟩ else do
    let ⟨x,hx⟩ ← read a
    let ⟨xs,hxs⟩ ← rows stride what read fuel (a+stride)
    return ⟨x :: xs,h,hx,hxs⟩

/-- Where the "PE" signature is. -/
def signature (b : ByteArray) : Nat := Elf.number b 0x3c 4

/-- The optional header follows the signature and the file header. -/
def optional (b : ByteArray) : Nat := signature b+24

def sectionTable (b : ByteArray) : Nat := optional b+Elf.number b (signature b+20) 2

/-- One row of the section table. The loader ignores names, so a long
name stays as the reference to the string table that the row holds. -/
def sectionRow (b : ByteArray) (p : Nat) : Region :=
  let flags := Elf.number b (p+36) 4
  let size := Elf.number b (p+8) 4
  let stored := Elf.number b (p+16) 4
  { name := text b p 8, address := Elf.number b (p+12) 4
    size := if size = 0 then stored else size
    offset := Elf.number b (p+20) 4, stored
    execute := flags.testBit 29, read := flags.testBit 30, write := flags.testBit 31 }

/-- A view without the tables that the directories point to. -/
def View.frame (v : View) : View :=
  { v with imports := #[], handles := #[], exportName := none, exports := #[], relocations := #[]
           unwind := #[], tls := none }

/-- What the headers of a file for machine `m` say. PE32 and PE32+ differ
only in the width of the addresses and sizes that depend on the machine. -/
def headers (b : ByteArray) (m : Machine) : View :=
  let l := signature b
  let o := optional b
  let w := m.width
  let flags := Elf.number b (l+22) 2
  let entry := Elf.number b (o+16) 4
  { machine := m, library := flags.testBit 13, characteristics := flags
    base := Elf.number b (o+32-w) w
    entry := if entry = 0 then none else some entry
    sectionAlign := Elf.number b (o+32) 4, fileAlign := Elf.number b (o+36) 4
    imageSize := Elf.number b (o+56) 4, headerSize := Elf.number b (o+60) 4
    subsystem := Elf.number b (o+68) 2, protections := Elf.number b (o+70) 2
    stack := (Elf.number b (o+72) w, Elf.number b (o+72+w) w)
    heap := (Elf.number b (o+72+2*w) w, Elf.number b (o+72+3*w) w)
    directories := (Array.range (Elf.number b (o+76+4*w) 4)).map fun i =>
      (Elf.number b (o+80+4*w+8*i) 4,Elf.number b (o+84+4*w+8*i) 4)
    regions := (Array.range (Elf.number b (l+6) 2)).map fun i => sectionRow b (sectionTable b+40*i)
    imports := #[], handles := #[], exportName := none, exports := #[], relocations := #[]
    unwind := #[], tls := none }

namespace View

def mapped (v : View) (b : ByteArray) : Mapped := ⟨b,v.regions.toList⟩

/-- A directory's address and size, zero when the file has none. -/
def directory (v : View) (i : Nat) : Nat × Nat := v.directories.getD i (0,0)

/-- IMAGE_FILE_RELOCS_STRIPPED: the image runs only at its own base. -/
def fixed (v : View) : Bool := v.characteristics.testBit 0

end View

/-- Each section starts at the first aligned address after the one before.
Windows refuses an image with gaps. -/
def Adjacent (align : Nat) : Nat → List Region → Nat → Prop
  | next, [], stop => next = stop
  | next, r :: rs, stop => r.address = next ∧ 0 < r.size ∧ Adjacent align (up align (next+r.size)) rs stop

instance adjacentDecidable (align : Nat) : (next : Nat) → (rs : List Region) → (stop : Nat) →
    Decidable (Adjacent align next rs stop)
  | _, [], _ => inferInstanceAs (Decidable (_ = _))
  | next, r :: rs, stop =>
    have := adjacentDecidable align (up align (next+r.size)) rs stop
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Each element comes before the next. -/
def Ascending (before : α → α → Prop) : List α → Prop
  | x :: y :: rest => before x y ∧ Ascending before (y :: rest)
  | _ => True

instance ascendingDecidable (before : α → α → Prop) [DecidableRel before] :
    (l : List α) → Decidable (Ascending before l)
  | [] | [_] => inferInstanceAs (Decidable True)
  | x :: y :: rest =>
    have := ascendingDecidable before (y :: rest)
    inferInstanceAs (Decidable (before x y ∧ _))

theorem Ascending.pairwise {before : α → α → Prop} (trans : ∀ {x y z}, before x y → before y z → before x z) :
    ∀ {l : List α}, Ascending before l → l.Pairwise before
  | [], _ => .nil
  | [x], _ => List.pairwise_singleton _ x
  | x :: y :: rest, h => by
    have tail : (y :: rest).Pairwise before :=
      pairwise (before := before) trans h.2
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_,tail⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact trans h.1 ((List.pairwise_cons.mp tail).1 z hz)

/-- Two ranges, given by start and length, share nothing. -/
def Apart (p q : Nat × Nat) : Prop := p.1+p.2 ≤ q.1 ∨ q.1+q.2 ≤ p.1

/-- Compare neighbors after sorting instead of every pair. -/
def apart (l : List (Nat × Nat)) (reason : String) : Result (PLift (l.Pairwise Apart)) := do
  let sorted := l.mergeSort fun p q => decide (p.1 ≤ q.1)
  let ok ← rule (Ascending (fun p q => p.1+p.2 ≤ q.1) sorted) reason
  have order : sorted.Pairwise fun p q : Nat × Nat => p.1+p.2 ≤ q.1 :=
    Ascending.pairwise (fun h k => by omega) ok.down
  have far : sorted.Pairwise Apart := order.imp Or.inl
  return ⟨far.perm (List.mergeSort_perm l _) fun h => h.symm⟩

/-- A power of two in a range. -/
def Alignment (low high n : Nat) : Prop := low ≤ n ∧ n ≤ high ∧ 2^n.log2 = n

instance (low high n : Nat) : Decidable (Alignment low high n) := inferInstanceAs (Decidable (_ ∧ _))

/-- The PE checksum: the end-around carry sum of the file's 16-bit words,
with the checksum itself as zero, plus the file size. -/
def checksum (b : ByteArray) (skip : Nat) : Nat :=
  let sum := b.size.fold (init := 0) fun i h sum =>
    if skip ≤ i ∧ i < skip+4 then sum else sum+(b.get i h).toNat*(if i%2 = 0 then 1 else 256)
  (if sum = 0 then 0 else (sum-1)%65535+1)+b.size

/-- What the loader requires of the headers. -/
structure Framed (b : ByteArray) (v : View) : Prop where
  dos : Elf.number b 0 2 = 0x5a4d
  aligned : 64 ≤ signature b ∧ 4 ∣ signature b
  magic : Elf.number b (signature b) 4 = 0x4550
  machine : Elf.number b (signature b+4) 2 = v.machine.code
  width : Elf.number b (optional b) 2 = if v.machine.width = 4 then 0x10b else 0x20b
  /-- Every directory lies in the optional header. -/
  room : v.directories.size ≤ 16 ∧
    80+4*v.machine.width+8*v.directories.size ≤ Elf.number b (signature b+20) 2
  read : v.frame = headers b v.machine
  /-- IMAGE_FILE_EXECUTABLE_IMAGE. -/
  complete : v.characteristics.testBit 1
  fits : sectionTable b+40*v.regions.size ≤ v.headerSize ∧ v.headerSize ≤ b.size
  reserved : Elf.number b (optional b+52) 4 = 0 ∧ Elf.number b (optional b+72+4*v.machine.width) 4 = 0
  sum : Elf.number b (optional b+64) 4 = 0 ∨
    Elf.number b (optional b+64) 4 = checksum b (optional b+64)
  /-- The COFF symbols, which only debuggers read, and the size of their names. -/
  symbols : Elf.number b (signature b+12) 4 = 0 ∨ v.headerSize ≤ Elf.number b (signature b+12) 4 ∧
    Elf.number b (signature b+12) 4+18*Elf.number b (signature b+16) 4+4 ≤ b.size

/-- What the loader requires of the sections and of addresses. -/
structure Placed (b : ByteArray) (v : View) : Prop where
  aligns : Alignment 512 65536 v.fileAlign ∧ Alignment 4096 (2^31) v.sectionAlign ∧
    v.fileAlign ≤ v.sectionAlign
  header : v.fileAlign ∣ v.headerSize
  adjacent : Adjacent v.sectionAlign (up v.sectionAlign v.headerSize) v.regions.toList v.imageSize
  stored : ∀ r ∈ v.regions.toList, r.stored = 0 ∨ v.fileAlign ∣ r.offset ∧ v.headerSize ≤ r.offset ∧
    r.offset+r.stored ≤ b.size ∧ r.stored ≤ up v.fileAlign r.size
  /-- No byte of the file fills two sections. -/
  separate : ((v.regions.toList.filter (·.stored ≠ 0)).map fun r => (r.offset,r.stored)).Pairwise Apart
  base : 65536 ∣ v.base ∧ v.base+v.imageSize ≤ 2^(8*v.machine.width)
  commits : v.stack.2 ≤ v.stack.1 ∧ v.heap.2 ≤ v.heap.1
  entry : match v.entry with
    | none => v.library
    | some a => (v.mapped b).Allows (·.execute) a 1

/-- A directory that no Windows linker fills: architecture, global
pointer, bound imports and the reserved one. -/
def unused (i : Nat) : Bool := i == 7 || i == 8 || i == 11 || i == 15

/-- Directory `i` is absent or lies in one section. Certificates are not
loaded, so theirs lies in the file. -/
def Directed (b : ByteArray) (v : View) (i : Nat) : Prop :=
  let d := v.directory i
  d = (0,0) ∨ unused i = false ∧ 0 < d.2 ∧
    if i = 4 then 8 ∣ d.1 ∧ v.headerSize ≤ d.1 ∧ d.1+d.2 ≤ b.size else (v.mapped b).Covers d.1 d.2

instance (b : ByteArray) (v : View) (i : Nat) : Decidable (Directed b v i) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- A row of the debug directory gives its data's file position, and its
address if it is loaded. They must agree. -/
def Debugged (b : ByteArray) (v : View) (a : Nat) : Prop :=
  let m := v.mapped b
  let size := m.number (a+16) 4
  let address := m.number (a+20) 4
  let offset := m.number (a+24) 4
  size = 0 ∨ offset+size ≤ b.size ∧
    (address = 0 ∨ (m.region address size).bind (·.position address size) = some offset)

instance (b : ByteArray) (v : View) (a : Nat) : Decidable (Debugged b v a) :=
  inferInstanceAs (Decidable (_ ∨ _))

structure Directories (b : ByteArray) (v : View) : Prop where
  each : ∀ i ∈ List.range 16, Directed b v i
  debug : 28 ∣ (v.directory 6).2 ∧
    ∀ i ∈ List.range ((v.directory 6).2/28), Debugged b v ((v.directory 6).1+28*i)

def framed (b : ByteArray) (v : View) (read : v.frame = headers b v.machine) :
    Result (PLift (Framed b v)) := do
  let dos ← rule _ "no DOS signature"
  let aligned ← rule _ "misplaced PE header"
  let magic ← rule _ "no PE signature"
  let machine ← rule _ "wrong machine"
  let width ← rule _ "the optional header is for another address width"
  let room ← rule _ "the directories do not fit in the optional header"
  let complete ← rule _ "not marked executable"
  let fits ← rule _ "the section table does not fit in the headers"
  let reserved ← rule _ "a reserved header field is set"
  let sum ← rule _ "wrong checksum"
  let symbols ← rule _ "the symbol table is outside the file"
  return ⟨⟨dos.down,aligned.down,magic.down,machine.down,width.down,room.down,read,
    complete.down,fits.down,reserved.down,sum.down,symbols.down⟩⟩

def placed (b : ByteArray) (v : View) : Result (PLift (Placed b v)) := do
  let aligns ← rule _ "bad section or file alignment"
  let header ← rule _ "the size of the headers is not aligned"
  let adjacent ← rule _ "sections are empty, misaligned, out of order or do not add up to the image size"
  let stored ← rule _ "a section's file contents are misplaced"
  let separate ← apart _ "two sections share part of the file"
  let base ← rule _ "bad image base"
  let commits ← rule _ "more stack or heap is committed than reserved"
  let entry ← match h : v.entry with
    | none => do
      let ok ← rule (v.library = true) "a program without an entry point"
      pure (⟨by simpa [h] using ok.down⟩ : PLift (match v.entry with
        | none => v.library | some a => (v.mapped b).Allows (·.execute) a 1))
    | some a => do
      let ok ← rule ((v.mapped b).Allows (·.execute) a 1) "the entry point is not in executable memory"
      pure ⟨by simpa [h] using ok.down⟩
  return ⟨⟨aligns.down,header.down,adjacent.down,stored.down,separate.down,base.down,commits.down,entry.down⟩⟩

def directed (b : ByteArray) (v : View) : Result (PLift (Directories b v)) := do
  let each ← rule _ "a directory is reserved or not in one section"
  let debug ← rule _ "the debug directory gives the wrong place for its data"
  return ⟨⟨each.down,debug.down⟩⟩

end PeLink
