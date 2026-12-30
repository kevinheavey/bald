import ShortSelect
import LinkTlsForms

/-! What a correct static x86-64 program is, in memory and without naming a table of the output file.
`Correct` is the whole claim. It says that the sections of the input files are in memory, that each
reference in them leads to the definition that `ShortObject` gives it, and that the program starts
where it should.

How the kernel and the startup code of the C library fill memory is modelled here as well, in a few lines
to compare with the ELF specification. -/
namespace Short
open LinkReference.TlsLower (Form gdForm ldForm subForm ieForm descForm apxForm evexForm)

/-! ## What the kernel does -/

structure Header where
  kind : Nat
  flags : Nat
  offset : Nat
  address : Nat
  /-- The number of bytes in the file. -/
  stored : Nat
  size : Nat
  align : Nat
  deriving Inhabited, Repr

def headers (b : ByteArray) : List Header := (List.range (num b 56 2)).map fun i =>
  let p := num b 32 8 + 56*i
  ⟨num b p 4,num b (p+4) 4,num b (p+8) 8,num b (p+16) 8,num b (p+32) 8,num b (p+40) 8,num b (p+48) 8⟩

def loads (b : ByteArray) : List Header := (headers b).filter (·.kind == 1)

def page : Nat := 4096
def up (align n : Nat) : Nat := (n+align-1)/align*align

/-- The kernel maps whole pages. -/
def Header.covers (h : Header) (a : Nat) : Bool := h.address/page*page ≤ a && a < up page (h.address+h.size)

/-- The kernel or a loader can map the file, at a fixed address or at any. No page belongs to two segments, so the
order in which it maps them does not matter. -/
structure Mappable (moves : Bool) (b : ByteArray) : Prop where
  /-- A 64-bit little-endian ELF file for x86-64, of type EXEC or DYN. -/
  elf : num b 0 6 = 0x0102464c457f ∧ num b 16 2 = (if moves then 3 else 2) ∧ num b 18 2 = 62 ∧ num b 54 2 = 56
  fits : ∀ h ∈ loads b, h.offset % page = h.address % page ∧ h.stored ≤ h.size ∧ (h.stored = 0 ∨ h.offset+h.stored ≤ b.size) ∧
    (moves = true ∨ 0x10000 ≤ h.address) ∧ h.address+h.size ≤ 2^46
  apart : (loads b).Pairwise fun g h => up page (g.address+g.size) ≤ h.address/page*page ∨
    up page (h.address+h.size) ≤ g.address/page*page

/-- The program finds its own headers in memory, through AT_PHDR. The C library looks for the thread-local block there. -/
def Visible (b : ByteArray) : Prop := ∃ h ∈ loads b, h.offset ≤ num b 32 8 ∧ num b 32 8 + 56*num b 56 2 ≤ h.offset+h.stored

/-- The kernel accepts the file as a program. -/
structure Loads (moves : Bool) (b : ByteArray) : Prop extends Mappable moves b where
  /-- No other program is asked to load it. -/
  alone : ∀ h ∈ headers b, h.kind ≠ 3
  visible : Visible b

/-- A byte after `execve`. The rest of a page around the stored bytes comes from the file too, unless zeros follow them. -/
def mapped (b : ByteArray) (a : Nat) : Option Nat :=
  ((loads b).find? (·.covers a)).map fun h =>
    if h.stored ≠ 0 ∧ (a < h.address+h.stored ∨ h.stored = h.size) then byte b (h.offset+a-h.address) else 0

/-- What the program may do there: 1 to run it, 2 to write it, 4 to read it. -/
def access (b : ByteArray) (a : Nat) : Nat := (((loads b).find? (·.covers a)).map (·.flags)).getD 0

/-! ## What the startup code does -/

/-- An indirect function is chosen by a resolver when the program starts. This description doesn't
know the choice, so it keeps it as a symbol. -/
inductive Cell where
  | byte (v : Nat)
  /-- Byte `i` of the address that the resolver at `f` returns. -/
  | chosen (f i : Nat)
  deriving DecidableEq, Repr

inductive Word where
  | number (v : Nat)
  | chosen (f : Nat)
  deriving DecidableEq, Repr

abbrev Memory := Nat → Option Cell

/-- `n` bytes at `a` as a number. -/
def Memory.number (m : Memory) (a n : Nat) : Option Nat :=
  (List.range n).foldr (fun i v => match m (a+i), v with
    | some (.byte c), some v => some (c+256*v)
    | _, _ => none) (some 0)

/-- The eight bytes at `a`. -/
def Memory.word (m : Memory) (a : Nat) : Option Word :=
  match m a with
  | some (.chosen f 0) => if (List.range 8).all fun i => m (a+i) == some (.chosen f i) then some (.chosen f) else none
  | _ => (m.number a 8).map .number

/-- A resolver, and the word that receives its result. -/
structure Choice where
  site : Nat
  resolver : Nat
  deriving DecidableEq, Repr

/-- The C library reads a list of records of 24 bytes between two names, as `apply_irel` in glibc does. -/
def Choices (b : ByteArray) (first last : Nat) (cs : List Choice) : Prop :=
  let word := fun a => (List.range 8).foldr (fun i v => (mapped b (a+i)).getD 0 + 256*v) 0
  last = first+24*cs.length ∧ ∀ x ∈ cs.zipIdx, let a := first+24*x.2
    word a = x.1.site ∧ word (a+8) = 37 ∧ word (a+16) = x.1.resolver ∧
      ∀ i < 8, access b (x.1.site+i) &&& 2 = 2

/-- Memory with the choices of these resolvers. -/
def Memory.choose (m : Memory) (cs : List Choice) : Memory := fun a =>
  match cs.find? fun c => c.site ≤ a && a < c.site+8 with
  | some c => some (.chosen c.resolver (a-c.site))
  | none => m a

/-- A program when its constructors run, wherever it is. -/
structure Image where
  file : ByteArray
  memory : Memory
  access : Nat → Nat
  /-- The program headers, with the addresses of this run. -/
  headers : List Header
  entry : Nat
  /-- How much farther from the thread pointer the file's block of thread-local variables is than in a program, where it ends there. -/
  behind : Int
  /-- What `__tls_get_addr` returns for the number of a file and an offset, as if the template were the block of the thread. -/
  lookup : Nat → Nat → Option Nat
  /-- The thread-local variable that a descriptor at this address finds. Without a loader there are none. -/
  described : Nat → Option Nat

/-- A program at a fixed address. -/
def Image.fixed (b : ByteArray) (cs : List Choice) : Image :=
  ⟨b,Memory.choose (fun a => (mapped b a).map .byte) cs,Short.access b,Short.headers b,num b 24 8,0,fun _ _ => none,fun _ => none⟩

/-! ## What a loader does

A position-independent program is mapped at some address `bias`. A loader, or the program's own startup code in a static one,
reads the dynamic section and changes the words that depend on the address. -/

/-- The entries of the dynamic section, up to one with tag zero. -/
def tagsIn (b : ByteArray) : (fuel p : Nat) → List (Nat × Nat)
  | 0, _ => []
  | fuel+1, p => if num b p 8 = 0 then [] else (num b p 8,num b (p+8) 8) :: tagsIn b fuel (p+16)

def tags (b : ByteArray) : List (Nat × Nat) :=
  ((headers b).find? (·.kind == 2)).elim [] fun h => tagsIn b (h.stored/16) h.offset

def tag (b : ByteArray) (t : Nat) : Option Nat := (tags b).lookup t

/-- The eight bytes at an address of the file, before the loader changes anything. -/
def wordAt (b : ByteArray) (a : Nat) : Nat := (List.range 8).foldr (fun i v => (mapped b (a+i)).getD 0 + 256*v) 0

/-- A relocation for the loader. -/
structure Fixup where
  site : Nat
  kind : Nat
  symbol : Nat
  addend : Nat
  deriving DecidableEq, Repr

/-- The records of 24 bytes in a table at an address. -/
def records (b : ByteArray) (a size : Nat) : List Fixup := (List.range (size/24)).map fun i =>
  let p := a+24*i
  ⟨wordAt b p,wordAt b (p+8) % 2^32,wordAt b (p+8) / 2^32,wordAt b (p+16)⟩

/-- The packed relocations of DT_RELR. An even word is the place of one, and an odd word has a bit for each of the 63 places behind
the last one. Each place holds its own addend. -/
def packed (b : ByteArray) : (a : Nat) → (count next : Nat) → List Fixup
  | _, 0, _ => []
  | a, n+1, next =>
    let w := wordAt b a
    let one := fun p => (⟨p,8,0,wordAt b p⟩ : Fixup)
    if w % 2 = 0 then one w :: packed b (a+8) n (w+8)
    else ((List.range 63).filter fun i => w / 2^(i+1) % 2 = 1).map (fun i => one (next+8*i)) ++ packed b (a+8) n (next+8*63)

/-- Everything that the loader changes: the tables of DT_RELR, DT_RELA and DT_JMPREL. An entry of kind 0 asks for nothing. -/
def entries (b : ByteArray) : List Fixup :=
  let part := fun t size => (tag b t).elim [] fun a => (records b a ((tag b size).getD 0)).filter (·.kind != 0)
  ((tag b 36).elim [] fun a => packed b a ((tag b 35).getD 0/8) 0) ++ part 7 8 ++ part 23 2

/-- The entries make sense: each is of a kind that this description knows, and changes a word of its own that can be written. -/
def Entries (b : ByteArray) : Prop :=
  (entries b).Pairwise (fun e f => e.site+8 ≤ f.site ∨ f.site+8 ≤ e.site) ∧
    ∀ e ∈ entries b, (e.kind = 8 ∨ e.kind = 37) ∧ ∀ i < 8, access b (e.site+i) &&& 2 = 2

/-- The program at `bias`. R_X86_64_RELATIVE (8) puts an address of the program into a word, and R_X86_64_IRELATIVE (37) the choice of a resolver. -/
def Image.moved (b : ByteArray) (bias : Nat) : Image :=
  let near := fun (f : Nat → Option Cell) a => if bias ≤ a then f (a-bias) else none
  ⟨b,near fun a => match (entries b).find? fun e => e.site ≤ a && a < e.site+8 with
      | some e => some (if e.kind = 37 then .chosen (bias+e.addend) (a-e.site) else .byte ((bias+e.addend) / 256^(a-e.site) % 256))
      | none => (mapped b a).map .byte,
    fun a => if bias ≤ a then Short.access b (a-bias) else 0,(Short.headers b).map fun h => {h with address := bias+h.address},bias+num b 24 8,
    0,fun _ _ => none,fun _ => none⟩

/-! ## Where things are -/

/-- The meaning of a name that the linker defines. -/
inductive Purpose where
  /-- The ELF header. -/
  | header
  /-- The end of the code. -/
  | codeEnd
  /-- The border between initialized and zero-filled data. -/
  | dataEnd
  /-- The end of everything. -/
  | end_
  /-- The global offset table, from which some code counts. -/
  | table
  /-- The place from which code counts the offsets of thread-local variables. -/
  | threads
  /-- The dynamic section, or zero without one. -/
  | dynamic
  /-- The first or last address of the list for `Choices`. -/
  | choices (last : Bool)
  /-- The first or last address of a row of sections. -/
  | row (name : List Nat) (last : Bool)
  deriving DecidableEq, Repr

def families : List (List Nat) := [".preinit_array",".init_array",".fini_array"].map ascii

def purposes : List (String × Purpose) :=
  [("__ehdr_start",.header),("__executable_start",.header),("etext",.codeEnd),("_etext",.codeEnd),("__etext",.codeEnd),
   ("edata",.dataEnd),("_edata",.dataEnd),("__bss_start",.dataEnd),("end",.end_),("_end",.end_),
   ("_GLOBAL_OFFSET_TABLE_",.table),("_TLS_MODULE_BASE_",.threads),("_DYNAMIC",.dynamic),
   ("__rela_iplt_start",.choices false),("__rela_iplt_end",.choices true)] ++
  ["preinit_array","init_array","fini_array"].flatMap fun f =>
    [("__" ++ f ++ "_start",.row (ascii ("." ++ f)) false),("__" ++ f ++ "_end",.row (ascii ("." ++ f)) true)]

/-- An empty family of constructors has a row too. Another section needs to be in some input. -/
def purpose (x : Inputs) (name : List Nat) : Option Purpose :=
  match purposes.find? (ascii ·.1 == name) with
  | some p => some p.2
  | none =>
    let start := ascii "__start_"
    let stop := ascii "__stop_"
    let r := if start.isPrefixOf name then some (name.drop start.length,false)
      else if stop.isPrefixOf name then some (name.drop stop.length,true) else none
    r.bind fun (s,last) => if x.any fun o => o.sections.any fun t => t.name == s && t.loaded then some (.row s last) else none

/-- Where a linker has put things. A correct program has some layout for which all of the below holds. -/
structure Layout where
  /-- The sections in the program, as file and number. -/
  kept : List (Nat × Nat)
  /-- The address of byte `i` of section `s` of file `o`. -/
  place : (o s i : Nat) → Nat
  /-- Byte `i` is left out. It belongs to an entry of a mergeable section to which nothing refers, or to an unwind record
  for code that is left out, or it is padding at the end of a record. -/
  omits : (o s i : Nat) → Bool
  /-- The names with COMMON storage, and its address. -/
  commons : List (List Nat)
  common : List Nat → Nat
  /-- The addresses of the names that the linker defines. A name without one is zero wherever the program is. -/
  names : List Nat → Option Nat
  /-- Rows of sections without anything else between them, such as the constructors, in order. -/
  row : List Nat → List (Nat × Nat)
  /-- The address where a row starts. -/
  first : List Nat → Nat
  choices : List Choice
  /-- An indirect function has a second address: that of code that jumps to the chosen one. A program
  that compares such addresses gets this one if there is one, and the chosen one otherwise. -/
  stub : Nat → Option Nat
  /-- Code that asks for the start of the thread's block can get the thread pointer minus this. Offsets in its section
  then count from there. -/
  gap : (o s : Nat) → Nat
  /-- The replacement for the instruction around a relocation, if the linker changed it: file, section, position in the list. -/
  changed : (o s r : Nat) → Option Nat

/-- The same places in a program that is `bias` further. -/
def Layout.shift (l : Layout) (bias : Nat) : Layout := { l with
  place := fun o s i => bias+l.place o s i
  common := fun n => bias+l.common n
  names := fun n => (l.names n).map (bias+·)
  first := fun n => bias+l.first n
  stub := fun f => if bias ≤ f then (l.stub (f-bias)).map (bias+·) else none }

/-- An entry of a mergeable section or an unwind record ends before byte `i`, so the next one can be anywhere. A string ends with a zero. -/
def cut (o : Object) (s : Section) (i : Nat) : Bool :=
  (s.records o).any (·.stop == i) || s.merges && s.entry != 0 && i % s.entry == 0 &&
    (!s.strings || (List.range s.entry).all fun k => byte o.bytes (s.offset+i-1-k) == 0)

def Layout.address (l : Layout) (x : Inputs) : Target → Nat
  | .inside o s i => l.place o s i
  | .number v => v
  | .common n => l.common n
  | .same n _ _ => (l.names n).getD 0
  | .open_ n weak => if (purpose x n).isNone && weak then 0 else (l.names n).getD 0

/-- The thread-local template. There can only be one. -/
def template (hs : List Header) : Option Header :=
  match hs.filter (·.kind == 7) with
  | [h] => some h
  | _ => none

/-- The thread pointer, as if the template itself were the block of the thread. The block ends there. -/
def threadPointer (hs : List Header) : Nat := (template hs).elim 0 fun h => up (max 1 h.align) (h.address+h.size)

/-- How far the start of the block is from its end. -/
def threadSize (hs : List Header) : Nat := threadPointer hs - (template hs).elim 0 (·.address)

/-! ## What a reference means -/

inductive Range where
  | signed | unsigned | either | wrap

/-- The field of `n` bytes at `a` holds this number. Addresses count modulo 2^64. -/
def Memory.holds (m : Memory) (a n : Nat) (r : Range) (v : Int) : Prop :=
  let u := (v % 2^64).toNat
  m.number a n = some (u % 256^n) ∧ match r with
    | .signed => -(256^n/2) ≤ signed u ∧ signed u < 256^n/2
    | .unsigned => u < 256^n
    | .either => u < 256^n ∨ -(256^n/2) ≤ signed u ∧ signed u < 0
    | .wrap => True

/-- What a relocation puts into its field. In the comments, S is the address of the definition, A the addend and P the place of the field. -/
inductive Formula where
  /-- S + A -/
  | plain
  /-- S + A - P -/
  | relative
  /-- S + A - P, also for a jump that leads to S -/
  | call
  /-- The distance from P to a word that holds S, plus A -/
  | slot
  /-- The distance from the GOT to a word that holds S, plus A -/
  | tableSlot
  /-- S + A - GOT -/
  | fromTable
  /-- S + A - GOT, also for a jump that leads to S -/
  | tableCall
  /-- GOT + A - P -/
  | table
  /-- The offset of S from the thread pointer, plus A -/
  | thread
  /-- The offset of S from the address that the code got for the start of the block, plus A -/
  | block
  /-- The distance from P to a word that holds the offset of S from the thread pointer, plus A -/
  | threadSlot
  /-- The size of the symbol, plus A -/
  | size
  /-- The distance from P to two words for which `__tls_get_addr` returns S, plus A -/
  | pair
  /-- The distance from P to two words for which it returns the start of the block of this file, plus A -/
  | ownPair
  /-- The distance from P to a descriptor that finds S, plus A -/
  | descriptor
  /-- No field, but the call through a descriptor -/
  | descriptorCall
  deriving DecidableEq, Repr

/-- The relocations of the x86-64 ABI, with the size of the field and the numbers that it can hold. -/
def formula : Nat → Option (Formula × Nat × Range)
  | 1 => some (.plain,8,.wrap)            -- R_X86_64_64
  | 2 => some (.relative,4,.signed)       -- PC32
  | 4 => some (.call,4,.signed)           -- PLT32
  | 3 => some (.tableSlot,4,.signed)      -- GOT32
  | 9 | 41 | 42 | 43 | 46 | 49 => some (.slot,4,.signed) -- GOTPCREL, GOTPCRELX, REX_GOTPCRELX, and those of APX
  | 10 => some (.plain,4,.unsigned)       -- 32
  | 11 => some (.plain,4,.signed)         -- 32S
  | 12 => some (.plain,2,.either)         -- 16
  | 13 => some (.relative,2,.signed)      -- PC16
  | 14 => some (.plain,1,.either)         -- 8
  | 15 => some (.relative,1,.signed)      -- PC8
  | 17 => some (.block,8,.wrap)           -- DTPOFF64
  | 18 => some (.thread,8,.wrap)          -- TPOFF64
  | 21 => some (.block,4,.signed)         -- DTPOFF32
  | 23 => some (.thread,4,.signed)        -- TPOFF32
  | 22 | 44 | 47 | 50 => some (.threadSlot,4,.signed) -- GOTTPOFF, and those of APX
  | 24 => some (.relative,8,.wrap)        -- PC64
  | 25 => some (.fromTable,8,.wrap)       -- GOTOFF64
  | 26 => some (.table,4,.signed)         -- GOTPC32
  | 27 | 30 => some (.tableSlot,8,.wrap)  -- GOT64, GOTPLT64
  | 28 => some (.slot,8,.wrap)            -- GOTPCREL64
  | 29 => some (.table,8,.wrap)           -- GOTPC64
  | 31 => some (.tableCall,8,.wrap)       -- PLTOFF64
  | 19 => some (.pair,4,.signed)          -- TLSGD
  | 20 => some (.ownPair,4,.signed)       -- TLSLD
  | 34 | 45 => some (.descriptor,4,.signed) -- GOTPC32_TLSDESC, and that of APX
  | 35 => some (.descriptorCall,0,.wrap)  -- TLSDESC_CALL
  | 32 => some (.size,4,.unsigned)        -- SIZE32
  | 33 => some (.size,8,.wrap)            -- SIZE64
  | 0x100000000 => some (.plain,4,.either) -- no relocation, as their types have 32 bits: the operand of an operation on 32 bits
  | _ => none

/-- Code that a linker may put in the place of an instruction, with the same effect. It starts `back` bytes
before the field of the relocation. -/
structure Change where
  back : Nat
  code : List Nat
  /-- The new field: its place in the code, its relocation, and what is added to the old addend. -/
  field : Option (Nat × Nat × Int)
  /-- It also replaces the call that follows, together with its relocation. -/
  call : Bool := false
  deriving Inhabited, Repr

def Change.ofForm (f : Form) (call : Bool) : Change := ⟨f.back,f.code,f.imm.map (·,23,4),call⟩

/-- Instead of a number, `add x@gottpoff(%rip),%rax` adds the word with the distance from the thread pointer. -/
def Change.added (f : Form) : Change := ⟨f.back,f.code.take 9 ++ [0x48,0x03,0x05,0,0,0,0] ++ f.code.drop 16,some (12,22,0),true⟩

/-- The same for a descriptor: `mov x@gottpoff(%rip)` into its register instead of `lea x@tlsdesc(%rip)`. -/
def Change.loaded (code : List Nat) (kind : Nat) : Change :=
  ⟨code.length,code.set (code.length-2) 0x8b ++ [0,0,0,0],some (code.length,kind,0),false⟩

/-- The changes for a relocation of this kind. `old` are the bytes of the section around the field, which starts at `p`.
The first group needs no slot any more, because the address is known. The second does the same for thread-local storage. -/
def changes (gap kind : Nat) (old : Nat → Nat) (p : Nat) : List Change :=
  let before := fun n => if n ≤ p then (List.range n).map fun i => old (p-n+i) else []
  let after := (List.range 15).map fun i => old (p+4+i)
  let r := old (p-1) / 8 % 8                       -- the register
  let direct := old (p-1) &&& 0xc7 == 5            -- an operand relative to the instruction
  match kind with
  | 9 | 41 | 42 | 43 =>
    let rex := old (p-3)
    -- With a prefix that has a bit of the register's number, that bit moves with the register to the other field of the instruction.
    let (wide,prefix_) := if kind == 41 then (0,[]) else
      (1,[if kind == 43 then rex / 8 % 2 * 8 + rex / 64 % 2 * 16 + rex / 4 % 2 else rex / 8 * 8 + rex / 4 % 2])
    -- The old addend has -4, since the operand counted from the end of the instruction. The new one is a plain number. An operation on 64 bits extends its sign.
    let number := if kind != 41 && rex/8%2 == 1 then 11 else 0x100000000
    let operand := fun op => if kind == 9 then [] else [⟨2+wide,prefix_ ++ op ++ [0,0,0,0],some (2+wide,number,4),false⟩]
    (match old (p-2), old (p-1) with
      | 0xff, 0x15 => [⟨2,[0x67,0xe8,0,0,0,0],some (2,4,0),false⟩,⟨2,[0xe8,0,0,0,0,0x90],some (1,4,0),false⟩]
      | 0xff, 0x25 => [⟨2,[0xe9,0,0,0,0,0x90],some (1,4,0),false⟩]
      | op, _ => if !direct then []
          else if op == 0x8b then ⟨2,[0x8d,old (p-1),0,0,0,0],some (2,2,0),false⟩ :: operand [0xc7,0xc0+r]
          else if op == 0x85 then operand [0xf7,0xc0+r]
          else if op < 0x40 && op % 8 == 3 then operand [0x81,0xc0+op-3+r] else [])
  | 19 => ((gdForm (before 4) after).or (gdForm (before 3) after)).toList.flatMap fun f => [.ofForm f.1 true,.added f.1]
  | 20 => ([subForm gap (before 3) after,if gap == 0 then ldForm (before 3) after else none].filterMap id).map fun f => .ofForm f.1 true
  | 22 => ((ieForm (before 3)).map (.ofForm · false)).toList
  | 34 => (descForm (before 3)).toList.flatMap fun f => [.ofForm f false,.loaded (before 3) 22]
  | 44 => ((apxForm 0x8b (before 4)).map (.ofForm · false)).toList
  | 45 => (apxForm 0x8d (before 4)).toList.flatMap fun f => [.ofForm f false,.loaded (before 4) 44]
  | 50 => ((evexForm (before 6)).map (.ofForm · false)).toList
  | 35 => [⟨0,[0x66,0x90],none,false⟩]
  | _ => []

/-! ## The claim -/

variable (x : Inputs) (g : Image) (l : Layout)

abbrev Inputs.at_ (x : Inputs) (q : Nat × Nat) : Section := x[q.1]!.sections[q.2]!

/-- Where a section starts. -/
def Layout.start (q : Nat × Nat) : Nat := l.place q.1 q.2 0

/-- Memory that the program itself uses for its data: address, size, and whether the program writes it.
Zero-filled thread-local data is only a size. -/
def Layout.data : List (Nat × Nat × Bool) :=
  (l.kept.filterMap fun q => let s := x.at_ q
    if s.size == 0 || s.merges || s.frames || s.threads && s.zeros then none else some (l.start q,s.size,s.writes)) ++
  (l.commons.filter fun n => (commonSize x n).1 != 0).map fun n => (l.common n,(commonSize x n).1,true)

/-- The program doesn't write the 8 bytes at `a`, which hold an address for its code. -/
def Layout.Quiet (a : Nat) : Prop := ∀ d ∈ l.data x, d.2.2 = true → a+8 ≤ d.1 ∨ d.1+d.2.1 ≤ a

/-- Code at `a` that jumps to the address in a word, which is this one: `jmp *slot(%rip)`,
perhaps behind `endbr64` and with the prefix `bnd`. The program doesn't write the word. -/
def Layout.Jumps (m : Memory) (a : Nat) (to : Word) : Prop :=
  ∃ front ∈ [[],[0xf3,0x0f,0x1e,0xfa],[0xf2],[0xf3,0x0f,0x1e,0xfa,0xf2]], let p := a+front.length
    (∀ i < front.length, m (a+i) = some (.byte front[i]!)) ∧ m.number p 2 = some 0x25ff ∧
    ∃ d ∈ m.number (p+2) 4, let q := (p+6+d+if d < 2^31 then 0 else 2^64-2^32) % 2^64
      m.word q = some to ∧ l.Quiet x q

/-- The address by which data and code know a symbol. -/
def Layout.word (t : Target) (symbolKind : Nat) : Word :=
  let a := l.address x t
  if symbolKind = 10 then ((l.stub a).map .number).getD (.chosen a) else .number a

/-- The place that a field of `n` bytes at `p` names by its distance, where `addend` counts from the field. -/
def Memory.names (m : Memory) (p n : Nat) (addend : Int) : Option Nat :=
  (m.number p n).map fun d => (((if d < 256^n/2 then (d : Int) else d - 256^n) + p - addend) % 2^64).toNat

/-- The program has no such thread-local variable. Its code has to test another name before it uses the offset, which
means nothing. -/
def absent (t : Target) : Bool :=
  match t with
  | .open_ n weak => (purpose x n).isNone && weak
  | _ => false

/-- The two words at `q` make `__tls_get_addr` return `a`. -/
def Returns (q a : Nat) : Prop :=
  ∃ file offset, g.memory.word q = some (.number file) ∧ g.memory.word (q+8) = some (.number offset) ∧ g.lookup file offset = some a

/-- The field at `p` is right for a relocation of this kind. -/
def Means (gap : Nat) (t : Target) (symbolKind size kind : Nat) (addend : Int) (p : Nat) : Prop :=
  let m := g.memory
  let a := l.address x t
  let table := (l.names (ascii "_GLOBAL_OFFSET_TABLE_")).getD 0
  let offset : Int := (a : Int) - threadPointer g.headers
  match formula kind with
  | none => False
  | some (f,n,range) =>
    match f with
    | .plain => match l.word x t symbolKind with
      | .number v => m.holds p n range (v+addend)
      | .chosen f => n = 8 ∧ addend = 0 ∧ m.word p = some (.chosen f)
    | .relative => match l.word x t symbolKind with
      | .number v => m.holds p n range (v+addend-p)
      | .chosen _ => False
    -- A weak function that nothing defines is never called, since the code tests its address.
    | .call => absent x t = true ∨ if symbolKind = 10 then ∃ q ∈ m.names p n addend, l.Jumps x m q (.chosen a)
        else m.holds p n range (a+addend-p) ∨ ∃ q ∈ m.names p n addend, l.Jumps x m q (.number a)
    | .slot => ∃ q ∈ m.names p n addend, m.word q = some (l.word x t symbolKind) ∧ l.Quiet x q
    | .tableSlot => ∃ v ∈ m.number p n, let q := (((if v < 256^n/2 then (v : Int) else v - 256^n) + table - addend) % 2^64).toNat
        m.word q = some (l.word x t symbolKind) ∧ l.Quiet x q
    | .fromTable => match l.word x t symbolKind with
      | .number v => m.holds p n range (v+addend-table)
      | .chosen _ => False
    | .tableCall => absent x t = true ∨ if symbolKind = 10 then ∃ v ∈ m.number p n, l.Jumps x m (((v : Int)+table-addend) % 2^64).toNat (.chosen a)
        else m.holds p n range (a+addend-table) ∨ ∃ v ∈ m.number p n, l.Jumps x m (((v : Int)+table-addend) % 2^64).toNat (.number a)
    | .table => m.holds p n range (table+addend-p)
    | .thread => absent x t = true ∨ m.holds p n range (offset-g.behind+addend)
    | .block => absent x t = true ∨ m.holds p n range (offset+gap+addend)
    | .threadSlot => absent x t = true ∨ ∃ q ∈ m.names p n addend, m.word q = some (.number ((offset-g.behind) % 2^64).toNat) ∧ l.Quiet x q
    | .size => m.holds p n range (size+addend)
    | .pair => absent x t = true ∨ ∃ q ∈ m.names p n addend, Returns g q a ∧ l.Quiet x q ∧ l.Quiet x (q+8)
    | .ownPair => ∃ q ∈ m.names p n addend, Returns g q (threadPointer g.headers-gap) ∧ l.Quiet x q ∧ l.Quiet x (q+8)
    | .descriptor => absent x t = true ∨ ∃ q ∈ m.names p n addend, g.described q = some a
    | .descriptorCall => True

/-- `call *x@GOTPCREL(%rip)` and the same jump don't see what the word holds. It can also be another place that runs the function
which a resolver chose. `old` are the bytes of the section, and `offset` is the place of the field there. -/
def Runs (t : Target) (symbolKind : Nat) (old : Nat → Nat) (kind offset : Nat) (addend : Int) (p : Nat) : Prop :=
  symbolKind = 10 ∧ 2 ≤ offset ∧ old (offset-2) = 0xff ∧ (old (offset-1) = 0x15 ∨ old (offset-1) = 0x25) ∧ addend = -4 ∧
    ∃ n range, formula kind = some (.slot,n,range) ∧ ∃ q ∈ g.memory.names p n addend, l.Quiet x q ∧
      (g.memory.word q = some (.chosen (l.address x t)) ∨ ∃ a, g.memory.word q = some (.number a) ∧ l.Jumps x g.memory a (.chosen (l.address x t)))

/-- Older names of constructors and destructors. Their priorities count down. -/
def older (name : Name) : Option Name :=
  if name = ascii ".init_array" then some (ascii ".ctors") else if name = ascii ".fini_array" then some (ascii ".dtors") else none

/-- The sections of a row, without empty ones. All files take part whose COMDAT groups do. A family of constructors
includes the names with a priority, such as `.init_array.00100`, and the older names. -/
def member (name : List Nat) (q : Nat × Nat) : Bool :=
  let s := x.at_ q
  s.loaded && s.size != 0 && !dropped x q.1 q.2 &&
    (s.name == name || families.contains name && (name ++ [46]).isPrefixOf s.name ||
      (older name).any fun n => s.name == n || (n ++ [46]).isPrefixOf s.name)

/-- The number behind the name of the family. Constructors without one run last. -/
def priority (name q : Name) : Nat :=
  let number := fun n => let d := q.drop (n.length+1)
    if (n ++ [46]).isPrefixOf q && !d.isEmpty && d.all (fun c => 48 ≤ c && c < 58) then some (decimal d) else none
  match number name with
  | some n => min n 65536
  | none => ((older name).bind number).elim 65536 (65535-·)

/-- `p` has to come before `q`: by priority, then by the order of the files in the command and of the sections in a file. Linkers
differ if the names spell one priority in two ways. -/
def Before (name : List Nat) (p q : Nat × Nat) : Prop :=
  let i := priority name (x.at_ p).name
  let j := priority name (x.at_ q).name
  i < j ∨ i = j ∧ ((x.at_ p).name = (x.at_ q).name ∨ i = 65536) ∧ (p.1 < q.1 ∧ x[p.1]!.member = false ∧ x[q.1]!.member = false ∨ p.1 = q.1 ∧ p.2 < q.2)

/-- Instructions without an effect, of any length. -/
def idle : (fuel : Nat) → (code : List Nat) → Bool
  | _, [] => true
  | 0, _ => false
  | fuel+1, code =>
    match code.dropWhile fun n => n == 0x66 || n == 0x2e with
    | 0x90::rest => idle fuel rest
    | 0x0f::0x1f::0x00::rest | 0x0f::0x1f::0x40::0::rest | 0x0f::0x1f::0x44::0::0::rest
    | 0x0f::0x1f::0x80::0::0::0::0::rest | 0x0f::0x1f::0x84::0::0::0::0::0::rest => idle fuel rest
    | _ => false

/-- The sections lie one after the other from `a` to `stop`, with no more space than their alignment needs. If the program
`runs` through them, there can be idle instructions instead. -/
def Packed (runs : Bool) : (a : Nat) → List (Nat × Nat) → (stop : Nat) → Prop
  | a, [], stop => a = stop
  | a, q :: qs, stop => (if runs then a ≤ l.start q ∧ ∃ code, idle code.length code = true ∧ code.length = l.start q - a ∧
        ∀ i < code.length, g.memory (a+i) = some (.byte code[i]!)
      else l.start q = up (max 1 (x.at_ q).align) a) ∧ Packed runs (l.start q+(x.at_ q).size) qs stop

/-- The row has all its sections, all of them in the program, and in an order that the command allows.
The order of sections between names such as `__start_x` is free. -/
def Row (name : List Nat) (runs : Bool) (stop : Nat) : Prop :=
  let row := l.row name
  row.Nodup ∧ (∀ o < x.size, ∀ s < x[o]!.sections.size, member x name (o,s) = true → (o,s) ∈ row) ∧
  (∀ q ∈ row, member x name q = true ∧ q ∈ l.kept) ∧
  (name ∈ families ++ [".init",".fini"].map ascii → row.Pairwise fun p q => ¬Before x name q p) ∧
  Packed x g l runs (l.first name) row stop

/-- Zeros behind `__bss_start`. Other zero-filled sections can be anywhere. -/
def Section.cleared (s : Section) : Bool :=
  s.name == ascii ".bss" || (ascii ".bss.").isPrefixOf s.name && !(ascii ".bss.rel.ro").isPrefixOf s.name

/-- Large data (SHF_X86_64_LARGE), which linkers put behind the other data. -/
def Section.large (s : Section) : Bool := s.flags &&& 0x10000000 != 0

/-- An address serves the purpose of a name that the linker defines. Linkers differ in the exact values. -/
def Serves (a : Option Nat) : Purpose → Prop
  | .header => let heads := num g.file 32 8
    ∃ p ∈ a, ∀ i, i < 64 ∨ heads ≤ i ∧ i < heads+56*num g.file 56 2 → g.memory (p+i) = some (.byte (byte g.file i))
  | .codeEnd => ∃ p ∈ a, ∀ q ∈ l.kept, (x.at_ q).code = true → (x.at_ q).size ≠ 0 → l.start q+(x.at_ q).size ≤ p
  | .dataEnd => ∃ p ∈ a, (∀ q ∈ l.kept, let s := x.at_ q
      s.writes = true → s.threads = false → s.size ≠ 0 → if s.zeros then s.cleared = true → p ≤ l.start q else s.large = false → l.start q+s.size ≤ p) ∧
    ∀ n ∈ l.commons, (commonSize x n).1 ≠ 0 → p ≤ l.common n
  | .end_ => ∃ p ∈ a, ∀ d ∈ l.data x, d.1+d.2.1 ≤ p
  | .table => True
  | .threads => a.isSome = true
  | .dynamic => a.getD 0 = ((g.headers.find? (·.kind == 2)).map (·.address)).getD 0
  | .choices last => match l.names (ascii "__rela_iplt_start"), l.names (ascii "__rela_iplt_end") with
    | some p, some q => Choices g.file p q l.choices ∧ a = some (if last then q else p)
    | none, none => l.choices = [] ∧ a = none
    | _, _ => False
  | .row name last => ∃ stop, Row x g l name false stop ∧ a = some (if last then stop else l.first name)

/-- The thing that a reference is to belongs to the program. -/
def Layout.Has : Target → Prop
  -- The other name can't be one of `--defsym` too.
  | .same n other plus => (∃ o i t kind, x[o]!.symbols[i]!.name = other ∧ Wins x o i ∧ Refers x o i t kind ∧
      (match t with
        | .inside o s i => (o,s) ∈ l.kept ∧ l.omits o s i = false
        | .common n => n ∈ l.commons
        | .number _ => True
        | _ => False) ∧ l.names n = some (((l.address x t : Int)+plus) % 2^64).toNat)
  | .inside o s i => (o,s) ∈ l.kept ∧ l.omits o s i = false
  | .number _ => True
  | .common n => n ∈ l.commons
  | .open_ n weak => match purpose x n with
    -- Only a weak name can be without an address.
    | some p => Serves x g l (l.names n) p ∧ (weak = false → (l.names n).isSome = true)
    | none => weak = true

/-- With the symbol of a mergeable section, the addend selects the entry. -/
def spot (t : Target) (symbolKind : Nat) (addend : Int) : Target × Int :=
  match t with
  | .inside o s i => if symbolKind = 3 ∧ (x.at_ (o,s)).merges then (.inside o s (i+addend).toNat,0) else (t,addend)
  | _ => (t,addend)

/-- The replacement for the code around relocation `n` of a section. -/
def Layout.change (o s n : Nat) : Option Change := do
  let c ← l.changed o s n
  let r ← x[o]!.relocs[s]![n]?
  (changes (l.gap o s) r.kind (x[o]!.byteAt s) r.offset)[c]?

/-- Relocation `n` belongs to a call that the linker replaced together with the relocation before it. -/
def Layout.gone (o s n : Nat) : Bool :=
  let at_ := fun i => (x[o]!.relocs[s]![i]?.map (·.offset)).getD 0
  n != 0 && (l.change x o s (n-1)).any fun c => c.call && at_ (n-1) < at_ n && at_ n+c.back < at_ (n-1)+c.code.length

/-- Relocation `n` of a kept section: its field, or the code that replaces it, leads to the definition of its symbol. -/
def Linked (o s n : Nat) (r : Reloc) : Prop :=
  l.gone x o s n = true ∨
  ∃ t kind size, Refers x o r.symbol t kind ∧ Sized x o r.symbol size ∧ l.Has x g (spot x t kind r.addend).1 ∧
    let means := fun k p addend => let u := spot x t kind addend; Means x g l (l.gap o s) u.1 kind size k u.2 p
    match l.changed o s n with
    | none => means r.kind (l.place o s r.offset) r.addend ∨ Runs x g l t kind (x[o]!.byteAt s) r.kind r.offset r.addend (l.place o s r.offset)
    | some _ => ∃ c ∈ l.change x o s n, let a := l.place o s (r.offset-c.back)
        c.back ≤ r.offset ∧
        (∀ i < c.code.length, (∀ f ∈ c.field, i < f.1 ∨ f.1+4 ≤ i) → g.memory (a+i) = some (.byte (c.code[i]!))) ∧
        ∀ f ∈ c.field, means f.2.1 (a+f.1) (r.addend+f.2.2)

/-- Byte `i` of a section belongs to a relocation, or to the length or the distance at the start of an unwind record,
so it isn't simply copied. -/
def Layout.relocated (o s i : Nat) : Prop :=
  (∃ f ∈ (x.at_ (o,s)).records x[o]!, f.start ≤ i ∧ i < f.start+if f.shared.isSome then 8 else 4) ∨
  ∃ q ∈ x[o]!.relocs[s]!.zipIdx, let r := q.1
    match l.change x o s q.2 with
    | some c => r.offset ≤ i+c.back ∧ i+c.back < r.offset+c.code.length
    | none => ∃ f ∈ formula r.kind, r.offset ≤ i ∧ i < r.offset+f.2.1

/-! ### Unwinding -/

/-- The code that a record of the inputs describes: its first address and its size. The record names it with a
relocation behind the first 8 bytes, and the size follows in as many bytes. -/
def Layout.covers (o s : Nat) (f : Frame) (code size : Nat) : Prop :=
  f.shared.isSome = true ∧ ∃ r ∈ x[o]!.relocs[s]!, r.offset = f.start+8 ∧ ∃ to i kind n,
    Refers x o r.symbol (.inside to.1 to.2 i) kind ∧ to ∈ l.kept ∧ (formula r.kind).map (·.2.1) = some n ∧
    code = l.place to.1 to.2 (i+(r.addend.toNat)) ∧ size = num x[o]!.bytes ((x.at_ (o,s)).offset+f.start+8+n) n

/-- The records in memory at these addresses follow each other from `a`, up to a length of zero. -/
def Stream (m : Memory) : (a : Nat) → List Nat → Prop
  | a, [] => m.number a 4 = some 0
  | a, p :: ps => p = a ∧ ∃ n ∈ m.number a 4, n ≠ 0 ∧ Stream m (a+4+n) ps

/-- The code of a record in memory: its first address and its size. They have 4 or 8 bytes, and the address is a distance. The last
byte of the data in the shared record says which. Letters, a zero and three numbers of a byte come before the length of that data. -/
def Memory.code (m : Memory) (p : Nat) : Option (Nat × Nat) := do
  let shared := p+4-(← m.number (p+4) 4)
  let letters ← (List.range 8).find? fun i => m.number (shared+9+i) 1 == some 0
  let data := shared+13+letters
  let form ← m.number (data+(← m.number data 1)) 1
  let n ← if form = 0x1b then some 4 else if form = 0x1c then some 8 else none
  return (← m.names (p+8) n 0,← m.number (p+8+n) n)

/-- With these records, an unwinder finds the right one wherever it stops in a function of the inputs from file `first` on.
In a list it takes one whose code contains the address. In a sorted table it takes the last one that starts before it. -/
def Unwinds (sorted : Bool) (first : Nat) (records : List Nat) : Prop :=
  ∀ q, first ≤ q.1 → q.1 < x.size → q.2 < x[q.1]!.sections.size → dropped x q.1 q.2 = false → ∀ f ∈ (x.at_ q).records x[q.1]!, ∀ code size,
    l.covers x q.1 q.2 f code size → size ≠ 0 → let p := l.place q.1 q.2 f.start
      q ∈ l.kept ∧ l.omits q.1 q.2 f.start = false ∧ p ∈ records ∧
      ∀ r ∈ records, r = p ∨ g.memory.number (r+4) 4 = some 0 ∨
        ∃ c ∈ g.memory.code r, code+size ≤ c.1 ∨ if sorted then c.1 < code else c.1+c.2 ≤ code ∨ c.2 = 0

/-- The table for `--eh-frame-hdr`: the version and encodings, the start of the records, their number, and rows with the
distances from the table to some code and to its record. The rows are sorted by their code. -/
def Indexed (m : Memory) (a : Nat) (records : List Nat) : Prop :=
  m.number a 4 = some 0x3b031b01 ∧ m.number (a+8) 4 = some records.length ∧
  (records.map m.code).Pairwise (fun c d => ∃ x ∈ c, ∃ y ∈ d, x.1 < y.1) ∧
  ∀ r ∈ records.zipIdx, ∃ d ∈ m.number (a+12+8*r.2) 4, ∃ e ∈ m.number (a+16+8*r.2) 4, ∃ c ∈ m.code r.1,
    c.1 = (a+d+if d < 2^31 then 0 else 2^64-2^32) % 2^64 ∧ r.1 = (a+e+if e < 2^31 then 0 else 2^64-2^32) % 2^64

/-! ### All together -/

/-- The section stays even if nothing refers to it and the command collects sections: a note, a part of the startup
code, a constructor, or one with SHF_GNU_RETAIN. Kind 16 is `SHT_PREINIT_ARRAY`. -/
def Section.stays (s : Section) : Bool :=
  s.flags &&& 0x200000 != 0 || s.kind == 7 || s.kind == 16 || [".init",".fini"].any (ascii · == s.name) ||
    ([".init_array",".fini_array",".ctors",".dtors"].map ascii).any fun n => s.name == n || (n ++ [46]).isPrefixOf s.name

/-- Linkers make notes and a table for stack traces of their own for these. -/
def Section.replaced (s : Section) : Bool := [".note.gnu.property",".note.gnu.build-id",".sframe"].any (ascii · == s.name)

/-- The first part of a name, such as `data` for `.data.rel`. Linkers put sections whose names start alike together. -/
def Section.stem (s : Section) : List Nat := (s.name.drop 1).takeWhile (· != 46)

/-- Some input has a section that starts alike and that the program writes. Then all of them can be writable. -/
def Joins (s : Section) : Prop := ∃ o ∈ x, ∃ t ∈ o.sections, t.loaded = true ∧ t.writes = true ∧ t.stem = s.stem

/-- Data that nothing writes once the program runs. -/
def Section.settled (s : Section) : Bool :=
  s.threads || (families ++ [".data.rel.ro",".bss.rel.ro",".gnu.linkonce.d.rel.ro",".ctors",".dtors",".jcr",".dynamic",".got"].map ascii).any fun n =>
    s.name == n || (n ++ [46]).isPrefixOf s.name

/-- `b` is the program that these files make, with its parts at the places in `l`. -/
structure Program (c : Request) : Prop where
  kept : l.kept.Nodup ∧ ∀ q ∈ l.kept, q.1 < x.size ∧ q.2 < x[q.1]!.sections.size ∧ (x.at_ q).loaded = true ∧ dropped x q.1 q.2 = false
  /-- Each section is in one piece, except between the entries of a mergeable one. -/
  whole : ∀ q ∈ l.kept, let s := x.at_ q
    ∀ i < s.size, cut x[q.1]! s (i+1) = false →
      l.place q.1 q.2 (i+1) = l.place q.1 q.2 i+1 ∧ (s.frames = true ∨ l.omits q.1 q.2 (i+1) = l.omits q.1 q.2 i)
  omitted : ∀ q ∈ l.kept, (x.at_ q).merges = false → (x.at_ q).frames = false → ∀ i ≤ (x.at_ q).size, l.omits q.1 q.2 i = false
  aligned : (∀ q ∈ l.kept, let s := x.at_ q
      s.frames = false →
      ∀ i < s.size, l.omits q.1 q.2 i = false → i % max 1 s.align = 0 → i = 0 ∨ cut x[q.1]! s i = true → l.place q.1 q.2 i % max 1 s.align = 0) ∧
    ∀ n ∈ l.commons, l.common n % max 1 (commonSize x n).2 = 0
  /-- Its bytes are those of its file, or zeros, apart from the relocated ones. -/
  copied : ∀ q ∈ l.kept, let s := x.at_ q
    ¬(s.threads ∧ s.zeros) → ∀ i < s.size, l.omits q.1 q.2 i = false → ¬l.relocated x q.1 q.2 i →
      g.memory (l.place q.1 q.2 i) = some (.byte (if s.zeros then 0 else x[q.1]!.byteAt q.2 i))
  cleared : ∀ n ∈ l.commons, ∀ i < (commonSize x n).1, g.memory (l.common n+i) = some (.byte 0)
  /-- Every reference leads to its definition. -/
  linked : ∀ q ∈ l.kept, ∀ r ∈ x[q.1]!.relocs[q.2]!.zipIdx, l.omits q.1 q.2 r.1.offset = true ∨ Linked x g l q.1 q.2 r.2 r.1
  /-- The program can write its writable data and run its code, and it can't write anything else except zeros and what is joined with such data. -/
  allowed : (∀ q ∈ l.kept, let s := x.at_ q
      ¬(s.threads ∧ s.zeros) → ∀ i < s.size, l.omits q.1 q.2 i = false → let f := g.access (l.place q.1 q.2 i)
        f &&& 4 = 4 ∧ (s.writes = true → f &&& 2 = 2) ∧ (f &&& 2 = 2 → s.writes = true ∨ s.zeros = true ∨ Joins x s) ∧ (s.code = true → f &&& 1 = 1) ∧
          (s.writes = true → f &&& 1 = 0)) ∧
    ∀ n ∈ l.commons, ∀ i < (commonSize x n).1, g.access (l.common n+i) % 8 = 6
  /-- After startup the C library protects these pages, so nothing else that is writable is there. -/
  protected_ : ∀ h ∈ g.headers, h.kind = 0x6474e552 →
    let first := h.address/page*page
    let last := (h.address+h.size)/page*page
    let free := fun a n => n = 0 ∨ last ≤ first ∨ a+n ≤ first ∨ last ≤ a
    (∀ q ∈ l.kept, let s := x.at_ q
      s.writes = true → s.settled = false → free (l.start q) s.size) ∧ ∀ n ∈ l.commons, free (l.common n) (commonSize x n).1
  /-- Different things have different addresses. Only equal entries of mergeable sections
  and equal unwind records can share theirs. -/
  apart : (l.data x).Pairwise fun d e => d.1+d.2.1 ≤ e.1 ∨ e.1+e.2.1 ≤ d.1
  /-- Each thread gets a copy of the template, with zeros behind its stored bytes. -/
  threads : ∀ q ∈ l.kept, let s := x.at_ q
    s.threads = true → s.size ≠ 0 → ∃ h ∈ template g.headers, h.address % max 1 h.align = 0 ∧ h.align % max 1 s.align = 0 ∧
      h.address+(if s.zeros then h.stored else 0) ≤ l.start q ∧ l.start q+s.size ≤ h.address+(if s.zeros then h.size else h.stored)
  threadsApart : (l.kept.filter fun q => (x.at_ q).threads && (x.at_ q).size != 0).Pairwise fun p q =>
    l.start p+(x.at_ p).size ≤ l.start q ∨ l.start q+(x.at_ q).size ≤ l.start p
  /-- In data, offsets count from the start of the thread's block. In code they can count from its end. A name stands for that place. -/
  block : ∀ q ∈ l.kept, (l.gap q.1 q.2 = threadSize g.headers ∨ (x.at_ q).code = true ∧ l.gap q.1 q.2 = 0) ∧
    ∀ r ∈ x[q.1]!.relocs[q.2]!, let base := ascii "_TLS_MODULE_BASE_"
      ∀ weak, Refers x q.1 r.symbol (.open_ base weak) 0 → l.names base = some (threadPointer g.headers-l.gap q.1 q.2)
  /-- The pieces of `.init` form one function that runs from its first to its last, and so do those of `.fini`. -/
  routines : ∀ name ∈ [".init",".fini"].map ascii, (∃ q ∈ l.kept, (x.at_ q).name = name) → ∃ stop, Row x g l name true stop
  /-- A resolver only runs if the program asks for the list of them. -/
  chosen : l.choices ≠ [] → ∃ q ∈ l.kept, ∃ r ∈ x[q.1]!.relocs[q.2]!,
    ∃ weak, Refers x q.1 r.symbol (.open_ (ascii "__rela_iplt_start") weak) 0
  /-- Two resolvers never fill one place, and none fills the program's own data except for the pointers there. -/
  filled : l.choices.Pairwise fun c d => c.site+8 ≤ d.site ∨ d.site+8 ≤ c.site
  /-- A second address of an indirect function works like the function. -/
  stubs : ∀ f, ∀ a ∈ l.stub f, l.Jumps x g.memory a (.chosen f)
  /-- What the program needs without a reference to it is there. Other sections can be missing if nothing in the program refers to them. -/
  present : ∀ o < x.size, ∀ s < x[o]!.sections.size, let t := x.at_ (o,s)
    t.loaded = true → t.size ≠ 0 → dropped x o s = false → t.replaced = false → t.frames = false →
      t.stays = true → t.zeros = false → (o,s) ∈ l.kept
  /-- An unwind record that isn't left out can lose or get padding at its end, which is zeros. Its length says so, and the
  record of a function has the distance back to the shared record that its file gives it. -/
  recorded : ∀ q ∈ l.kept, ∀ f ∈ (x.at_ q).records x[q.1]!, l.omits q.1 q.2 f.start = false →
    let p := l.place q.1 q.2 f.start
    ∃ stop, f.start+8 ≤ stop ∧ g.memory.number p 4 = some (stop-f.start-4) ∧
      (∀ i, f.stop ≤ i → i < stop → g.memory (p+(i-f.start)) = some (.byte 0)) ∧
      (∀ i, f.start ≤ i → i < f.stop → l.omits q.1 q.2 i = decide (stop ≤ i) ∧
        (stop ≤ i → byte x[q.1]!.bytes ((x.at_ q).offset+i) = 0)) ∧
      ∀ c ∈ f.shared, l.omits q.1 q.2 c = false ∧ g.memory.holds (p+4) 4 .unsigned ((p+4 : Int)-l.place q.1 q.2 c)
  /-- Startup code of the compiler gives the unwinder the records from a place in `.eh_frame` on. The files before it have none there. -/
  registered : ∀ q ∈ l.kept, ∀ r ∈ x[q.1]!.relocs[q.2]!, ∀ o s i kind, Refers x q.1 r.symbol (.inside o s i) kind →
    (x.at_ (o,s)).frames = true → ∃ records, Stream g.memory (l.place o s i) records ∧ Unwinds x g l false o records
  /-- The unwinder finds the table through its program header, if there is something to find. -/
  indexed : c.index = true → Unwinds x g l true 0 [] ∨ ∃ h ∈ g.headers, h.kind = 0x6474e550 ∧ ∃ records, Indexed g.memory h.address records ∧ Unwinds x g l true 0 records
  /-- The stack holds no code, unless some file asks for that or doesn't say. -/
  stack : (∃ h ∈ g.headers, h.kind = 0x6474e551 ∧ h.flags % 2 = 0) ∨
    ∃ o < x.size, ∀ s < x[o]!.sections.size, (x.at_ (o,s)).name = ascii ".note.GNU-stack" → (x.at_ (o,s)).code = true
  /-- The program starts at its entry symbol. A shared library has none. -/
  entry : c.shared = true ∨ ∃ o i t kind, Wins x o i ∧ x[o]!.symbols[i]!.name = c.entry ∧ Refers x o i t kind ∧ l.Has x g t ∧ g.entry = l.address x t
  /-- Code that finds a descriptor and the call through it are replaced together. -/
  paired : ∀ q ∈ l.kept, ∀ r ∈ x[q.1]!.relocs[q.2]!.zipIdx, ∀ s ∈ x[q.1]!.relocs[q.2]!.zipIdx, r.1.symbol = s.1.symbol →
    r.1.kind = 34 ∨ r.1.kind = 45 → s.1.kind = 35 → (l.changed q.1 q.2 r.2 = none ↔ l.changed q.1 q.2 s.2 = none)

/-- The file is a correct program for these objects and this request. A program that can move is right at every address
where the kernel can put it. -/
def Links (b : ByteArray) (c : Request) : Prop := Loads c.moves b ∧ Single x ∧
  if c.moves then Entries b ∧ ∃ l : Layout, ∀ bias, bias % 2^21 = 0 → bias ≤ 2^46 → Program x (.moved b bias) (l.shift bias) c
  else ∃ l : Layout, Program x (.fixed b l.choices) l c

/-- The file is a correct program for the words of a linker's command without shared libraries, given what each path holds. -/
def Correct (files : Name → Option ByteArray) (words : List String) (b : ByteArray) : Prop :=
  ∃ x c, Command.inputs files words = some (x,c) ∧ (∀ o ∈ x, num o.bytes 16 2 ≠ 3) ∧ Links x b c

end Short
