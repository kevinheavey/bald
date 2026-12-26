import ShortProgram

/-! What a dynamic loader does with the files of a process. This follows the ELF specification with its supplement for x86-64, the
document about symbol versions, and glibc where these leave something open. The first part reads what a file tells the loader,
the second finds the definition of a name, and the third fills in the words of a file.

A process is any list of files at any addresses, in the order in which the loader searches them. So the model needs no rule for how
libraries are found. -/
namespace Short

/-! ## What a file tells the loader -/

/-- Where the byte at an address is in the file. Without one there, this is behind the end of the file, where `num` reads zeros. -/
def stored (b : ByteArray) (a : Nat) : Nat :=
  ((loads b).find? fun h => h.address ≤ a && a < h.address+h.stored).elim b.size fun h => h.offset+a-h.address

/-- The number in `n` bytes at an address. -/
def numberAt (b : ByteArray) (a n : Nat) : Nat := num b (stored b a) n

/-- Text `i` of the table of names: DT_STRTAB. -/
def string (b : ByteArray) (i : Nat) : Name := text b (stored b ((tag b 5).getD 0)+i)

/-- The addresses of `count` records, each with the distance to the next one in its 4 bytes at `next`. The last one has zero there. -/
def chained (b : ByteArray) (next : Nat) : (count a : Nat) → List Nat
  | 0, _ => []
  | count+1, a => a :: if numberAt b (a+next) 4 = 0 then [] else chained b next count (a+numberAt b (a+next) 4)

/-- The loader compares versions by a hash of their names first. -/
abbrev Version := Nat × Name

/-- A version with its number in the file. -/
structure Tagged where
  number : Nat
  version : Version
  /-- The library that has to have it, or none if the file defines it. -/
  library : Option Name
  /-- 1 for the name of the file itself, 2 if the loader can do without it. -/
  flags : Nat
  deriving Repr

/-- The records of a table of versions. The next tag has their number. -/
def versionTable (b : ByteArray) (t next : Nat) : List Nat := (tag b t).elim [] fun a => chained b next ((tag b (t+1)).getD 0) a

/-- The versions that one record of DT_VERNEED needs from its library. -/
def neededBy (b : ByteArray) (a : Nat) : List Nat := chained b 12 (numberAt b (a+2) 2) (a+numberAt b (a+8) 4)

/-- The versions that the file needs (DT_VERNEED) and those that it defines (DT_VERDEF). -/
def versions (b : ByteArray) : List Tagged :=
  let word := numberAt b
  ((versionTable b 0x6ffffffe 12).flatMap fun a => (neededBy b a).map fun q =>
    ⟨word (q+6) 2 % 2^15,(word q 4,string b (word (q+8) 4)),some (string b (word (a+4) 4)),word (q+4) 2⟩) ++
  (versionTable b 0x6ffffffc 16).map fun a => ⟨word (a+4) 2 % 2^15,(word (a+8) 4,string b (word (a+word (a+12) 4) 4)),none,word (a+2) 2⟩

/-- A row of the dynamic symbol table: DT_SYMTAB with DT_VERSYM. -/
structure NameRow where
  name : Name
  bind : Nat
  kind : Nat
  visibility : Nat
  /-- Zero if the file doesn't define the name, and 0xfff1 (SHN_ABS) for a plain number. -/
  place : Nat
  value : Nat
  size : Nat
  /-- The number of its version. 0 and 1 stand for none. -/
  number : Nat
  /-- Only a reference that names the version finds it, as for `f@V`. The others find `f@@V`. -/
  hidden : Bool
  version : Option Version
  deriving Repr, Inhabited, DecidableEq

def nameRow (b : ByteArray) (i : Nat) : NameRow :=
  let p := stored b ((tag b 6).getD 0+24*i)
  let v := (tag b 0x6ffffff0).elim 1 fun t => numberAt b (t+2*i) 2
  let n := v % 2^15
  ⟨string b (num b p 4),byte b (p+4) / 16,byte b (p+4) % 16,byte b (p+5) % 4,num b (p+6) 2,num b (p+8) 8,num b (p+16) 8,n,2^15 ≤ v,
    if n < 2 then none else ((versions b).find? (·.number == n)).map (·.version)⟩

/-! ### Hash tables -/

def sysvHash (n : Name) : Nat := n.foldl (fun h c => let h := (16*h+c) % 2^32; (h ^^^ h/2^28*16) % 2^28) 0
def gnuHash (n : Name) : Nat := n.foldl (fun h c => (33*h+c) % 2^32) 5381

/-- The rows for a name in the table at `t` of the kind DT_HASH: the number of buckets, that of symbols, the first row of each bucket,
and for each row the next one. -/
def sysvRows (b : ByteArray) (t : Nat) (n : Name) : List Nat :=
  let word := fun i => numberAt b (t+4*i) 4
  let rec walk : (fuel i : Nat) → List Nat
    | 0, _ => []
    | fuel+1, i => if i = 0 then [] else i :: walk fuel (word (2+word 0+i))
  (walk (word 1) (word (2+sysvHash n % word 0))).filter fun i => (nameRow b i).name == n

/-- The rows for a name in the table at `t` of the kind DT_GNU_HASH: the number of buckets, the first row in the table, the size of a filter in
words of 8 bytes, a shift, the filter, the first row of each bucket, and the hash of each row. The lowest bit of a hash ends a bucket. The filter
has two bits for each name in the table. -/
def gnuRows (b : ByteArray) (t : Nat) (n : Name) : List Nat :=
  let word := fun a => numberAt b a 4
  let h := gnuHash n
  let filter := numberAt b (t+16+8*(h/64 &&& (word (t+8)-1))) 8
  let buckets := t+16+8*word (t+8)
  let rec walk : (fuel i : Nat) → List Nat
    | 0, _ => []
    | fuel+1, i =>
      let c := word (buckets+4*word t+4*(i-word (t+4)))
      (if c/2 = h/2 ∧ (nameRow b i).name = n then [i] else []) ++ if c % 2 = 1 then [] else walk fuel (i+1)
  let first := word (buckets+4*(h % word t))
  if filter.testBit (h % 64) && filter.testBit ((h >>> word (t+12)) % 64) && first != 0 then walk b.size first else []

/-- The hash tables of the file, as functions from names to rows. glibc and musl use the first one. -/
def tables (b : ByteArray) : List (Name → List Nat) :=
  ((tag b 0x6ffffef5).map (gnuRows b)).toList ++ ((tag b 4).map (sysvRows b)).toList

/-! ## Finding a definition -/

/-- What a reference needs. A program can give a function of a library an address of its own. All that take the address get that one, and
only calls find the function itself. A copy needs the variable of the library, not the place for the copy. -/
inductive Need where
  | address | call | copy
  deriving DecidableEq, Repr

/-- The definition that a file has for a name. A reference with a version gets that one, or a definition without any. One without a version
gets the oldest version, or else the default one. -/
def offering (b : ByteArray) (n : Name) (version : Option Version) (need : Need) : Option NameRow :=
  let rows := (((tables b).head?.elim [] (· n)).map (nameRow b)).filter fun r =>
    [1,2,10].contains r.bind && [0,1,2,5,6,10].contains r.kind && (r.value != 0 || r.place == 0xfff1 || r.kind == 6) &&
      -- A row without a place only stands for a function of another file.
      (r.place != 0 || need == .address && r.kind != 6)
  match version with
  | some v => rows.find? fun r => r.version == some v || r.version.isNone && !r.hidden
  | none => (rows.find? (·.number < 3)).or (match rows.filter (!·.hidden) with
    | [r] => some r
    | _ => none)

/-- A file in a process. -/
structure Module where
  file : ByteArray
  /-- How far its addresses are from those in the file. -/
  bias : Nat
  /-- The number by which `__tls_get_addr` knows it. -/
  number : Nat
  /-- How far its block of thread-local variables starts below the thread pointer. -/
  below : Nat
  deriving Inhabited

/-- The files in the order in which the loader searches them for a name. -/
abbrev Process := List Module

/-- A definition, with its file. -/
abbrev Definition := Module × NameRow

def Definition.address (f : Definition) : Nat := if f.2.place = 0xfff1 then f.2.value else (f.1.bias+f.2.value) % 2^64

/-- What the loader puts into a word that is for this definition. It calls the resolver of an indirect function. -/
def Definition.word (f : Definition) : Word := if f.2.kind = 10 ∧ f.2.place ≠ 0 then .chosen f.address else .number f.address

/-- The library looks for its names in itself first: DT_SYMBOLIC, or DF_SYMBOLIC in DT_FLAGS. -/
def itselfFirst (b : ByteArray) : Bool := (tag b 16).isSome || (tag b 30).getD 0 &&& 2 != 0

/-- What file `k` of the process gets for a name: the first definition. -/
def Process.find (p : Process) (k : Nat) (need : Need) (n : Name) (version : Option Version) : Option Definition :=
  let others := if need = .copy then p.eraseIdx k else p
  (if itselfFirst p[k]!.file then p[k]! :: others else others).findSome? fun m => (offering m.file n version need).map (m,·)

/-! ## Filling in the words

The rest is about one file `m` of a process. `find` gives the definitions that it gets, and `numbered` the file with a number. -/

variable (m : Module) (find : Need → Name → Option Version → Option Definition) (numbered : Nat → Option Module)

/-- The definition for an entry. An entry without a symbol means the file itself, and so does one that no other file can define. glibc makes one
exception, which the ABI leaves open: a protected function gets the address that the program gives it, if there is one. -/
def Module.target (e : Fixup) : Option Definition :=
  let r := nameRow m.file e.symbol
  if r.bind = 0 ∨ r.visibility ≠ 0 then some (m,r)
  else find (if [1,6,32,33].contains e.kind then .address else if e.kind = 5 then .copy else .call) r.name r.version

/-- What an entry puts into its word. In the comments, S is the address of the definition, A the addend and B the bias. An optional name
that no file defines has the address zero. -/
def Module.filled (e : Fixup) : Option Word :=
  let found := m.target find e
  let lost := if (nameRow m.file e.symbol).bind = 2 then some (Word.number (if e.kind = 1 then e.addend else 0)) else none
  match e.kind with
  | 1 => found.elim lost fun f => match f.word with                            -- R_X86_64_64: S + A
      | .number a => some (.number ((a+e.addend) % 2^64))
      | .chosen a => if e.addend = 0 then some (.chosen a) else none
  | 6 | 7 => found.elim lost fun f => some f.word                              -- GLOB_DAT, JUMP_SLOT: S
  | 8 => some (.number ((m.bias+e.addend) % 2^64))                             -- RELATIVE: B + A
  | 16 => found.elim lost fun f => some (.number f.1.number)                   -- DTPMOD64: the number of the file with S
  | 17 => found.elim lost fun f => some (.number ((f.2.value+e.addend) % 2^64)) -- DTPOFF64: the offset of S in its block, plus A
  | 18 => found.elim lost fun f =>                                             -- TPOFF64: the offset from the thread pointer, plus A
      some (.number ((((f.2.value+e.addend : Nat) : Int)-f.1.below) % 2^64).toNat)
  | 32 => found.elim lost fun f => some (.number ((f.2.size+e.addend) % 2^32)) -- SIZE32
  | 33 => found.elim lost fun f => some (.number ((f.2.size+e.addend) % 2^64)) -- SIZE64: the size of S, plus A
  | 37 => some (.chosen ((m.bias+e.addend) % 2^64))                            -- IRELATIVE: what the resolver at B + A returns
  | _ => none

/-- How many bytes an entry fills in: those of the variable for R_X86_64_COPY (5), and two words for R_X86_64_TLSDESC (36). -/
def Fixup.width (b : ByteArray) (e : Fixup) : Nat := if e.kind = 5 then (nameRow b e.symbol).size else if e.kind = 36 then 16 else if e.kind = 32 then 4 else 8

def Word.cell : Word → Nat → Cell
  | .number v, i => .byte (v / 256^i % 256)
  | .chosen f, i => .chosen f i

/-- The loader binds all functions at the start: DT_BIND_NOW, DF_BIND_NOW or DF_1_NOW. -/
def eager (b : ByteArray) : Bool := (tag b 24).isSome || (tag b 30).getD 0 &&& 8 != 0 || (tag b 0x6ffffffb).getD 0 &&& 1 != 0

/-- The memory of the file when its constructors run. A function that is bound at its first call counts as bound already. Copied variables,
descriptors, and the two words that the loader keeps in the GOT for late calls have no value here, so nothing else can be there. -/
def Module.memory : Memory := fun a =>
  let q := a-m.bias
  if a < m.bias then none else
  match (entries m.file).find? fun e => e.site ≤ q && q < e.site+e.width m.file with
  | some e => (m.filled find e).map (·.cell (q-e.site))
  | none =>
    if !eager m.file && (tag m.file 23).isSome && (tag m.file 3).any (fun t => t+8 ≤ q && q < t+24) then none
    else (mapped m.file q).map .byte

/-- The place of a thread-local variable, given its file and offset, as if the template of `m` were the block of the thread. -/
def Module.threadPlace (d : Module) (offset : Nat) : Nat :=
  ((((template (headers m.file)).elim 0 (m.bias+·.address)+m.below+offset : Nat) : Int)-d.below) % 2^64 |>.toNat

/-- The file as it runs in the process. -/
def Module.image : Image where
  file := m.file
  memory := m.memory find
  access a := if m.bias ≤ a then access m.file (a-m.bias) else 0
  headers := (headers m.file).map fun h => {h with address := m.bias+h.address}
  entry := m.bias+num m.file 24 8
  behind := (m.below : Int)-threadSize (headers m.file)
  lookup file offset := (numbered file).map (m.threadPlace · offset)
  described q := ((entries m.file).find? fun e => e.kind = 36 ∧ m.bias+e.site = q).bind fun e =>
    (m.target find e).map fun f => m.threadPlace f.1 (f.2.value+e.addend)

end Short
