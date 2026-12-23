import RelrObjects

/-! The two choices that ELF leaves to a machine: the size of an address and
the order of the bytes in a number. Everything that reads or writes a file
for more than one machine takes them from here. A default format is the one
of x86-64, for which `number_little` gives the plain reader back. -/
namespace Relr.Elf

structure Format where
  /-- Bytes in an address. -/
  word : Nat := 8
  /-- The most significant byte comes first. -/
  big : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Read `n` bytes with the most significant one first. -/
def bigNumber (b : ByteArray) (p : Nat) : Nat → Nat → Nat
  | 0, v => v
  | n+1, v => bigNumber b (p+1) n (256*v+bytes b p)

/-- The last `n` digits of a number, with the least significant one first. -/
def digits : Nat → Nat → List UInt8
  | 0, _ => []
  | n+1, v => v.toUInt8 :: digits n (v/256)

theorem digits_length (n v : Nat) : (digits n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [digits,ih]

namespace Format
variable (f : Format)

/-- The format that a file claims in its identification. -/
def of (b : ByteArray) : Format := ⟨if bytes b 4 == 1 then 4 else 8,bytes b 5 == 2⟩

def number (b : ByteArray) (p n : Nat) : Nat := if f.big then bigNumber b p n 0 else Elf.number b p n

theorem number_little (b : ByteArray) (p n : Nat) (little : f.big = false) : f.number b p n = Elf.number b p n := by
  simp [number,little]

def address (b : ByteArray) (p : Nat) : Nat := f.number b p f.word

/-- The bytes of a number that has `n` of them. -/
def encode (n v : Nat) : ByteArray := ⟨(if f.big then (digits n v).reverse else digits n v).toArray⟩

theorem encode_size (n v : Nat) : (f.encode n v).data.size = n := by
  unfold encode
  split <;> simp [digits_length]

/-- One more than the largest address. -/
def space : Nat := 2^(8*f.word)

/-- An unsigned number read as a signed one of the size of an address. -/
def signed (v : Nat) : Int := if v < 2^(8*f.word-1) then v else (v : Int)-2^(8*f.word)

/-! Compiled code parses a literal of 2^32 or more from its text at each use.
A constant of its own is made only once. -/
@[noinline] def sign64 : Nat := 9223372036854775807
@[noinline] def space64 : Int := 18446744073709551616
@[noinline] def space32 : Int := 4294967296
@[noinline] def count32 : Nat := 4294967296

/-- The usual sizes without their powers of two, which take most of the time. -/
def signedDirect (f : Format) (v : Nat) : Int :=
  if f.word = 8 then if v ≤ sign64 then v else (v : Int)-space64
  else if f.word = 4 then if v ≤ 2147483647 then v else (v : Int)-space32
  else if v < 2^(8*f.word-1) then v else (v : Int)-2^(8*f.word)

@[csimp] theorem signed_direct : signed = signedDirect := by
  funext f v
  change (if v < 2^(8*f.word-1) then (v : Int) else (v : Int)-2^(8*f.word)) =
    if f.word = 8 then if v ≤ 9223372036854775807 then (v : Int) else (v : Int)-18446744073709551616
    else if f.word = 4 then if v ≤ 2147483647 then (v : Int) else (v : Int)-4294967296
    else if v < 2^(8*f.word-1) then (v : Int) else (v : Int)-2^(8*f.word)
  by_cases wide : f.word = 8
  · simp only [wide,ite_true]
    split <;> split <;> omega
  · by_cases narrow : f.word = 4
    · simp only [narrow,Nat.reduceEqDiff,ite_false,ite_true]
      split <;> split <;> omega
    · simp only [wide,narrow,ite_false]

/-! ## The sizes and places of ELF records -/

/-- The first seven bytes of the identification. -/
def ident : List UInt8 := [0x7f,0x45,0x4c,0x46,if f.word == 4 then 1 else 2,if f.big then 2 else 1,1]

/-- The file header. -/
def header : Nat := 40+3*f.word
def program : Nat := if f.word == 4 then 32 else 56
def section_ : Nat := if f.word == 4 then 40 else 64
def symbol : Nat := if f.word == 4 then 16 else 24
/-- A relocation, which can have an addend of its own. -/
def relocation (addend : Bool) : Nat := if addend then 3*f.word else 2*f.word

/-- The positions of e_shoff and e_flags. -/
def tableField : Nat := 24+2*f.word
def flagsField : Nat := 24+3*f.word

/-- The two halves of r_info: the symbol and the type. -/
def info (v : Nat) : Nat × Nat := if f.word == 4 then (v/256,v%256) else (v/2^32,v%2^32)
def infoDirect (f : Format) (v : Nat) : Nat × Nat :=
  if f.word == 4 then (v/256,v%256) else (v/count32,v%count32)
@[csimp] theorem info_direct : info = infoDirect := rfl
def joinInfo (symbol code : Nat) : Nat := symbol*(if f.word == 4 then 256 else 2^32)+code

/-- Compression headers have a gap only if addresses have eight bytes. -/
def compression : Nat := if f.word == 4 then 12 else 24

/-! ## Reading -/

def flags (b : ByteArray) : Nat := f.number b f.flagsField 4
def programs (b : ByteArray) : Nat × Nat := (f.address b (24+f.word),f.number b (f.header-8) 2)
def sections (b : ByteArray) : Nat := f.address b f.tableField

/-- The number of section headers. A count that does not fit its field is in
the first of them, and a file without a table has none. -/
def sectionCount (b : ByteArray) : Nat :=
  let n := f.number b (f.header-4) 2
  if n == 0 && f.sections b != 0 then f.address b (f.sections b+8+3*f.word) else n

def sectionNames (b : ByteArray) : Nat :=
  let n := f.number b (f.header-2) 2
  if n == 0xffff then f.number b (f.sections b+8+4*f.word) 4 else n

def readSection (b : ByteArray) (i p : Nat) : Objects.Section :=
  let w := f.word
  let k := p+8+4*w
  ⟨i,f.number b (p+4) 4,f.address b (p+8),f.address b (p+8+2*w),f.address b (p+8+3*w),
   f.number b k 4,f.number b (k+4) 4,f.address b (k+8+w)⟩

/-- The alignment of the section whose header is at `p`. -/
def sectionAlign (b : ByteArray) (p : Nat) : Nat := f.address b (p+16+4*f.word)

/-- A row of a symbol table without its name: the position of the name,
st_info, st_other, st_shndx, the value and the size. -/
def readSymbol (b : ByteArray) (p : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  let u := f.number b
  if f.word == 4 then (u p 4,u (p+12) 1,u (p+13) 1,u (p+14) 2,u (p+4) 4,u (p+8) 4)
  else (u p 4,u (p+4) 1,u (p+5) 1,u (p+6) 2,u (p+8) 8,u (p+16) 8)

def writeSymbol (name info other sect value size : Nat) : List ByteArray :=
  let e := f.encode
  if f.word == 4 then [e 4 name,e 4 value,e 4 size,e 1 info,e 1 other,e 2 sect]
  else [e 4 name,e 1 info,e 1 other,e 2 sect,e 8 value,e 8 size]

/-- A program header: kind, flags, offset, address, load address, size in the
file and in memory, and alignment. -/
structure Program where
  kind : Nat
  flags : Nat
  offset : Nat
  addr : Nat
  load : Nat
  filesz : Nat
  memsz : Nat
  align : Nat

def readProgram (b : ByteArray) (p : Nat) : Program :=
  let w := f.word
  let u := f.number b
  let q := if w == 4 then p+4 else p+8
  ⟨u p 4,if w == 4 then u (p+24) 4 else u (p+4) 4,u q w,u (q+w) w,u (q+2*w) w,u (q+3*w) w,u (q+4*w) w,
    if w == 4 then u (p+28) 4 else u (p+48) 8⟩

def writeProgram (h : Program) : List ByteArray :=
  let e := f.encode
  let w := f.word
  let sizes := [e w h.offset,e w h.addr,e w h.load,e w h.filesz,e w h.memsz]
  if w == 4 then e 4 h.kind :: sizes ++ [e 4 h.flags,e 4 h.align]
  else [e 4 h.kind,e 4 h.flags] ++ sizes ++ [e 8 h.align]

private def check (test : Bool) (reason : String) : Except String Unit := if test then .ok () else .error reason

/-- The sections and the symbol table of a file of this type. A relocatable
object can do without symbols. -/
def readInfo (kind machine : Nat) (b : ByteArray) (tableKind := 2) : Except String Objects.FileInfo := do
  let u := f.number b
  let (eh,sh,sy) := (f.header,f.section_,f.symbol)
  check (b.size ≥ eh && (List.range 7).all (fun i => bytes b i == ((f.ident[i]?).getD 0).toNat) && u 16 2 == kind && u 18 2 == machine &&
    u 20 4 == 1 && u (eh-12) 2 == eh && u (eh-6) 2 == sh) "unexpected ELF format or machine"
  let start := f.sections b
  let n := f.sectionCount b
  let names := f.sectionNames b
  let object := kind == 1
  check (0 < n && n < 0x100000000 && start ≥ eh && start+sh*n ≤ b.size) "section headers"
  if object then
    check (names < n && (if n ≥ 0xff00 then u (eh-4) 2 == 0 else u (eh-4) 2 == n && f.address b (start+8+3*f.word) == 0) &&
      (if names ≥ 0xff00 then u (eh-2) 2 == 0xffff else u (eh-2) 2 == names && u (start+8+4*f.word) 4 == 0)) "section headers"
  let sections := (Array.range n).map fun i => f.readSection b i (start+i*sh)
  if object then
    check (sections.all fun s =>
      if s.index == 0 then s.kind == 0 else s.kind != 0 && (s.kind == 8 || s.start+s.size ≤ b.size)) "invalid input section extent"
    if sections.all Objects.symbolIndependent then
      check (f.sectionAlign b start == 0 && u (start+12+4*f.word) 4 == 0) "invalid null section of symbol-free object"
      return ⟨sections,0,#[]⟩
  let #[st] := sections.filter (·.kind == tableKind) | throw "expected one symbol table"
  let some strings := sections[st.link]? | throw "string table index"
  check (st.stride == sy && st.size % sy == 0 && st.start+st.size ≤ b.size && strings.kind == 3 &&
    strings.start+strings.size ≤ b.size) "bad symbol or string table"
  let extras := if object then sections.filter (·.kind == 18) else #[]
  check (extras.size ≤ 1) "multiple extended symbol index tables"
  for t in extras do
    check (t.link == st.index && t.stride == 4 && t.size == st.size/sy*4 && t.start+t.size ≤ b.size)
      "invalid extended symbol index table"
  let symbols ← (Array.range (st.size/sy)).mapM fun i => do
    let (name,info,other,raw,value,size) := f.readSymbol b (st.start+sy*i)
    let large := (extras[0]?).elim 0 fun t => u (t.start+4*i) 4
    let sect ← if !object then pure raw
      else if raw == 0xffff then do
        check (large ≥ 0xff00 && large < n) "invalid SHN_XINDEX section"
        pure large
      else do
        check (large == 0) "unexpected extended symbol index"
        if raw < 0xff00 then
          check (raw < n) "direct symbol section out of range"
          pure raw
        else
          -- Processors have their own numbers for small and large common storage.
          check (raw == 0xfff1 || raw == 0xfff2 || raw == 0xff02 && machine == 62) "unsupported reserved symbol index"
          pure (0x100000000+raw)
    return (⟨← Objects.nameAt b strings name,sect,info,other,value,size⟩ : Objects.Symbol)
  return ⟨sections,st.index,symbols⟩

/-- A file that can be read has the kind and the machine that the reader asked for. -/
theorem readInfo_kind {f : Format} {kind machine tables : Nat} {b : ByteArray} {i : Objects.FileInfo}
    (ok : f.readInfo kind machine b tables = .ok i) : f.number b 16 2 = kind ∧ f.number b 18 2 = machine := by
  unfold readInfo at ok
  dsimp only at ok
  generalize hc : (b.size ≥ f.header && _ && _ && _ && _ && _ && _ : Bool) = c at ok
  cases c with
  | false => cases ok
  | true =>
    simp only [Bool.and_eq_true,beq_iff_eq] at hc
    exact ⟨hc.1.1.1.1.2,hc.1.1.1.2⟩

end Format
end Relr.Elf
