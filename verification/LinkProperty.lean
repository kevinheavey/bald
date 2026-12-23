import LinkResolve
import RelrObjects

/-! GNU ELF64 property notes on x86-64 and AArch64. The descriptor list uses
strictly increasing property types and eight-byte alignment. Merge
only selected files, before section collection. -/
namespace LinkProperty
open Relr.Elf Relr.Elf.Objects LinkResolve

abbrev Rows := List (Nat × Nat)
def name := ".note.gnu.property".toList.map Char.toNat
def stackSize := 1
def noCopy := 2
def abiNeeded := 0xb0008000
def compatUsed := 0xc0000000
def compatNeeded := 0xc0000001
def feature1 := 0xc0000002
def compat2Needed := 0xc0008000
def needed2 := 0xc0008001
def isaNeeded := 0xc0008002
def compat2Used := 0xc0010000
def used2 := 0xc0010001
def isaUsed := 0xc0010002

/-- Machines number their own types independently from 0xc0000000. On
AArch64 the first one is the word of BTI, PAC and GCS, which must hold for
every file. Rows keep the machine above the 32 bits in the note, so that it
cannot be taken for the x86-64 type of the same number. -/
def armFeature1 := 183 * 2^32 + 0xc0000000

def x86Kinds := [stackSize,noCopy,abiNeeded,compatUsed,compatNeeded,feature1,
  compat2Needed,needed2,isaNeeded,compat2Used,used2,isaUsed]
def armKinds := [stackSize,noCopy,abiNeeded,armFeature1]
def kinds := x86Kinds ++ [armFeature1]

def kindsFor (machine : Nat) := if machine == 183 then armKinds else x86Kinds

def width (k : Nat) := if k == stackSize then 8 else if k == noCopy then 0 else 4

def usedKinds := [compatUsed,compat2Used,used2,isaUsed]
/-- A feature of the output is one that all files have. -/
def featureKinds := [feature1,armFeature1]
def neededKinds := [abiNeeded,compatNeeded,compat2Needed,needed2,isaNeeded]

/-- rustc emits a non-allocated property note on the ELF metadata
members of an rlib. Other non-allocated notes carry no load contract. -/
def note (s : Section) (label : List Nat) :=
  s.kind == 7 && label == name

/-- Walk the known types once in ABI order. A duplicate, an
unknown property or an out-of-order record leaves unconsumed bytes.
NO_COPY has only a header. Only four-byte words need padding. -/
def decode (b : ByteArray) (p n : Nat) (machine : Nat := 62) : Except String Rows := do
  need (p % 8 == 0 && p+n ≤ b.size && 24 ≤ n && n ≤ 16 + 16*kinds.length && n % 8 == 0 &&
    number b p 4 == 4 && number b (p+4) 4 == n-16 &&
    number b (p+8) 4 == 5 && number b (p+12) 4 == 0x00554e47) "malformed GNU property note"
  let mut rows := []
  let mut off := p+16
  for code in kindsFor machine do
    if off == p+n then break
    if number b off 4 != code % 2^32 then continue
    let w := width code
    let next := off + (if w == 0 then 8 else 16)
    need (next ≤ p+n && number b (off+4) 4 == w &&
      (w != 4 || number b (off+12) 4 == 0)) "invalid GNU property entry"
    rows := (code,number b (off+8) w) :: rows
    off := next
  need (off == p+n) "invalid GNU property entry"
  return rows.reverse

/-- An assembler can append several notes to one section. Their sizes
partition its bytes exactly, with every note checked on its own. -/
def decodeAll (b : ByteArray) (p n : Nat) (machine : Nat := 62) : Except String (List Rows) :=
  go (n/24+1) p n
where
  go : Nat → Nat → Nat → Except String (List Rows)
    | 0, _, _ => .error "malformed GNU property note"
    | fuel+1, p, n => do
      need (24 ≤ n && p+n ≤ b.size) "malformed GNU property note"
      let size := 16 + number b (p+4) 4
      need (size ≤ n) "malformed GNU property note"
      let rows ← decode b p size machine
      if size == n then return [rows]
      return rows :: (← go fuel (p+size) (n-size))

/-- One file supplies one value for each property. A later stack size
replaces an earlier one. Words are united, FEATURE_1_AND included: its
intersection only applies between files. -/
def entry (k : Nat) (xs : List Rows) : Option Nat :=
  xs.foldl step none
where
  step (acc : Option Nat) (rows : Rows) : Option Nat :=
    match rows.lookup k with
    | none => acc
    | some v => some (if k == stackSize then v else acc.getD 0 ||| v)

def join : List Rows → Rows
  | [rows] => rows
  | xs => kinds.filterMap fun k => (entry k xs).map (k,·)

def read (b : ByteArray) (f : FileInfo) (strings : Section) : Except String Rows := do
  let notes ← f.sections.toList.filterM fun s => do
    if s.kind != 7 then return false
    let label ← nameAt b strings (number b (number b 40 8 + 64*s.index) 4)
    return note s label
  if notes.isEmpty then return []
  let [s] := notes | throw "multiple GNU property notes"
  let off := number b 40 8 + 64*s.index
  let label ← nameAt b strings (number b off 4)
  let machine := number b 18 2
  need (label == name && (machine == 62 || machine == 183) && (s.flags == 0 || s.flags == 2) && s.link == 0 &&
    s.info == 0 && s.stride == 0 && number b (off+48) 8 == 8)
    "unsupported GNU property note"
  -- Assemblers for AArch64 mark the start of data with a local $d.
  let marker := fun (sym : Symbol) => machine == 183 && sym.kind == 0 && sym.name.head? == some 36
  need (!f.symbols.any (fun sym => sym.sect == s.index &&
      (sym.binding != 0 || (sym.kind != 3 && !marker sym))) &&
    !f.sections.any (fun t => t.relocations && t.info == s.index))
    "addressable GNU property note"
  return join (← decodeAll b s.start s.size machine)

def files (i : Input) := (select i).filter fun o => o.fileSlot.isSome

def word (k : Nat) (o : Object) := (o.properties.lookup k).getD 0

/-- Select the largest stack request. Features are intersected.
NEEDED is a union. USED is a union only when every file specifies it. -/
def value (k : Nat) (os : List Object) :=
  if k == stackSize then os.foldl (fun n x => max n (word k x)) 0
  else if featureKinds.contains k then
    match os with
    | [] => 0
    | o :: rest => rest.foldl (fun acc x => acc &&& word k x) (word k o)
  else if usedKinds.contains k && !os.all (fun x => (x.properties.lookup k).isSome) then 0
  else os.foldl (fun acc x => acc ||| word k x) 0

/-- An explicit zero stack size still requests a descriptor. The
payload-free NO_COPY_ON_PROTECTED property records presence alone. -/
def retain (k : Nat) (os : List Object) (v : Nat) :=
  if k == stackSize || k == noCopy then os.any fun o => (o.properties.lookup k).isSome
  else v != 0

def merged (i : Input) : Rows :=
  let os := files i
  kinds.filterMap fun k =>
    let v := value k os
    if retain k os v then some (k,v) else none

def fields (xs : Rows) : List Nat :=
  xs.flatMap fun (k,v) =>
    let w := width k
    Relr.octets 4 k ++ Relr.octets 4 w ++ Relr.octets w v ++
      (if w == 4 then [0,0,0,0] else [])

def encode (rows : Rows) : List Nat :=
  if rows.isEmpty then [] else
    let body := fields rows
    Relr.octets 4 4 ++ Relr.octets 4 body.length ++ Relr.octets 4 5 ++ [71,78,85,0] ++ body

end LinkProperty
