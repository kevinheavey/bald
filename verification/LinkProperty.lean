import LinkResolve
import RelrObjects

/-! GNU x86-64 ELF properties. Each descriptor carries sorted, unique
32-bit words, each padded to an 8-byte boundary. The merge is over the
selected files before section collection. -/
namespace LinkProperty
open Relr.Elf Relr.Elf.Objects LinkResolve

abbrev Rows := List (Nat × Nat)
def name := ".note.gnu.property".toList.map Char.toNat
def feature1 := 0xc0000002
def needed2 := 0xc0008001
def isaNeeded := 0xc0008002
def used2 := 0xc0010001
def isaUsed := 0xc0010002
def kinds := [feature1,needed2,isaNeeded,used2,isaUsed]

/-- rustc emits a non-allocated property note on the ELF metadata
members of an rlib. Other non-allocated notes carry no load contract. -/
def note (s : Section) (label : List Nat) :=
  s.kind == 7 && (s.flags &&& 2 != 0 || label == name)

/-- Check lengths before reading any descriptor or iterating over it.
This path currently understands the five x86 uint32 properties. -/
def decode (b : ByteArray) (p n : Nat) : Except String Rows := do
  need (p % 8 == 0 && p+n ≤ b.size && 32 ≤ n && n ≤ 16 + 16*kinds.length && n % 16 == 0 &&
    number b p 4 == 4 && number b (p+4) 4 == n-16 &&
    number b (p+8) 4 == 5 && number b (p+12) 4 == 0x00554e47) "malformed GNU property note"
  let mut rows := []
  let mut prev := 0
  for i in [1:n/16] do
    let off := p + i*16
    let code := number b off 4
    need (kinds.contains code && prev < code && number b (off+4) 4 == 4 &&
      number b (off+12) 4 == 0) "invalid GNU property entry"
    rows := (code,number b (off+8) 4) :: rows
    prev := code
  return rows.reverse

def read (b : ByteArray) (f : FileInfo) (strings : Section) : Except String Rows := do
  let notes ← f.sections.toList.filterM fun s => do
    if s.kind != 7 then return false
    let label ← nameAt b strings (number b (number b 40 8 + 64*s.index) 4)
    return note s label
  if notes.isEmpty then return []
  let [s] := notes | throw "multiple GNU property notes"
  let off := number b 40 8 + 64*s.index
  let label ← nameAt b strings (number b off 4)
  need (label == name && number b 18 2 == 62 && (s.flags == 0 || s.flags == 2) && s.link == 0 &&
    s.info == 0 && s.stride == 0 && number b (off+48) 8 == 8)
    "expected x86-64 GNU property note"
  need (!f.symbols.any (fun sym => sym.sect == s.index && (sym.binding != 0 || sym.kind != 3)) &&
    !f.sections.any (fun t => (t.kind == 4 || t.kind == 9) && t.info == s.index))
    "addressable GNU property note"
  decode b s.start s.size

def files (i : Input) := (select i).filter fun o => o.fileSlot.isSome

def word (k : Nat) (o : Object) := (o.properties.lookup k).getD 0

/-- FEATURE_1_AND is intersected. NEEDED is a union. USED also
requires the descriptor to occur in every selected object. -/
def value (k : Nat) (os : List Object) :=
  if k == feature1 then
    match os with
    | [] => 0
    | o :: rest => rest.foldl (fun acc x => acc &&& word k x) (word k o)
  else if (k == used2 || k == isaUsed) && !os.all (fun x => (x.properties.lookup k).isSome) then 0
  else os.foldl (fun acc x => acc ||| word k x) 0

def merged (i : Input) : Rows :=
  let os := files i
  kinds.filterMap fun k =>
    let bits := value k os
    if bits == 0 then none else some (k,bits)

def fields (xs : Rows) : List Nat :=
  xs.flatMap fun (k,v) => Relr.octets 4 k ++ Relr.octets 4 4 ++ Relr.octets 4 v ++ [0,0,0,0]

def encode (rows : Rows) : List Nat :=
  if rows.isEmpty then [] else
    let body := fields rows
    Relr.octets 4 4 ++ Relr.octets 4 body.length ++ Relr.octets 4 5 ++ [71,78,85,0] ++ body

end LinkProperty
