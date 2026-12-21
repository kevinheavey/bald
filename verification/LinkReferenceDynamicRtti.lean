import LinkReferenceDynamic
import LinkReferenceInput

/-! Read Itanium class RTTI emitted by GCC and Clang. Accept complete classes
and public, non-virtual bases. A multiple-inheritance descriptor carries
one offset and one pointer per direct base in declaration order. -/
namespace LinkReference.Dynamic

def Cxx.stdlib := ascii "libstdc++.so.6"
def Cxx.abi := ascii "CXXABI_1.3"

namespace Rtti
open LinkObjects Relr.Elf Relr.Elf.Objects

def table (count : Nat) := ascii (match count with
  | 0 => "_ZTVN10__cxxabiv117__class_type_infoE"
  | 1 => "_ZTVN10__cxxabiv120__si_class_type_infoE"
  | _ => "_ZTVN10__cxxabiv121__vmi_class_type_infoE")

def imports : List Import := [0,1,2].map fun d => ⟨table d,1,Cxx.stdlib,some Cxx.abi⟩

def spelling (name : Name) := ascii "_ZTS" ++ name.drop 4

def digit (c : Nat) : Bool := 48 ≤ c && c ≤ 57

/-- Read a decimal byte count followed by an identifier. Reject
overlong counts before accumulating arbitrarily large naturals. -/
def component (bs : Name) : Option Name := do
  let ds := bs.takeWhile digit
  guard (!ds.isEmpty && ds.head? != some 48)
  let mut count := 0
  for d in ds do
    count := count*10+(d-48)
    guard (count ≤ bs.length)
  let rest := bs.drop ds.length
  guard (count ≤ rest.length && (rest.take count).all fun c =>
    digit c || (65 ≤ c && c ≤ 90) || c == 95 || (97 ≤ c && c ≤ 122))
  return rest.drop count

def nested : Nat → Name → Bool
  | 0, _ => false
  | n+1, bs => match component bs with
    | none => false
    | some rest => rest == [69] || nested n rest

def user (name : Name) : Bool :=
  let bs := name.drop 4
  (ascii "_ZTI").isPrefixOf name &&
    (component bs == some [] || (bs.head? == some 78 && nested bs.length bs.tail))

def localType (s : Objects.Symbol) :=
  s.info == 0x21 && s.other == 0 && s.sect != 0 && s.value == 0 &&
    (s.size == 16 || s.size == 24 || (s.size ≥ 56 && s.size % 16 == 8)) && user s.name

structure Base where
  name : Name
  offset : Nat
  deriving DecidableEq

def pointer (count i : Nat) := if count == 1 then 16 else 24 + 16*i

structure Node where
  name : Name
  parents : List Base
  id : Nat
  text : Nat
  deriving DecidableEq

def Node.inFile (i : Nat) (d : Node) :=
  {d with id := i*65536+d.id, text := i*65536+d.text}

def Node.ids (d : Node) := [d.id,d.text]

private def target (b : ByteArray) (f : FileInfo) (p offset addend : Nat) :
    ResultOf Objects.Symbol := do
  need (number b p 8 == offset && number b (p+8) 4 == 1 && number b (p+16) 8 == addend)
    "invalid class pointer relocation"
  let some t := f.symbols[number b (p+12) 4]? | throw "missing class pointer symbol"
  return t

def readNode (b : ByteArray) (f : FileInfo) (md : Metadata) (s : Objects.Symbol) :
    ResultOf Node := do
  let some info := f.sections[s.sect]? | throw "missing class descriptor"
  let [r] := tablesFor f info | throw "expected class pointer table"
  let count := if s.size == 16 then 0 else if s.size == 24 then 1 else (s.size-24)/16
  let h := number b 40 8+64*s.sect
  need (localType s && info.kind == 1 && info.flags == 0x203 && info.size == s.size &&
    number b (h+48) 8 == 8 && number b info.start 16 == 0 &&
    (← nameAt b md.strings (number b h 4)) == ascii ".data.rel.ro." ++ s.name &&
    r.size == 24*(count+2) && (r.flags == 0x200 || r.flags == 0x240) &&
    md.object.groups.contains ⟨key s.name,[s.sect,r.index]⟩) "invalid class descriptor"
  let vt ← target b f r.start 0 16
  need (vt.name == table count && vt.info == 0x10 && vt.sect == 0 && vt.other == 0 &&
    vt.value == 0 && vt.size == 0) "unexpected class vtable"
  let n ← target b f (r.start+24) 8 0
  let some str := f.sections[n.sect]? | throw "missing class name"
  let bytes' := s.name.drop 4 ++ [0]
  let off := number b 40 8+64*n.sect
  need (n.name == spelling s.name && n.info == 0x21 && n.other == 0 &&
    n.value == 0 && n.size == bytes'.length && str.kind == 1 && str.flags == 0x202 &&
    str.size == n.size && (tablesFor f str).isEmpty &&
    (← nameAt b md.strings (number b off 4)) == ascii ".rodata." ++ n.name &&
    Relr.Store.read (bytes b) str.start str.size == bytes' &&
    md.object.groups.contains ⟨key n.name,[n.sect]⟩) "invalid class name"
  -- A VMI header has zero hierarchy flags followed by a 32-bit
  -- count. The low byte of each offset word carries the ABI flags.
  if count ≥ 2 then
    need (number b (info.start+16) 8 == count*2^32) "invalid class hierarchy header"
  let parents ← (List.range count).mapM fun i => do
    let atBase := pointer count i
    let base ← target b f (r.start+24*(i+2)) atBase 0
    need (localType base && number b (info.start+atBase) 8 == 0) "expected class base"
    let flags := if count == 1 then 2 else number b (info.start+atBase+8) 8
    need (flags % 256 == 2 && flags < 2^63) "expected public non-virtual class base"
    return Base.mk base.name (flags/256)
  need (parents.head?.all (·.offset == 0) &&
    decide (parents.Pairwise fun a b => a.offset ≤ b.offset)) "unsupported base offsets"
  return ⟨s.name,parents,s.sect,n.sect⟩

def read (b : ByteArray) (f : FileInfo) (md : Metadata) : ResultOf (List Node) := do
  let types := f.symbols.toList.filter fun s =>
    s.binding != 0 && s.sect != 0 && (ascii "_ZTI").isPrefixOf s.name
  let ds ← types.mapM (readNode b f md)
  need (decide (ds.flatMap Node.ids).Nodup && decide (ds.map Node.name).Nodup &&
    ds.all fun d => f.symbols.all fun s => s.binding == 0 ||
      ((s.sect != d.id || s.name == d.name) &&
       (s.sect != d.text || s.name == spelling d.name))) "duplicate or aliased class descriptor"
  return ds

def find (ds : List Node) (name : Name) := ds.find? (·.name == name)

/-- Enumerate the class and every base subobject. A repeated name
would require RTTI hierarchy flags outside this profile. The depth
bound rejects cycles without relying on the input order. -/
def ancestry (ds : List Node) : Nat → Name → Option (List Name)
  | 0, _ => none
  | k+1, name => do
    let d ← find ds name
    let children ← d.parents.mapM fun a => ancestry ds k a.name
    let ns := name :: children.flatten
    guard ns.Nodup
    return ns

def retained (ds : List Node) :=
  ds.filter fun d => find ds d.name == some d

def validate (ds : List Node) : ResultOf (List Node) := do
  need (decide (ds.flatMap Node.ids).Nodup &&
    ds.all fun d => (find ds d.name).any (·.parents == d.parents))
    "inconsistent class definitions"
  let keep := retained ds
  need (keep.all fun d => (ancestry keep keep.length d.name).isSome) "invalid class hierarchy"
  return keep

end Rtti
end LinkReference.Dynamic
