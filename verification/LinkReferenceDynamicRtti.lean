import LinkReferenceDynamic
import LinkReferenceInput

/-! Read Itanium class RTTI emitted by GCC and Clang. A complete class
and a public, non-virtual single base use different vtables. Every
copy supplies both the descriptor and its mangled name in COMDATs. -/
namespace LinkReference.Dynamic

def Cxx.stdlib := ascii "libstdc++.so.6"
def Cxx.abi := ascii "CXXABI_1.3"

namespace Rtti
open LinkObjects Relr.Elf Relr.Elf.Objects

def table (derived : Bool) := ascii (if derived then "_ZTVN10__cxxabiv120__si_class_type_infoE"
  else "_ZTVN10__cxxabiv117__class_type_infoE")

def imports : List Import := [false,true].map fun d => ⟨table d,1,Cxx.stdlib,some Cxx.abi⟩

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
    (s.size == 16 || s.size == 24) && user s.name

structure Node where
  name : Name
  parent : Option Name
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
  let derived := s.size == 24
  let h := number b 40 8+64*s.sect
  need (localType s && info.kind == 1 && info.flags == 0x203 && info.size == s.size &&
    number b (h+48) 8 == 8 && number b info.start s.size == 0 &&
    (← nameAt b md.strings (number b h 4)) == ascii ".data.rel.ro." ++ s.name &&
    r.size == 3*s.size && (r.flags == 0x200 || r.flags == 0x240) &&
    md.object.groups.contains ⟨key s.name,[s.sect,r.index]⟩) "invalid class descriptor"
  let vt ← target b f r.start 0 16
  need (vt.name == table derived && vt.info == 0x10 && vt.sect == 0 && vt.other == 0 &&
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
  let parent ← if derived then do
    let base ← target b f (r.start+48) 16 0
    need (localType base) "expected class base"
    pure (some base.name)
  else pure none
  return ⟨s.name,parent,s.sect,n.sect⟩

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

/-- A chain must end at a root in at most the number of distinct
types. This checks missing bases and cycles independently of order. -/
def rooted (ds : List Node) : Nat → Node → Bool
  | 0, _ => false
  | k+1, d => d.parent.all fun n => (find ds n).any (rooted ds k)

def retained (ds : List Node) :=
  ds.filter fun d => find ds d.name == some d

def validate (ds : List Node) : ResultOf (List Node) := do
  need (decide (ds.flatMap Node.ids).Nodup &&
    ds.all fun d => (find ds d.name).any (·.parent == d.parent))
    "inconsistent class definitions"
  let keep := retained ds
  need (keep.all (rooted keep keep.length)) "invalid class hierarchy"
  return keep

end Rtti
end LinkReference.Dynamic
