import IndexedList
import RelrDynamic

/-! File-backed x86-64 DSOs with SysV symbol counts and eager binding.
Read the dynamic directory directly, without section headers. -/
namespace Relr.Dynamic

open Elf Mapping Store

private def tag (ts : Tags) (key : Nat) : Except String Nat := do
  let some n := ts.lookup key | throw s!"missing dynamic tag {key}"
  return n

private def region (b : ByteArray) (ss : List Segment) (addr size : Nat) :
    Except String Table := do
  let some off := mapRange ss b.size addr size | throw "unmapped table"
  return ⟨addr,off,size⟩

private def symbols (b : ByteArray) (ss : List Segment) (ts : Tags) :
    Except String (Table × Table × Table) := do
  let hashAddr ← tag ts 4
  let h ← region b ss hashAddr 8
  let buckets := number b h.offset 4
  let count := number b (h.offset+4) 4
  need (buckets > 0 && count > 0 && (← tag ts 11) == 24) "invalid symbol table"
  let hash ← region b ss hashAddr (8+4*(buckets+count))
  let syms ← region b ss (← tag ts 6) (count*24)
  let strs ← region b ss (← tag ts 5) (← tag ts 10)
  return (hash,syms,strs)

private def symbolName (b : ByteArray) (strs : Table) (start : Nat) :
    Except String NameBytes := do
  need (start < strs.size) "invalid string offset"
  let mut name := []
  for j in [start:strs.size] do
    let c := bytes b (strs.offset+j)
    if c == 0 then
      need (!name.isEmpty) "empty name"
      return name.reverse
    name := c :: name
  throw "unterminated name"

private def imported (b : ByteArray) (syms strs : Table) (i : Nat) :
    Except String NameBytes := do
  need (i != 0 && (i+1)*24 ≤ syms.size) "invalid symbol index"
  let p := syms.offset + i*24
  let info := number b (p+4) 1
  need (info / 16 == 1 && info % 16 ≤ 2 && number b (p+5) 3 == 0 &&
    number b (p+8) 8 == 0) "expected default-visible undefined global"
  symbolName b strs (number b p 4)

/-- ELF hash, evaluated as a 32-bit unsigned accumulator. -/
private def elfHash (name : NameBytes) : Nat :=
  name.foldl (fun h c =>
    let v := (h*16 + c) % 2^32
    (v % 2^28) ^^^ ((v / 2^28)*16)) 0

/-- Validate reachability of each distinct export in the actual bucket
chain. A malformed or cyclic chain cannot cause an unbounded walk. -/
private def reachable (b : ByteArray) (hash : Table) (name : NameBytes) (i : Nat) : Bool := Id.run do
  let buckets := number b hash.offset 4
  let count := number b (hash.offset+4) 4
  let base := hash.offset+8
  let mut j := number b (base+4*(elfHash name % buckets)) 4
  for _ in [:count] do
    if j == 0 || j ≥ count then return false
    if j == i then return true
    j := number b (base+4*(buckets+j)) 4
  return false

/-- A provider is a leaf DSO containing only ordinary global definitions.
Its relocation-independent symbol values become process addresses here. -/
def exports (b : ByteArray) (bias : Nat) : Except String Scope := do
  let (w,ss,_,ts) ← directory b
  need (w == 8 && ts.all fun t => [4,5,6,10,11,24,30,0x6ffffffb].contains t.1)
    "unsupported provider"
  need ([0,8].contains ((ts.lookup 30).getD 0) && (ts.lookup 0x6ffffffb).getD 0 ≤ 1)
    "unsupported provider flags"
  let (hash,syms,strs) ← symbols b ss ts
  let mut scope : Scope := []
  for i in [1:syms.size / 24] do
    let p := syms.offset + i*24
    let info := number b (p+4) 1
    let shndx := number b (p+6) 2
    let v := number b (p+8) 8
    need (info / 16 == 1 && info % 16 ≤ 2 && number b (p+5) 1 == 0 &&
      shndx > 0 && shndx < 0xff00 && (mapRange ss b.size v 1).isSome &&
      bias + v < 2^64) "invalid provider definition"
    let name ← symbolName b strs (number b p 4)
    need ((scope.lookup name).isNone && reachable b hash name i) "duplicate or unreachable export"
    scope := (name,bias+v) :: scope
  return scope.reverse

def searchScope (providers : List (ByteArray × Nat)) : Except String Scope := do
  let scopes ← providers.mapM fun (b,bias) => exports b bias
  return scopes.flatten

private def rows (b : ByteArray) (syms strs t : Table) (plt : Bool) (count : Nat) :
    Except String (List Op) := do
  need (t.size % 24 == 0 && count ≤ t.size / 24) "invalid RELA size or count"
  let mut ops := []
  for i in [:t.size / 24] do
    let p := t.offset + i*24
    let info := number b (p+8) 8
    let kind := info % 2^32
    let a := number b (p+16) 8
    need (i ≥ count || info == 8) "nonrelative in DT_RELACOUNT prefix"
    let f ← if !plt && info == 8 then pure (Fixup.relative a) else do
      let n ← imported b syms strs (info / 2^32)
      match plt, kind with
      | false, 1 => pure (.absolute n a)
      | false, 6 => need (a == 0) "GLOB_DAT addend"; pure (.glob n)
      | true, 7 => need (a == 0) "JUMP_SLOT addend"; pure (.jump n)
      | _, _ => throw "unsupported relocation or wrong table"
    ops := Op.mk (number b p 8) f :: ops
  return ops.reverse

structure Image where
  memory : File
  ops : List Op

def parse (b : ByteArray) : Except String Image := do
  let (w,ss,dyn,ts) ← directory b
  need (w == 8) "expected x86-64"
  let allowed := [2,3,4,5,6,7,8,9,10,11,20,23,24,30,35,36,37,0x6ffffff9,0x6ffffffb]
  need (ts.all fun t => allowed.contains t.1) "unsupported dynamic tag"
  let flags := (ts.lookup 30).getD 0
  let flags1 := (ts.lookup 0x6ffffffb).getD 0
  need ((flags == 0 || flags == 8) && flags1 ≤ 1 &&
    (flags == 8 || flags1 == 1 || (ts.lookup 24).isSome)) "expected eager binding"
  let (hash,syms,strs) ← symbols b ss ts
  let packed ← table b ss ts 36 35 37 8
  let some rela ← table b ss ts 7 8 9 24 | throw "missing RELA"
  need ((← tag ts 20) == 7) "expected PLT RELA"
  let plt ← region b ss (← tag ts 23) (← tag ts 2)
  let some sites := readIncremental (payload b packed) | throw "invalid RELR"
  let mem : File := fun p => (loadedByte ss (bytes b) p).getD 0
  let front := sites.map fun p => Op.mk p (.relr (peek 8 mem p))
  let main ← rows b syms strs rela false ((ts.lookup 0x6ffffff9).getD 0)
  let jumps ← rows b syms strs plt true 0
  let ops := front ++ main ++ jumps
  let metadata := [hash,syms,strs,rela,plt,⟨dyn.vaddr,dyn.offset,dyn.filesz⟩] ++ packed.toList
  let ph := number b 32 8
  for op in ops do
    let some off := mapRange ss b.size op.site 8 | throw "unmapped site"
    need (metadata.all fun t => away off 8 (some t)) "site overlaps metadata"
    need (ss.indexed.any fun (i,s) => hit op.site s &&
      number b (ph+i*56+4) 4 / 2 % 2 == 1) "site outside writable load"
  return ⟨mem,ops⟩

def certify (b : ByteArray) (scope : Scope) (manifest : List Op) : Bool :=
  match parse b with
  | .error _ => false
  | .ok image => check scope image.memory manifest image.ops

def Loaded (b : ByteArray) (scope : Scope) (manifest : List Op) : Prop :=
    ∃ image, parse b = .ok image ∧ ∀ schedule : List Op, schedule.Perm image.ops →
      ∀ bias, (∀ op ∈ manifest, (schedule.map Op.site).count op.site = 1 ∧
        Correct scope bias op.fixup (peek 8 (schedule.foldl (step scope bias) image.memory) op.site)) ∧
      (∀ p, (∀ op ∈ manifest, p < op.site ∨ op.site + 8 ≤ p) →
        schedule.foldl (step scope bias) image.memory p = image.memory p)

theorem certified {b : ByteArray} {scope : Scope} {manifest : List Op}
    (ok : certify b scope manifest) : Loaded b scope manifest := by
  cases h : parse b with
  | error e => simp [certify, h] at ok
  | ok image =>
    simp only [certify, h] at ok
    exact ⟨image,h,fun _ pm => sound ok pm⟩

def approve (b : ByteArray) (providers : List (ByteArray × Nat)) (manifest : List Op) : Bool :=
  match searchScope providers with
  | .error _ => false
  | .ok scope => certify b scope manifest

theorem group {b : ByteArray} {providers : List (ByteArray × Nat)} {manifest : List Op}
    (ok : approve b providers manifest) :
    ∃ scope, searchScope providers = .ok scope ∧ Loaded b scope manifest := by
  cases h : searchScope providers with
  | error e => simp [approve, h] at ok
  | ok scope =>
    simp only [approve, h] at ok
    exact ⟨scope,rfl,certified ok⟩

end Relr.Dynamic
