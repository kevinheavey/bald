import LinkReferenceDynamicRttiProofs

/-! Follow the installed pointers from a thrown type to the type
named by a handler. Each VMI offset is measured from the immediately
enclosing subobject. The runtime chooses which handler to enter. -/
namespace LinkReference.Dynamic
open Relr.Dynamic Relr.Elf Relr.Store

namespace Rtti

inductive Path (ds : List Entry) : Entry → List (Entry × Nat) → Entry → Nat → Prop
  | here {d} (live : d ∈ ds) : Path ds d [] d 0
  | step {d e z : Entry} {a : Base} {i n : Nat} {tail}
      (live : d ∈ ds) (edge : (i,a) ∈ d.parents.indexed) (name : a.name = e.name)
      (visible : a.isPublic = true) (fixed : a.isVirtual = false)
      (next : Path ds e tail z n) : Path ds d ((d,i)::tail) z (a.offset+n)

theorem Path.live {ds d hops z n} (p : Path ds d hops z n) : d ∈ ds ∧ z ∈ ds := by
  induction p with
  | here h => exact ⟨h,h⟩
  | step h _ _ _ _ _ ih => exact ⟨h,ih.2⟩

def decodeBase (m : File) (d : Entry) (i : Nat) : Option (Bool × Bool × Nat) := do
  if d.form == 1 then
    guard (i == 0)
    return (true,false,0)
  let head := peek 8 m (d.address+16)
  let flags := peek 8 m (d.slot i+8)
  guard (head % 2^32 < 4 && i < head / 2^32)
  let low := flags % 256
  if low == 0 || low == 2 then
    guard (flags < 2^63)
    return (low == 2,false,flags/256)
  let off := 2^56-flags/256
  guard ((low == 1 || low == 3) && off < 2^55 && off ≥ 24 && off % 8 == 0)
  return (low == 3,true,off)

/-- An inaccessible base still participates in object layout. Only
a public edge can be followed for the exception conversion. -/
def decode (m : File) (d : Entry) (i : Nat) : Option (Bool × Nat) := do
  let (true,edge) ← decodeBase m d i | none
  return edge

def offset (m : File) (d : Entry) (i : Nat) : Option Nat := do
  let (false,n) ← decode m d i | none
  return n

def adjust (m : File) (bias target : Nat) : List (Entry × Nat) → Nat → Option Nat
  | [], src => if src == target then some 0 else none
  | (d,i)::rest, src => do
    guard (src == (bias+d.address) % 2^64)
    let n ← offset m d i
    let k ← adjust m bias target rest (peek 8 m (d.slot i))
    return n+k

/-- Exactly the facts needed to traverse a loaded base graph. A
descriptor can come from either the ordinary or the mixed TLS reader. -/
structure Loaded (ds : List Entry) (ps : Pointers) (m : File) (bias : Nat) : Prop where
  bases : ∀ d ∈ ds, d.Bases ds ps
  address : ∀ {d e : Entry}, d ∈ ds → e ∈ ds → d.name = e.name → d.address = e.address
  constant : ∀ {p v : Nat}, ps.constant p v → peek 8 m p = v
  relative : ∀ {p v : Nat}, ps.relative p v → peek 8 m p = (bias+v) % 2^64

variable {ds : List Entry} {ps : Pointers} {m : File} {bias : Nat} {d z : Entry}

theorem loaded {spots : Map} {b : ByteArray} {o : Mixed.Image}
    (classes : ∀ e ∈ ds, e.Checked ds spots b o ps)
    (constant : ∀ {p v}, ps.constant p v → peek 8 m p = v)
    (relative : ∀ {p v}, ps.relative p v → peek 8 m p = (bias+v) % 2^64) :
    Loaded ds ps m bias := by
  refine ⟨fun e mem => (classes e mem).2.2.2.2.1,?_,constant,relative⟩
  intro a e left right same
  have p := (classes a left).1
  rw [same] at p
  exact congrArg DynSym.value (List.cons.inj (p.symm.trans (classes e right).1)).1

theorem Loaded.decodeBase (g : Loaded ds ps m bias) (derived : d ∈ ds) {a : Base} {i : Nat}
    (edge : (i,a) ∈ d.parents.indexed) :
    Rtti.decodeBase m d i = some (a.isPublic,a.isVirtual,a.offset) := by
  have parents := g.bases d derived
  have row := (parents.2 _ edge).2
  have lt := (List.mem_indexed edge).1
  by_cases single : d.form = 1
  · have len : d.parents.length = 1 := by
      unfold Entry.form shape at single
      split at single <;> omega
    simp only [single,beq_self_eq_true,↓reduceIte] at row
    simp [Rtti.decodeBase,guard,single,row.1,row.2.1,row.2.2,show i = 0 by omega]
  have many : 2 ≤ d.form := by
    have eq : d.form = 2 ∨ d.form = d.parents.length := by unfold Entry.form shape; split <;> simp
    omega
  simp only [beq_iff_eq,single,↓reduceIte] at row
  have ⟨header,bits⟩ := parents.1 many
  have head := g.constant header
  have word : peek 8 m (d.slot i+8) = a.word := g.constant row.1
  have bound : a.offset < 2^55 := row.2.1
  have rem : (d.parents.length*2^32+d.flags) % 2^32 = d.flags := by omega
  have size : (d.parents.length*2^32+d.flags) / 2^32 = d.parents.length := by omega
  simp only [Rtti.decodeBase,beq_iff_eq,single,↓reduceIte,head,word,rem,size,lt,bits,decide_true,
    Bool.and_true]
  let tag := if a.isPublic then 2 else 0
  have bits : tag = 0 ∨ tag = 2 := by unfold tag; split <;> simp
  cases virt : a.isVirtual with
  | false =>
    have lo : (256*a.offset+tag) % 256 = tag := by omega
    have hi : 256*a.offset+tag < 2^63 := by omega
    have div : (256*a.offset+tag) / 256 = a.offset := by omega
    have eq : a.word = 256*a.offset+tag := by simp [Base.word,virt,tag]
    simp only [eq,lo,div,hi]
    cases pub : a.isPublic <;> simp [tag,pub,guard]
  | true =>
    have ⟨low,aligned⟩ := row.2.2 virt
    have lo : (2^64-256*a.offset+(tag+1)) % 256 = tag+1 := by omega
    have div : 2^56 - (2^64-256*a.offset+(tag+1)) / 256 = a.offset := by omega
    have eq : a.word = 2^64-256*a.offset+(tag+1) := by simp [Base.word,virt,tag]
    simp only [eq,lo,div]
    cases pub : a.isPublic <;> simp [tag,pub,guard,low,aligned,bound]

theorem Loaded.access (g : Loaded ds ps m bias) (derived : d ∈ ds) {a : Base} {i : Nat}
    (edge : (i,a) ∈ d.parents.indexed) :
    decode m d i = if a.isPublic then some (a.isVirtual,a.offset) else none := by
  cases pub : a.isPublic <;> simp [decode,g.decodeBase derived edge,pub]

theorem Loaded.adjustment (g : Loaded ds ps m bias) (derived : d ∈ ds) {a : Base} {i : Nat}
    (edge : (i,a) ∈ d.parents.indexed) (visible : a.isPublic = true) (fixed : a.isVirtual = false) :
    offset m d i = some a.offset := by
  simp [offset,g.access derived edge,visible,fixed]

theorem Loaded.basePath (g : Loaded ds ps m bias) {hops n} (path : Path ds d hops z n) :
    adjust m bias ((bias+z.address) % 2^64) hops ((bias+d.address) % 2^64) = some n := by
  induction path with
  | here => simp [adjust]
  | @step d e z a i n tail live edge name visible fixed next ih =>
    obtain ⟨base,mem,target,ptr⟩ := ((g.bases d live).2 _ edge).1
    have same := g.address mem next.live.1 (target.trans name)
    have word := g.relative ptr
    rw [same] at word
    simp [adjust,guard,word,g.adjustment live edge visible fixed,ih]

end Rtti

end LinkReference.Dynamic
