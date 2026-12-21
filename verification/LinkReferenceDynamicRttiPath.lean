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
      (next : Path ds e tail z n) : Path ds d ((d,i)::tail) z (a.offset+n)

theorem Path.live {ds d hops z n} (p : Path ds d hops z n) : d ∈ ds ∧ z ∈ ds := by
  induction p with
  | here h => exact ⟨h,h⟩
  | step h _ _ _ ih => exact ⟨h,ih.2⟩

def offset (m : File) (d : Entry) (i : Nat) : Option Nat := do
  if d.parents.length == 1 then
    guard (i == 0)
    return 0
  let head := peek 8 m (d.address+16)
  let flags := peek 8 m (d.slot i+8)
  guard (head % 2^32 == 0 && i < head / 2^32 && flags % 256 == 2 && flags < 2^63)
  return flags / 256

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

theorem Loaded.adjustment (g : Loaded ds ps m bias) (derived : d ∈ ds) {a : Base} {i : Nat}
    (edge : (i,a) ∈ d.parents.indexed) :
    offset m d i = some a.offset := by
  have parents := g.bases d derived
  have row := (parents.2 _ edge).2
  have lt := (List.mem_indexed edge).1
  by_cases single : d.parents.length = 1
  · have off : a.offset = 0 := by simpa [single] using row
    simp [Rtti.offset,guard,single,off,show i = 0 by omega]
  · simp only [single,beq_iff_eq,↓reduceIte] at row
    have head := g.constant (parents.1 (by omega))
    have word : peek 8 m (d.slot i+8) =
        a.offset*256+2 := g.constant row.1
    have bound : a.offset < 2^55 := row.2
    have lo : (a.offset*256+2) % 256 = 2 := by omega
    have hi : a.offset*256+2 < 2^63 := by omega
    have size : (a.offset*256+2) / 256 = a.offset := by omega
    simp [Rtti.offset,guard,single,head,word,lo,hi,size,lt]

theorem Loaded.basePath (g : Loaded ds ps m bias) {hops n} (path : Path ds d hops z n) :
    adjust m bias ((bias+z.address) % 2^64) hops ((bias+d.address) % 2^64) = some n := by
  induction path with
  | here => simp [adjust]
  | @step d e z a i n tail live edge name next ih =>
    obtain ⟨base,mem,target,ptr⟩ := ((g.bases d live).2 _ edge).1
    have same := g.address mem next.live.1 (target.trans name)
    have word := g.relative ptr
    rw [same] at word
    simp [adjust,guard,word,g.adjustment live edge,ih]

end Rtti

namespace Libc
open Rtti (Path)

variable {x : Image} {b : ByteArray} {d z : Rtti.Entry}

variable (c : Certificate x b) (bias : Nat) {scope} (ok : applies scope c.obj.mem c.obj.rs)
  {schedule} (pm : List.Perm schedule (c.obj.rs.map Relr.Dynamic.Request.lower))

include ok pm in
private theorem constant {p v : Nat} (h : Rtti.Constant c.obj p v) :
    peek 8 (relocate scope c.obj.mem c.obj.rs bias schedule) p = v := by
  apply Eq.trans _ h.1
  apply congrArg Relr.value
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  apply (apply_sound ok bias pm).2
  intro r mem
  have safe := h.2 r mem
  omega

include ok pm in
private theorem loaded : Rtti.Loaded x.classes (Rtti.ordinary c.obj)
    (relocate scope c.obj.mem c.obj.rs bias schedule) bias :=
  Rtti.loaded c.classes (constant c bias ok pm) fun ptr => (rebaseApplied ptr ok bias pm).2

include ok pm in
theorem adjustment (derived : d ∈ x.classes) {a : Rtti.Base} {i : Nat}
    (edge : (i,a) ∈ d.parents.indexed) :
    Rtti.offset (relocate scope c.obj.mem c.obj.rs bias schedule) d i = some a.offset :=
  (loaded c bias ok pm).adjustment derived edge

include ok pm in
theorem basePath {hops n} (path : Path x.classes d hops z n) :
    let m := relocate scope c.obj.mem c.obj.rs bias schedule
    Rtti.adjust m bias ((bias+z.address) % 2^64) hops ((bias+d.address) % 2^64) = some n :=
  (loaded c bias ok pm).basePath path

include ok pm in
/-- Read the type pointer installed for a handler and the pointer of
every intermediate class. The final adjustment is exactly the sum
of the public, non-virtual offsets along that path. -/
theorem handlerPath {exc : Exceptions.Expected} (has : exc ∈ x.exceptions)
    {r : Exceptions.Placed} (member : r ∈ exc.records)
    {t : Exceptions.TypeEntry} (typed : t ∈ r.types) (user : Cxx.imported t.name = false)
    {hops n} (path : Path x.classes d hops z n) (matchName : z.name = t.name) :
    let m := relocate scope c.obj.mem c.obj.rs bias schedule
    Rtti.adjust m bias (peek 8 m t.slot) hops ((bias+d.address) % 2^64) = some n := by
  obtain ⟨_,handler,mem,name,word⟩ := classHandler c has member typed user bias ok pm
  have same := (loaded c bias ok pm).address mem path.live.2 (name.trans matchName.symm)
  rw [same] at word
  dsimp only
  rw [word]
  exact basePath c bias ok pm path

end Libc
end LinkReference.Dynamic
