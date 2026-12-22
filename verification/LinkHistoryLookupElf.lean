import LinkHistoryLookupTyped

/-! Check the active, ordered ELF hash rows once. Move each DSO to any
other bias, without moving SHN_ABS symbols. The same contract applies
at those placements and in larger application scopes. -/
namespace LinkHistoryLookup
open Relr.Dynamic
open Relr.Dynamic.Runtime (Entry entries)
open Relr.Dynamic.Mixed (Image)

private theorem exposed (s t : Source) (d : DynDir) (v : Versions) (raw : List DynSym) :
    publicIndices (symbolsOf s d v raw) = publicIndices (symbolsOf t d v raw) := by
  simp only [publicIndices,symbolsOf,List.indexed,List.indexedFrom,List.zipIdx_map,
    List.map_map,List.filterMap_map]
  rfl

def move (o : Image) (shared : o.src.elfType = 3) (base : Nat) : Image where
  src := {o.src with bias := base}
  dir := o.dir
  raw := o.raw
  ver := o.ver
  symbols := o.symbols
  versionsRead := o.versionsRead
  directory := by
    have h := o.directory
    have file : ({o.src with bias := base} : Source).elfType = 3 := shared
    simp only [Source.header,shared,file,beq_self_eq_true,Bool.true_or] at h ⊢
    exact h
  hashes := by
    rw [exposed _ o.src]
    exact o.hashes

theorem shapes (o : Image) (shared : o.src.elfType = 3) (base : Nat) :
    (entries [move o shared base]).map shape = (entries [o]).map shape := by
  simp only [entries,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_filterMap,Runtime.atIndex,Option.map_map]
  rfl

private theorem names (es : List Entry) (n : NameBytes) :
    chain (es.map Entry.sym) n =
      ((es.map shape).filter (·.sym.name == n)).map Shape.sym := by
  simp only [chain,List.filter_map,List.map_map]
  rfl

private theorem of_shapes {a b : List Entry} (same : a.map shape = b.map shape) :
    Compatible a b := by
  refine ⟨?_,by rw [same]⟩
  intro n
  rw [names,names,same]

structure Library (file : ByteArray) where
  elf : Image
  parsed : Mixed.image ⟨file,0,none⟩ = .ok elf
  bytes : elf.src.bytes.data = file.data
  shared : elf.src.elfType = 3
  dso : elf.dir.pie = false

def read (b : ByteArray) : Except String (Library b) := do
  match parsed : Mixed.image ⟨b,0,none⟩ with
  | .error e => throw e
  | .ok o =>
    if h : o.src.bytes.data = b.data ∧ o.src.elfType = 3 ∧ o.dir.pie = false then
      return ⟨o,parsed,h.1,h.2.1,h.2.2⟩
    throw "expected an x86-64 library"

structure Pair (a b : ByteArray) where
  left : Library a
  right : Library b
  soname : left.elf.dir.soname = right.elf.dir.soname
  lookup : Compatible (entries [left.elf]) (entries [right.elf])

def compare (a b : ByteArray) : Except String (Pair a b) := do
  let l ← read a
  let r ← read b
  if same : l.elf.dir.soname = r.elf.dir.soname ∧ agree (entries [l.elf]) (entries [r.elf]) then
    return ⟨l,r,same.1,agree_iff.mp same.2⟩
  throw "different library interface"

variable {a b : ByteArray}

def Library.place (l : Library a) (base : Nat) := move l.elf l.shared base

theorem Library.source (l : Library a) (base : Nat) :
    (l.place base).src.bytes = a ∧ (l.place base).src.bias = base :=
  ⟨congrArg ByteArray.mk l.bytes,rfl⟩

theorem Pair.anyPlacement (p : Pair a b) (i j : Nat) :
    Compatible (entries [p.left.place i]) (entries [p.right.place j]) :=
  (of_shapes (shapes _ p.left.shared i)).trans
    (p.lookup.trans (of_shapes (shapes _ p.right.shared j).symm))

/-- The additional libraries may themselves be replaced. Nothing in
this proof inspects a consumer's requested symbols or relocations. -/
theorem Pair.scope (p : Pair a b) (i j : Nat) {xs ys us vs : List Image}
    (pre : Compatible (entries xs) (entries ys)) (post : Compatible (entries us) (entries vs)) :
    Compatible (entries (xs ++ p.left.place i :: us)) (entries (ys ++ p.right.place j :: vs)) := by
  have h := pre.append ((p.anyPlacement i j).append post)
  simpa only [entries,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] using h

end LinkHistoryLookup
