import LinkReferenceDynamicChain

/-! Track byte updates at the physical address in each object. Normalize
each byte by all exported names that cover it, including partial aliases.
Later reads consult the most recent write even across calls and aliases. -/
namespace LinkReference.Dynamic.Compare.Chain
open Relr.Elf Relr.Dynamic

variable {src : Source} {files : List Source} {g : Loaded src files}

abbrev Address := Name × Nat
abbrev Heap := List (Address × Nat)
abbrev Catalog := List (Scope.Key × Nat × Nat)

deriving instance Ord for Scope.Key

structure Label where
  symbol : Scope.Key
  offset : Nat
  deriving DecidableEq, Ord

def exported (o : Dso) : Catalog :=
  match o.dir.ts.lookup 6 with
  | none => []
  | some table =>
    o.symbols.indexed.filterMap fun (i,s) => do
      let row ← o.raw[i]?
      guard (publicRow s && row.info%16 == 1 && row.shndx < 0xff00)
      return (Scope.key s,row.value,peek 8 o.mem (table+24*i+16))

def catalog (g : Loaded src files) := g.objects.flatMap exported

def locate (a : Catalog) (k : Label) : Option Address := do
  let (base,size) ← a.lookup k.symbol
  guard (k.offset < size)
  return (k.symbol.owner,base+k.offset)

def namesAt (a : Catalog) (p : Address) : List Label :=
  (a.filterMap fun (s,base,_) =>
    let k := Label.mk s (p.2-base)
    if locate a k == some p then some k else none).mergeSort (fun x y => compare x y != .gt)

structure Edit where
  names : List Label
  byte : Nat
  deriving DecidableEq

def Edit.position (a : Catalog) (e : Edit) := e.names.head?.bind (locate a)

def Edit.physical (a : Catalog) (e : Edit) : Option (Address × Nat) :=
  (e.position a).map (·,e.byte)

/-- Readable, writable and non-executable. Protect the whole first
page of RELRO, the dynamic directory, reserved GOT and loader writes. -/
def Writable (o : Dso) (p n : Nat) :=
  let ts := o.dir.ts
  let dyn := o.dir.dyn
  (∃ t ∈ o.dir.ss.indexed, t.2.kind = 1 ∧ t.2.vaddr ≤ p ∧ p+n ≤ t.2.vaddr+t.2.memsz ∧
    number o.src.bytes (number o.src.bytes 32 8+56*t.1+4) 4 &&& 7 = 6) ∧
  (∀ s ∈ o.dir.ss, s.kind = 0x6474e552 →
    p+n ≤ s.vaddr/4096*4096 ∨ s.vaddr+s.memsz ≤ p) ∧
  (∀ got ∈ (ts.lookup 3).toList, p+n ≤ got ∨ got+24 ≤ p) ∧
  (p+n ≤ dyn.vaddr ∨ dyn.vaddr+dyn.memsz ≤ p) ∧ Clean o p n

instance (o p n) : Decidable (Writable o p n) := by
  unfold Writable
  infer_instance

def ApprovedIn (g : Loaded src files) (a : Catalog) (e : Edit) :=
  e.byte < 256 ∧ ∃ p ∈ (e.position a).toList,
    e.names = namesAt a p ∧
    ∃ o ∈ g.objects, o.dir.soname = p.1 ∧ Writable o p.2 1

instance (g : Loaded src files) (a e) : Decidable (ApprovedIn g a e) := by
  unfold ApprovedIn
  infer_instance

abbrev Approved (g : Loaded src files) (e : Edit) := ApprovedIn g (catalog g) e

def edits (a : Catalog) (owner : Name) (p n v : Nat) :=
  (Relr.octets n v).indexed.map fun (i,x) => Edit.mk (namesAt a (owner,p+i)) x

def commit (a : Catalog) (changes : List Edit) (heap : Heap) :=
  changes.reverse.filterMap (Edit.physical a) ++ heap

def stored (changes : List Edit) (k : Label) :=
  changes.reverse.findSome? fun e => if k ∈ e.names then some e.byte else none

def contents (m : View g) (heap : Heap) (o : Member g) (p : Nat) :=
  match heap.lookup (o.val.dir.soname,p) with
  | some v => v
  | none => if clean : Clean o.val p 1 then m.data o p 1 clean else 0

def readScalar (m : View g) (heap : Heap) (r : Region g) (off n : Nat) : Except String Nat := do
  readable r off n
  return peek n (contents m heap r.file) (r.base+off)

end LinkReference.Dynamic.Compare.Chain
