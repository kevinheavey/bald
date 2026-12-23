import LinkReferenceDynamicRuntimeGroup
import LinkReferenceDynamicRuntimeMapping

/-! Ordinary application data beside TLS. Compare at most the file
prefix. A large zero-filled object must not allocate a list of its
virtual size. Check that no loader write can change this value before
a COPY or a load through a GOT word. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application
open Relr.Mapping
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open TlsCompare (initial)
open Relr.Store (read)

abbrev Row := Relr.Dynamic.Runtime.Entry

def backing (o : Image) (p n : Nat) :=
  let s := o.dir.ss.find? (resident p)
  min n ((s.map fun h => h.vaddr+h.filesz-p).getD 0)

def Plain (o : Image) (p n k : Nat) :=
  0 < n ∧ k ≤ n ∧ layoutOk o.dir.ss o.src.bytes.size = true ∧
  Relr.Dynamic.Runtime.permission o p n 2 = true ∧
  (∀ s ∈ o.dir.ss, s.kind = 1 → p+n ≤ s.vaddr ∨ s.vaddr+s.filesz ≤ p+k ∨ n = k) ∧
  ∃ rs ∈ (Relr.Dynamic.Runtime.records o).toOption, Stable o rs p n

instance (o p n k) : Decidable (Plain o p n k) := by unfold Plain; infer_instance

def SameData (l r : Image) (a b n : Nat) :=
  let k := max (backing l a n) (backing r b n)
  k ≤ max l.src.bytes.size r.src.bytes.size ∧
  Plain l a n k ∧ Plain r b n k ∧ read (initial l) a k = read (initial r) b k

instance (l r a b n) : Decidable (SameData l r a b n) := by unfold SameData; infer_instance

def Value (ls rs : List Image) (a b : Row) :=
  a.size = b.size ∧
    ∃ l ∈ ls, l.dir.soname = a.sym.owner ∧
      ∃ r ∈ rs, r.dir.soname = b.sym.owner ∧ SameData l r a.raw.value b.raw.value a.size

instance (ls rs a b) : Decidable (Value ls rs a b) := by unfold Value; infer_instance

end LinkReference.Dynamic.RuntimeCompare.Application
