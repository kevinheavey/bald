import DynPublish
import LinkReferenceDynamicProvider

/-! Relate physical .dynsym and .gnu.version slots across two layouts.
The native command profile has one unversioned data export and unique
import names. Keep version names and providers attached to each row. -/
namespace LinkReference.Dynamic.Publication
open Relr.Dynamic
open Relr.Dynamic.Mixed (Image)

abbrev image := Provider.image

def ordinal (l n : Image) (i : Nat) :=
  match l.raw[i]? with
  | none => n.raw.length
  | some r => n.raw.findIdx (fun (s : DynSym) => s.name == r.name)

def indices (l n : Image) := (List.range l.raw.length).map (ordinal l n)

/-- Preserve the reserved indices, hidden bit and equivalence classes
of all numbered requirements. The numbers themselves are image-local. -/
def VersionWords (l n : Image) (ws vs : List Nat) :=
  let left := fun i => ws.getD i 0
  let right := fun i => vs.getD (ordinal l n i) 0
  ws.length = l.raw.length ∧ vs.length = n.raw.length ∧
  ∀ i ∈ List.range ws.length,
    left i / 32768 = right i / 32768 ∧
    min (left i % 32768) 2 = min (right i % 32768) 2 ∧
    ∀ k ∈ List.range ws.length,
      (left i % 32768 = left k % 32768 ↔ right i % 32768 = right k % 32768)

def Aligned (l n : Image) (a b i k : Nat) :=
  (i = 0 ↔ k = 0) ∧
  l.ver.entries[i]?.join = n.ver.entries[k]?.join ∧
  l.ver.locals.contains i = n.ver.locals.contains k ∧
  l.ver.hiddenGlobals.contains i = n.ver.hiddenGlobals.contains k ∧
  l.size i = n.size k ∧
  ∃ u ∈ l.raw[i]?.toList, ∃ t ∈ n.raw[k]?.toList,
    u.name = t.name ∧ u.info = t.info ∧ u.visibility = t.visibility ∧
    ((u.shndx = 0 ∧ t.shndx = 0 ∧ u.value = t.value) ∨
     (0 < u.shndx ∧ u.shndx < 0xff00 ∧ 0 < t.shndx ∧ t.shndx < 0xff00 ∧
       -- Index 2 affects unversioned lookups of definitions only.
       l.ver.legacy.contains i = n.ver.legacy.contains k ∧
       a ≤ u.value ∧ b ≤ t.value ∧ u.value-a = t.value-b))

def Tables (l n : Image) (a b : Nat) :=
  l.dir.needed = n.dir.needed ∧ (indices l n).Perm (List.range n.raw.length) ∧
  (n.raw.map DynSym.name).Nodup ∧ l.ver.requirements.Perm n.ver.requirements ∧
  l.ver.definitions = n.ver.definitions ∧ l.ver.weakRequirements = n.ver.weakRequirements ∧
  (∀ i ∈ List.range l.raw.length, Aligned l n a b i (ordinal l n i)) ∧
  ∃ ws ∈ (Publish.physical l).toList, ∃ vs ∈ (Publish.physical n).toList,
    VersionWords l n ws vs

instance (l n ws vs) : Decidable (VersionWords l n ws vs) := by
  unfold VersionWords
  infer_instance

instance (l n a b i k) : Decidable (Aligned l n a b i k) := by
  unfold Aligned
  infer_instance

instance (l n a b) : Decidable (Tables l n a b) := by
  unfold Tables
  infer_instance

end LinkReference.Dynamic.Publication
