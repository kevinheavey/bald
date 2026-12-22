import LinkHistoryLookupSignature

/-! Read TLS modules from the current files in any consumer-supplied
order. The delta and virtual address need not be the same on both
sides. Module numbers are the ones assigned by this consumer. -/
namespace LinkHistoryLookup
open LinkDelta.Dynamic
open Relr.Dynamic Relr.Dynamic.Tls

def Signed (l r : Files) (dst : Nat) :=
  ∃ a b, l dst = some a ∧ r dst = some b ∧ Nonempty (Signature a b)

theorem Signed.available {l r dst} (ok : Signed l r dst) : Available l r dst := by
  obtain ⟨a,b,first,second,⟨p⟩⟩ := ok
  exact ⟨a,b,first,second,⟨p.toPair⟩⟩

structure Allocation where
  path : Nat
  id : Nat
  reference : Nat
  native : Nat

def Library.slots {a : ByteArray} (l : Library a) (id delta : Nat) : List Module :=
  if l.tls then [Local.place l.module id delta] else []

inductive Allocated (fs : Files) (delta : Allocation → Nat) :
    List Allocation → List Module → Prop where
  | nil : Allocated fs delta [] []
  | cons {k : Allocation} {a : ByteArray} {ks ms} (lib : Library a) :
      fs k.path = some a → Allocated fs delta ks ms →
      Allocated fs delta (k :: ks) (lib.slots k.id (delta k) ++ ms)

theorem Allocated.unique {fs : Files} {delta : Allocation → Nat} {ks xs ys}
    (left : Allocated fs delta ks xs) (right : Allocated fs delta ks ys) : xs = ys := by
  induction left generalizing ys with
  | nil => cases right; rfl
  | cons lib first _ ih =>
    cases right with
    | cons other second rest =>
      cases Option.some.inj (first.symm.trans second)
      rw [lib.unique other,ih rest]

structure Storage (l r : Files) (ks : List Allocation) where
  left : List Module
  right : List Module
  first : Allocated l Allocation.reference ks left
  second : Allocated r Allocation.native ks right
  matching : Local.Matches left right

variable {l r : Files} {ks : List Allocation}

theorem allocate (available : ∀ k ∈ ks, Signed l r k.path) : Nonempty (Storage l r ks) := by
  induction ks with
  | nil => exact ⟨[],[],.nil,.nil,fun _ => rfl⟩
  | cons k ks ih =>
    obtain ⟨a,b,first,second,⟨p⟩⟩ := available k List.mem_cons_self
    obtain ⟨rest⟩ := ih (fun j mem => available j (List.mem_cons_of_mem _ mem))
    refine ⟨_,_,.cons p.left first rest.first,.cons p.right second rest.second,
      Local.Matches.append ?_ rest.matching⟩
    unfold Library.slots
    rw [← p.storage.1]
    split
    · exact (p.storage.2 ‹_›).2.2.place _ _ _
    · intro n; rfl

theorem Storage.lookup (m : Storage l r ks) {xs ys us vs : List Module}
    (pre : Local.Matches xs ys) (post : Local.Matches us vs) (n : NameBytes) :
    (Tls.lookup (xs ++ m.left ++ us) n).map Local.key =
      (Tls.lookup (ys ++ m.right ++ vs) n).map Local.key :=
  ((pre.append m.matching).append post).lookup n

end LinkHistoryLookup
