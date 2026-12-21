import Std.Data.HashMap.Lemmas

/-! String table positions for the ELF directory. Keep the byte string
and the first-occurrence rule even when output names repeat. -/
namespace LinkReference

abbrev Name := List Nat

def offset (name : Name) : List Name → Nat
  | [] => 1
  | n :: ns => if n == name then 1 else n.length + 1 + offset name ns

/-- Index zero in either table denotes the empty name. -/
def nameOffset (name : Name) (names : List Name) :=
  if name.isEmpty then 0 else offset name names

namespace NameIndex
open Std

abbrev Table := HashMap Name Nat

def scan : List Name → Table → Nat → Table × Nat
  | [], t, pos => (t,pos+1)
  | n::ns, t, pos => scan ns (t.insertIfNew n (pos+1)) (pos + (n.length+1))

private theorem first (name : Name) (names : List Name) (t : Table) (pos : Nat) :
    let r := scan names t pos
    r.1.getD name r.2 = t.getD name (pos + offset name names) := by
  induction names generalizing t pos with
  | nil => rfl
  | cons n ns ih =>
    simp only [scan,ih,HashMap.getD_insertIfNew,offset]
    by_cases e : n = name
    · subst n
      cases h : t[name]? <;> simp [HashMap.getD_eq_getD_getElem?,HashMap.mem_iff_isSome_getElem?,h]
    · simp [e,Nat.add_assoc]

/-- Construct the lookup once per table. Keeping it in a record avoids
eta expansion that would rebuild the index at every call. -/
structure Resolver where
  find : Name → Nat

def lookup (names : List Name) : Resolver := ⟨fun n => nameOffset n names⟩

def indexed (names : List Name) : Resolver :=
  let r := scan names ∅ 0
  ⟨fun n => if n.isEmpty then 0 else r.1.getD n r.2⟩

/-- Applies to every name, including an empty name, repeated spellings
and the sentinel just after the table for a missing nonempty name. -/
@[csimp] theorem compiled : lookup = indexed := by
  funext names
  unfold lookup indexed
  congr 1
  funext n
  simp only [nameOffset,first,HashMap.getD_empty,Nat.zero_add]

end NameIndex
end LinkReference
