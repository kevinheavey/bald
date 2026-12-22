import DynNamespaceResident

/-! RTLD_NEXT follows the loader chain even after a shared dependency
acquires another local scope. The original breadth-first order fixes the
first requester. A later mapping of that name cannot replace it. -/
namespace Relr.Dynamic.Namespace.Lookup

variable {c : Catalog} {st : State c} {origin : Group c} {f p : Frame c}

def requests (c : Catalog) (child candidate : NameBytes) :=
  c.files.any fun o => o.node.soname == candidate && o.node.needed.contains child

def opener (origin : Group c) (key : NameBytes) :=
  (origin.order.take (origin.order.idxOf key)).find? (requests c key)

def parent (st : State c) (origin : Group c) (f : Frame c) : Option (Frame c) :=
  (opener origin f.key).bind fun key => (st.get key).bind fun old =>
  if old.generation = f.generation then some old else none

theorem parent_iff : parent st origin f = some p ↔
    opener origin f.key = some p.key ∧ st.get p.key = some p ∧ p.generation = f.generation := by
  constructor
  · simp only [parent,Option.bind_eq_some_iff]
    rintro ⟨key,first,old,hit,h⟩
    split at h <;> try contradiction
    cases h
    have named : p.key = key := by simpa using List.find?_some hit
    exact ⟨named.symm ▸ first,named.symm ▸ hit,by assumption⟩
  · rintro ⟨first,hit,same⟩
    simp [parent,first,hit,same]

theorem parent_first (hit : parent st origin f = some p) :
    origin.order.idxOf p.key < origin.order.idxOf f.key ∧
    (∃ o ∈ c.files, o.node.soname = p.key ∧ f.key ∈ o.node.needed) ∧
    ∃ before after, origin.order.take (origin.order.idxOf f.key) = before ++ p.key::after ∧
      ∀ k ∈ before, requests c f.key k = false := by
  have first := (parent_iff.mp hit).1
  obtain ⟨i,hi,eq⟩ := List.mem_take_iff_getElem.mp (List.mem_of_find?_eq_some first)
  obtain ⟨needs,prior⟩ := List.find?_eq_some_iff_append.mp first
  refine ⟨?_,by simpa [requests] using needs,by simpa using prior⟩
  rw [← eq,origin.exact.unique.idxOf_getElem]
  omega

def top (st : State c) (origin : Group c) (f : Frame c) : Frame c :=
  match _h : parent st origin f with
  | none => f
  | some p => top st origin p
termination_by origin.order.idxOf f.key
decreasing_by exact (parent_first _h).1

theorem top_live (mem : f ∈ st.frames) :
    top st origin f ∈ st.frames ∧ (top st origin f).generation = f.generation ∧
    parent st origin (top st origin f) = none := by
  fun_induction top st origin f with
  | case1 _ none => exact ⟨mem,rfl,none⟩
  | case2 _ p hit ih =>
    obtain ⟨_,found,same⟩ := parent_iff.mp hit
    obtain ⟨live,gen,stop⟩ := ih (List.mem_of_find?_eq_some found)
    exact ⟨live,gen.trans same,stop⟩

/-- A startup root also sees subsequent RTLD_GLOBAL additions. -/
def loader (st : State c) (f : Frame c) :=
  let root := top st f.origin f
  if st.startup == some root.key then st.globals else root.home.order

end Relr.Dynamic.Namespace.Lookup
