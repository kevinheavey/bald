import ImageStageJoin

/-! The address condition of Case.conditions depends only on the section
numbering and the placement rows. Rows may omit atoms and arrive in any order. -/
namespace SystemLink.Stages.DriverBaseIndex
open Std Meaning

def key (p : Selection) (i : Nat) : Section :=
  (p.atoms[i]!.file,p.atoms[i]!.data.index)

/-- Even an unplaced atom must not alias a placed one's key: present
scans the entire selection. Addresses themselves need not be distinct. -/
structure Indexed (p : Selection) (rows : List (Nat × Nat)) : Prop where
  distinct : ((List.range p.atoms.size).map (key p)).Nodup
  once : (rows.map Prod.fst).Nodup
  small : ∀ r ∈ rows, r.1 < p.atoms.size

variable {p : Selection} {rows : List (Nat × Nat)} {c : Case}

theorem Indexed.same (h : Indexed p rows) {i j : Nat}
    (hi : i < p.atoms.size) (hj : j < p.atoms.size) (eq : key p i = key p j) : i = j := by
  refine (List.Nodup.getElem?_inj (by simpa using hi) h.distinct).mp ?_
  simp only [List.getElem?_map,List.getElem?_range hi,List.getElem?_range hj,Option.map_some]
  exact congrArg some eq

private theorem unique (h : Indexed p rows) :
    (rows.map fun r => (key p r.1,r.2)).Pairwise fun a b => (a.1 == b.1) = false := by
  rw [List.pairwise_map]
  refine (List.pairwise_map.mp h.once).imp_of_mem fun {r t} mr mt ne => ?_
  exact beq_eq_false_iff_ne.mpr fun e => ne (h.same (h.small r mr) (h.small t mt) e)

/-- Exact domain and values, including queries for keys outside the selection. -/
theorem Indexed.lookup (h : Indexed p rows) (s : Section) (a : Nat) :
    (bases p rows)[s]? = some a ↔ ∃ i, (i,a) ∈ rows ∧ key p i = s := by
  have get (i b : Nat) (mem : (i,b) ∈ rows) : (bases p rows)[key p i]? = some b :=
    HashMap.getElem?_ofList_of_mem (k := key p i) (by simp) (unique h)
      (List.mem_map.mpr ⟨(i,b),mem,rfl⟩)
  constructor
  · intro found
    obtain ⟨hit,_⟩ := HashMap.getElem?_eq_some_iff.mp found
    unfold bases at hit
    rw [HashMap.mem_ofList,List.contains_eq_mem,decide_eq_true_eq,List.map_map] at hit
    obtain ⟨⟨i,b⟩,mem,rfl⟩ := List.mem_map.mp hit
    have eq := Option.some.inj ((get i b mem).symm.trans found)
    exact ⟨i,eq ▸ mem,rfl⟩
  · rintro ⟨i,mem,rfl⟩
    exact get i a mem

theorem present (h : Indexed c.program rows) (base : c.places.base.Equiv (bases c.program rows))
    {i a : Nat} : (i,a) ∈ c.present ↔ (i,a) ∈ rows := by
  unfold Case.present
  simp only [base.getElem?_eq,List.mem_filterMap,List.mem_range,Option.map_eq_some_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨j,lt,b,found,rfl,rfl⟩
    obtain ⟨k,mem,eq⟩ := (h.lookup _ _).mp found
    exact h.same (h.small _ mem) lt eq ▸ mem
  · exact fun mem => ⟨i,h.small _ mem,a,(h.lookup _ _).mpr ⟨i,mem,rfl⟩,rfl,rfl⟩

theorem coverage (h : Indexed c.program rows) (base : c.places.base.Equiv (bases c.program rows)) :
    c.present.Perm rows := by
  have nd : c.present.Nodup := by
    unfold Case.present List.Nodup
    rw [List.pairwise_filterMap]
    refine List.nodup_range.imp fun {i j} ne s hs t ht => ?_
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp ht
    exact fun eq => ne (congrArg Prod.fst eq)
  exact (List.perm_ext_iff_of_nodup nd
    ((List.pairwise_map.mp h.once).imp fun ne e => ne (congrArg Prod.fst e))).mpr fun _ => present h base

theorem listed (h : Indexed c.program rows) (base : c.places.base.Equiv (bases c.program rows)) :
    c.listed = true := by
  unfold Case.listed
  rw [beq_iff_eq,(coverage h base).length_eq,base.size_eq]
  exact (HashMap.size_ofList (unique h)).trans (List.length_map ..) |>.symm

/-- Install the concrete index while preserving all other choices. -/
def install (p : Selection) (rows : List (Nat × Nat)) (w : Places) : Places :=
  {w with base := bases p rows}

theorem addresses (h : Indexed p rows) (w : Places) (f : File) :
    let c : Case := ⟨p,install p rows w,f⟩
    c.conditions[1]? = some ("addresses",true) ∧ c.present.Perm rows := by
  let c : Case := ⟨p,install p rows w,f⟩
  change some ("addresses",c.listed) = _ ∧ _
  rw [listed (c := c) h (.refl _)]
  exact ⟨rfl,coverage (c := c) h (.refl _)⟩

#print axioms Indexed.lookup
#print axioms present
#print axioms coverage
#print axioms listed
#print axioms addresses
end SystemLink.Stages.DriverBaseIndex
