import BaldJoinLayout
import RunPacking

/-! The field `linked` of `BaldStage.Addressed`: the records of a SHF_LINK_ORDER section follow the sections
that they describe. Bald sorts them by the offset if they all describe one output section, and otherwise by address. -/
open Aeneas Aeneas.Std Result
namespace LinkedOrder
open BaldStage LinkReference LinkObjects LinkPlan

variable {d : Demand} {raw : List ByteArray} {m : Match} {σ : Type} [bald_output_apply_types.Foreign σ] {b : Binding σ} {s : Sections} {a : Addresses}
  {t : Target} {g : Plan} {sizes : List Nat}

/-- Two records of one name, neither of them empty. -/
def Peers (g : Plan) (t : Target) (p q : Part) : Prop :=
  p ∈ (g.cut t).parts ∧ q ∈ (g.cut t).parts ∧ p.name = q.name ∧ 0 < p.size ∧ 0 < q.size

/-- The order of the sort: `rank`, then `offset`. -/
def Before (x y : Nat × Nat) : Prop := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2

/-- The key by which Bald sorts the records follows the addresses of what they describe. `key` is by the number of what is described. -/
def Climbs (g : Plan) (a : Addresses) (t : Target) (key : Nat → Nat × Nat) : Prop :=
  ∀ p q, Peers g t p q → ∀ o ∈ p.block.linkOrder, ∀ r ∈ q.block.linkOrder,
    (atId (g.layout a t) o).address < (atId (g.layout a t) r).address → Before (key o) (key r)

/-- What the sort gives. Records of one name go to one output section, in the order of what they describe. -/
def Sorted (g : Plan) (t : Target) (key : Nat → Nat × Nat) : Prop :=
  ∀ p q, Peers g t p q → ∀ o ∈ p.block.linkOrder, ∀ r ∈ q.block.linkOrder, Before (key o) (key r) → Ahead g p q

/-- One line of the sort: its key, and the room that the record takes. -/
structure Row where
  /-- The record describes something. The others come before or after all of these. -/
  linked : Bool
  rank : Nat
  offset : Nat
  item : RunPacking.Item

/-- The records of an output section are in the order of their keys, and packed one after the other. -/
structure Packed (g : Plan) (t : Target) (key : Nat → Nat × Nat) (k : Nat) (rows : List Row) : Prop where
  sorted : rows.Pairwise fun x y => x.linked = true → y.linked = true → x.rank < y.rank ∨ x.rank = y.rank ∧ x.offset ≤ y.offset
  aligned : ∀ x ∈ rows.map Row.item, 0 < x.align
  rows : ∀ p ∈ (g.cut t).parts, 0 < p.size → (g.place p.block.id).1 = k → ∀ o ∈ p.block.linkOrder, ∃ (i : Nat) (x : Row),
    rows[i]? = some x ∧ x.linked = true ∧ (x.rank,x.offset) = key o ∧ p.size ≤ x.item.room ∧
    (RunPacking.pack 0 (rows.map Row.item)).1[i]? = some (g.place p.block.id).2

theorem sorted {key : Nat → Nat × Nat}
    (one : ∀ p q, Peers g t p q → p.block.linkOrder.isSome → q.block.linkOrder.isSome → (g.place p.block.id).1 = (g.place q.block.id).1)
    (rows : Nat → List Row) (packed : ∀ k, Packed g t key k (rows k)) : Sorted g t key := by
  intro p q peers o eo r er less
  have same := one p q peers (Option.isSome_iff_exists.mpr ⟨o,eo⟩) (Option.isSome_iff_exists.mpr ⟨r,er⟩)
  refine ⟨same,?_⟩
  have P := packed (g.place q.block.id).1
  obtain ⟨i,x,fx,lx,kx,sx,px⟩ := P.rows p peers.1 peers.2.2.2.1 same o eo
  obtain ⟨j,y,fy,ly,ky,sy,py⟩ := P.rows q peers.2.1 peers.2.2.2.2 rfl r er
  rw [← kx,← ky] at less
  unfold Before at less
  simp only at less
  generalize rows (g.place q.block.id).1 = l at *
  obtain ⟨hi,vi⟩ := List.getElem?_eq_some_iff.mp fx
  obtain ⟨hj,vj⟩ := List.getElem?_eq_some_iff.mp fy
  have lt : i < j := by
    rcases Nat.lt_trichotomy i j with h|h|h
    · exact h
    · subst h
      obtain rfl := vi.symm.trans vj
      omega
    · have := List.pairwise_iff_getElem.mp P.sorted j i hj hi h
      rw [vi,vj] at this
      have := this ly lx
      omega
  have ordered := List.pairwise_iff_getElem.mp (RunPacking.pack_ordered 0 (l.map Row.item) P.aligned)
  obtain ⟨ni,wi⟩ := List.getElem?_eq_some_iff.mp px
  obtain ⟨nj,wj⟩ := List.getElem?_eq_some_iff.mp py
  have := ordered i j (by simp only [List.length_zip,List.length_map]; omega) (by simp only [List.length_zip,List.length_map]; omega) lt
  simp only [List.getElem_zip,List.getElem_map,vi,wi,wj] at this
  omega

#print axioms sorted

/-- The addresses keep what the order gave the output sections, apart from more size. -/
def Same (s : Sections) (a : Addresses) : Prop :=
  a.outputs.length = s.outputs.length ∧ ∀ (k : Nat) o o', s.outputs[k]? = some o → a.outputs[k]? = some o' →
    o'.flags = o.flags ∧ o'.sh_type = o.sh_type ∧ o.size.val ≤ o'.size.val ∧ max 1 o.align.val ∣ max 1 o'.align.val

/-- Where a part lies. -/
theorem lies (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g) (same : Same s a) {p : Part} (mem : p ∈ g.parts t) :
    ∃ o, a.outputs[(g.place p.block.id).1]? = some o ∧
      (g.place p.block.id).2 + p.size ≤ o.size.val ∧
      (atId (g.layout a t) p.block.id).address = o.addr.val + (g.place p.block.id).2 := by
  obtain ⟨⟨o,here,inside,-⟩⟩ := fits arranged merged mem
  obtain ⟨n,-⟩ := List.getElem?_eq_some_iff.mp here
  have n' : (g.place p.block.id).1 < a.outputs.length := same.1 ▸ n
  have found := List.getElem?_eq_getElem n'
  refine ⟨_,found,Nat.le_trans inside (same.2 _ _ _ here found).2.2.1,?_⟩
  rw [at_part merged mem]
  unfold Plan.base
  rw [found]

/-- Records that all describe one output section go by the offset there, whatever its rank. -/
theorem climbs_alone (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g) (same : Same s a) {key : Nat → Nat × Nat}
    (kept : ∀ p ∈ (g.cut t).parts, ∀ o ∈ p.block.linkOrder, ∃ q ∈ g.parts t, q.block.id = o)
    (alone : ∀ p q, Peers g t p q → ∀ o ∈ p.block.linkOrder, ∀ r ∈ q.block.linkOrder, (g.place o).1 = (g.place r).1 ∧
      (key o).1 = (key r).1 ∧ (key o).2 = (g.place o).2 ∧ (key r).2 = (g.place r).2) : Climbs g a t key := by
  intro p q peers o eo r er lt
  obtain ⟨one,k1,k2,k3⟩ := alone p q peers o eo r er
  obtain ⟨x,mx,rfl⟩ := kept p peers.1 o eo
  obtain ⟨y,my,rfl⟩ := kept q peers.2.1 r er
  obtain ⟨u,hu,-,au⟩ := lies arranged merged same mx
  obtain ⟨v,hv,-,av⟩ := lies arranged merged same my
  rw [one] at hu
  obtain rfl := Option.some.inj (hu.symm.trans hv)
  exact .inr ⟨k1,by omega⟩

/-- Otherwise they go by the address itself. -/
theorem climbs_addressed (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g) (same : Same s a) {key : Nat → Nat × Nat}
    (kept : ∀ p ∈ (g.cut t).parts, ∀ o ∈ p.block.linkOrder, ∃ q ∈ g.parts t, q.block.id = o)
    (addressed : ∀ p ∈ (g.cut t).parts, ∀ o ∈ p.block.linkOrder, ∀ u, a.outputs[(g.place o).1]? = some u →
      (key o).1 = u.addr.val + (g.place o).2) : Climbs g a t key := by
  intro p q peers o eo r er lt
  obtain ⟨x,mx,rfl⟩ := kept p peers.1 o eo
  obtain ⟨y,my,rfl⟩ := kept q peers.2.1 r er
  obtain ⟨u,hu,-,au⟩ := lies arranged merged same mx
  obtain ⟨v,hv,-,av⟩ := lies arranged merged same my
  have := addressed p peers.1 _ eo u hu
  have := addressed q peers.2.1 _ er v hv
  exact .inl (by omega)

#print axioms climbs_alone
#print axioms climbs_addressed

/-- The field `linked`. -/
theorem linked (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g) (same : Same s a) {key : Nat → Nat × Nat}
    (climbs : Climbs g a t key) (sorted : Sorted g t key) : Order.Linked (g.cut t) (g.layout a t) := by
  intro p mp o eo q mq r er name_ lt
  by_cases zp : p.size = 0
  · exact .inl zp
  by_cases zq : q.size = 0
  · exact .inr (.inl zq)
  refine .inr (.inr ?_)
  have peers : Peers g t p q := ⟨mp,mq,name_,by omega,by omega⟩
  obtain ⟨one,before_⟩ := sorted p q peers o eo r er (climbs p q peers o eo r er lt)
  obtain ⟨w,hw,-,aw⟩ := lies arranged merged same (List.mem_append_left _ mp)
  obtain ⟨z,hz,-,az⟩ := lies arranged merged same (List.mem_append_left _ mq)
  rw [one] at hw
  obtain rfl := Option.some.inj (hw.symm.trans hz)
  rw [aw,az]
  omega

#print axioms linked
end LinkedOrder
