import BaldJoinLayout
import RunPacking

/-! The field `linked` of `BaldStage.Addressed`: the records of a SHF_LINK_ORDER section follow the sections
that they describe. Bald sorts them by the output section of what they describe, then by the offset there. -/
open Aeneas Aeneas.Std Result
namespace LinkedOrder
open BaldStage LinkReference LinkObjects LinkPlan

variable {d : Demand} {raw : List ByteArray} {m : Match} {σ : Type} [bald_output_apply_types.Foreign σ] {b : Binding σ} {s : Sections} {a : Addresses}
  {t : Target} {g : Plan} {sizes : List Nat}

/-- The rank by which Bald sorts output sections here follows their addresses. -/
def Climbs (a : Addresses) (rank : Nat → Nat) : Prop :=
  ∀ (i j : Nat) o o', a.outputs[i]? = some o → a.outputs[j]? = some o' → rank i < rank j →
    o.addr.val + o.size.val ≤ o'.addr.val

/-- Two records of one name, neither of them empty. -/
def Peers (g : Plan) (t : Target) (p q : Part) : Prop :=
  p ∈ (g.cut t).parts ∧ q ∈ (g.cut t).parts ∧ p.name = q.name ∧ 0 < p.size ∧ 0 < q.size

/-- What the sort gives. Records of one name go to one output section, in the order of what they describe. The link keeps
what a record describes. -/
structure Sorted (g : Plan) (t : Target) (rank : Nat → Nat) : Prop where
  kept : ∀ p ∈ (g.cut t).parts, ∀ o ∈ p.block.linkOrder, ∃ q ∈ g.parts t, q.block.id = o
  order : ∀ p q, Peers g t p q → ∀ o ∈ p.block.linkOrder, ∀ r ∈ q.block.linkOrder,
    rank (g.place o).1 < rank (g.place r).1 ∨ (g.place o).1 = (g.place r).1 ∧ (g.place o).2 < (g.place r).2 → Ahead g p q
  /-- If all of them describe one output section, any rank will do. -/
  own : ∀ p q, Peers g t p q → ∀ o ∈ p.block.linkOrder, ∀ r ∈ q.block.linkOrder,
    rank (g.place o).1 = rank (g.place r).1 → (g.place o).1 = (g.place r).1

/-- One line of the sort: its key, and the room that the record takes. -/
structure Row where
  /-- The record describes something. The others come before or after all of these. -/
  linked : Bool
  rank : Nat
  offset : Nat
  item : RunPacking.Item

/-- The records of an output section are in the order of their keys, and packed one after the other. -/
structure Packed (g : Plan) (t : Target) (rank : Nat → Nat) (k : Nat) (rows : List Row) : Prop where
  sorted : rows.Pairwise fun x y => x.linked = true → y.linked = true → x.rank < y.rank ∨ x.rank = y.rank ∧ x.offset ≤ y.offset
  aligned : ∀ x ∈ rows.map Row.item, 0 < x.align
  rows : ∀ p ∈ (g.cut t).parts, 0 < p.size → (g.place p.block.id).1 = k → ∀ o ∈ p.block.linkOrder, ∃ (i : Nat) (x : Row),
    rows[i]? = some x ∧ x.linked = true ∧ x.rank = rank (g.place o).1 ∧ x.offset = (g.place o).2 ∧ p.size ≤ x.item.room ∧
    (RunPacking.pack 0 (rows.map Row.item)).1[i]? = some (g.place p.block.id).2

theorem sorted {rank : Nat → Nat} (kept : ∀ p ∈ (g.cut t).parts, ∀ o ∈ p.block.linkOrder, ∃ q ∈ g.parts t, q.block.id = o)
    (own : ∀ p q, Peers g t p q → ∀ o ∈ p.block.linkOrder, ∀ r ∈ q.block.linkOrder,
      rank (g.place o).1 = rank (g.place r).1 → (g.place o).1 = (g.place r).1)
    (one : ∀ p q, Peers g t p q → p.block.linkOrder.isSome → q.block.linkOrder.isSome → (g.place p.block.id).1 = (g.place q.block.id).1)
    (rows : Nat → List Row) (packed : ∀ k, Packed g t rank k (rows k)) : Sorted g t rank where
  kept := kept
  own := own
  order p q peers o eo r er less := by
    have same := one p q peers (Option.isSome_iff_exists.mpr ⟨o,eo⟩) (Option.isSome_iff_exists.mpr ⟨r,er⟩)
    refine ⟨same,?_⟩
    have P := packed (g.place q.block.id).1
    obtain ⟨i,x,fx,lx,rx,ox,sx,px⟩ := P.rows p peers.1 peers.2.2.2.1 same o eo
    obtain ⟨j,y,fy,ly,ry,oy,sy,py⟩ := P.rows q peers.2.1 peers.2.2.2.2 rfl r er
    generalize rows (g.place q.block.id).1 = l at *
    obtain ⟨hi,vi⟩ := List.getElem?_eq_some_iff.mp fx
    obtain ⟨hj,vj⟩ := List.getElem?_eq_some_iff.mp fy
    have key : rank (g.place o).1 < rank (g.place r).1 ∨ rank (g.place o).1 = rank (g.place r).1 ∧ (g.place o).2 < (g.place r).2 := by
      rcases less with h|⟨h,h'⟩
      · exact .inl h
      · exact .inr ⟨by rw [h],h'⟩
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

/-- The field `linked`. -/
theorem linked (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g) {rank : Nat → Nat}
    (same : a.outputs.length = s.outputs.length ∧ ∀ (k : Nat) o o', s.outputs[k]? = some o → a.outputs[k]? = some o' →
      o'.flags = o.flags ∧ o'.sh_type = o.sh_type ∧ o.size.val ≤ o'.size.val ∧ max 1 o.align.val ∣ max 1 o'.align.val)
    (climbs : Climbs a rank) (sorted : Sorted g t rank) : Order.Linked (g.cut t) (g.layout a t) := by
  -- Where a part lies.
  have at_ {p : Part} (mem : p ∈ g.parts t) : ∃ o, a.outputs[(g.place p.block.id).1]? = some o ∧
      (g.place p.block.id).2 + p.size ≤ o.size.val ∧
      (atId (g.layout a t) p.block.id).address = o.addr.val + (g.place p.block.id).2 := by
    obtain ⟨⟨o,here,inside,-⟩⟩ := fits arranged merged mem
    obtain ⟨n,-⟩ := List.getElem?_eq_some_iff.mp here
    have found : a.outputs[(g.place p.block.id).1]? = some a.outputs[(g.place p.block.id).1] :=
      List.getElem?_eq_getElem (same.1 ▸ n)
    refine ⟨_,found,Nat.le_trans inside (same.2 _ _ _ here found).2.2.1,?_⟩
    rw [at_part merged mem]
    unfold Plan.base
    rw [found]
  intro p mp o eo q mq r er name_ lt
  by_cases zp : p.size = 0
  · exact .inl zp
  by_cases zq : q.size = 0
  · exact .inr (.inl zq)
  refine .inr (.inr ?_)
  obtain ⟨x,mx,rfl⟩ := sorted.kept p mp o eo
  obtain ⟨y,my,rfl⟩ := sorted.kept q mq r er
  obtain ⟨u,hu,iu,au⟩ := at_ mx
  obtain ⟨v,hv,iv,av⟩ := at_ my
  rw [au,av] at lt
  obtain ⟨one,before_⟩ : Ahead g p q := by
    refine sorted.order p q ⟨mp,mq,name_,by omega,by omega⟩ _ eo _ er ?_
    by_cases e : (g.place x.block.id).1 = (g.place y.block.id).1
    · rw [e] at hu
      obtain rfl := Option.some.inj (hu.symm.trans hv)
      exact .inr ⟨e,by omega⟩
    · rcases Nat.lt_trichotomy (rank (g.place x.block.id).1) (rank (g.place y.block.id).1) with l|l|l
      · exact .inl l
      · exact absurd (sorted.own p q ⟨mp,mq,name_,by omega,by omega⟩ _ eo _ er l) e
      · have := climbs _ _ _ _ hv hu l
        omega
  obtain ⟨w,hw,-,aw⟩ := at_ (List.mem_append_left _ mp)
  obtain ⟨z,hz,-,az⟩ := at_ (List.mem_append_left _ mq)
  rw [one] at hw
  obtain rfl := Option.some.inj (hw.symm.trans hz)
  rw [aw,az]
  omega

#print axioms linked
end LinkedOrder
