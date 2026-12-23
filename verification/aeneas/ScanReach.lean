import ResolveScanOrder
import Straight

/-! Which provider of a name GNU ld's archive scan reaches first. Each
input has a rank: an archive's members share one, and so do the inputs of
a group. From the file with the reference the scan goes through the rest
of its archive and of its group, then around to the start of the group,
then on to later inputs. What it has passed for good comes last. -/
open Aeneas Aeneas.Std Result bald_resolve_scan_order
namespace ScanReach

def rankOf (o : ScanOrder) (i : Nat) : Nat := (o.rank.val[i]?.map (·.val)).getD 0
def startOf (o : ScanOrder) (i : Nat) : Nat := (o.start.val[i]?.map (·.val)).getD 0

/-- In the same group and ahead of the scan, or in the archive that it is in.
GNU ld goes through one archive until it extracts nothing. -/
def Ahead (o : ScanOrder) (i r : Nat) : Prop :=
  rankOf o i = rankOf o r ∧ (r ≤ i ∨ startOf o i = startOf o r)

instance (o i r) : Decidable (Ahead o i r) := by unfold Ahead; infer_instance

/-- The inputs in the order in which the scan reaches them from input `r`. -/
def visits (o : ScanOrder) (r : Nat) : List Nat :=
  let all := List.range o.rank.val.length
  all.filter (fun i => Ahead o i r) ++
    all.filter (fun i => rankOf o i = rankOf o r ∧ ¬Ahead o i r) ++
    all.filter (fun i => rankOf o r < rankOf o i) ++
    all.filter (fun i => rankOf o i < rankOf o r)

/-- `i` comes before `j` in the scan. -/
def Before (l : List Nat) (i j : Nat) : Prop := ∃ a b, l = a ++ j :: b ∧ i ∈ a

/-- The tables have one entry for each input. -/
structure Sized (o : ScanOrder) : Prop where
  same : o.start.val.length = o.rank.val.length

theorem read (v : alloc.vec.Vec Std.U32) (i : Std.Usize) (h : i.val < v.val.length) :
    ∃ x, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i = ok x ∧
      x.val = (v.val[i.val]?.map (·.val)).getD 0 := by
  obtain ⟨x,run,eq⟩ := Straight.result (alloc.vec.Vec.index_usize_spec v i h)
  exact ⟨x,run,by simp [List.getElem?_eq_getElem h,eq]⟩

def group (o : ScanOrder) (i r : Nat) : Nat :=
  if rankOf o i = rankOf o r then if Ahead o i r then 0 else 1 else if rankOf o r < rankOf o i then 2 else 3

theorem key_value (o : ScanOrder) (size : Sized o) (gnu : o.lld = false) (i r : Std.Usize)
    (hi : i.val < o.rank.val.length) (hr : r.val < o.rank.val.length) :
    ∃ c : Std.U8, ScanOrder.key o i r = ok (c,i) ∧ c.val = group o i.val r.val := by
  obtain ⟨x,read1,ex⟩ := read o.rank i hi
  obtain ⟨y,read2,ey⟩ := read o.rank r hr
  obtain ⟨s,read3,es⟩ := read o.start i (size.same ▸ hi)
  obtain ⟨t,read4,et⟩ := read o.start r (size.same ▸ hr)
  have same : x = y ↔ rankOf o i.val = rankOf o r.val := by
    unfold rankOf; rw [← ex,← ey]; exact UScalar.eq_equiv x y
  have start : s = t ↔ startOf o i.val = startOf o r.val := by
    unfold startOf; rw [← es,← et]; exact UScalar.eq_equiv s t
  have more : x > y ↔ rankOf o r.val < rankOf o i.val := by unfold rankOf; rw [← ex,← ey]; exact Iff.rfl
  have ahead : i ≥ r ↔ r.val ≤ i.val := Iff.rfl
  unfold ScanOrder.key group Ahead
  simp only [gnu,read1,read2,read3,read4,bind_ok,Bool.false_eq_true,ite_false,same,start,more,ahead]
  split_ifs <;> first | (exfalso; tauto) | exact ⟨_,rfl,by simp⟩

/-- What a smaller key means. -/
def Less (o : ScanOrder) (r i j : Nat) : Prop := group o i r < group o j r ∨ (group o i r = group o j r ∧ i < j)

theorem visits_mem (o : ScanOrder) (r i : Nat) : i ∈ visits o r ↔ i < o.rank.val.length := by
  simp only [visits,List.mem_append,List.mem_filter,List.mem_range,decide_eq_true_eq]
  have := @Classical.em (Ahead o i r)
  have := Nat.lt_trichotomy (rankOf o i) (rankOf o r)
  tauto

theorem visits_order (o : ScanOrder) (r : Nat) : (visits o r).Pairwise (Less o r) := by
  have part (p : Nat → Bool) (c : Nat) (is : ∀ i, p i = true → group o i r = c) :
      ((List.range o.rank.val.length).filter p).Pairwise (Less o r) := by
    refine (List.Pairwise.filter p List.pairwise_lt_range).imp_of_mem fun {i j} hi hj lt => .inr ⟨?_,lt⟩
    rw [is i (List.mem_filter.mp hi).2,is j (List.mem_filter.mp hj).2]
  have g0 : ∀ i, decide (Ahead o i r) = true → group o i r = 0 := by
    intro i h; have h := of_decide_eq_true h; simp [group,h,h.1]
  have g1 : ∀ i, decide (rankOf o i = rankOf o r ∧ ¬Ahead o i r) = true → group o i r = 1 := by
    intro i h; have h := of_decide_eq_true h; simp [group,h]
  have g2 : ∀ i, decide (rankOf o r < rankOf o i) = true → group o i r = 2 := by
    intro i h; have h := of_decide_eq_true h; simp [group,h,Nat.ne_of_gt h]
  have g3 : ∀ i, decide (rankOf o i < rankOf o r) = true → group o i r = 3 := by
    intro i h; have h := of_decide_eq_true h; simp [group,Nat.ne_of_lt h,Nat.not_lt.mpr (Nat.le_of_lt h)]
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨part _ 0 g0,part _ 1 g1,?_⟩,
    part _ 2 g2,?_⟩,part _ 3 g3,?_⟩
  · intro i hi j hj
    exact .inl (by rw [g0 i (List.mem_filter.mp hi).2,g1 j (List.mem_filter.mp hj).2]; decide)
  · intro i hi j hj
    rw [Less,g2 j (List.mem_filter.mp hj).2]
    rcases List.mem_append.mp hi with h | h
    · exact .inl (by rw [g0 i (List.mem_filter.mp h).2]; decide)
    · exact .inl (by rw [g1 i (List.mem_filter.mp h).2]; decide)
  · intro i hi j hj
    rw [Less,g3 j (List.mem_filter.mp hj).2]
    rcases List.mem_append.mp hi with h | h
    · rcases List.mem_append.mp h with h | h
      · exact .inl (by rw [g0 i (List.mem_filter.mp h).2]; decide)
      · exact .inl (by rw [g1 i (List.mem_filter.mp h).2]; decide)
    · exact .inl (by rw [g2 i (List.mem_filter.mp h).2]; decide)

theorem less_before (o : ScanOrder) (r i j : Nat) (hi : i < o.rank.val.length) (hj : j < o.rank.val.length) :
    Less o r i j ↔ Before (visits o r) i j := by
  have order := visits_order o r
  constructor
  · intro less
    obtain ⟨a,b,eq⟩ := List.append_of_mem ((visits_mem o r j).mpr hj)
    refine ⟨a,b,eq,?_⟩
    have mem := (visits_mem o r i).mpr hi
    rw [eq] at mem order
    rcases List.mem_append.mp mem with h | h
    · exact h
    · rcases List.mem_cons.mp h with h | h
      · subst h; unfold Less at less; omega
      · have back := (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 i h
        unfold Less at less back; omega
  · rintro ⟨a,b,eq,mem⟩
    rw [eq] at order
    exact (List.pairwise_append.mp order).2.2 i mem j (by simp)

/-- One input has a smaller key than another exactly when the scan
reaches it first. -/
theorem key_order (o : ScanOrder) (size : Sized o) (gnu : o.lld = false) (i j r : Std.Usize)
    (hi : i.val < o.rank.val.length) (hj : j.val < o.rank.val.length) (hr : r.val < o.rank.val.length) :
    ∃ c d : Std.U8, ScanOrder.key o i r = ok (c,i) ∧ ScanOrder.key o j r = ok (d,j) ∧
      ((c.val < d.val ∨ (c.val = d.val ∧ i.val < j.val)) ↔ Before (visits o r.val) i.val j.val) := by
  obtain ⟨c,first,ec⟩ := key_value o size gnu i r hi hr
  obtain ⟨d,second,ed⟩ := key_value o size gnu j r hj hr
  refine ⟨c,d,first,second,?_⟩
  rw [ec,ed]
  exact less_before o r.val i.val j.val hi hj

/-- The scan has passed an archive for good when it reads an input of a later rank. -/
theorem backward_exact (o : ScanOrder) (gnu : o.lld = false) (p r : Std.Usize)
    (hp : p.val < o.rank.val.length) (hr : r.val < o.rank.val.length) :
    ScanOrder.backward o p r = ok (decide (rankOf o p.val < rankOf o r.val)) := by
  obtain ⟨x,read1,ex⟩ := read o.rank p hp
  obtain ⟨y,read2,ey⟩ := read o.rank r hr
  unfold ScanOrder.backward rankOf
  simp only [gnu,read1,read2,bind_ok,Bool.false_eq_true,ite_false,← ex,← ey]
  rfl

/-- Nothing is blocked unless the driver asks for that. -/
theorem blocks_never (o : ScanOrder) (free : o.skip_backward = false) (p r : Std.Usize) :
    ScanOrder.blocks o p r = ok false := by
  unfold ScanOrder.blocks
  simp only [free,Bool.false_eq_true,ite_false]

/-- An archive that is passed for good comes after everything that is still to be read. -/
theorem passed_last (o : ScanOrder) (r i j : Nat) (hi : i < o.rank.val.length) (hj : j < o.rank.val.length)
    (passed : rankOf o j < rankOf o r) (open_ : ¬rankOf o i < rankOf o r) : Before (visits o r) i j := by
  refine (less_before o r i j hi hj).mp (.inl ?_)
  unfold group
  split_ifs <;> omega

#print axioms key_order
#print axioms backward_exact
#print axioms blocks_never
#print axioms passed_last
end ScanReach
