import ProviderPick
import ScanQueue
import LinkResolveReplay

/-! When GNU ld's scan reaches a member again: `next_visit` and `next_sweep`
give the next time (`Due.next`) of the hand-written scan. -/
open Aeneas Aeneas.Std Result
open bald_resolve_extract_pipeline
open LinkResolve
set_option linter.unusedSimpArgs false
namespace ScanVisits

abbrev ScanOrder := bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder
abbrev Visit := bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit

abbrev rankOf (o : ScanOrder) (i : Nat) : Nat := ScanReach.rankOf (ProviderPick.scan o) i
abbrev startOf (o : ScanOrder) (i : Nat) : Nat := ScanReach.startOf (ProviderPick.scan o) i

/-- `place i` is where input `i` stands on the command, and unit `u` has `size u` archives and files. -/
structure Placed (o : ScanOrder) (size : Nat → Nat) (place : Nat → Place) : Prop where
  same : o.start.val.length = o.rank.val.length
  small : ∀ i, i < o.rank.val.length → (place i).shelf < size (place i).unit
  unit : ∀ i j, i < o.rank.val.length → j < o.rank.val.length → (rankOf o i < rankOf o j ↔ (place i).unit < (place j).unit)
  shelf : ∀ i j, i < o.rank.val.length → j < o.rank.val.length → rankOf o i = rankOf o j →
    (startOf o i < startOf o j ↔ (place i).shelf < (place j).shelf)
  row : ∀ i j, i < o.rank.val.length → j < o.rank.val.length → rankOf o i = rankOf o j → startOf o i = startOf o j →
    (i < j ↔ (place i).row < (place j).row)

/-- The time of a look at the member at `x`, in this sweep of this pass. -/
def due (size : Nat → Nat) (pass sweep : Nat) (x : Place) : Due := ⟨x.unit,pass * size x.unit + x.shelf,sweep,x.row⟩

theorem due_at {size : Nat → Nat} {pass sweep : Nat} {x : Place} (small : x.shelf < size x.unit) : (due size pass sweep x).At (size x.unit) x :=
  ⟨rfl,by unfold due; rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt small],rfl⟩

/-- The visit is to the archive of input `i`. -/
def To (o : ScanOrder) (v : Visit) (i : Nat) : Prop := v.rank.val = rankOf o i ∧ v.archive.val = startOf o i

theorem bit (p : Prop) [Decidable p] : (core.convert.num.FromU32Bool.from (decide p)).val = if p then 1 else 0 := by
  by_cases h : p <;> simp [h,core.convert.num.FromU32Bool.from]

/-- The next visit to the archive of an input that the scan has not passed for good. -/
theorem visit_exact {o : ScanOrder} (same : o.start.val.length = o.rank.val.length) (i : Std.Usize) (hi : i.val < o.rank.val.length)
    (v : Visit) (ahead : v.rank.val ≤ rankOf o i.val) (room : v.pass.val < Std.U32.max) :
    ∃ u, o.next_visit i v = ok u ∧ To o u i.val ∧
      u.pass.val = if rankOf o i.val = v.rank.val then v.pass.val + (if startOf o i.val < v.archive.val then 1 else 0) else 0 := by
  obtain ⟨r,run,er⟩ := ScanReach.read o.rank i hi
  obtain ⟨s,run',es⟩ := ScanReach.read o.start i (same ▸ hi)
  change r.val = rankOf o i.val at er
  change s.val = startOf o i.val at es
  unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.next_visit To
  have order : core.cmp.impls.OrdU32.cmp r v.rank = compare r.val v.rank.val := rfl
  simp only [run,run',bind_ok,lift,order]
  rcases Nat.lt_or_eq_of_le ahead with lt | eq
  · rw [← er] at lt
    simp only [Nat.compare_eq_gt.mpr lt]
    exact ⟨_,rfl,⟨er,es⟩,by rw [← er,ite_eq_right (Nat.ne_of_gt lt)]; rfl⟩
  · rw [← er] at eq
    simp only [Nat.compare_eq_eq.mpr eq.symm]
    have b := bit (s < v.archive)
    obtain ⟨p,sum,sum',ep⟩ := Straight.plus32 v.pass (core.convert.num.FromU32Bool.from (decide (s < v.archive))) (by rw [b]; split <;> omega)
    simp only [sum,sum',bind_ok]
    refine ⟨_,rfl,⟨er,es⟩,?_⟩
    rw [← er,ite_eq_left eq.symm,← es]
    exact ep.trans (by rw [b]; rfl)

/-- A reference that member `j` makes, taken up in sweep `s` of the visit `v`, waits for the next time after the look at `j`. -/
theorem sweep_exact {o : ScanOrder} {size : Nat → Nat} {place : Nat → Place} (b : Placed o size place) (i j : Std.Usize)
    (hi : i.val < o.rank.val.length) (hj : j.val < o.rank.val.length) (other : i ≠ j) (v : Visit) (s : Std.U32) (here : To o v j.val)
    (ahead : v.rank.val ≤ rankOf o i.val) (room : v.pass.val < Std.U32.max) (room' : s.val < Std.U32.max) :
    ∃ u t, o.next_sweep i (v,s) j = ok (u,t) ∧ To o u i.val ∧
      due size u.pass.val t.val (place i.val) = (due size v.pass.val s.val (place j.val)).next (size (place i.val).unit) (place i.val) := by
  obtain ⟨u,run,at_,pass⟩ := visit_exact b.same i hi v ahead room
  obtain ⟨hr,ha⟩ := here
  rw [hr] at pass ahead
  have unit := b.unit i.val j.val hi hj
  have unit' := b.unit j.val i.val hj hi
  have shelf := b.shelf i.val j.val hi hj
  have shelf' := b.shelf j.val i.val hj hi
  have row := b.row i.val j.val hi hj
  have small := b.small i.val hi
  have small' := b.small j.val hj
  have ne : i.val ≠ j.val := fun e => other (UScalar.eq_of_val_eq e)
  have eq : bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialEqVisit.eq u v =
      ok (decide (rankOf o i.val = rankOf o j.val ∧ startOf o i.val = startOf o j.val)) := by
    have same (a b : Std.U32) : a = b ↔ a.val = b.val := UScalar.eq_equiv a b
    unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialEqVisit.eq
    simp only [same,at_.1,at_.2,hr,ha]
    by_cases r : rankOf o i.val = rankOf o j.val
    · by_cases a : startOf o i.val = startOf o j.val
      · have : u.pass.val = v.pass.val := by rw [pass,ite_eq_left r,ha,a]; simp
        simp [r,a,this]
      · simp [r,a]
    · simp [r]
  unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.next_sweep
  simp only [uncurry,run,bind_ok,eq]
  by_cases first : rankOf o i.val = rankOf o j.val ∧ startOf o i.val = startOf o j.val
  · have bb := bit (i < j)
    obtain ⟨t,sum,sum',et⟩ := Straight.plus32 s (core.convert.num.FromU32Bool.from (decide (i < j))) (by rw [bb]; split <;> omega)
    simp only [first,and_self,decide_true,ite_true,lift,bind_ok,sum,sum']
    refine ⟨u,t,rfl,at_,?_⟩
    have before : i < j ↔ i.val < j.val := Iff.rfl
    have et := et.trans (by rw [bb])
    rw [ite_eq_left first.1,ha,ite_eq_right (by omega)] at pass
    have rows := row first.1 first.2
    have us : (place i.val).unit = (place j.val).unit := by omega
    have ss : (place i.val).shelf = (place j.val).shelf := by have := shelf first.1; have := shelf' first.1.symm; omega
    have mod : (v.pass.val * size (place j.val).unit + (place j.val).shelf) % size (place j.val).unit = (place j.val).shelf := by
      rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt small']
    unfold Due.next due
    dsimp only
    rw [us,mod,ite_eq_left rfl,ite_eq_left ss,pass,et]
    have back := b.row j.val i.val hj hi first.1.symm first.2.symm
    simp only [before,rows,ss]
    congr 1
    split_ifs <;> omega
  · simp only [first,decide_false,Bool.false_eq_true,ite_false]
    refine ⟨u,0#u32,rfl,at_,?_⟩
    by_cases r : rankOf o i.val = rankOf o j.val
    · have us : (place i.val).unit = (place j.val).unit := by omega
      have differ : startOf o i.val ≠ startOf o j.val := fun e => first ⟨r,e⟩
      have sh := shelf r
      have sh' := shelf' r.symm
      rw [ite_eq_left r,ha] at pass
      unfold Due.next due
      dsimp only
      rw [us] at small ⊢
      generalize size (place j.val).unit = size at *
      have mod : (v.pass.val * size + (place j.val).shelf) % size = (place j.val).shelf := by
        rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt small']
      rw [mod,ite_eq_left rfl,ite_eq_right (by omega),pass]
      have wrap : ((place i.val).shelf + size - (place j.val).shelf) % size =
          if (place i.val).shelf < (place j.val).shelf then (place i.val).shelf + size - (place j.val).shelf else (place i.val).shelf - (place j.val).shelf := by
        split
        · exact Nat.mod_eq_of_lt (by omega)
        · rw [show (place i.val).shelf + size - (place j.val).shelf = ((place i.val).shelf - (place j.val).shelf) + size by omega,Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      rw [wrap]
      simp only [sh]
      congr 1
      by_cases lt : (place i.val).shelf < (place j.val).shelf <;>
        simp only [lt,ite_true,ite_false,Nat.add_mul,Nat.one_mul,Nat.add_zero] <;> omega
    · have us : (place i.val).unit ≠ (place j.val).unit := by omega
      unfold Due.next due
      dsimp only
      rw [ite_eq_right us,pass,ite_eq_right r,Nat.zero_mul,Nat.zero_add]
      rfl

private theorem digits {size a b x y : Nat} (hx : x < size) (hy : y < size) : a * size + x < b * size + y ↔ a < b ∨ (a = b ∧ x < y) := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := Nat.mul_le_mul_right size (show a + 1 ≤ b from h)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega
  · subst h; omega
  · have := Nat.mul_le_mul_right size (show b + 1 ≤ a from h)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega

private theorem word (x : Std.U32) : x.val < 2^32 := x.bv.isLt

/-- The keys of the queue, and then the members, are in the order of the times. -/
theorem code_order {o : ScanOrder} {size : Nat → Nat} {place : Nat → Place} (b : Placed o size place) {i j : Nat}
    (hi : i < o.rank.val.length) (hj : j < o.rank.val.length) {v w : Visit} (hv : To o v i) (hw : To o w j) (s t : Std.U32) :
    (ScanQueue.code v s.val < ScanQueue.code w t.val ∨ (ScanQueue.code v s.val = ScanQueue.code w t.val ∧ i < j)) ↔
      (due size v.pass.val s.val (place i)).Lt (due size w.pass.val t.val (place j)) := by
  have unit := b.unit i j hi hj
  have unit' := b.unit j i hj hi
  have shelf := b.shelf i j hi hj
  have shelf' := b.shelf j i hj hi
  have row := b.row i j hi hj
  have key : ScanQueue.code v s.val < ScanQueue.code w t.val ↔ v.rank.val < w.rank.val ∨ (v.rank.val = w.rank.val ∧ (v.pass.val < w.pass.val ∨
      (v.pass.val = w.pass.val ∧ (v.archive.val < w.archive.val ∨ (v.archive.val = w.archive.val ∧ s.val < t.val))))) := by
    have := word v.rank; have := word v.pass; have := word v.archive; have := word s
    have := word w.rank; have := word w.pass; have := word w.archive; have := word t
    unfold ScanQueue.code
    omega
  have same : ScanQueue.code v s.val = ScanQueue.code w t.val ↔ v.rank.val = w.rank.val ∧ v.pass.val = w.pass.val ∧
      v.archive.val = w.archive.val ∧ s.val = t.val := by
    have := word v.rank; have := word v.pass; have := word v.archive; have := word s
    have := word w.rank; have := word w.pass; have := word w.archive; have := word t
    unfold ScanQueue.code
    omega
  rw [key,same,hv.1,hv.2,hw.1,hw.2]
  unfold Due.Lt due
  dsimp only
  clear key same hv hw
  by_cases r : rankOf o i = rankOf o j
  · have shelf := shelf r
    have shelf' := shelf' r.symm
    have row := row r
    have e : (place i).unit = (place j).unit := by omega
    have si := b.small i hi
    have sj := b.small j hj
    rw [e] at si ⊢
    have d := digits (a := v.pass.val) (b := w.pass.val) si sj
    have d' := digits (a := w.pass.val) (b := v.pass.val) sj si
    have equal : v.pass.val * size (place j).unit + (place i).shelf = w.pass.val * size (place j).unit + (place j).shelf ↔
        v.pass.val = w.pass.val ∧ (place i).shelf = (place j).shelf := by
      clear unit unit' shelf shelf' row
      omega
    rw [d,equal]
    clear unit unit' si sj d d' equal
    simp only [r,e,Nat.lt_irrefl,false_or,true_and]
    by_cases a : startOf o i = startOf o j
    · have row := row a
      have e : (place i).shelf = (place j).shelf := by omega
      simp only [a,e,Nat.lt_irrefl,false_or,true_and,and_false,or_false,and_true,row]
      omega
    · have e : (place i).shelf ≠ (place j).shelf := by omega
      simp only [a,e,false_and,and_false,or_false,shelf]
  · have e : (place i).unit ≠ (place j).unit := by omega
    simp only [r,e,false_and,or_false,unit]

#print axioms visit_exact
#print axioms sweep_exact
#print axioms code_order
end ScanVisits
