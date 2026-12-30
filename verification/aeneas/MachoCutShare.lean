import MachoCutNames
import CollectOnce

/-! Each piece of a section gets the relocations in its range, in their order. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input ParseRun ControlFlow
open MachoInput (recordOf)
open MachoLink.Bald (Follow)
open bald_macho_types (RelocationInfo)
namespace MachoCut
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Where a relocation is in its section. -/
def place (r : RelocationInfo) : Nat := r.r_address.val.toNat

/-- The records of a piece. -/
def share (rs : List RelocationInfo) (q : Cell) : List MachoLink.Reloc.Record :=
  ((rs.map recordOf).filter fun r => q.1.val ≤ r.offset && r.offset < q.2.1.val).map fun r => { r with offset := r.offset-q.1.val }

theorem cast64 {a : Std.I32} (low : 0 ≤ a.val) : (IScalar.hcast .U64 a : Std.U64).val = a.val.toNat := by
  have high := a.hBounds
  rw [IScalar.hcast_val_eq,Int.emod_eq_of_lt low]
  simp only [IScalarTy.numBits,UScalarTy.numBits] at high ⊢
  omega

theorem moved_ok {r r' : RelocationInfo} {start : Std.U64} (low : 0 ≤ r.r_address.val) (inside : start.val ≤ place r) (h : moved r start = ok r') :
    recordOf r' = { recordOf r with offset := (recordOf r).offset-start.val } := by
  unfold moved at h
  peel h with i cast_
  peel h with i1 less
  cases same h
  have high := r.r_address.hBounds
  unfold place at inside
  simp only [IScalarTy.numBits] at high
  have i_ : i.val = start.val := by
    rw [← same cast_]
    have spec := UScalar.hcast_inBounds_spec .I32 start (by scalar_tac)
    simpa only [lift,WP.spec_ok] using spec
  have i1_ : i1.val = r.r_address.val - i.val := by
    first
    | (have total := IScalar.sub_equiv r.r_address i
       rw [less] at total
       exact total.2.1)
    | (rw [← same less,I32.wrapping_sub_val_eq]
       exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega))
  unfold recordOf
  dsimp only
  congr 1
  omega

/-! ## A descending list -/

def Descending (l : List RelocationInfo) : Prop := l.Pairwise fun a b => place b ≤ place a

theorem descending_ok {l : Slice RelocationInfo} (low : ∀ r ∈ l.val, 0 ≤ r.r_address.val) (h : descending l = ok true) : Descending l.val := by
  unfold descending at h
  obtain ⟨b,run,means⟩ := core.slice.Slice.is_sorted_by_key.pairwise descending.closure.Insts.CoreOpsFunctionFnMutTupleShared1RelocationInfoU64 core.cmp.PartialOrdU64 l ()
    (fun r => ~~~ (IScalar.hcast .U64 r.r_address : Std.U64)) (fun a b => a.val ≤ b.val) (fun _ => by simp [descending.closure.Insts.CoreOpsFunctionFnMutTupleShared1RelocationInfoU64.call_mut,lift]) (fun _ _ => rfl) (fun _ _ _ => Nat.le_trans)
  rw [run] at h
  refine (means.mp (same h)).imp_of_mem fun {a b} ma mb le => ?_
  have flip (x : Std.U64) : (~~~ x).val = 2^64-1-x.val := by
    show (~~~ x.bv).toNat = _
    rw [BitVec.toNat_not]; rfl
  rw [flip,flip,cast64 (low a ma),cast64 (low b mb)] at le
  have := a.r_address.hBounds
  have := b.r_address.hBounds
  simp only [IScalarTy.numBits] at *
  unfold place
  omega

theorem split_down {p : Nat} : ∀ {l : List RelocationInfo}, Descending l → l.take (l.findIdx fun r => decide (place r < p)) = l.filter (fun r => decide (p ≤ place r)) ∧
    l.drop (l.findIdx fun r => decide (place r < p)) = l.filter fun r => decide (place r < p)
  | [], _ => ⟨rfl,rfl⟩
  | r :: l, down => by
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp down
    by_cases lt : place r < p
    · have all : ∀ x ∈ r :: l, place x < p := by
        intro x m
        rcases List.mem_cons.mp m with rfl | m
        · exact lt
        · have := first x m; omega
      rw [List.findIdx_cons]
      simp only [lt,decide_true]
      exact ⟨(List.filter_eq_nil_iff.mpr fun x m => by have := all x m; simp; omega).symm,(List.filter_eq_self.mpr fun x m => by simpa using all x m).symm⟩
    · obtain ⟨a,b⟩ := split_down (p := p) rest
      rw [List.findIdx_cons]
      simp only [lt,decide_false,List.take_succ_cons,List.drop_succ_cons,Bool.false_eq_true,ite_false,a,b]
      exact ⟨(List.filter_cons_of_pos (by simpa using lt)).symm,(List.filter_cons_of_neg (by simpa using lt)).symm⟩

theorem from_place_ok {l : Slice RelocationInfo} {p : Std.U64} {n} (low : ∀ r ∈ l.val, 0 ≤ r.r_address.val) (down : Descending l.val) (h : from_place l p = ok n) :
    l.val.take n.val = l.val.filter (fun r => decide (p.val ≤ place r)) ∧ l.val.drop n.val = l.val.filter fun r => decide (place r < p.val) := by
  unfold from_place at h
  peel h with it start
  cases same start
  two h with o it1 find_
  rw [core.slice.iter.IteratorSliceIter.position_eq _ p (fun r => decide ((IScalar.hcast .U64 r.r_address : Std.U64).val < p.val)) (fun _ => by simp [from_place.closure.Insts.CoreOpsFunctionFnMutTupleShared1RelocationInfoBool.call_mut,lift])] at find_
  have same_ : l.val.findIdx (fun r => decide ((IScalar.hcast .U64 r.r_address : Std.U64).val < p.val)) = l.val.findIdx fun r => decide (place r < p.val) := by
    refine congrArg (fun f => f) ?_
    have : ∀ (m : List RelocationInfo), (∀ r ∈ m, 0 ≤ r.r_address.val) → m.findIdx (fun r => decide ((IScalar.hcast .U64 r.r_address : Std.U64).val < p.val)) = m.findIdx fun r => decide (place r < p.val) := by
      intro m
      induction m with
      | nil => intro _; rfl
      | cons r m ih =>
        intro low
        rw [List.findIdx_cons,List.findIdx_cons,ih fun r m => low r (List.mem_cons_of_mem _ m),cast64 (low r (by simp))]
        rfl
    exact this l.val low
  have n_ : n.val = l.val.findIdx fun r => decide (place r < p.val) := by
    rw [← same h]
    split at find_
    · cases same find_
      rw [← same_]
      simp
    · rename_i no
      cases same find_
      rw [← same_]
      have := List.findIdx_le_length (p := fun r : RelocationInfo => decide ((IScalar.hcast .U64 r.r_address : Std.U64).val < p.val)) (xs := l.val)
      show l.val.length = _
      omega
  rw [n_]
  exact split_down down

theorem prefix_ok {self a b : RelocationRun} {n : Std.Usize} (none_ : self.values = none) (h : self.take_prefix n = ok (a,b)) :
    a.entries.val = self.entries.val.take n.val ∧ a.values = none ∧ b.entries.val = self.entries.val.drop n.val ∧ b.values = none := by
  unfold RelocationRun.take_prefix at h
  two h with x y cut
  two h with o back open_
  rw [none_] at open_
  cases same open_
  cases same h
  unfold core.slice.Slice.split_at at cut
  split at cut
  · cases same cut
    simp
  · exact (failed cut).elim

/-! ## The two ways to give them out -/

/-- The sections `S` after the pieces `ps` have got relocations. -/
structure Sent (S : List MachoSection) (ps : List Cell) (goal : Cell → List MachoLink.Reloc.Record) (S' : List MachoSection) : Prop where
  long : S'.length = S.length
  others : ∀ i, (∀ q ∈ ps, q.2.2.val ≠ i) → S'[i]? = S[i]?
  each : ∀ q ∈ ps, ∃ s w, S[q.2.2.val]? = some s ∧ S'[q.2.2.val]? = some { s with relocs := w } ∧ w.val.map recordOf = goal q

theorem rev_next {ps : List Cell} {it it' : core.iter.adapters.rev.Rev (core.slice.iter.Iter Cell)} {o} (from_ : it.iter.i = 0) (is : it.iter.slice.val = ps)
    (h : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Cell) it = ok (o,it')) :
    (o = none ∧ ps = []) ∨ ∃ front x, o = some x ∧ ps = front ++ [x] ∧ it'.iter.i = 0 ∧ it'.iter.slice.val = front := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at h
  two h with o1 it1 step
  cases same h
  have step : core.slice.iter.IteratorSliceIter.next_back it.iter = ok (o,it1) := step
  by_cases some_ : ps = []
  · unfold core.slice.iter.IteratorSliceIter.next_back at step
    rw [_root_.dite_eq_right (by rw [from_,is,some_]; simp)] at step
    cases same step
    exact .inl ⟨rfl,some_⟩
  · have spec := core.slice.iter.IteratorSliceIter.next_back.spec it.iter (by rw [from_,is]; exact List.length_pos_iff.mpr some_)
    rw [step] at spec
    simp only [WP.spec_ok] at spec
    obtain ⟨a,b,c⟩ := spec
    refine .inr ⟨ps.dropLast,ps.getLast some_,by rw [a,is,List.getLast?_eq_some_getLast some_],(List.dropLast_append_getLast some_).symm,by rw [c,from_],?_⟩
    rw [b,is,List.dropLast_eq_take]

theorem follow_apart {size : Nat} {x : Cell} {back : List Cell} : ∀ {front : List Cell} {p : Nat}, Follow size p ((front ++ x :: back).map cell) →
    x.1.val ≤ x.2.1.val ∧ ∀ q ∈ front, q.2.1.val ≤ x.1.val
  | [], _, ⟨_,le,_⟩ => ⟨le,by simp⟩
  | q :: front, _, ⟨_,_,more⟩ => by
    obtain ⟨a,b⟩ := follow_apart more
    refine ⟨a,fun y m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ((follow_low more).2 (cell x) (List.mem_map_of_mem (by simp))).1
    · exact b y m

theorem Sent.more {S S1 : List MachoSection} {back goal} (sent : Sent S back goal S1) {x : Cell} (new : ∀ q ∈ back, q.2.2.val ≠ x.2.2.val) {s} (hs : S[x.2.2.val]? = some s)
    {w : alloc.vec.Vec RelocationInfo} (good : w.val.map recordOf = goal x) : Sent S (x :: back) goal (S1.set x.2.2.val { s with relocs := w }) := by
  have lt : x.2.2.val < S1.length := by rw [sent.long]; exact (List.getElem?_eq_some_iff.mp hs).1
  refine ⟨by simp [sent.long],fun i none_ => ?_,fun q m => ?_⟩
  · rw [List.getElem?_set_ne (none_ x (by simp))]
    exact sent.others i fun q m => none_ q (by simp [m])
  · rcases List.mem_cons.mp m with rfl | m
    · exact ⟨s,w,hs,List.getElem?_set_self lt,good⟩
    · obtain ⟨t,w1,a,b,c⟩ := sent.each q m
      exact ⟨t,w1,a,by rw [List.getElem?_set_ne (Ne.symm (new q m))]; exact b,c⟩

/-- The relocations in the range of a piece, once they count from its start. -/
theorem share_ok {rs l w : List RelocationInfo} {x : Cell} (cut : l = rs.filter fun r => decide (x.1.val ≤ place r) && decide (place r < x.2.1.val)) (low : ∀ r ∈ l, 0 ≤ r.r_address.val)
    (all : List.Forall₂ (fun r r' => moved r x.1 = ok r') l w) : w.map recordOf = share rs x := by
  have one : w.map recordOf = l.map fun r => { recordOf r with offset := (recordOf r).offset-x.1.val } := by
    have inside : ∀ r ∈ l, x.1.val ≤ place r := by
      intro r m
      rw [cut] at m
      have := (List.mem_filter.mp m).2
      simp only [Bool.and_eq_true,decide_eq_true_eq] at this
      exact this.1
    clear cut
    induction all with
    | nil => rfl
    | cons h _ ih =>
      rw [List.map_cons,List.map_cons,ih (fun r m => low r (List.mem_cons_of_mem _ m)) (fun r m => inside r (List.mem_cons_of_mem _ m)),
        moved_ok (low _ (by simp)) (inside _ (by simp)) h]
  rw [one,cut]
  unfold share
  rw [List.filter_map,List.map_map]
  rfl

theorem called {x y : RelocationInfo} {a b : Std.U64} (h : distribute_in_runs.closure.Insts.CoreOpsFunctionFnMutTupleShared3RelocationInfoRelocationInfo.call_mut a x = ok (y,b)) :
    moved x a = ok y ∧ b = a := by
  simp only [distribute_in_runs.closure.Insts.CoreOpsFunctionFnMutTupleShared3RelocationInfoRelocationInfo.call_mut] at h
  peel h with z e
  cases same h
  exact ⟨e,rfl⟩

theorem narrow {a b : Nat} (le : a ≤ b) (l : List RelocationInfo) : (l.filter fun r => decide (place r < b)).filter (fun r => decide (place r < a)) = l.filter fun r => decide (place r < a) := by
  rw [List.filter_filter]
  refine List.filter_congr fun r _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem in_runs_ok {whole : RelocationRun} (none_ : whole.values = none) (low : ∀ r ∈ whole.entries.val, 0 ≤ r.r_address.val) (down : Descending whole.entries.val) {ps : Slice Cell} {size : Nat}
    (follow : Follow size 0 (ps.val.map cell)) (apart : (ps.val.map (·.2.2)).Nodup) {S S' : Slice MachoSection} (ready : ∀ q ∈ ps.val, ∃ s, S.val[q.2.2.val]? = some s)
    (h : distribute_in_runs whole ps S = ok S') : Sent S.val ps.val (share whole.entries.val) S'.val := by
  unfold distribute_in_runs at h
  peel h with it start
  cases same start
  peel h with it1 start
  cases same start
  unfold distribute_in_runs_loop at h
  refine loop_ok (Inv := fun x => ∃ front back, ps.val = front ++ back ∧ x.1.iter.i = 0 ∧ x.1.iter.slice.val = front ∧ x.2.1.values = none ∧ Descending x.2.1.entries.val ∧
      (∀ r ∈ x.2.1.entries.val, 0 ≤ r.r_address.val) ∧
      (∀ q ∈ front, x.2.1.entries.val.filter (fun r => decide (place r < q.2.1.val)) = whole.entries.val.filter fun r => decide (place r < q.2.1.val)) ∧
      Sent S.val back (share whole.entries.val) x.2.2.val) (left := fun x => x.1.iter.slice.val.length)
    (Post := fun x => Sent S.val ps.val (share whole.entries.val) x.val) ?goes ?stops _ _
    ⟨ps.val,[],by simp,rfl,rfl,none_,down,low,fun _ _ => rfl,rfl,fun _ _ => rfl,by simp⟩ h
  case stops =>
    rintro ⟨it,r,s⟩ s' ⟨front,back,all,i0,is,_,_,_,_,sent⟩ run
    try dsimp only at all i0 is sent run ⊢
    unfold distribute_in_runs_loop.body at run
    two run with o it1 step
    rcases rev_next i0 is step with ⟨rfl,rfl⟩ | ⟨front,x,rfl,_⟩
    · cases same run
      rw [all]; exact sent
    · exfalso
      try dsimp only at run
      peel run with n1 e1
      two run with a1 r1 e2
      peel run with n2 e3
      two run with a2 r2 e4
      peel run with i1 e5
      peel run with m1 e6
      peel run with v e7
      two run with b1 b2 e8
      two run with c1 c2 e9
      peel run with o1 e10
      cases o1 with
      | none => cases same run
      | some vs =>
        try dsimp only at run
        peel run with v1 e11
        two run with d1 d2 e12
        two run with f1 f2 e13
        cases same run
  case goes =>
    rintro ⟨it,r,s⟩ ⟨it',r',s'⟩ ⟨front0,back,all,i0,is,nv,down,low,keep,sent⟩ run
    try dsimp only at all i0 is nv down low keep sent run ⊢
    unfold distribute_in_runs_loop.body at run
    two run with o it1 step
    rcases rev_next i0 is step with ⟨rfl,_⟩ | ⟨front,x,rfl,rfl,i1,is1⟩
    · cases same run
    obtain ⟨start,stop,index⟩ := x
    try dsimp only at run
    peel run with n1 e1
    have cut1 := (from_place_ok low down e1).2
    two run with a1 r1 e2
    obtain ⟨_,_,r1_,nv1⟩ := prefix_ok nv e2
    rw [cut1] at r1_
    have low1 : ∀ q ∈ r1.entries.val, 0 ≤ q.r_address.val := fun q m => by rw [r1_] at m; exact low q (List.mem_filter.mp m).1
    have down1 : Descending r1.entries.val := by rw [r1_]; exact down.filter _
    peel run with n2 e3
    obtain ⟨take2,drop2⟩ := from_place_ok low1 down1 e3
    two run with a2 r2 e4
    obtain ⟨a2_,av,r2_,nv2⟩ := prefix_ok nv1 e4
    rw [take2] at a2_
    rw [drop2] at r2_
    peel run with i1 e5
    cases same e5
    peel run with m1 e6
    cases same e6
    peel run with v e7
    have each := CollectRuns.collected (f := start) (fun _ _ _ e => (called e).2) (core.iter.traits.iterator.Iterator.Yields.ofSlice _ 0) e7
    two run with b1 b2 e8
    two run with c1 c2 e9
    peel run with o1 e10
    rw [av] at e10
    cases same e10
    cases same run
    rw [List.drop_zero] at each
    have here := opened e8
    have there := opened e9
    -- The entry is still the one of the start, which has another number than those done.
    have unique : ∀ q ∈ back, q.2.2.val ≠ index.val := by
      rw [all,List.append_assoc,List.map_append] at apart
      have := (List.nodup_append.mp apart).2.1
      simp only [List.singleton_append,List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at this
      exact fun q m e => this.1 q m (UScalar.eq_of_val_eq e)
    obtain ⟨s0,hs0⟩ := ready (start,stop,index) (by rw [all]; simp)
    dsimp only at hs0
    have lt : index.val < s.val.length := (List.getElem?_eq_some_iff.mp here.1).1
    have b1_ : b1 = s0 := by
      have := here.1
      rw [sent.others _ unique,hs0] at this
      exact (Option.some.inj this).symm
    have c1_ : c1 = b1 := by
      have := there.1
      rw [here.2,List.getElem?_set_self lt] at this
      exact (Option.some.inj this).symm
    have wrote : (c2 { c1 with relocs := v }).val = s.val.set index.val { s0 with relocs := v } := by
      rw [there.2,here.2,List.set_set,c1_,b1_]
    have ordered : start.val ≤ stop.val ∧ ∀ q ∈ front, q.2.1.val ≤ start.val := by
      rw [all,List.append_assoc] at follow
      exact follow_apart (x := (start,stop,index)) follow
    have mine : r1.entries.val = whole.entries.val.filter fun q => decide (place q < stop.val) := by
      rw [r1_]; exact keep (start,stop,index) (by simp)
    have low2 : ∀ q ∈ r'.entries.val, 0 ≤ q.r_address.val := fun q m => by rw [r2_] at m; exact low1 q (List.mem_filter.mp m).1
    have given := share_ok (rs := whole.entries.val) (x := (start,stop,index)) (by rw [a2_,mine,List.filter_filter]) (fun q m => by rw [a2_] at m; exact low1 q (List.mem_filter.mp m).1)
      (each.imp fun _ _ e => (called e).1)
    refine ⟨⟨front,(start,stop,index) :: back,by rw [all]; simp,i1,is1,nv2,by rw [r2_]; exact down1.filter _,low2,fun q m => ?_,?_⟩,?_⟩
    · rw [r2_,narrow (ordered.2 q m),mine,narrow (Nat.le_trans (ordered.2 q m) ordered.1)]
    · rw [wrote]
      exact sent.more unique hs0 given
    · rw [is,is1]; simp

theorem share_more (rs : List RelocationInfo) (r : RelocationInfo) (q : Cell) :
    share (rs ++ [r]) q = share rs q ++ if q.1.val ≤ place r ∧ place r < q.2.1.val then [{ recordOf r with offset := (recordOf r).offset-q.1.val }] else [] := by
  unfold share
  rw [List.map_append,List.filter_append,List.map_append]
  congr 1
  simp only [List.map_cons,List.map_nil,List.filter_cons,List.filter_nil]
  have off : (recordOf r).offset = place r := rfl
  by_cases c : q.1.val ≤ place r ∧ place r < q.2.1.val
  · rw [ite_eq_left c,ite_eq_left (by simpa [off] using c)]; rfl
  · rw [ite_eq_right c,ite_eq_right (by simpa [off] using c)]; rfl

theorem singly_ok {rs : Slice RelocationInfo} (low : ∀ r ∈ rs.val, 0 ≤ r.r_address.val) {ps : Slice Cell} {size : Nat} (follow : Follow size 0 (ps.val.map cell))
    (apart : (ps.val.map (·.2.2)).Nodup) {S S' : Slice MachoSection} (ready : ∀ q ∈ ps.val, ∃ s, S.val[q.2.2.val]? = some s ∧ s.relocs.val = [])
    (h : distribute_singly rs none ps S = ok S') : Sent S.val ps.val (share rs.val) S'.val := by
  unfold distribute_singly at h
  peel h with it start
  cases same start
  peel h with it1 start
  cases same start
  unfold distribute_singly_loop at h
  refine loop_ok (Inv := fun x => ∃ j, Before rs j x.1 ∧ x.2.1 = none ∧ Sent S.val ps.val (share (rs.val.take j)) x.2.2.val) (left := fun x => rs.val.length - x.1.iter.i)
    (Post := fun x => Sent S.val ps.val (share rs.val) x.val) ?goes ?stops _ _ ⟨0,⟨rfl,rfl⟩,rfl,rfl,fun _ _ => rfl,?start⟩ h
  case start =>
    intro q m
    obtain ⟨s,hs,empty⟩ := ready q m
    exact ⟨s,s.relocs,hs,hs,by rw [empty]; rfl⟩
  case stops =>
    rintro ⟨it,vs,s⟩ s' ⟨j,at_,rfl,sent⟩ run
    try dsimp only at at_ sent run ⊢
    unfold distribute_singly_loop.body at run
    two run with o it1 step
    rcases next_ok at_ step with ⟨rfl,past⟩ | ⟨i,r,rfl,hi,hr,at1⟩
    · cases same run
      rwa [List.take_of_length_le past] at sent
    · exfalso
      try dsimp only at run
      peel run with i1 e1
      peel run with o1 e2
      cases o1 with
      | none => cases same run
      | some t =>
        try dsimp only at run
        two run with a1 a2 e3
        peel run with r1 e4
        peel run with v e5
        cases same run
  case goes =>
    rintro ⟨it,vs,s⟩ ⟨it',vs',s'⟩ ⟨j,at_,rfl,sent⟩ run
    try dsimp only at at_ sent run ⊢
    unfold distribute_singly_loop.body at run
    two run with o it1 step
    rcases next_ok at_ step with ⟨rfl,_⟩ | ⟨i,r,rfl,hi,hr,at1⟩
    · cases same run
    have lt := (List.getElem?_eq_some_iff.mp hr).1
    have left_ : rs.val.length - it1.iter.i < rs.val.length - it.iter.i := by
      rw [at_.1,at1.1]; simp only; omega
    have take_ : rs.val.take (j+1) = rs.val.take j ++ [r] := by rw [List.take_add_one,hr]; rfl
    have low_ := low r (List.mem_of_getElem? hr)
    try dsimp only at run
    peel run with i1 e1
    have i1_ : i1.val = place r := by rw [← same e1]; exact cast64 low_
    peel run with o1 e2
    have found := find_ok follow e2
    cases o1 with
    | none =>
      cases same run
      refine ⟨⟨j+1,at1,rfl,?_⟩,left_⟩
      have same_ : ∀ q ∈ ps.val, share (rs.val.take (j+1)) q = share (rs.val.take j) q := fun q m => by
        rw [take_,share_more,ite_eq_right (by have := found q m; rwa [i1_] at this),List.append_nil]
      exact ⟨sent.long,sent.others,fun q m => by
        obtain ⟨t,w,a,b,c⟩ := sent.each q m
        exact ⟨t,w,a,b,by rw [c,same_ q m]⟩⟩
    | some x =>
      obtain ⟨start,stop,index⟩ := x
      try dsimp only at run found
      rw [i1_] at found
      two run with a1 a2 e3
      obtain ⟨here,there⟩ := opened e3
      peel run with r1 e4
      peel run with v e5
      have push := MachoInput.pushed e5
      cases same run
      have moved_ := moved_ok low_ found.2.1 e4
      obtain ⟨s0,w,hs0,now,goal⟩ := sent.each _ found.1
      dsimp only at now
      rw [now] at here
      cases here
      refine ⟨⟨j+1,at1,rfl,?_⟩,left_⟩
      have lt : index.val < s.val.length := (List.getElem?_eq_some_iff.mp now).1
      have unique : ∀ q ∈ ps.val, q.2.2 = index → q = (start,stop,index) := fun q m e =>
        List.inj_on_of_nodup_map apart m found.1 e
      rw [there]
      refine ⟨by simp [sent.long],fun i none_ => ?_,fun q m => ?_⟩
      · rw [List.getElem?_set_ne (none_ _ found.1)]
        exact sent.others i none_
      · by_cases e : q.2.2 = index
        · obtain rfl := unique q m e
          refine ⟨s0,v,hs0,List.getElem?_set_self lt,?_⟩
          rw [push,List.map_append,goal,take_,share_more,ite_eq_left found.2]
          simp only [List.map_cons,List.map_nil,moved_]
        · obtain ⟨t,w1,a,b,c⟩ := sent.each q m
          refine ⟨t,w1,a,?_,?_⟩
          · rw [List.getElem?_set_ne (fun e1 => e (UScalar.eq_of_val_eq e1.symm))]; exact b
          · rw [c,take_,share_more,ite_eq_right,List.append_nil]
            intro inside
            have := follow_one (off := place r) follow (List.mem_map_of_mem m) (List.mem_map_of_mem found.1) inside.1 inside.2 found.2.1 found.2.2
            exact e (UScalar.eq_of_val_eq (congrArg (·.2.2) this))

/-- **Every piece gets the records in its range, in their order.** -/
theorem distribute_ok {s : MachoSection} (plain_ : ∀ e, s.extras = some e → e.reloc_values.val = []) (low : ∀ r ∈ s.relocs.val, 0 ≤ r.r_address.val) {ps : Slice Cell} {size : Nat}
    (follow : Follow size 0 (ps.val.map cell)) (apart : (ps.val.map (·.2.2)).Nodup) {S S' : Slice MachoSection} (ready : ∀ q ∈ ps.val, ∃ s, S.val[q.2.2.val]? = some s ∧ s.relocs.val = [])
    (h : distribute_relocations s ps S = ok S') : Sent S.val ps.val (share s.relocs.val) S'.val := by
  unfold distribute_relocations at h
  peel h with run new
  have run_ : run.entries = s.relocs.slice ∧ run.values = none := by
    unfold RelocationRun.new at new
    peel new with entries whole
    peel new with values read_
    peel new with b empty
    peel new with v1 e1
    peel new with b1 e2
    peel new with u e3
    cases same new
    refine ⟨(same whole).symm,?_⟩
    have : values.val = [] := by
      unfold MachoSection.reloc_values at read_
      peel read_ with o e4
      cases same e4
      peel read_ with t e5
      cases same e5
      cases e : s.extras with
      | none => rw [e] at read_; rw [← same read_]; simp [Std.Array.empty]
      | some x =>
        rw [e] at read_
        have read_ : ok x.reloc_values.deref = ok values := read_
        rw [← same read_,deref_is]
        exact plain_ x e
    have b_ : b = true := by
      rw [← same empty]
      simp [this]
    subst b_
    exact (same e1).symm
  obtain ⟨e,none_⟩ := run_
  have low : ∀ r ∈ run.entries.val, 0 ≤ r.r_address.val := by rw [e]; exact low
  have goal : s.relocs.val = run.entries.val := by rw [e]; rfl
  rw [goal]
  try dsimp only at h
  rw [none_] at h
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · peel h with b down
    rcases tested h with ⟨yes,h⟩ | ⟨_,h⟩
    · subst yes
      exact in_runs_ok none_ low (descending_ok low down) follow apart (fun q m => ⟨_,(ready q m).choose_spec.1⟩) h
    · exact singly_ok low follow apart ready h
  · exact singly_ok low follow apart ready h

#print axioms distribute_ok

end MachoCut
