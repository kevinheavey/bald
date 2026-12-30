import ConditionalEdges
import NamedRoots

/-! The conditional edges of `__start_x` markers: a section that refers to one keeps what the marker selects. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open bald_input_types (InputSectionId)
open bald_gc_unwind (ArmedFdeGroup Fde marker_group marker_group_loop0 marker_group_loop1)
open PartialLoop NamedRoots
namespace MarkerGroup

abbrev Table := List (alloc.vec.Vec InputSectionId)

/-- How many sections come before those of this name. -/
def offset (targets : Table) (k : Nat) : Nat := ((targets.take k).flatMap (·.val)).length

private theorem offset_next {targets : Table} {k : Nat} {T} (h : targets[k]? = some T) : offset targets (k+1) = offset targets k + T.val.length := by
  rw [offset,List.take_add_one,h,List.flatMap_append,List.length_append]
  simp [offset]

private theorem offset_mono (targets : Table) {a b : Nat} (h : a ≤ b) : offset targets a ≤ offset targets b := by
  unfold offset
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add,List.flatMap_append,List.length_append]
  omega

private theorem piece {targets : Table} {k : Nat} {T} (h : targets[k]? = some T) :
    ((targets.flatMap (·.val)).drop (offset targets k)).take T.val.length = T.val := by
  obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.mp h
  have split : targets = targets.take k ++ T :: targets.drop (k+1) := by
    rw [← is,List.cons_getElem_drop_succ,List.take_append_drop]
  conv_lhs => rw [split,List.flatMap_append,List.flatMap_cons]
  rw [show offset (targets.take k ++ T :: targets.drop (k+1)) k = ((targets.take k).flatMap (·.val)).length by
    rw [← split]; rfl,List.drop_left,List.take_left]

private theorem offset_le (targets : Table) (k : Nat) : offset targets k ≤ (targets.flatMap (·.val)).length := by
  conv_rhs => rw [← List.take_append_drop k targets,List.flatMap_append,List.length_append]
  unfold offset
  omega

/-- The record of one referrer. -/
def Row (targets : Table) (r : InputSectionId × Std.U32) (f : Fde) : Prop :=
  ∃ T, targets[r.2.val]? = some T ∧ f.func = r.1 ∧ f.lsda_start.val = offset targets r.2.val ∧ f.lsda_len.val = T.val.length

private theorem starts_exact (targets : Slice (alloc.vec.Vec InputSectionId)) (few : (targets.val.flatMap (·.val)).length < 2^32)
    (starts : alloc.vec.Vec Std.U32) (empty : starts.val = []) : Gives (marker_group_loop0 ⟨targets,0⟩ (.new _) starts) fun r =>
      r.1.val = targets.val.flatMap (·.val) ∧ r.2.val.length = targets.val.length ∧
        ∀ k n, r.2.val[k]? = some n → n.val = offset targets.val k := by
  unfold marker_group_loop0
  refine .loops (fun x => x.1.slice = targets ∧ x.1.i ≤ targets.val.length ∧ x.2.1.val = (targets.val.take x.1.i).flatMap (·.val) ∧
    x.2.2.val.length = x.1.i ∧ ∀ k n, x.2.2.val[k]? = some n → n.val = offset targets.val k) (fun x here => ?_)
    ⟨rfl,Nat.zero_le _,by simp,by simp [empty],by simp [empty]⟩
  obtain ⟨it,v,starts⟩ := x
  obtain ⟨same,inside,so_far,count,each⟩ := here
  dsimp only at same inside so_far count each
  unfold bald_gc_unwind.marker_group_loop0.body
  refine .step fun r next => ?_
  obtain ⟨o,it1⟩ := r
  obtain ⟨keeps,ends,goes⟩ := next_element _ next
  dsimp only at keeps ends goes
  cases o with
  | none =>
    have past := (ends rfl).1
    rw [same] at past
    exact .ret ⟨by simpa [List.take_of_length_le past] using so_far,by dsimp only; omega,each⟩
  | some T =>
    obtain ⟨there,on⟩ := goes T rfl
    rw [same] at there
    obtain ⟨more,-⟩ := List.getElem?_eq_some_iff.mp there
    refine .step fun i cast => .step fun starts1 push => .step fun v1 longer => .ret ⟨keeps.trans same,by dsimp only; omega,?_,?_,?_⟩
    · dsimp only
      rw [extended v1 longer,so_far,on,List.take_add_one,there,List.flatMap_append]
      simp [alloc.vec.Vec.deref]
    · dsimp only
      rw [pushed _ push,List.length_append,count,on]
      rfl
    · intro k n at_
      dsimp only at at_
      rw [pushed _ push] at at_
      by_cases old : k < starts.val.length
      · rw [List.getElem?_append_left old] at at_
        exact each k n at_
      · rw [List.getElem?_append_right (by omega)] at at_
        obtain ⟨zero,is⟩ := List.getElem?_eq_some_iff.mp at_
        have k_ : k = it.i := by simp at zero; omega
        have size : (alloc.vec.Vec.len v).val = offset targets.val it.i := by simp [offset,so_far]
        have bound := offset_le targets.val it.i
        simp only [k_,count,Nat.sub_self,List.getElem_cons_zero] at is
        rw [← is,← ok_injective cast,UScalar.cast_val_eq,k_,← size]
        exact Nat.mod_eq_of_lt (by rw [size]; exact Nat.lt_of_le_of_lt bound few)

/-- The group has one record for each referrer, in order. -/
theorem marker_rows (targets : Slice (alloc.vec.Vec InputSectionId)) (referrers : Slice (InputSectionId × Std.U32))
    (few : (targets.val.flatMap (·.val)).length < 2^32) : Gives (marker_group targets referrers) fun g =>
      g.lsdas.val = targets.val.flatMap (·.val) ∧ List.Forall₂ (Row targets.val) referrers.val g.fdes.val := by
  unfold marker_group
  refine .step fun it fresh => ?_
  obtain rfl : (⟨targets,0⟩ : core.slice.iter.Iter _) = it := ok_injective fresh
  refine .step fun r first => ?_
  obtain ⟨v,starts⟩ := r
  obtain ⟨all,count,each⟩ := starts_exact targets few _ (by simp [alloc.vec.Vec.with_capacity]) _ first
  dsimp only at all count each
  refine .step fun it fresh => ?_
  obtain rfl : (⟨referrers,0⟩ : core.slice.iter.Iter _) = it := ok_injective fresh
  refine .step fun fdes second => .ret ⟨all,?_⟩
  revert second
  suffices Gives (marker_group_loop1 ⟨referrers,0⟩ targets (alloc.vec.Vec.with_capacity Fde (Slice.len referrers)) starts)
      (fun fdes => List.Forall₂ (Row targets.val) referrers.val fdes.val) from this fdes
  unfold marker_group_loop1
  refine .loops (fun x => x.1.slice = referrers ∧ List.Forall₂ (Row targets.val) (referrers.val.take x.1.i) x.2.val) (fun x here => ?_)
    ⟨rfl,by simp [alloc.vec.Vec.with_capacity]⟩
  obtain ⟨it,v⟩ := x
  obtain ⟨same,so_far⟩ := here
  dsimp only at same so_far
  unfold bald_gc_unwind.marker_group_loop1.body
  refine .step fun r next => ?_
  obtain ⟨o,it1⟩ := r
  obtain ⟨keeps,ends,goes⟩ := next_element _ next
  dsimp only at keeps ends goes
  cases o with
  | none =>
    have past := (ends rfl).1
    rw [same] at past
    exact .ret (by simpa [List.take_of_length_le past] using so_far)
  | some p =>
    obtain ⟨there,on⟩ := goes p rfl
    rw [same] at there
    obtain ⟨func,n⟩ := p
    refine .step fun n1 cast => .step fun i start => .step fun T found => .step fun len short => .step fun v1 push => .ret ⟨keeps.trans same,?_⟩
    have n_ : n1.val = n.val := by rw [← ok_injective cast]; simp
    have start := each _ _ (got i start)
    have found : targets.val[n.val]? = some T := n_ ▸ ScanFrames.indexed found
    dsimp only
    rw [on,List.take_add_one,there,pushed _ push]
    refine List.rel_append so_far (.cons ⟨T,found,rfl,by rw [start,n_],?_⟩ .nil)
    have bound := offset_le targets.val (n.val+1)
    rw [offset_next found] at bound
    rw [← ok_injective short,UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change T.val.length < 2^32; omega)

/-- What a record of the group keeps: the sections of its name. -/
private theorem of_row {g : ArmedFdeGroup} {targets : Table} (all : g.lsdas.val = targets.flatMap (·.val)) {r f} (row : Row targets r f) :
    ∃ T, targets[r.2.val]? = some T ∧ UnwindPass.of g f = T.val ∧ f.func = r.1 := by
  obtain ⟨T,found,func,start,len⟩ := row
  exact ⟨T,found,by rw [UnwindPass.of,all,start,len,piece found],func⟩

/-- A section keeps another one in this group exactly if it refers to a marker that selects it. The records lie in the group's list,
and those of one name share a range, as the fixpoint needs. -/
theorem marker_exact (targets : Slice (alloc.vec.Vec InputSectionId)) (referrers : Slice (InputSectionId × Std.U32))
    (few : (targets.val.flatMap (·.val)).length < 2^32) : Gives (marker_group targets referrers) fun g =>
      (∀ a b, UnwindPass.Keeps g a b ↔ ∃ n T, (a,n) ∈ referrers.val ∧ targets.val[n.val]? = some T ∧ b ∈ T.val) ∧ UnwindPass.Fits g ∧
        g.fdes.val.length = referrers.val.length ∧ ∀ gs : List ArmedFdeGroup, ChaseWaiting.Shared (gs ++ [g]) gs.length := by
  intro g run
  obtain ⟨all,rows⟩ := marker_rows targets referrers few g run
  have back {f} (mem : f ∈ g.fdes.val) : ∃ r ∈ referrers.val, Row targets.val r f := by
    obtain ⟨k,inside,rfl⟩ := List.mem_iff_getElem.mp mem
    exact ⟨_,List.getElem_mem (by rw [rows.length_eq]; exact inside),(List.forall₂_iff_get.mp rows).2 k (by rw [rows.length_eq]; exact inside) inside⟩
  refine ⟨fun a b => ⟨?_,?_⟩,?_,rows.length_eq.symm,?_⟩
  · rintro ⟨f,mem,rfl,kept⟩
    obtain ⟨r,listed,row⟩ := back mem
    obtain ⟨T,found,of_,func⟩ := of_row all row
    exact ⟨r.2,T,func ▸ listed,found,of_ ▸ kept⟩
  · rintro ⟨n,T,listed,found,kept⟩
    obtain ⟨k,inside,is⟩ := List.mem_iff_getElem.mp listed
    have inside' : k < g.fdes.val.length := by rw [← rows.length_eq]; exact inside
    have row := (List.forall₂_iff_get.mp rows).2 k inside inside'
    simp only [List.get_eq_getElem,is] at row
    obtain ⟨T',found',of_,func⟩ := of_row all row
    obtain rfl : T = T' := Option.some.inj (found.symm.trans found')
    exact ⟨_,List.getElem_mem inside',func,of_ ▸ kept⟩
  · intro f mem
    obtain ⟨r,-,T,found,-,start,len⟩ := back mem
    have bound := offset_le targets.val (r.2.val+1)
    rw [offset_next found] at bound
    rw [all,start,len]
    exact bound
  · intro gs i G i' G' f f' low low' at_ at_' mem mem' same nonempty t kept
    have mine {i G} (low : gs.length ≤ i) (at_ : (gs ++ [g])[i]? = some G) : G = g := by
      rw [List.getElem?_append_right low] at at_
      obtain ⟨zero,is⟩ := List.getElem?_eq_some_iff.mp at_
      simp at zero
      simpa [zero] using is.symm
    obtain rfl  := mine low at_
    obtain rfl  := mine low' at_'
    obtain ⟨r,-,row⟩ := back mem
    obtain ⟨r',-,row'⟩ := back mem'
    obtain ⟨T,found,of_,-⟩ := of_row all row
    obtain ⟨T',found',of_',-⟩ := of_row all row'
    obtain ⟨_,again,-,start,len⟩ := row
    obtain rfl : T = _ := Option.some.inj (found.symm.trans again)
    obtain ⟨_,again',-,start',-⟩ := row'
    obtain rfl : T' = _ := Option.some.inj (found'.symm.trans again')
    rw [of_]
    rw [of_'] at kept
    have some' : 0 < T'.val.length := List.length_pos_of_mem kept
    rcases Nat.lt_trichotomy r.2.val r'.2.val with less | eq | more
    · have := offset_mono targets.val less
      rw [Nat.succ_eq_add_one,offset_next found] at this
      omega
    · rw [eq] at found
      obtain rfl := Option.some.inj (found.symm.trans found')
      exact kept
    · have := offset_mono targets.val more
      rw [Nat.succ_eq_add_one,offset_next found'] at this
      omega

/-- What `gc_finish` hands to the fixpoint: the groups of the unwind records and the group of the markers. -/
theorem armed_exact {gs : List ArmedFdeGroup} {g : ArmedFdeGroup} (fits : ∀ G ∈ gs, UnwindPass.Fits G) (last : UnwindPass.Fits g)
    (same : ChaseWaiting.Shared (gs ++ [g]) gs.length) (count : gs.length + 1 < 2^32) (few : ∀ G ∈ gs, G.fdes.val.length < 2^32)
    (few' : g.fdes.val.length < 2^32) : ConditionalEdges.Armed (gs ++ [g]) gs.length where
  fits G mem := by
    rcases List.mem_append.mp mem with old | new
    · exact fits G old
    · exact List.mem_singleton.mp new ▸ last
  same := same
  last := by simp
  few := ⟨by simpa using count,fun G mem => by
    rcases List.mem_append.mp mem with old | new
    · exact few G old
    · exact List.mem_singleton.mp new ▸ few'⟩

/-- The same without markers. -/
theorem armed_alone {gs : List ArmedFdeGroup} (fits : ∀ G ∈ gs, UnwindPass.Fits G) (count : gs.length < 2^32)
    (few : ∀ G ∈ gs, G.fdes.val.length < 2^32) : ConditionalEdges.Armed gs gs.length where
  fits := fits
  same g G g' G' f f' low _ at_ := by rw [List.getElem?_eq_none low] at at_; cases at_
  last := ⟨le_rfl,by omega⟩
  few := ⟨count,few⟩

#print axioms marker_rows
#print axioms marker_exact
#print axioms armed_exact
#print axioms armed_alone
end MarkerGroup
