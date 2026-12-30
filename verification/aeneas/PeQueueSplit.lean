import PeQueueList

/-! Each worker finds the events of its names together (`bald_pe_extract_level::List::split`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue
namespace PeLevelRust
open PeQueueRust
-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open bald_pe_extract_level (What Job Turn Event)
open CountSort
open PeLevel (Act)

/-- The part of the names that an event is for. -/
def partIs (e : Event) : Nat := e.id.val / 2^16

theorem add_checked {ty : UScalarTy} {x y z : UScalar ty} (h : (x + y : Result (UScalar ty)) = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h] at this
  exact this.2.1

theorem add_u32 {x y z : Std.U32} (h : lift (Std.U32.wrapping_add x y) = ok z) (small : x.val + y.val < 2^32) : z.val = x.val + y.val := by
  cases same h
  refine (UScalar.wrapping_add_val_eq ..).trans ?_
  exact Nat.mod_eq_of_lt (by simpa [U32.size,U32.numBits] using small)

theorem add_usize (wide : System.Platform.numBits = 64) {x y z : Std.Usize} (h : lift (Std.Usize.wrapping_add x y) = ok z) (small : x.val + y.val < 2^64) : z.val = x.val + y.val := by
  cases same h
  refine (UScalar.wrapping_add_val_eq ..).trans ?_
  exact Nat.mod_eq_of_lt (by simpa [Usize.size,Usize.numBits,wide] using small)

theorem shr16 {x y : Std.U32} (h : (x >>> bald_pe_extract_level.WIDTH_BITS : Result Std.U32) = ok y) : y.val = x.val / 2^16 := by
  rw [width_val] at h
  have e : (x >>> 16#u32 : Result Std.U32) = ok ⟨x.bv >>> 16⟩ := rfl
  rw [e] at h
  cases same h
  exact (BitVec.toNat_ushiftRight ..).trans (Nat.shiftRight_eq_div_pow ..)

theorem shr16_wraps {x y : Std.U32} (h : lift (Std.U32.wrapping_shr x bald_pe_extract_level.WIDTH_BITS) = ok y) : y.val = x.val / 2^16 := by
  rw [width_val] at h
  cases same h
  exact (BitVec.toNat_ushiftRight x.bv 16).trans (Nat.shiftRight_eq_div_pow ..)

theorem shr16_long (wide : System.Platform.numBits = 64) {x y : Std.Usize} (h : (x >>> bald_pe_extract_level.WIDTH_BITS : Result Std.Usize) = ok y) : y.val = x.val / 2^16 := by
  rw [width_val] at h
  change UScalar.shiftRight x (16#u32 : Std.U32).val = _ at h
  unfold UScalar.shiftRight at h
  rw [ite_eq_left (by simp only [UScalarTy.numBits,wide]; decide)] at h
  cases same h
  exact (BitVec.toNat_ushiftRight x.bv 16).trans (Nat.shiftRight_eq_div_pow ..)

theorem shr16_long_wraps (wide : System.Platform.numBits = 64) {x y : Std.Usize} (h : lift (Std.Usize.wrapping_shr x bald_pe_extract_level.WIDTH_BITS) = ok y) : y.val = x.val / 2^16 := by
  rw [width_val] at h
  cases same h
  have : (16#u32 : Std.U32).val % UScalarTy.Usize.numBits = 16 := by simp only [UScalarTy.numBits,wide]; rfl
  change (x.bv.ushiftRight ((16#u32 : Std.U32).val % UScalarTy.Usize.numBits)).toNat = _
  rw [this]
  exact (BitVec.toNat_ushiftRight x.bv 16).trans (Nat.shiftRight_eq_div_pow ..)

theorem part_ok (wide : System.Platform.numBits = 64) {e : Event} {i : Std.Usize}
    (h : bald_pe_extract_level.List.split.closure.Insts.CoreOpsFunctionFnTupleShared1EventUsize.call () e = ok i) : i.val = partIs e := by
  unfold bald_pe_extract_level.List.split.closure.Insts.CoreOpsFunctionFnTupleShared1EventUsize.call at h
  obtain ⟨x,shift,h⟩ := bind_ok.mp h
  have : x.val = e.id.val / 2^16 := by
    first
    | exact shr16 shift
    | exact shr16_wraps shift
  cases same h
  rw [cast_long wide,this]; rfl

/-- The number at a place of a table. -/
def countAt (v : List Std.U32) (k : Nat) : Nat := ((v[k]?).map (·.val)).getD 0

theorem countAt_set {v : List Std.U32} {i : Nat} {x : Std.U32} (lt : i < v.length) (k : Nat) : countAt (v.set i x) k = if k = i then x.val else countAt v k := by
  unfold countAt
  split
  · rename_i e; subst e; rw [List.getElem?_set_self lt]; rfl
  · rename_i e; rw [List.getElem?_set_ne (Ne.symm e)]

/-- Counting the events of each part, a place on. -/
theorem counts_ok (wide : System.Platform.numBits = 64) {events : alloc.vec.Vec Event} {v w : alloc.vec.Vec Std.U32} {it}
    (into : alloc.vec.IntoIteratorSharedVec.into_iter events = ok it)
    (h : bald_pe_extract_level.List.split_loop0 it v = ok w) (zero : ∀ k, countAt v.val k = 0) (_few : events.val.length < 2^32) :
    w.val.length = v.val.length ∧ countAt w.val 0 = 0 ∧ ∀ k, countAt w.val (k+1) = (having partIs events.val k).length := by
  unfold bald_pe_extract_level.List.split_loop0 at h
  have left_ : ForLoops.left it = events.val := by
    cases same into
    simp [ForLoops.left,deref_part]
  refine ForLoops.over (rem := ForLoops.left)
    (inv := fun seen w => w.val.length = v.val.length ∧ countAt w.val 0 = 0 ∧ ∀ k, countAt w.val (k+1) = (having partIs seen k).length)
    (post := fun w => w.val.length = v.val.length ∧ countAt w.val 0 = 0 ∧ ∀ k, countAt w.val (k+1) = (having partIs events.val k).length)
    h ⟨rfl,zero 0,fun k => by rw [zero]; rfl⟩ ?_
  rintro seen jt w r cut ⟨len,first,rest⟩ run
  unfold bald_pe_extract_level.List.split_loop0.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := ForLoops.reads _ _ _ next
  cases o with
  | none =>
    cases same run
    exact ⟨next,fun x => by rw [left_] at x; exact x⟩
  | some e =>
    dsimp only at run next
    obtain ⟨i,part,run⟩ := bind_ok.mp run
    have part := part_ok wide part
    have small : partIs e < 2^16 := by
      have : e.id.val < 2^32 := by simpa using e.id.hBounds
      unfold partIs; omega
    obtain ⟨i1,add,run⟩ := bind_ok.mp run
    have add : i1.val = i.val + 1 := by
      first
      | exact add_checked add
      | exact add_usize wide add (by rw [part]; show _ + 1 < _; omega)
    obtain ⟨⟨x,put⟩,got,run⟩ := bind_ok.mp run
    obtain ⟨at_,put_⟩ := index_mut_vec got
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have x_ : x.val = (having partIs seen (partIs e)).length := by
      rw [← rest,← part,← add]; simp [countAt,at_]
    obtain ⟨y,sum,run⟩ := bind_ok.mp run
    have total : seen.length + (e :: ForLoops.left it').length = events.val.length := by rw [← next,← List.length_append,← cut,left_]
    have sum : y.val = x.val + 1 := by
      have : (having partIs seen (partIs e)).length ≤ seen.length := List.length_filter_le ..
      simp only [List.length_cons] at total
      first
      | exact add_checked sum
      | exact add_u32 sum (by rw [x_]; show _ + 1 < _; omega)
    cases same run
    refine ⟨e,next,by rw [put_]; simpa using len,?_,fun k => ?_⟩
    · rw [put_,countAt_set lt]; rw [ite_eq_right (by omega)]; exact first
    · rw [put_,countAt_set lt,having_append,List.length_append]
      by_cases is : k = partIs e
      · subst is
        rw [ite_eq_left (by omega),sum,x_]; simp [having]
      · rw [ite_eq_right (by omega),rest]; simp [having,Ne.symm is]

/-- Adding up from the first on. -/
theorem sums_ok {v w : alloc.vec.Vec Std.U32} {it : core.ops.range.Range Std.Usize} (from_ : it.start.val = 1) (upto : it.end.val = v.val.length)
    (h : bald_pe_extract_level.List.split_loop1 it v = ok w) {b : Nat} (_low : b < 2^32) {s : Nat → Nat} (zero : countAt v.val 0 = s 0)
    (sum : ∀ k, k+1 < v.val.length → s k + countAt v.val (k+1) = s (k+1)) (_le : ∀ k, s k ≤ b) :
    w.val.length = v.val.length ∧ ∀ k, k < v.val.length → countAt w.val k = s k := by
  unfold bald_pe_extract_level.List.split_loop1 at h
  have whole : ForLoops.ahead it = List.range' 1 (v.val.length - 1) := by simp [ForLoops.ahead,from_,upto]
  refine ForLoops.over (rem := ForLoops.ahead)
    (inv := fun seen w => w.val.length = v.val.length ∧ (∀ k, k ≤ seen.length → k < v.val.length → countAt w.val k = s k) ∧ ∀ k, seen.length < k → countAt w.val k = countAt v.val k)
    (post := fun w => w.val.length = v.val.length ∧ ∀ k, k < v.val.length → countAt w.val k = s k)
    h ⟨rfl,fun k z _ => by simp at z; subst z; exact zero,fun _ _ => rfl⟩ ?_
  rintro seen jt w r cut ⟨len,done_,rest⟩ run
  unfold bald_pe_extract_level.List.split_loop1.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := ForLoops.reads_range _ _ _ next
  cases o with
  | none =>
    cases same run
    refine ⟨next,fun ⟨len,all,_⟩ => ⟨len,fun k lt => all k ?_ lt⟩⟩
    rw [whole,List.length_range']; omega
  | some i =>
    dsimp only at run next
    have cut := cut
    rw [next,whole] at cut
    have at_ : i.val = seen.length + 1 := by
      have := congrArg (·[seen.length]?) cut
      simp only [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero] at this
      obtain ⟨_,this⟩ := List.getElem?_eq_some_iff.mp this
      rw [List.getElem_range'] at this
      omega
    obtain ⟨i0,minus,run⟩ := bind_ok.mp run
    have i0_ : i0.val = seen.length := by
      have : i0.val = i.val - (1#usize : Std.Usize).val := by
        first
        | exact place_ok minus (by rw [at_]; show 1 ≤ _; omega)
        | exact place_wraps minus (by rw [at_]; show 1 ≤ _; omega)
      rw [this,at_]; rfl
    obtain ⟨a,ga,run⟩ := bind_ok.mp run
    have ga := index_vec ga
    obtain ⟨⟨x,put⟩,got,run⟩ := bind_ok.mp run
    obtain ⟨gx,put_⟩ := index_mut_vec got
    have lt := (List.getElem?_eq_some_iff.mp gx).1
    have a_ : a.val = s seen.length := by
      rw [← done_ seen.length (Nat.le_refl _) (by omega),← i0_]; simp [countAt,ga]
    have x_ : x.val = countAt v.val (seen.length+1) := by
      have := rest (seen.length+1) (Nat.lt_succ_self _)
      rw [← this,← at_]; simp [countAt,gx]
    have next_ := sum seen.length (by omega)
    obtain ⟨y,add,run⟩ := bind_ok.mp run
    have y_ : y.val = s (seen.length+1) := by
      have : y.val = x.val + a.val := by
        first
        | exact add_checked add
        | exact add_u32 add (by have := _le (seen.length+1); omega)
      omega
    cases same run
    refine ⟨_,next,by rw [put_]; simpa using len,fun k le_ lt_ => ?_,fun k gt => ?_⟩
    · rw [put_,countAt_set lt]
      split
      · rename_i e; rw [y_,e,at_]
      · rename_i e
        simp only [List.length_append,List.length_singleton] at le_
        exact done_ k (by omega) lt_
    · simp only [List.length_append,List.length_singleton] at gt
      rw [put_,countAt_set lt,ite_eq_right (by omega)]
      exact rest k (by omega)

/-- Each event goes to the next free place of its part. -/
theorem places_ok (wide : System.Platform.numBits = 64) {events out : alloc.vec.Vec Event} {v : alloc.vec.Vec Std.U32} {w : alloc.vec.Vec Event}
    (h : bald_pe_extract_level.List.split_loop2 events v out = ok w) (_few : events.val.length < 2^32) (long : out.val.length = events.val.length)
    (inside : ∀ e ∈ events.val, partIs e < v.val.length) (starts : ∀ k, k < v.val.length → countAt v.val k = below partIs events.val k) :
    Placed partIs events.val events.val w.val := by
  unfold bald_pe_extract_level.List.split_loop2 at h
  refine ForLoops.over (rem := fun v : alloc.vec.into_iter.IntoIter Event => alloc.vec.Vec.val v)
    (inv := fun seen x => Placed partIs events.val seen x.2.val ∧ x.1.val.length = v.val.length ∧ ∀ k, k < v.val.length → countAt x.1.val k = free partIs events.val seen k)
    (post := fun w => Placed partIs events.val events.val w.val)
    h ⟨Placed.start _ long,rfl,fun k lt => by rw [starts k lt]; simp [free,having]⟩ ?_
  rintro seen jt ⟨f,out⟩ r cut ⟨here,len,frees⟩ run
  unfold bald_pe_extract_level.List.split_loop2.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := ForLoops.reads_vec _ _ _ next
  cases o with
  | none =>
    cases same run
    exact ⟨next,fun x => x.1⟩
  | some e =>
    dsimp only at run next here len frees
    have cut_ : events.val = seen ++ e :: alloc.vec.Vec.val it' := by rw [← next]; exact cut
    have in_ := inside e (by rw [cut_]; simp)
    obtain ⟨i,part,run⟩ := bind_ok.mp run
    have part := part_ok wide part
    obtain ⟨⟨x,put⟩,got,run⟩ := bind_ok.mp run
    obtain ⟨gx,put_⟩ := index_mut_vec got
    have lt := (List.getElem?_eq_some_iff.mp gx).1
    have x_ : x.val = free partIs events.val seen (partIs e) := by
      rw [← frees _ in_,← part]; simp [countAt,gx]
    have less := Placed.free_lt partIs cut_
    have most := below_le partIs events.val (partIs e + 1)
    obtain ⟨_,c,run⟩ := bind_ok.mp run
    cases same c
    obtain ⟨⟨old,put1⟩,got1,run⟩ := bind_ok.mp run
    obtain ⟨_,put1_⟩ := index_mut_vec got1
    obtain ⟨y,add,run⟩ := bind_ok.mp run
    have y_ : y.val = x.val + 1 := by
      first
      | exact add_checked add
      | exact add_u32 add (by rw [x_]; show _ + 1 < _; omega)
    cases same run
    obtain ⟨placed_,free_⟩ := here.step partIs cut_
    refine ⟨e,next,?_,by rw [put_]; simpa using len,fun k lt_ => ?_⟩
    · dsimp only
      rw [put1_,cast_long wide,x_]; exact placed_
    · dsimp only
      rw [put_,countAt_set lt,free_ k,part]
      split
      · rename_i e_; rw [y_,x_,e_]
      · exact frees k lt_

/-- **`List::split`**: each part has its events, in their order. -/
theorem split_ok (wide : System.Platform.numBits = 64) {l : bald_pe_extract_level.List} {ends : alloc.vec.Vec Std.U32} {j : Job}
    (h : bald_pe_extract_level.List.split l ends = ok j)
    (given : l.at.val < 2^32 → l.last.val < 2^32 → l.events.val.length ≤ l.at.val ∧ ∀ e ∈ l.events.val, e.id.val ≤ l.last.val) :
    l.at.val < 2^32 - 1 ∧ l.last.val < 2^32 - 1 ∧ j.ends = ends ∧ j.last = l.last ∧
      ∀ part, cutOf j part = l.events.val.filter fun e => decide (partIs e = part) := by
  unfold bald_pe_extract_level.List.split at h
  obtain ⟨m,c,h⟩ := bind_ok.mp h
  have m_ : m.val = max l.at.val l.last.val := by cases same c; exact larger ..
  obtain ⟨n,c,h⟩ := bind_ok.mp h
  have n_ : n.val = 2^32 - 1 := by
    cases same c
    rw [cast_long wide]; rfl
  obtain ⟨_,asserted,h⟩ := bind_ok.mp h
  have asserted : m.val < n.val := by
    unfold massert at asserted
    split at asserted
    · rename_i lt; simpa using lt
    · simp at asserted
  have a : l.at.val < 2^32 - 1 := by omega
  have b : l.last.val < 2^32 - 1 := by omega
  obtain ⟨count,inside⟩ := given (by omega) (by omega)
  refine ⟨a,b,?_⟩
  obtain ⟨p,shift,h⟩ := bind_ok.mp h
  have p_ : p.val = l.last.val / 2^16 := by
    first
    | exact shr16_long wide shift
    | exact shr16_long_wraps wide shift
  obtain ⟨k,add,h⟩ := bind_ok.mp h
  have k_ : k.val = p.val + 2 := by
    first
    | exact add_checked add
    | exact add_usize wide add (by show _ + 2 < _; omega)
  obtain ⟨v0,fresh,h⟩ := bind_ok.mp h
  have v0_ : v0.val = List.replicate k.val 0#u32 := by
    obtain ⟨w,run,is,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 k rfl)
    rw [run] at fresh; cases same fresh; exact is
  obtain ⟨it,into,h⟩ := bind_ok.mp h
  obtain ⟨v1,counted,h⟩ := bind_ok.mp h
  have zero : ∀ i, countAt v0.val i = 0 := fun i => by
    unfold countAt
    rw [v0_,List.getElem?_replicate]
    split <;> rfl
  obtain ⟨len1,first,rest⟩ := counts_ok wide into counted zero (by omega)
  obtain ⟨v2,added,h⟩ := bind_ok.mp h
  have size : v1.val.length = k.val := by rw [len1,v0_]; simp
  obtain ⟨len2,sums_⟩ := sums_ok rfl (by simp) added (b := l.events.val.length) (by omega) (s := below partIs l.events.val)
    (by rw [first]; simp [below]) (fun i _ => by rw [rest,below_succ]) (below_le partIs _)
  obtain ⟨v3,cloned,h⟩ := bind_ok.mp h
  have : v3 = v2 := by
    unfold alloc.vec.CloneVec.clone at cloned
    obtain ⟨s',c,cloned⟩ := bind_ok.mp cloned
    obtain ⟨s'',run,is⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v2.slice) fun _ _ => rfl)
    rw [run] at c
    cases same c
    cases same cloned
    rw [← is]
  subst this
  obtain ⟨blank,made,h⟩ := bind_ok.mp h
  have blank_ : blank.val.length = l.events.val.length := by
    obtain ⟨w,run,is,_⟩ := Straight.result (alloc.vec.from_elem_global_spec bald_pe_extract_level.Event.Insts.CoreCloneClone ⟨0#u32,0#u32,.Load⟩
      (alloc.vec.Vec.len l.events) (by unfold bald_pe_extract_level.Event.Insts.CoreCloneClone bald_pe_extract_level.Event.Insts.CoreCloneClone.clone; rfl))
    rw [run] at made
    cases same made
    simp [is]
  obtain ⟨it2,into2,h⟩ := bind_ok.mp h
  cases same into2
  obtain ⟨sorted_,went,h⟩ := bind_ok.mp h
  cases same h
  have len3 : v3.val.length = k.val := by omega
  have pl := places_ok wide went (by omega) blank_ (fun e m => by
    have := inside e m
    rw [len3,k_,p_]
    have : partIs e ≤ l.last.val / 2^16 := Nat.div_le_div_right this
    omega) (fun i lt => sums_ i (by omega))
  refine ⟨rfl,rfl,fun part => ?_⟩
  unfold cutOf
  dsimp only
  by_cases lt : part + 1 < v3.val.length
  · rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem lt]
    have one := sums_ part (by omega)
    have two := sums_ (part+1) (by omega)
    simp only [countAt,List.getElem?_eq_getElem (show part < v3.val.length by omega),List.getElem?_eq_getElem lt,Option.map_some,Option.getD_some] at one two
    dsimp only
    rw [one,two]
    unfold List.slice
    have := pl.all partIs part
    rw [below_succ,Nat.add_sub_cancel_left]
    exact this
  · have : l.events.val.filter (fun e => decide (partIs e = part)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun e m => ?_
      have := inside e m
      have : partIs e ≤ l.last.val / 2^16 := Nat.div_le_div_right this
      simp only [decide_eq_true_eq]
      omega
    rw [this,List.getElem?_eq_none (show v3.val.length ≤ part+1 by omega)]
    cases v3.val[part]? <;> rfl

/-- Members that were loaded before only end the wait for their names. -/
theorem repeats_ok {at_ place : Std.Usize} {l : bald_archive_extract.IdState} {repeats rest : Slice (Std.Usize × Std.Usize)} {v v' : alloc.vec.Vec Event} {a a' m m' : Std.Usize} {st}
    (h : bald_pe_extract_level.list_loop0_loop0 repeats at_ l v a m place = ok (rest,st,v',a',m'))
    {known : Nat → Bool} (is : ∀ id, known id = decide (bits l.bits.val id &&& 1 ≠ 0)) {raws : List Raw} (sofar : Noted' known raws a m v.val) :
    st = l ∧ ∃ gap, (∀ x ∈ gap, x.2 = Act.claim) ∧ Noted' known (raws ++ gap) a' m' v'.val := by
  unfold bald_pe_extract_level.list_loop0_loop0 at h
  refine PartialLoop.returns (fun x => x.2.1 = l ∧ ∃ gap, (∀ x ∈ gap, x.2 = Act.claim) ∧ Noted' known (raws ++ gap) x.2.2.2.1 x.2.2.2.2 x.2.2.1.val)
    (fun x => x.2.1 = l ∧ ∃ gap, (∀ x ∈ gap, x.2 = Act.claim) ∧ Noted' known (raws ++ gap) x.2.2.2.1 x.2.2.2.2 x.2.2.1.val) ?_ ⟨rfl,[],by simp,by simpa using sofar⟩ h
  rintro ⟨rp,s,w,b,n⟩ r ⟨rfl,gap,idle,here⟩ run
  dsimp only at run
  unfold bald_pe_extract_level.list_loop0_loop0.body at run
  split at run
  · obtain ⟨⟨before,reason⟩,_,run⟩ := bind_ok.mp run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    split at run
    · obtain ⟨l1,note,run⟩ := bind_ok.mp run
      cases same run
      obtain ⟨st,n1⟩ := note_ok note is here
      refine ⟨st,gap ++ [(reason.val,.claim)],fun x m => ?_,by simpa [actOf] using n1⟩
      rcases List.mem_append.mp m with m | m
      · exact idle x m
      · simp at m; rw [m]
    · cases same run; exact ⟨rfl,gap,idle,here⟩
  · cases same run; exact ⟨rfl,gap,idle,here⟩

theorem repeats_left_ok {it} {l : bald_archive_extract.IdState} {v v' : alloc.vec.Vec Event} {a a' m m' : Std.Usize} {st}
    (h : bald_pe_extract_level.list_loop1 it l v a m = ok (st,v',a',m'))
    {known : Nat → Bool} (is : ∀ id, known id = decide (bits l.bits.val id &&& 1 ≠ 0)) {raws : List Raw} (sofar : Noted' known raws a m v.val) :
    st = l ∧ ∃ gap, (∀ x ∈ gap, x.2 = Act.claim) ∧ Noted' known (raws ++ gap) a' m' v'.val := by
  unfold bald_pe_extract_level.list_loop1 at h
  refine PartialLoop.returns (fun x => x.2.1 = l ∧ ∃ gap, (∀ x ∈ gap, x.2 = Act.claim) ∧ Noted' known (raws ++ gap) x.2.2.2.1 x.2.2.2.2 x.2.2.1.val)
    (fun x => x.1 = l ∧ ∃ gap, (∀ x ∈ gap, x.2 = Act.claim) ∧ Noted' known (raws ++ gap) x.2.2.1 x.2.2.2 x.2.1.val) ?_ ⟨rfl,[],by simp,by simpa using sofar⟩ h
  rintro ⟨jt,s,w,b,n⟩ r ⟨rfl,gap,idle,here⟩ run
  unfold bald_pe_extract_level.list_loop1.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  cases o with
  | none => cases same run; exact ⟨rfl,gap,idle,here⟩
  | some x =>
    obtain ⟨before,reason⟩ := x
    obtain ⟨l1,note,run⟩ := bind_ok.mp run
    cases same run
    obtain ⟨st,n1⟩ := note_ok note is here
    refine ⟨st,gap ++ [(reason.val,.claim)],fun x m => ?_,by simpa [actOf] using n1⟩
    rcases List.mem_append.mp m with m | m
    · exact idle x m
    · simp at m; rw [m]

theorem Listed.end_le {ts : List Turn} {raws : List Raw} {ends : List Nat} (h : Listed ts raws ends) : ∀ e ∈ ends, e ≤ raws.length := by
  induction h with
  | nil => simp
  | snoc before idle does_ ih =>
    intro e m
    rcases List.mem_append.mp m with m | m
    · have := ih e m; simp only [List.length_append]; omega
    · simp at m; subst m; simp

/-- What a job has of some files. -/
structure JobOf (known : Nat → Bool) (ts : List Turn) (j : Job) (raws gap : List Raw) : Prop where
  listed : Listed ts raws (j.ends.val.map (·.val))
  idle : ∀ x ∈ gap, x.2 = Act.claim
  few : (raws ++ gap).length < 2^32
  last : j.last.val < 2^32 - 1
  names : ∀ r ∈ raws ++ gap, r.1 ≤ j.last.val
  parts : ∀ part job, (cutOf j part).map (eventOf job) = (placed job 0 (raws ++ gap)).filter fun e => keep known e && decide (e.id / 2^16 = part)

/-- **`list`**: a job has what its files do, in their order. -/
theorem list_ok (wide : System.Platform.numBits = 64) {at_ : Std.Usize} {turns : Slice Turn} {repeats : Slice (Std.Usize × Std.Usize)} {l : bald_archive_extract.IdState}
    {line : Slice Bool} {j : Job} (h : bald_pe_extract_level.list (at_,turns) repeats l line = ok j)
    {known : Nat → Bool} (is : ∀ id, known id = decide (bits l.bits.val id &&& 1 ≠ 0)) : ∃ raws gap, JobOf known turns.val j raws gap := by
  unfold bald_pe_extract_level.list at h
  dsimp only at h
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨⟨rp,st,v,a,m,ends⟩,ran,h⟩ := bind_ok.mp h
  have small : 2^33 ≤ Std.Usize.max := by simp [Std.Usize.max,Std.Usize.numBits,wide]
  have : st = l ∧ ∃ raws es, Listed turns.val raws es ∧ Noted' known raws a m v.val ∧ (raws.length < 2^32 → ends.val.map (·.val) = es) := by
    unfold bald_pe_extract_level.list_loop0 at ran
    refine ForLoops.over (rem := ForLoops.numbered)
      (inv := fun seen x => x.2.1 = l ∧ ∃ raws es, Listed (seen.map (·.1)) raws es ∧ Noted' known raws x.2.2.2.1 x.2.2.2.2.1 x.2.2.1.val ∧
        (raws.length < 2^32 → x.2.2.2.2.2.val.map (·.val) = es))
      (post := fun x => x.2.1 = l ∧ ∃ raws es, Listed turns.val raws es ∧ Noted' known raws x.2.2.2.1 x.2.2.2.2.1 x.2.2.1.val ∧
        (raws.length < 2^32 → x.2.2.2.2.2.val.map (·.val) = es))
      ran ⟨rfl,[],[],.nil,⟨by simp,by simp,fun _ _ _ => by simp [placed]⟩,fun _ => rfl⟩ ?_
    rintro seen jt ⟨rp,s,w,b,n,ends⟩ r cut ⟨rfl,raws,es,listed,here,ends_⟩ run
    unfold bald_pe_extract_level.list_loop0.body at run
    obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
    have next := ForLoops.reads_numbered _ _ _ next
    cases o with
    | none =>
      cases same run
      refine ⟨next,fun x => ?_⟩
      simpa [ForLoops.numbered,ForLoops.left] using x
    | some x =>
      obtain ⟨place,t⟩ := x
      dsimp only at run next here ends_
      obtain ⟨⟨rp1,s1,w1,b1,n1⟩,reps,run⟩ := bind_ok.mp run
      obtain ⟨st1,gap,idle,here1⟩ := repeats_ok reps is here
      obtain ⟨l1,turn,run⟩ := bind_ok.mp run
      obtain ⟨s2,mine,does_,here2⟩ := turn_ok wide turn (by dsimp only; rw [st1]; exact is) here1
      obtain ⟨_,c,run⟩ := bind_ok.mp run
      cases same c
      obtain ⟨ends1,push,run⟩ := bind_ok.mp run
      cases same run
      refine ⟨_,next,s2.trans st1,_,_,by rw [List.map_append]; exact listed.snoc idle does_,here2,fun few => ?_⟩
      have few_ : raws.length < 2^32 := by simp only [List.length_append] at few; omega
      dsimp only
      rw [PartialLoop.pushed _ push,List.map_append,ends_ few_]
      have := here2.count
      simp only [List.map_cons,List.map_nil]
      rw [short32 (by omega),this,Nat.min_eq_right (by omega)]
  obtain ⟨st0,raws,es,listed,noted,ends_⟩ := this
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨⟨st1,v1,a1,m1⟩,ran1,h⟩ := bind_ok.mp h
  obtain ⟨_,gap,idle,noted1⟩ := repeats_left_ok ran1 (by rw [st0]; exact is) noted
  have given : a1.val < 2^32 → m1.val < 2^32 → (raws ++ gap).length = a1.val ∧ ∀ job, v1.val.map (eventOf job) = (placed job 0 (raws ++ gap)).filter (keep known) := by
    intro x y
    have len : (raws ++ gap).length = a1.val := by have := noted1.count; omega
    exact ⟨len,noted1.events (by omega) fun r m => Nat.lt_of_le_of_lt (noted1.last r m) y⟩
  obtain ⟨a_,b_,ends1,last_,parts⟩ := split_ok wide h (by
    intro x y
    obtain ⟨len,evs⟩ := given x y
    have evs := evs 0
    refine ⟨?_,fun e m => ?_⟩
    · have := congrArg List.length evs
      rw [List.length_map] at this
      dsimp only
      rw [this,← len]
      refine (List.length_filter_le ..).trans ?_
      simp [placed]
    · have : eventOf 0 e ∈ (placed 0 0 (raws ++ gap)).filter (keep known) := by rw [← evs]; exact List.mem_map_of_mem m
      obtain ⟨z,zm,ze⟩ := List.mem_map.mp (List.mem_filter.mp this).1
      have zm := List.mem_zipIdx zm
      have := noted1.last z.1 (by rw [zm.2.2]; exact List.getElem_mem _)
      have := congrArg PeLevel.Event.id ze
      simp only [eventOf] at this
      dsimp only
      omega)
  dsimp only at a_ b_ last_ parts
  obtain ⟨len,evs⟩ := given (by omega) (by omega)
  refine ⟨raws,gap,by rw [ends1,ends_ (by simp only [List.length_append] at len; omega)]; exact listed,idle,by omega,by rw [last_]; exact b_,by rw [last_]; exact noted1.last,fun part job => ?_⟩
  rw [parts]
  have : ∀ e : Event, decide (partIs e = part) = decide ((eventOf job e).id / 2^16 = part) := fun _ => rfl
  simp only [this]
  have swap : (placed job 0 (raws ++ gap)).filter (fun e => keep known e && decide (e.id / 2^16 = part)) =
      ((placed job 0 (raws ++ gap)).filter (keep known)).filter fun e => decide (e.id / 2^16 = part) := by
    rw [List.filter_filter]
    congr 1
    funext e
    exact Bool.and_comm ..
  rw [swap,← evs job,List.filter_map]
  rfl

end PeLevelRust
