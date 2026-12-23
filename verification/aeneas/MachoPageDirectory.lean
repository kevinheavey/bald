import MachoPageRecord

/-! The segments' directory of a table of chained fixups: how Bald reads it, and how it writes it after a record grew. -/
open Aeneas Aeneas.Std Result
open MachoOctets (step)
open MachoChainRecord (Buffer append)
open bald_macho_incr_chain_pages
namespace MachoPageDirectory
open MachoPageRecord
set_option linter.unusedSimpArgs false

/-- The 32-bit word at `p`. -/
def word (l : List Std.U8) (p : Nat) : Nat := Stub.unsigned (Stub.field l p 4)

theorem read_word {d : Slice Std.U8} {p : Std.Usize} {w : Std.U32} (run : bald_binary_read.read_u32_le d p = ok (some w)) :
    p.val + 4 ≤ d.val.length ∧ w.val = word d.val p.val := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  have sum := Std.Usize.checked_add_bv_spec p 4#usize
  cases e : Std.Usize.checked_add p 4#usize with
  | none =>
    simp [bald_binary_read.read_u32_le,bald_binary_read.slice,bald_binary_read.range_end,lift,e,core.option.Option.filter,core.option.Try.branch,
      core.option.FromResidual.from_residual] at run
  | some m =>
    rw [e] at sum
    have is : m.val = p.val + 4 := sum.2.1
    by_cases fits : m.val ≤ d.val.length
    · refine ⟨by omega,?_⟩
      obtain ⟨s,at_,part⟩ := Stub.middle d p m (by omega) (by omega)
      obtain ⟨a,copy,same⟩ := Stub.four s (by rw [part,List.length_take,List.length_drop]; omega)
      have run' : bald_binary_read.read_u32_le d p = ok (some (core.num.U32.from_le_bytes a)) := by
        simp [bald_binary_read.read_u32_le,bald_binary_read.slice,bald_binary_read.range_end,lift,e,core.option.Option.filter,core.option.Try.branch,fits,
          bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,core.slice.index.Slice.index,at_,copy,
          core.result.Result.ok]
      rw [run] at run'
      obtain rfl : w = _ := by simpa using run'
      rw [Stub.word32,same,part,word,Stub.field]; congr 2; omega
    · simp [bald_binary_read.read_u32_le,bald_binary_read.slice,bald_binary_read.range_end,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,lift,e,core.option.Option.filter,core.option.Try.branch,
        core.option.FromResidual.from_residual,fits] at run

private theorem rows_read {d : Slice Std.U8} {starts count : Std.Usize} (host : 2^36 ≤ Std.Usize.max) (low : starts.val < 2^32)
    (few : count.val < 2^32) : ∀ (left : Nat) (rows out : alloc.vec.Vec Std.U32), count.val = rows.val.length + left →
    grow.directory_loop d starts count rows = ok (some out) →
    ∃ l, out.val = rows.val ++ l ∧ l.length = left ∧ (∀ i < left, l[i]?.map (·.val) = some (word d.val (starts.val+4+4*(rows.val.length+i)))) := by
  intro left
  induction left with
  | zero =>
    intro rows out all run
    unfold grow.directory_loop at run
    rw [loop.eq_def] at run
    have len : (alloc.vec.Vec.len rows).val = rows.val.length := by simp
    simp only [grow.directory_loop.body,show ¬ alloc.vec.Vec.len rows < count from by change ¬ (alloc.vec.Vec.len rows).val < count.val; omega,
      ite_false,bind_ok] at run
    obtain rfl : rows = out := by simpa using run
    exact ⟨[],by simp,rfl,by simp⟩
  | succ left ih =>
    intro rows out all run
    unfold grow.directory_loop at run
    rw [loop.eq_def] at run
    have len : (alloc.vec.Vec.len rows).val = rows.val.length := by simp
    go run c body
    simp only [grow.directory_loop.body,show alloc.vec.Vec.len rows < count from by change (alloc.vec.Vec.len rows).val < count.val; omega,
      ite_true] at body
    have four : (4#usize : Std.Usize).val = 4 := rfl
    go body a a1
    have a_ := sum (by either a1) (by omega)
    go body b b1
    have b_ := product (by either b1) (by rw [len,four]; omega)
    go body p p1
    have p_ := sum (by either p1) (by rw [b_,len,four]; omega)
    go body o here_
    rcases o with _ | w
    · simp [core.option.Try.branch,core.option.FromResidual.from_residual] at body
      subst body
      simp at run
    simp only [core.option.Try.branch,bind_ok] at body
    go body rows1 push
    obtain rfl : _ = c := by simpa using body
    have pushed : rows1.val = rows.val ++ [w] := by
      obtain ⟨r,run',is⟩ := Straight.result (alloc.vec.Vec.push_spec rows w (by have := count.hBounds; scalar_tac))
      rw [push] at run'
      obtain rfl : rows1 = r := by simpa using run'
      exact is
    have more : rows1.val.length = rows.val.length + 1 := by rw [pushed]; simp
    obtain ⟨l,all_,size,are⟩ := ih rows1 out (by omega) run
    refine ⟨w :: l,by rw [all_,pushed]; simp,by simp [size],?_⟩
    intro i less
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,Option.map_some,(read_word here_).2,p_,a_,b_,len,four]
      congr 2; omega
    | succ i => rw [List.getElem?_cons_succ,are i (by omega),more]; congr 3; omega

/-- `directory` reads one word for each segment. -/
theorem directory_exact {d : Slice Std.U8} {starts count : Std.Usize} {out : alloc.vec.Vec Std.U32} (host : 2^36 ≤ Std.Usize.max)
    (low : starts.val < 2^32) (few : count.val < 2^32) (run : grow.directory d starts count = ok (some out)) :
    out.val.map (·.val) = (List.range count.val).map fun i => word d.val (starts.val+4+4*i) := by
  obtain ⟨l,all,size,are⟩ := rows_read host low few count.val (alloc.vec.Vec.new Std.U32) out (by simp) run
  have : out.val = l := by simpa using all
  rw [this]
  apply List.ext_getElem?
  intro i
  by_cases less : i < count.val
  · rw [List.getElem?_map,are i less]; simp [less]
  · rw [List.getElem?_map,List.getElem?_eq_none (by omega)]; simp; omega

/-- `o` is the least word of `l` over `above`. -/
def Next (l : List Std.U32) (above : Nat) (o : Option Std.U32) : Prop :=
  (∀ w ∈ o, above < w.val ∧ w ∈ l) ∧ ∀ x ∈ l, above < x.val → ∃ w ∈ o, w.val ≤ x.val

private theorem next_run (l : Slice Std.U32) (above : Std.U32) : ∀ (left : Nat) (k : Std.Usize) (seen : List Std.U32) (o r : Option Std.U32),
    left = l.val.length - k.val → Next seen above.val o → grow.first_after_loop l above o k = ok r → Next (seen ++ l.val.drop k.val) above.val r := by
  intro left
  induction left with
  | zero =>
    intro k seen o r all is run
    unfold grow.first_after_loop at run
    rw [loop.eq_def] at run
    have len : (Slice.len l).val = l.val.length := by simp
    simp only [grow.first_after_loop.body,show ¬ k < Slice.len l from by change ¬ k.val < (Slice.len l).val; omega,ite_false,bind_ok] at run
    obtain rfl : o = r := by simpa using run
    rw [List.drop_eq_nil_of_le (by omega),List.append_nil]; exact is
  | succ left ih =>
    intro k seen o r all is run
    have here_ : k.val < l.val.length := by omega
    unfold grow.first_after_loop at run
    rw [loop.eq_def] at run
    have len : (Slice.len l).val = l.val.length := by simp
    go run c body
    simp only [grow.first_after_loop.body,show k < Slice.len l from by change k.val < (Slice.len l).val; omega,ite_true] at body
    go body x get
    obtain ⟨x',get',at_⟩ := Straight.result (Slice.index_usize_spec l k here_)
    rw [get] at get'
    obtain rfl : x = x' := by simpa using get'
    go body o' choose
    go body j next
    obtain rfl : _ = c := by simpa using body
    simp only at run
    have one : (1#usize : Std.Usize).val = 1 := rfl
    have top : l.val.length ≤ Std.Usize.max := l.property
    have j_ := sum (by either next) (by omega)
    have split : seen ++ l.val.drop k.val = (seen ++ [x]) ++ l.val.drop j.val := by
      rw [j_,one,List.drop_eq_getElem_cons here_,at_]; simp
    rw [split]
    refine ih j (seen ++ [x]) o' r (by omega) ?_ run
    have picked : o' = if above.val < x.val ∧ (∀ w ∈ o, x.val < w.val) then some x else o := by
      by_cases big : above.val < x.val
      · have : x > above := big
        simp only [this,ite_true] at choose
        cases o with
        | none => simp [core.option.Option.is_none_or] at choose; simp [big,← choose]
        | some w =>
          simp only [core.option.Option.is_none_or,grow.first_after.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once,bind_ok,
            decide_eq_true_eq] at choose
          have : (x < w) ↔ x.val < w.val := Iff.rfl
          by_cases less : x.val < w.val
          · simp [this,less] at choose; simp [big,less,← choose]
          · simp [this,less] at choose; simp [big,less,← choose]
      · have : ¬ x > above := big
        simp only [this,ite_false] at choose
        simp [big]; simpa using choose.symm
    rw [picked]
    obtain ⟨fits,least⟩ := is
    split_ifs with h
    · refine ⟨by simp [h.1],?_⟩
      intro y mem over
      refine ⟨x,rfl,?_⟩
      rcases List.mem_append.mp mem with m | m
      · obtain ⟨w,mw,le⟩ := least y m over; have := h.2 w mw; omega
      · rw [List.mem_singleton.mp m]
    · refine ⟨fun w mw => ⟨(fits w mw).1,List.mem_append_left _ (fits w mw).2⟩,?_⟩
      intro y mem over
      rcases List.mem_append.mp mem with m | m
      · exact least y m over
      · rw [List.mem_singleton.mp m] at over ⊢
        simp only [over,true_and,not_forall] at h
        obtain ⟨w,mw,le⟩ := h
        exact ⟨w,mw,by omega⟩

/-- `first_after` finds the least word over `above` from segment `first` on. -/
theorem first_after_exact {l : Slice Std.U32} {first : Std.Usize} {above : Std.U32} {r : Option Std.U32}
    (run : grow.first_after l first above = ok r) : Next (l.val.drop first.val) above.val r :=
  next_run l above _ first [] none r rfl ⟨by simp,by simp⟩ run

/-- Where segment `i`'s record goes, which was at `info`: segment `root` to `place`, and a record from `stop` on `delta` later. -/
def moved (root place stop delta i info : Nat) : Nat :=
  if i = root then place else if info ≠ 0 ∧ stop ≤ info then info + delta else info

theorem flatMap_wire (l : List Nat) (n : Nat) : (l.flatMap (wire n)).length = n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons,List.length_append,wire_length,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

private theorem put_run {l : Slice Std.U32} {root place stop delta : Std.Usize} : ∀ (left : Nat) (k : Std.Usize) (out r : Buffer),
    left = l.val.length - k.val → grow.put_directory_loop out l root place stop delta k = ok (.Ok (),r) →
    ∃ ws : List Nat, ws.length = left ∧ (∀ i < left, ws[i]? = l.val[k.val+i]?.map fun w => moved root.val place.val stop.val delta.val (k.val+i) w.val) ∧
      (∀ w ∈ ws, w < 2^32) ∧ r.val = out.val ++ ws.flatMap (wire 4) := by
  intro left
  induction left with
  | zero =>
    intro k out r all run
    unfold grow.put_directory_loop at run
    rw [loop.eq_def] at run
    have len : (Slice.len l).val = l.val.length := by simp
    simp only [grow.put_directory_loop.body,show ¬ k < Slice.len l from by change ¬ k.val < (Slice.len l).val; omega,ite_false,bind_ok] at run
    obtain rfl : out = r := by simpa using run
    exact ⟨[],rfl,by simp,by simp,by simp⟩
  | succ left ih =>
    intro k out r all run
    have here_ : k.val < l.val.length := by omega
    unfold grow.put_directory_loop at run
    rw [loop.eq_def] at run
    have len : (Slice.len l).val = l.val.length := by simp
    go run c body
    simp only [grow.put_directory_loop.body,show k < Slice.len l from by change k.val < (Slice.len l).val; omega,ite_true] at body
    go body x get
    obtain ⟨x',get',at_⟩ := Straight.result (Slice.index_usize_spec l k here_)
    rw [get] at get'
    obtain rfl : x = x' := by simpa using get'
    go body info cast_
    obtain rfl : UScalar.cast .Usize x = info := by simpa [lift] using cast_
    have info_ : (UScalar.cast .Usize x : Std.Usize).val = x.val := by simp
    have one : (1#usize : Std.Usize).val = 1 := rfl
    have top : l.val.length ≤ Std.Usize.max := l.property
    suffices ∃ v : Std.U32, v.val = moved root.val place.val stop.val delta.val k.val x.val ∧ ∃ out1 j, j.val = k.val + 1 ∧
        c = .cont (out1,j) ∧ out1.val = out.val ++ wire 4 v.val by
      clear body
      obtain ⟨v,v_,out1,j,j_,rfl,put⟩ := this
      obtain ⟨ws,size,are,small,is⟩ := ih j out1 r (by omega) run
      refine ⟨v.val :: ws,by simp [size],?_,?_,by rw [is,put]; simp⟩
      · intro i less
        cases i with
        | zero => rw [Nat.add_zero,List.getElem?_eq_getElem here_,← at_,List.getElem?_cons_zero,v_]; rfl
        | succ i => rw [List.getElem?_cons_succ,are i (by omega),j_]; simp only [Nat.add_assoc,Nat.add_comm 1 i]
      · intro w mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact v.hBounds
        · exact small w m
    have finish {v : Std.U32} {n : Nat} {after : Result Std.Usize} (one_ : ∀ j, after = ok j → j.val = k.val + 1) (v_ : v.val = n)
        (body : (do
          let a ← lift (core.num.U32.to_le_bytes v)
          let s ← lift (Array.to_slice a)
          let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
          let j ← after
          ok (.cont (out1,j))) = ok c) : ∃ v : Std.U32, v.val = n ∧ ∃ out1 j, j.val = k.val + 1 ∧
        c = .cont (out1,j) ∧ out1.val = out.val ++ wire 4 v.val := by
      go body _ a1
      obtain rfl := by simpa [lift] using a1
      go body _ a2
      obtain rfl := by simpa [lift] using a2
      go body out1 put
      go body j next
      exact ⟨v,v_,out1,j,one_ j next,by simpa using body.symm,append32 put⟩
    have settled : c = .done (.Ok (),r) ∨ ∃ y, c = .cont y := by
      rcases c with y | y
      · exact .inr ⟨y,rfl⟩
      · exact .inl (congrArg _ (by simpa using run))
    clear run ih
    by_cases first : k = root
    · have : k.val = root.val := congrArg _ first
      simp only [first,ite_true] at body
      rw [moved,ite_eq_left this]
      rcases settled with rfl | ⟨y,rfl⟩ <;> (fit body v h; rw [← first] at body; exact finish (fun _ next => sum (by either next) (by omega)) h body)
    have other : ¬ k.val = root.val := fun h => first (UScalar.eq_of_val_eq h)
    simp only [first,ite_false] at body
    rw [moved,ite_eq_right other]
    by_cases blank : x.val = 0
    · have : (UScalar.cast .Usize x != 0#usize) = false := by
        rw [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (info_.trans blank)
      simp only [this,Bool.false_eq_true,ite_false] at body
      rw [ite_eq_right (by omega)]
      rcases settled with rfl | ⟨y,rfl⟩ <;> (fit body v h; exact finish (fun _ next => sum (by either next) (by omega)) (h.trans info_) body)
    have : (UScalar.cast .Usize x != 0#usize) = true := by
      rw [bne_iff_ne]; exact fun h => blank (info_.symm.trans (congrArg _ h))
    simp only [this,ite_true] at body
    by_cases behind : stop.val ≤ x.val
    · have : UScalar.cast .Usize x ≥ stop := by change stop.val ≤ (UScalar.cast .Usize x : Std.Usize).val; rw [info_]; exact behind
      simp only [this,ite_true] at body
      rw [ite_eq_left ⟨blank,behind⟩]
      have add := Std.Usize.checked_add_bv_spec (UScalar.cast .Usize x) delta
      rcases settled with rfl | ⟨y,rfl⟩ <;> (
        ask body t h
        obtain h : Std.Usize.checked_add (UScalar.cast .Usize x) delta = some t := by simpa [lift] using h
        rw [h] at add
        fit body v h'
        exact finish (fun _ next => sum (by either next) (by omega)) (h'.trans (add.2.1.trans (by rw [info_]))) body)
    · have : ¬ UScalar.cast .Usize x ≥ stop := by change ¬ stop.val ≤ (UScalar.cast .Usize x : Std.Usize).val; rw [info_]; exact behind
      simp only [this,ite_false] at body
      rw [ite_eq_right (fun h => behind h.2)]
      rcases settled with rfl | ⟨y,rfl⟩ <;> (fit body v h; exact finish (fun _ next => sum (by either next) (by omega)) (h.trans info_) body)

/-- `put_directory` writes one word for each segment. -/
theorem put_directory_exact {l : Slice Std.U32} {root place stop delta : Std.Usize} {out r : Buffer}
    (run : grow.put_directory out l root place stop delta = ok (.Ok (),r)) :
    let ws := l.val.mapIdx fun i w => moved root.val place.val stop.val delta.val i w.val
    (∀ w ∈ ws, w < 2^32) ∧ r.val = out.val ++ ws.flatMap (wire 4) := by
  obtain ⟨ws,size,are,small,is⟩ := put_run l.val.length 0#usize out r (by simp) run
  have : ws = l.val.mapIdx fun i w => moved root.val place.val stop.val delta.val i w.val := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_mapIdx]
    by_cases less : i < l.val.length
    · rw [are i less]; simp
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]; rfl
  exact this ▸ ⟨small,is⟩

#print axioms directory_exact
#print axioms first_after_exact
#print axioms put_directory_exact

end MachoPageDirectory
