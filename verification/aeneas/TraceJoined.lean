import TraceHead

/-! The claim's reader finds Bald's rows in the joined table. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceSteps TraceTable TraceStore TraceRow TraceMove TraceWrite TraceOwn TraceLoop TraceHead
open SystemLink (Machine)
namespace TraceJoined
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- What someone who reads row `r` learns, if the table is at `p` in the file and at `base` in memory: which function it is about, and what holds there. -/
structure Tells (x : Reader) (version p base start : Nat) (d : TraceLoop.Tells) (r : SystemLink.Traces.Row) : Prop where
  start : ((if version = 3 then base+(r.site-p) else base : Nat) : Int)+r.start = start
  size : r.size = d.size
  form : r.form = d.form
  count : r.count = d.count
  length : r.length = d.length
  steps : Stub.field x.bytes.val r.first r.length = d.steps

theorem all_rows {f : Nat → Option SystemLink.Traces.Row} {P : Nat → SystemLink.Traces.Row → Prop} : ∀ (n a : Nat), (∀ k, a ≤ k → k < a+n → ∃ r, f k = some r ∧ P k r) →
    ∃ rs, (List.range' a n).mapM f = some rs ∧ rs.length = n ∧ ∀ k r, rs[k]? = some r → P (a+k) r := by
  intro n
  induction n with
  | zero => intro a _; exact ⟨[],rfl,rfl,by simp⟩
  | succ n ih =>
    intro a each
    obtain ⟨r,is,holds⟩ := each a (Nat.le_refl _) (by omega)
    obtain ⟨rs,all_,len,rest⟩ := ih (a+1) fun k lo hi => each k (by omega) (by omega)
    refine ⟨r::rs,by rw [List.range'_succ,List.mapM_cons,is,all_]; rfl,by simp [len],fun k x h => ?_⟩
    cases k with
    | zero => cases h; exact holds
    | succ k => have := rest k x h; rwa [show a+1+k = a+(k+1) by omega] at this

theorem three_bytes : ∀ (l : List Std.U8) (h : l.length = 3), [l[0].val,l[1].val,l[2].val] = l.map (·.val)
  | [_,_,_],_ => rfl

/-- The table that Bald writes has the rows of `starts`, in their order. -/
theorem written_ok {m : Machine} {version front : Nat} {stride : Std.Usize} (shape : Shape version stride front) {files : Slice bald_input_types.ObjectFile} {plan : Plan}
    (order : m.format.big = plan.big_endian) {tells : Nat → TraceLoop.Tells} (rows : Rows m version front files plan.big_endian plan.fdes.val plan.synthetic.val tells) {base : Std.U64}
    {starts : Slice (Std.U64 × Std.Usize)} {t t' : Slice Std.U8} (count : starts.val.length = plan.fdes.val.length+plan.synthetic.val.length)
    (room : t.val.length+2^40 ≤ Std.Usize.max) (high : base.val+t.val.length < 2^63)
    (whole : 28+starts.val.length*stride.val+before front tells starts.val starts.val.length = t.val.length)
    (sum_ : ∀ b, Plan.row_bytes plan = ok b → b.val = before front tells starts.val starts.val.length) (small : before front tells starts.val starts.val.length < 2^32)
    (few : starts.val.length*stride.val < 2^32) (far : ∀ s ∈ starts.val, s.1.val < 2^63)
    (ran : write_sorted stride t plan base files starts = ok (.Ok (),t')) {x : Reader} {p top : Nat} (image : Alike x ⟨t',plan.big_endian⟩ p 0 t.val.length)
    (within : p+t.val.length ≤ top) (most : top ≤ (file x).size) :
    ∃ w, SystemLink.Traces.table m (file x) p top = some w ∧ w.version = version ∧ w.abi = plan.abi.val.map (·.val) ∧
      w.pointers = (version == 2 && plan.frame_pointer) ∧ w.sorted = true ∧ w.fields = (version == 3) ∧ w.stop = p+t.val.length ∧ w.rows.length = starts.val.length ∧
      ∀ (k : Nat) (s : Std.U64 × Std.Usize) (r : SystemLink.Traces.Row), starts.val[k]? = some s → w.rows[k]? = some r → Tells x version p base.val s.1.val (tells s.2.val) r := by
  unfold write_sorted at ran
  dsimp only at ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨nf,_,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have strides : stride.val = SystemLink.Traces.stride version ∧ 16 ≤ stride.val := by
    rcases shape with ⟨e1,e2,_⟩ | ⟨e1,e2,_⟩ <;> subst e1 e2 <;> decide
  have la : (alloc.vec.Vec.len plan.fdes).val = plan.fdes.val.length := by simp
  have lb : (alloc.vec.Vec.len plan.synthetic).val = plan.synthetic.val.length := by simp
  have wide : starts.val.length ≤ starts.val.length*stride.val := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨n,s1,w1,v1⟩ := Straight.plusSize (alloc.vec.Vec.len plan.fdes) (alloc.vec.Vec.len plan.synthetic) (by omega)
  have v1 : n.val = starts.val.length := by omega
  take ran as s1 w1
  obtain ⟨i,s2,w2,v2⟩ := Straight.timesSize n stride (by rw [v1]; omega)
  rw [v1] at v2
  take ran as s2 w2
  obtain ⟨steps,s3,w3,v3⟩ := Straight.plusSize HEADER i (by rw [show HEADER.val = 28 by unfold HEADER; rfl]; omega)
  rw [show HEADER.val = 28 by unfold HEADER; rfl,v2] at v3
  take ran as s3 w3
  replace ran := peel (m := lift _) rfl ran
  obtain ⟨b,summed,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have isB := sum_ b summed
  replace ran := peel (m := lift _) rfl ran
  obtain ⟨t1,head,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have c1 : (UScalar.cast .U32 n).val = starts.val.length := by rw [UScalar.cast_val_eq,v1]; exact Nat.mod_eq_of_lt (by show _ < 2^32; omega)
  have c2 : (UScalar.cast .U32 b).val = before front tells starts.val starts.val.length := by rw [UScalar.cast_val_eq,isB]; exact Nat.mod_eq_of_lt small
  obtain ⟨h1,h2,h3,⟨x2,isVer,h4⟩,⟨x3,isFlag,h5⟩,h6,h7,h8,h9,h10,h11,h12⟩ := header_ok shape (by rw [c1]; exact few) head
  obtain ⟨old,got3,rest⟩ := bound ran
  clear ran; rename' rest => ran
  replace ran := peel (m := lift _) rfl ran
  obtain ⟨t2,up,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨lt3,p3⟩ := update_ok up
  obtain ⟨it0,made0,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨it,made,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have start_ : it.iter = ⟨starts,0⟩ ∧ it.count.val = 0 := by
    have e0 : it0 = ⟨starts,0⟩ := (ok_inj made0).symm
    subst e0
    rw [← ok_inj made]; exact ⟨rfl,rfl⟩
  have three : (3#usize : Std.Usize).val = 3 := rfl
  rw [three] at p3 lt3
  have l2 : t2.val.length = t.val.length := by rw [p3,put_length (by show _+1 ≤ _; omega)]; exact h2
  unfold write_sorted_loop at ran
  obtain ⟨l,same,puts⟩ := written_loop shape order rows room high v3 (by omega) small far starts.val.length 0 it t2 0#usize (by omega) start_.1 start_.2 l2 (by simp [before])
    (fun j _ no => absurd no (Nat.not_lt_zero j)) ran
  -- The header at the end.
  have size : (file ⟨t',plan.big_endian⟩).size = t.val.length := by rw [file_size]; exact l
  have at_head : ∀ q k, q+k ≤ 28 → Stub.field t'.val q k = Stub.field t2.val q k := by
    intro q k h
    have a := field_part (l := t'.val) (p := 0) (n := 28) (i := q) (k := k) h
    have b := field_part (l := t2.val) (p := 0) (n := 28) (i := q) (k := k) h
    rw [Nat.zero_add] at a b
    rw [a,b,same]
  have other : ∀ q k, q+k ≤ 28 → (q+k ≤ 3 ∨ 4 ≤ q) → Stub.field t'.val q k = Stub.field t1.val q k := by
    intro q k h1_ h2_
    rw [at_head q k h1_,p3]; exact put_other (by show _+1 ≤ _; omega) h2_
  have image0 : ∀ q k, q+k ≤ t.val.length → Alike x ⟨t',plan.big_endian⟩ (p+q) q k := by
    intro q k h
    refine ⟨image.order,by have := image.left; omega,by omega,?_⟩
    have a := field_part (l := x.bytes.val) (p := p) (n := t.val.length) (i := q) (k := k) h
    have b := field_part (l := t'.val) (p := 0) (n := t.val.length) (i := q) (k := k) h
    rw [Nat.zero_add] at b
    rw [a,image.bytes]; exact b.symm
  have orderX : m.format.big = x.big_endian := order.trans image.order.symm
  have number : ∀ q k, q+k ≤ 28 → m.read (file x) (p+q) k = value plan.big_endian (Stub.field t'.val q k) := by
    intro q k h
    rw [read_num orderX]
    have := (image0 q k (by omega)).num (i := 0) (k := k) (by omega)
    rw [Nat.add_zero,Nat.add_zero] at this
    rw [this,num_value (by omega)]
  have byte : ∀ q (y : Std.U8), q+1 ≤ 28 → Stub.field t'.val q 1 = [y] → Relr.Elf.bytes (file x) (p+q) = y.val := by
    intro q y le h
    have := (image0 q 1 (by omega)).byte (i := 0) (by omega)
    rw [Nat.add_zero,Nat.add_zero] at this
    rw [this]; exact byte_in (i := 0) h (by simp)
  have isOld : old = x3 := by
    have g := got got3
    rw [three] at g
    simp only [Stub.field,List.take_one,List.head?_drop,g,Option.toList_some,List.cons.injEq,and_true] at h5
    exact h5
  have b2 : Relr.Elf.bytes (file x) (p+2) = version := by rw [byte 2 x2 (by omega) (by rw [other 2 1 (by omega) (by omega)]; exact h4)]; exact isVer
  have b3 : Relr.Elf.bytes (file x) (p+3) = (x3 ||| F_FDE_SORTED).val := by
    refine byte 3 _ (by omega) ?_
    rw [at_head 3 1 (by omega),p3,put_here (n := 1) (by show _+1 ≤ _; omega) rfl,isOld]
  have b7 : Relr.Elf.bytes (file x) (p+7) = 0 := by rw [byte 7 0#u8 (by omega) (by rw [other 7 1 (by omega) (by omega)]; exact h7)]; rfl
  have b456 : Stub.field t'.val 4 3 = plan.abi.val := by rw [other 4 3 (by omega) (by omega)]; exact h6
  have flagsAre : (x3 ||| F_FDE_SORTED).val%2 = 1 ∧ (x3 ||| F_FDE_SORTED).val/4%2 = (if version = 3 then 1 else 0) ∧
      (x3 ||| F_FDE_SORTED).val/2%2 = (if version = 2 ∧ plan.frame_pointer = true then 1 else 0) := by
    have sorted : F_FDE_SORTED = 1#u8 := by unfold F_FDE_SORTED; rfl
    rw [sorted]
    rcases shape with ⟨e,_⟩ | ⟨e,_⟩ <;> subst e
    · cases fp : plan.frame_pointer
      · have : x3 = 1#u8 := UScalar.eq_of_val_eq (by rw [isFlag,fp]; rfl)
        subst this; decide
      · have : x3 = 3#u8 := UScalar.eq_of_val_eq (by rw [isFlag,fp]; rfl)
        subst this; decide
    · have : x3 = 4#u8 := UScalar.eq_of_val_eq (by rw [isFlag]; rfl)
      subst this
      exact ⟨by decide,by decide,by rw [ite_eq_right (by intro no; exact absurd no.1 (by decide))]; decide⟩
  have mix : version = 2 ∨ version = 3 := by rcases shape with h | h <;> simp [h.1]
  have front_ : front = if version = 3 then 5 else 0 := by rcases shape with ⟨e1,_,e3⟩ | ⟨e1,_,e3⟩ <;> subst e1 e3 <;> rfl
  have small_ : sizeAt version ≤ 8 ∧ (version = 2 → SystemLink.Traces.stride version = 20) := by
    rcases mix with e | e <;> subst e <;> decide
  have each : ∀ k, 0 ≤ k → k < 0+starts.val.length → ∃ r, SystemLink.Traces.row m (file x) version (p+28) (p+steps.val) (p+t.val.length) k = some r ∧
      ∀ s, starts.val[k]? = some s → Tells x version p base.val s.1.val (tells s.2.val) r := by
    intro k _ lt
    obtain ⟨s,is⟩ : ∃ s, starts.val[k]? = some s := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨place,told,reads,text,inside,fit⟩ := puts k s is
    have site : p+28+k*SystemLink.Traces.stride version = p+(28+k*SystemLink.Traces.stride version) := by omega
    have move : ∀ q n, q+n ≤ t.val.length → m.read (file x) (p+q) n = num ⟨t',plan.big_endian⟩ q n := by
      intro q n h
      rw [read_num orderX]
      have := (image0 q n h).num (i := 0) (k := n) (by omega)
      rwa [Nat.add_zero,Nat.add_zero] at this
    have moved : Reads m (file x) version (p+28+k*SystemLink.Traces.stride version) (p+(steps.val+before front tells starts.val k)) (tells s.2.val).size (tells s.2.val).count
        (tells s.2.val).form (tells s.2.val).length := by
      rw [site]
      refine reads_move orderX ?_ (fun e => ?_) ?_ reads
      · rw [Nat.add_assoc p]; exact image0 _ _ (by omega)
      · have := small_.2 e
        rw [Nat.add_assoc p]; exact image0 _ _ (by omega)
      · exact image0 _ _ (by rw [← front_]; omega)
    refine ⟨_,row_of mix (by
        rw [show p+28+k*SystemLink.Traces.stride version+sizeAt version+4 = p+(28+k*SystemLink.Traces.stride version+sizeAt version+4) by omega,move _ _ (by omega),told]; omega)
      (by omega) moved (by rw [← front_]; omega),fun s' is' => ?_⟩
    rw [is] at is'; cases is'
    refine ⟨?_,rfl,rfl,rfl,rfl,?_⟩
    · show _+SystemLink.Traces.signed _ (m.read _ _ _) = _
      rw [site,move _ _ (by omega),place]
      dsimp only
      rw [Nat.add_sub_cancel_left]
      generalize (if version = 3 then base.val+(28+k*SystemLink.Traces.stride version) else base.val) = q
      omega
    · dsimp only
      rw [← front_,show p+(steps.val+before front tells starts.val k)+front = p+(steps.val+before front tells starts.val k+front) by omega,(image0 _ _ (by omega)).bytes]
      exact text
  obtain ⟨rs,read,len,told⟩ := all_rows starts.val.length 0 each
  have found := claimed (m := m) (b := file x) (p := p) (top := top) (count := starts.val.length) (index := p+28) (steps := p+steps.val) (stop := p+t.val.length) (rows := rs)
    (by omega) most (by have := number 0 2 (by omega); rw [Nat.add_zero] at this; rw [this,other 0 2 (by omega) (by omega)]; exact h3) b2 mix (fun e => by rw [b3,flagsAre.2.1,ite_eq_left e])
    (by rw [b7,number _ _ (by omega),other _ _ (by omega) (by omega),h11]) (by rw [b7,number _ _ (by omega),other _ _ (by omega) (by omega),h12,c1]; omega)
    (by rw [number _ _ (by omega),other _ _ (by omega) (by omega),h10,c2]; omega) (by rw [number _ _ (by omega),other _ _ (by omega) (by omega),h8,c1])
    within (by rw [← strides.1]; omega) read
  refine ⟨_,found,rfl,?_,?_,?_,?_,rfl,len,fun k s r h g => ?_⟩
  · have three_ : plan.abi.val.length = 3 := by simp
    have a : ∀ i (lt : i < 3), Relr.Elf.bytes (file x) (p+(4+i)) = (plan.abi.val[i]'(by omega)).val := by
      intro i lt
      have := (image0 (4+i) 1 (by omega)).byte (i := 0) (by omega)
      rw [Nat.add_zero,Nat.add_zero] at this
      rw [this]; exact byte_in b456 (by omega)
    show [Relr.Elf.bytes (file x) (p+(4+0)),Relr.Elf.bytes (file x) (p+(4+1)),Relr.Elf.bytes (file x) (p+(4+2))] = _
    rw [a 0 (by omega),a 1 (by omega),a 2 (by omega)]
    exact three_bytes _ three_
  · show (Relr.Elf.bytes (file x) (p+3)/2%2 == 1) = _
    rw [b3,flagsAre.2.2]
    rcases mix with e | e <;> subst e <;> cases plan.frame_pointer <;> rfl
  · show (Relr.Elf.bytes (file x) (p+3)%2 == 1) = _
    rw [b3,flagsAre.1]; rfl
  · show (Relr.Elf.bytes (file x) (p+3)/4%2 == 1) = _
    rw [b3,flagsAre.2.1]
    rcases mix with e | e <;> subst e <;> rfl
  · have := told k r g s (by rw [Nat.zero_add]; exact h); exact this

#print axioms written_ok
end TraceJoined
