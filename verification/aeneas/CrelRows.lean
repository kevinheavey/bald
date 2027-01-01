import CrelLeb

/-! The records of a compact relocation table. If Bald decodes the table, the
reference decodes it to the same rows. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse.bald_elf_crel
open LinkCrel (Cursor Record)

/-- Pass a question mark in a function that also returns its position. -/
macro "onward " h:ident " with " v:ident : tactic =>
  `(tactic| (replace $h:ident := ParseRun.bind_ok.mp $h:ident
             obtain ⟨_,go,$h:ident⟩ := $h:ident
             obtain ⟨$v:ident,shape,shape'⟩ | ⟨_,shape,shape'⟩ := ParseRun.branched.mp go
             all_goals subst shape shape'
             case' inr =>
               exfalso
               replace $h:ident := ParseRun.bind_ok.mp $h:ident
               obtain ⟨_,bad,$h:ident⟩ := $h:ident
               cases ParseRun.same $h:ident
               exact ParseRun.residual bad
             clear go))

theorem lowered {x z : Std.U64} {s : Std.U32} (small : s.val < 64)
    (h : x >>> s = ok z ∨ lift (Std.U64.wrapping_shr x s) = ok z) : z.val = x.val >>> s.val := by
  have : z = ⟨x.bv >>> s.val⟩ := by
    rcases h with h | h
    · rw [Straight.shrBy x s small] at h; exact (same h).symm
    · rw [← same h]
      exact (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.ushiftRight (Nat.mod_eq_of_lt small))
  rw [this]
  exact BitVec.toNat_ushiftRight ..

theorem shifted {x : Std.U64} {s : Std.U32} (small : s.val < 64) :
    (core.num.U64.wrapping_shl x s).val = x.val * 2^s.val % 2^64 :=
  raised small (.inr rfl)

theorem minus {a b c : Std.U32} (le : b.val ≤ a.val)
    (h : a - b = ok c ∨ lift (Std.U32.wrapping_sub a b) = ok c) : c.val = a.val - b.val := by
  obtain ⟨z,eq,eq',val⟩ := Straight.minus32 a b le
  rcases h with h | h
  · rw [eq] at h; rw [← same h]; exact val
  · rw [← same h,eq']; exact val

theorem doubled {x z : Std.U64} (h : x <<< 32#i32 = ok z ∨ lift (Std.U64.wrapping_shl x (IScalar.hcast .U32 32#i32)) = ok z) :
    z.val = x.val * 2^32 % 2^64 := by
  have : z = ⟨x.bv <<< 32⟩ := by
    rcases h with h | h
    · rw [Straight.shl x 32#i32 (by decide)] at h; exact (same h).symm
    · rw [Straight.shlU64 x 32#i32 (by decide)] at h; exact (same h).symm
  rw [this]
  show (x.bv <<< 32).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  rfl

/-- One relocation in both programs. -/
structure Same (x : bald_elf_abi.Rela) (r : Record) : Prop where
  offset : x.r_offset.val = r.offset
  info : x.r_info.val = r.symbol * 2^32 + r.code
  addend : x.r_addend.bv.toNat = r.addend

theorem changed_ok {s : Slice Std.U8} {pos b v w q} (bits : Nat) (dvd : bits ≤ 64) (small : v.val < 2^bits)
    (h : changed s pos b v = ok (.Ok w,q)) :
    pos.val ≤ q.val ∧ LinkCrel.delta (bytes s.val) pos.val v.val bits b = .ok (w.val % 2^bits,q.val) := by
  unfold changed at h
  unfold LinkCrel.delta
  rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
  · peel h with r read
    obtain ⟨r,q1⟩ := r
    onward h with d
    peel h with z sum
    cases same h
    refine ⟨Nat.le_of_lt (leb_grows read),?_⟩
    have read := leb_ok read
    rw [yes]
    simp only [Bool.not_true,Bool.false_eq_true,ite_false,read]
    have : w.val = (v.val + d.val) % 2^64 := by
      rw [← same sum]
      rw [core.num.U64.wrapping_add_val_eq,UScalar.size_def]; rfl
    show Except.ok ((v.val + d.val) % 2^bits,q.val) = _
    rw [this,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 dvd)]
  · cases same h
    refine ⟨le_refl _,?_⟩
    have no : b = false := by simpa using no
    rw [no]
    show Except.ok (v.val,pos.val) = _
    rw [Nat.mod_eq_of_lt small]

theorem advance_ok {s : Slice Std.U8} {pos first flags w q} (two : flags.val = 2 ∨ flags.val = 3)
    (h : advance s pos first flags = ok (.Ok w,q)) :
    pos.val ≤ q.val ∧ ∃ hi, (if first.val < 128 then pure (0,pos.val) else LinkCrel.leb (bytes s.val) pos.val false) = .ok (hi,q.val) ∧
      ∀ v, (v + w.val) % 2^64 = (v + (((first.val % 128) >>> flags.val) + (hi <<< (7-flags.val)))) % 2^64 := by
  unfold advance at h
  peel h with low7 mask
  peel h with wide cast
  have wide_ : wide.val = first.val % 128 := by
    rw [← same cast,core.convert.num.FromU64U8.from_val_eq,← same mask]
    exact low_bits first
  peel h with low shift
  have low_ : low.val = (first.val % 128) >>> flags.val := by
    rw [← wide_]
    exact lowered (by omega) (by either shift)
  peel h with top high
  have high : top = 0#u8 ↔ first.val < 128 := by rw [← same high]; exact high_bit first
  rcases tested h with ⟨stop,h⟩ | ⟨more,h⟩
  · cases same h
    exact ⟨le_refl _,0,by rw [ite_eq_left (high.mp stop)]; rfl,fun v => by rw [low_,Nat.zero_shiftLeft,Nat.add_zero]⟩
  · peel h with r read
    obtain ⟨r,q1⟩ := r
    onward h with hi
    peel h with left diff
    peel h with up shift2
    peel h with both join
    cases same h
    refine ⟨Nat.le_of_lt (leb_grows read),hi.val,by rw [ite_eq_right (fun e => more (high.mpr e))]; exact leb_ok read,?_⟩
    intro v
    have left_ : left.val = 7 - flags.val := by
      have : flags.val ≤ (7#u32 : Std.U32).val := by show flags.val ≤ 7; omega
      exact minus this (by either diff)
    have up_ : up.val = hi.val * 2^(7-flags.val) % 2^64 := by
      rw [← same shift2,shifted (by omega),left_]
    have room : low.val < 2^(7-flags.val) := by
      rw [low_,Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add,
        show 7 - flags.val + flags.val = 7 by omega]
      exact Nat.mod_lt _ (by decide)
    have sum : w.val = (low.val + hi.val * 2^(7-flags.val)) % 2^64 := by
      rw [← same join,UScalar.val_or,up_]
      exact union (by omega) room _
    rw [sum,Nat.add_mod_mod,low_,Nat.shiftLeft_eq]

theorem bit (b m : Std.U8) (n : Nat) (h : m.val = n) : ((b &&& m) != 0#u8) = (b.val &&& n != 0) := by
  rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,not_iff_not,← h,← UScalar.val_and]
  exact ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq (e.trans rfl)⟩

theorem symbol_ok {s : Slice Std.U8} {pos first sy mx w q top} (h : next_symbol s pos first sy mx = ok (.Ok w,q,top)) :
    pos.val ≤ q.val ∧ LinkCrel.delta (bytes s.val) pos.val sy.val 32 (first.val &&& 1 != 0) = .ok (w.val,q.val) ∧
      mx.val ≤ top.val ∧ (sy.val ≤ mx.val → w.val ≤ top.val) ∧ (top = mx ∨ top = w) := by
  unfold next_symbol at h
  unfold LinkCrel.delta
  peel h with i low
  have flag : (i != 0#u8) = (first.val &&& 1 != 0) := by rw [← same low]; exact bit first _ _ rfl
  rw [← flag]
  rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
  · cases same h
    have : (i != 0#u8) = false := by simpa using yes
    rw [this]
    exact ⟨le_refl _,rfl,le_refl _,id,.inl rfl⟩
  · peel h with r read
    obtain ⟨r,q1⟩ := r
    onward h with d
    peel h with n cast
    peel h with z sum
    peel h with m most
    cases same h
    have : (i != 0#u8) = true := by simpa using no
    rw [this]
    refine ⟨Nat.le_of_lt (leb_grows read),?_,?_⟩
    · simp only [Bool.not_true,Bool.false_eq_true,ite_false,leb_ok read]
      have : w.val = (sy.val + d.val % 2^32) % 2^32 := by
        rw [← same sum,core.num.U32.wrapping_add_val_eq,UScalar.size_def,← same cast,UScalar.cast_val_eq]; rfl
      rw [this,Nat.add_mod_mod]
      rfl
    · have := same most
      subst this
      simp only [core.cmp.impls.OrdU32.max]
      split
      · exact ⟨by scalar_tac,by scalar_tac,.inl rfl⟩
      · exact ⟨by scalar_tac,by scalar_tac,.inr rfl⟩

/-- What the header says about each record. -/
structure Form (h : Nat) (addends : Bool) (flags scale : Std.U32) : Prop where
  addends : addends = LinkCrel.explicit h
  flags : flags.val = if LinkCrel.explicit h then 3 else 2
  scale : scale.val = h % 4

theorem Form.two {h a f s} (o : Form h a f s) : f.val = 2 ∨ f.val = 3 := by
  rw [o.flags]; split <;> simp

/-- The same in the loop, which ends with the error. -/
macro "strand " h:ident " with " v:ident : tactic =>
  `(tactic| (replace $h:ident := ParseRun.bind_ok.mp $h:ident
             obtain ⟨_,go,$h:ident⟩ := $h:ident
             obtain ⟨$v:ident,shape,shape'⟩ | ⟨_,shape,shape'⟩ := ParseRun.branched.mp go
             all_goals subst shape shape'
             case' inr =>
               right
               replace $h:ident := ParseRun.bind_ok.mp $h:ident
               obtain ⟨_,bad,$h:ident⟩ := $h:ident
               cases ParseRun.same $h:ident
               refine ⟨_,_,rfl,?_⟩
               intro _ eq
               subst eq
               exact (ParseRun.residual bad).elim
             clear go))

open core.mem.maybe_uninit in
/-- One round of Bald's loop reads the record that the reference reads. -/
theorem record_ok {T T1 : Type} {conv : core.ops.function.FnMut T1 bald_elf_abi.Rela (core.result.Result T Malformed)}
    {into_back} {s : Slice Std.U8} {addends flags scale} {h : Nat} (form : Form h addends flags scale)
    {l : Slice (MaybeUninit T)} {k : Nat} {back pos c off sy ki ad mx high y}
    (run : decode_records_loop.body conv into_back s addends flags scale ⟨l,k⟩ back pos c off sy ki ad mx high = ok y) :
    (∃ back' pos' c' off' sy' ki' ad' mx' high', y = .cont (⟨l,k+1⟩,back',pos',c',off',sy',ki',ad',mx',high') ∧ k < l.val.length ∧
      pos.val < pos'.val ∧ (sy.val ≤ mx.val → sy'.val ≤ mx'.val) ∧ mx.val ≤ mx'.val ∧ (mx' = mx ∨ mx' = sy') ∧
      ∃ r x t, LinkCrel.read (bytes s.val) h ⟨pos.val,off.val,sy.val,ki.val,ad.val⟩ =
          .ok (r,⟨pos'.val,off'.val,sy'.val,ki'.val,ad'.val⟩) ∧ Same x r ∧ r.symbol = sy'.val ∧
        conv.call_mut c x = ok (.Ok t,c') ∧ back' = fun im => back ⟨im.slice.setAtNat k (some t),im.i⟩) ∨
    ∃ res out, y = .done (res,out) ∧ ∀ ir, res = .Ok ir → l.val.length ≤ k ∧ pos.val = s.val.length ∧
      out = into_back (back ⟨l,k⟩) ∧ SliceMaybeUninit.assume_init_ref out = ok ir.rows ∧ ir.maximum = mx := by
  unfold decode_records_loop.body core.slice.iter.IteratorIterMut.next at run
  by_cases lt : k < l.val.length
  · simp only [show k < l.len.val from lt,_root_.dite_true] at run
    replace run := bind_ok.mp run
    obtain ⟨_,first_,run⟩ := run
    cases same first_
    peel run with o get
    have get : o = s.val[pos.val]? := by
      simpa [core.slice.Slice.get,core.slice.index.Usize.get,eq_comm] using get
    subst get
    cases there : s.val[pos.val]? with
    | none =>
      rw [there] at run
      cases same run
      exact .inr ⟨_,_,rfl,by simp⟩
    | some first =>
      rw [there] at run
      have inside := (List.getElem?_eq_some_iff.mp there).1
      peel run with p1 step
      have step := next_ok rfl inside (by either step)
      peel run with r a1
      obtain ⟨r,p2⟩ := r
      strand run with v1
      peel run with off' sum
      peel run with r a2
      obtain ⟨r,p3,mx'⟩ := r
      strand run with sy'
      peel run with b2 bit2
      peel run with w2 wide2
      peel run with r a3
      obtain ⟨r,p4⟩ := r
      strand run with v3
      peel run with ki' cast2
      peel run with bk pack
      obtain ⟨b,back1⟩ := bk
      peel run with r a4
      obtain ⟨r,p5⟩ := r
      strand run with v4
      peel run with _scaled _scale
      peel run with high' _maximum
      peel run with o1 scaled_
      peel run with w3 wide3
      peel run with hi raise
      peel run with w4 wide4
      peel run with info join
      peel run with sign cast3
      peel run with r call
      obtain ⟨r,c'⟩ := r
      strand run with t
      peel run with wr put
      obtain ⟨t',wb⟩ := wr
      cases same put
      cases same run
      obtain ⟨g1,hiN,read1,adv⟩ := advance_ok form.two a1
      have w2_ : w2.val = ki.val := by rw [← same wide2]; exact core.convert.num.FromU64U32.from_val_eq _
      obtain ⟨g2,read2,most_⟩ := symbol_ok a2
      obtain ⟨g3,read3⟩ := changed_ok 32 (by decide) (by rw [w2_]; exact ki.hBounds) a3
      obtain ⟨g4,read4⟩ := changed_ok 64 (by decide) ad.hBounds a4
      have ki_ : ki'.val = v3.val % 2^32 := by rw [← same cast2]; exact UScalar.cast_val_eq ..
      have off_ : off'.val = (off.val + v1.val) % 2^64 := by
        rw [← same sum,core.num.U64.wrapping_add_val_eq,UScalar.size_def]; rfl
      have b2_ : (b2 != 0#u8) = (first.val &&& 2 != 0) := by rw [← same bit2]; exact bit first _ _ rfl
      have pack_ : b = (LinkCrel.explicit h && first.val &&& 4 != 0) ∧ back1 = fun mu im =>
          (match some mu with
            | none => im
            | some x => { slice := im.slice.setAtNat k x, i := im.i } : core.slice.iter.IterMut (MaybeUninit T)) := by
        rw [← form.addends]
        rcases tested pack with ⟨yes,pack⟩ | ⟨no,pack⟩
        · peel pack with b4 bit4
          cases same pack
          rw [yes,← same bit4]
          exact ⟨bit first _ _ rfl,rfl⟩
        · cases same pack
          have no : addends = false := by simpa using no
          rw [no]; exact ⟨rfl,rfl⟩
      obtain ⟨b_,rfl⟩ := pack_
      rw [b2_,w2_,← ki_] at read3
      rw [b_,Nat.mod_eq_of_lt (show v4.val < 2^64 from v4.hBounds)] at read4
      refine .inl ⟨_,p5,c',off',sy',ki',v4,mx',high',rfl,lt,by omega,most_.2.1,most_.1,most_.2.2,
        ⟨(off'.val <<< (h%4)) % 2^64,sy'.val,ki'.val,v4.val⟩,_,t,?_,⟨?_,?_,?_⟩,rfl,call,rfl⟩
      · unfold LinkCrel.read
        rw [byte_there,there]
        have flags_ : (if LinkCrel.explicit h = true then 3 else 2) = flags.val := form.flags.symm
        simp only [Option.map_some,raw_nat,flags_]
        rw [step] at read1
        have units := (adv off.val).symm
        rw [← off_] at units
        by_cases one : first.val < 128
        all_goals
          first
            | rw [ite_eq_left one] at read1 ⊢
            | rw [ite_eq_right one] at read1 ⊢
          rw [read1]
          simp only [Bind.bind,Except.bind,read2,read3,read4,pure,Except.pure,units]
      · rw [← same scaled_,shifted (by rw [form.scale]; omega),form.scale,Nat.shiftLeft_eq]
      · have w3_ : w3.val = sy'.val := by rw [← same wide3]; exact core.convert.num.FromU64U32.from_val_eq _
        have w4_ : w4.val = ki'.val := by rw [← same wide4]; exact core.convert.num.FromU64U32.from_val_eq _
        have small : ki'.val < 2^32 := ki'.hBounds
        have big : sy'.val < 2^32 := sy'.hBounds
        have hi_ : hi.val = sy'.val * 2^32 % 2^64 := by
          rw [← w3_]
          exact doubled (by either raise)
        rw [← same join,UScalar.val_or,hi_,w4_,Nat.or_comm,union (by decide) small]
        show _ = sy'.val * 2^32 + ki'.val
        omega
      · rw [← same cast3]
        show (v4.bv.setWidth 64).toNat = _
        rw [BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt v4.hBounds
  · right
    simp only [show ¬k < l.len.val from lt,_root_.dite_false] at run
    replace run := bind_ok.mp run
    obtain ⟨_,first_,run⟩ := run
    cases same first_
    rcases tested run with ⟨_,run⟩ | ⟨ends,run⟩
    · cases same run
      exact ⟨_,_,rfl,by simp⟩
    · peel run with rows init
      cases same run
      refine ⟨_,_,rfl,?_⟩
      intro ir eq
      cases eq
      have : pos = s.len := by simpa only [bne_iff_ne,ne_eq,not_not] using ends
      exact ⟨by omega,by rw [this]; rfl,rfl,init,rfl⟩

/-- What the conversion of a row keeps true. -/
def Keeps {T T1 : Type} (conv : core.ops.function.FnMut T1 bald_elf_abi.Rela (core.result.Result T Malformed))
    (P : T1 → Prop) (Y : T → bald_elf_abi.Rela → Prop) : Prop :=
  ∀ c x t c', P c → conv.call_mut c x = ok (.Ok t,c') → P c' ∧ Y t x

open core.mem.maybe_uninit in
theorem rows_ok {T T1 : Type} {conv : core.ops.function.FnMut T1 bald_elf_abi.Rela (core.result.Result T Malformed)}
    {P Y} (keeps : Keeps conv P Y) {into_back} {s : Slice Std.U8} {addends flags scale} {h : Nat}
    (form : Form h addends flags scale) {l : Slice (MaybeUninit T)} {ir out} :
    ∀ (n k : Nat) back pos c off sy ki ad mx high, l.val.length = k + n → P c → sy.val ≤ mx.val →
    decode_records_loop conv into_back ⟨l,k⟩ back s pos c addends flags scale off sy ki ad mx high = ok (.Ok ir,out) →
    ∃ (rs : List Record) (ts : List T) (l1 : Slice (MaybeUninit T)) (j : Nat), rs.length = n ∧ pos.val + n ≤ s.val.length ∧
      (∀ acc, LinkCrel.many (bytes s.val) h n ⟨pos.val,off.val,sy.val,ki.val,ad.val⟩ acc =
        .ok (acc.reverse ++ rs,s.val.length)) ∧
      (∀ r ∈ rs, r.symbol ≤ ir.maximum.val) ∧ mx.val ≤ ir.maximum.val ∧
      (ir.maximum = mx ∨ ∃ r ∈ rs, r.symbol = ir.maximum.val) ∧
      List.Forall₂ (fun t r => ∃ x, Y t x ∧ Same x r) ts rs ∧
      out = into_back (back ⟨l1,j⟩) ∧ l1.val = l.val.take k ++ ts.map some ∧
      SliceMaybeUninit.assume_init_ref out = ok ir.rows := by
  intro n
  induction n with
  | zero =>
    intro k back pos c off sy ki ad mx high len pc below run
    unfold decode_records_loop at run
    rw [loop] at run
    peel run with y step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,lt,_⟩ | ⟨res,o,rfl,ends⟩ := record_ok form step
    · omega
    cases same run
    obtain ⟨_,stop,out_,init,most⟩ := ends ir rfl
    refine ⟨[],[],l,k,rfl,by omega,?_,by simp,by rw [most],.inl most,.nil,out_,?_,init⟩
    · intro acc
      rw [LinkCrel.many,← stop,List.append_nil]; rfl
    · rw [List.take_of_length_le (by omega)]; simp
  | succ n ih =>
    intro k back pos c off sy ki ad mx high len pc below run
    unfold decode_records_loop at run
    rw [loop] at run
    peel run with y step
    obtain ⟨back',pos',c',off',sy',ki',ad',mx',high',rfl,lt,grows,top,more,either_,r,x,t,read,same_,sym,call,back_⟩ |
      ⟨res,o,rfl,ends⟩ := record_ok form step
    case inr => cases same run; have := (ends ir rfl).1; omega
    obtain ⟨pc',yt⟩ := keeps _ _ _ _ pc call
    obtain ⟨rs,ts,l1,j,count,room,all,bound,most,hit,made,out_,slots,init⟩ :=
      ih (k+1) back' pos' c' off' sy' ki' ad' mx' high' (by omega) pc' (top below) run
    have at_ : k < (l1.val).length := by rw [slots]; simp; omega
    refine ⟨r::rs,t::ts,l1.setAtNat k (some t),j,by simp [count],by omega,?_,?_,by omega,?_,
      .cons ⟨x,yt,same_⟩ made,?_,?_,init⟩
    · intro acc
      rw [LinkCrel.many,read]
      show LinkCrel.many _ _ _ _ _ = _
      rw [all]
      simp
    · intro r' mem
      rcases List.mem_cons.mp mem with rfl | mem
      · have := top below; omega
      · exact bound r' mem
    · rcases hit with hit | ⟨r',mem,hit⟩
      · rcases either_ with e | e
        · exact .inl (hit.trans e)
        · exact .inr ⟨r,.head _,by rw [hit,e]; exact sym⟩
      · exact .inr ⟨r',.tail _ mem,hit⟩
    · rw [out_,back_]
    · simp only [Slice.setAtNat,Slice.from_val]
      rw [slots]
      have : l.val.take (k+1) = l.val.take k ++ [l.val[k]] := by simp
      rw [this,List.append_assoc,List.set_append_right _ _ (by simp),List.length_take_of_le (by omega)]
      simp

theorem eighths {x z : Std.U64} (h : x >>> 3#i32 = ok z ∨ lift (Std.U64.wrapping_shr x (IScalar.hcast .U32 3#i32)) = ok z) :
    z.val = x.val / 8 := by
  have : z = ⟨x.bv >>> 3⟩ := by
    rcases h with h | h
    · rw [Straight.shr x 3#i32 (by decide)] at h; exact (same h).symm
    · rw [Straight.shrU64 x 3#i32 (by decide)] at h; exact (same h).symm
  rw [this]
  show (x.bv >>> 3).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

theorem table_ok {bytes_ : Slice Std.U8} {table} (h : CrelTable.impl.header bytes_ = ok (.Ok table)) :
    table.bytes = bytes_ ∧ table.header.val / 8 ≤ Std.Usize.max ∧ LinkCrel.leb (bytes bytes_.val) 0 false = .ok (table.header.val,table.pos.val) := by
  unfold CrelTable.impl.header at h
  peel h with r read
  obtain ⟨r,p⟩ := r
  pass h with v e
  subst e
  peel h with i eighth
  peel h with r1 fits
  peel h with r2 kept
  pass h with n e
  subst e
  cases same h
  obtain rfl := mapped kept
  refine ⟨rfl,?_,leb_ok read⟩
  rw [← eighths (by either eighth),← usize_ok fits]
  scalar_tac

theorem header_form {header i4 i3 : Std.U64} {flags scale : Std.U32} (four : lift (header &&& 4#u64) = ok i4)
    (pick : (if i4 != 0#u64 then ok 3#u32 else ok 2#u32) = ok flags) (three : lift (header &&& 3#u64) = ok i3)
    (cast : lift (UScalar.cast .U32 i3) = ok scale) : Form header.val (i4 != 0#u64) flags scale := by
  have explicit_ : (i4 != 0#u64) = LinkCrel.explicit header.val := by
    unfold LinkCrel.explicit
    rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,not_iff_not,← same four]
    show _ ↔ (header &&& 4#u64).val = 0
    exact ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq (e.trans rfl)⟩
  refine ⟨explicit_,?_,?_⟩
  · rw [← explicit_]
    rcases tested pick with ⟨yes,pick⟩ | ⟨no,pick⟩
    · rw [ite_eq_left yes,← same pick]; rfl
    · rw [ite_eq_right no,← same pick]; rfl
  · rw [← same cast,UScalar.cast_val_eq,← same three]
    have : (header &&& 3#u64).val = header.val % 4 := by
      rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 2
    rw [this]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

/-- The largest symbol of the rows. -/
def Highest (rows : List Record) (m : Nat) : Prop := (∀ r ∈ rows, r.symbol ≤ m) ∧ (rows ≠ [] → ∃ r ∈ rows, r.symbol = m)

open core.mem.maybe_uninit in
/-- The records after a header, for any form of the rows. -/
theorem records_ok {T T1 : Type} {conv : core.ops.function.FnMut T1 bald_elf_abi.Rela (core.result.Result T Malformed)}
    {P Y} (keeps : Keeps conv P Y) {b : Slice Std.U8} {pos : Std.Usize} {header : Std.U64} {buffer c o ir} (pc : P c)
    (count : buffer.val.length = header.val / 8)
    (head : LinkCrel.leb (bytes b.val) 0 false = .ok (header.val,pos.val))
    (run : decode_records conv b pos header buffer c = ok (.Ok ir,o)) :
    ∃ t, LinkCrel.decode (bytes b.val) = .ok t ∧ t.hasAddends = LinkCrel.explicit header.val ∧ Highest t.rows ir.maximum.val ∧
      ∃ ts : List T, o.val = ts.map some ∧ List.Forall₂ (fun t r => ∃ x, Y t x ∧ Same x r) ts t.rows ∧
        SliceMaybeUninit.assume_init_ref o = ok ir.rows := by
  unfold decode_records at run
  peel run with i4 four
  peel run with flags pick
  peel run with i3 three
  peel run with scale cast
  peel run with it start
  cases same start
  have form := header_form four pick three cast
  obtain ⟨rs,ts,l1,j,len,room,all,bound,_,hit,made,out_,slots,init⟩ :=
    rows_ok keeps form (into_back := fun it => it.slice) buffer.val.length 0 _ _ _ _ _ _ _ _ _ (by simp) pc (le_refl _) run
  have top : Highest rs ir.maximum.val := by
    refine ⟨bound,fun some_ => hit.elim (fun zero => ?_) id⟩
    obtain ⟨r,mem⟩ := List.exists_mem_of_ne_nil rs some_
    have := bound r mem
    rw [zero] at this ⊢
    exact ⟨r,mem,Nat.le_antisymm this (Nat.zero_le _)⟩
  refine ⟨⟨LinkCrel.explicit header.val,rs⟩,?_,rfl,top,ts,by rw [out_]; simpa using slots,made,init⟩
  unfold LinkCrel.decode
  rw [head]
  show (do
    Relr.Elf.need (pos.val + header.val/8 ≤ (bytes b.val).size) _
    let (xs,stop) ← LinkCrel.many (bytes b.val) header.val (header.val/8) ⟨pos.val,0,0,0,0⟩ []
    Relr.Elf.need (stop == (bytes b.val).size) _
    return _) = _
  have a := all []
  simp only [List.reverse_nil,List.nil_append] at a
  have z : (0#u64 : Std.U64).val = 0 ∧ (0#u32 : Std.U32).val = 0 := ⟨rfl,rfl⟩
  rw [z.1,z.2] at a
  rw [← count,bytes_size,a]
  simp only [Relr.Elf.need,decide_eq_true room,ite_true]
  simp [Bind.bind,Except.bind,pure,Except.pure]

/-- The buffer has room for the rows that the header declares. -/
theorem sized {table : CrelTable} {i n : Std.Usize} (small : table.header.val / 8 ≤ Std.Usize.max)
    (counted : CrelTable.count table = ok i) (same_ : i = n) : n.val = table.header.val / 8 := by
  unfold CrelTable.count at counted
  peel counted with e eighth
  have eighth := eighths (by either eighth)
  have cast := same counted
  rw [← same_,← cast,UScalar.cast_val_eq,eighth]
  refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small ?_)
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  simp only [Std.Usize.max,Std.Usize.numBits_def]
  omega

open core.mem.maybe_uninit in
/-- Reading slots that were all written gives what was written. -/
theorem all_read {T : Type} {o : Slice (MaybeUninit T)} {ts : List T} {s : Slice T} (made : o.val = ts.map some)
    (read : SliceMaybeUninit.assume_init_ref o = ok s) : s.val = ts := by
  unfold SliceMaybeUninit.assume_init_ref at read
  obtain ⟨_,read⟩ | ⟨_,read⟩ := tested read
  · rw [← same read]
    simp [made]
  · exact (failed read).elim

/-- If Bald decodes a table, the reference decodes it to the same rows, and Bald returns their largest symbol. -/
theorem full_ok {b : Slice Std.U8} {c : CrelTable} {buffer ir out} (head : CrelTable.impl.header b = ok (.Ok c))
    (h : CrelTable.full c buffer = ok (.Ok ir,out)) :
    ∃ t, LinkCrel.decode (bytes b.val) = .ok t ∧ t.hasAddends = LinkCrel.explicit c.header.val ∧ Highest t.rows ir.maximum.val ∧
      out.val = ir.rows.val.map some ∧ List.Forall₂ Same ir.rows.val t.rows := by
  obtain ⟨own,small,head⟩ := table_ok head
  unfold CrelTable.full at h
  peel h with count counted
  rcases tested h with ⟨_,h⟩ | ⟨many_,h⟩
  · peel h with e _e; cases same h
  peel h with r run
  obtain ⟨r,o⟩ := r
  onward h with rows
  cases same h
  have keeps : Keeps (P.Insts.CoreOpsFunctionFnMutTupleTResult bald_elf_abi.Rela Malformed)
      (· = core.result.Result.Ok.constructor Malformed) (fun t x => t = x) := by
    rintro c x t c' rfl call
    peel call with r made
    cases same made
    cases same call
    exact ⟨rfl,rfl⟩
  have count_ := sized (n := buffer.len) small counted (by simpa only [bne_iff_ne,ne_eq,not_not] using many_)
  rw [own] at run
  obtain ⟨t,ref,explicit_,bound,ts,slots,made,read⟩ := records_ok keeps rfl count_ head run
  have is := all_read slots read
  exact ⟨t,ref,explicit_,bound,by rw [is]; exact slots,by rw [is]; exact made.imp fun t r ⟨x,e,s⟩ => e ▸ s⟩

#print axioms full_ok

end bald_input_parse.bald_elf_crel
