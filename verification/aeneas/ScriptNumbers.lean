import ScriptNumber
import ScriptTokens
import LoopRounds
import Straight

/-! The number at the start of a linker script expression is the one that the linker which the script is for would read. -/
open Aeneas Aeneas.Std Result
open bald_script_number
namespace ScriptNumbers
open ScriptTokens
variable {σ : Type} [Foreign σ]
-- The two builds of the crate do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Digits -/

private theorem digit_eq (b : Std.U8) : core.num.radix.digit b.val = digit b := by
  unfold core.num.radix.digit digit; rfl

private theorem to_digit (b : Std.U8) (r : Std.U32) (h : 2 ≤ r.val ∧ r.val ≤ 36) :
    ∃ c o, core.char.convert.FromCharU8.from b = ok c ∧ core.char.methods.Char.to_digit c r = ok o ∧
      o.map UScalar.val = if digit b < r.val then some (digit b) else none := by
  obtain ⟨o,call,val⟩ := Straight.result (core.char.methods.Char.to_digit.spec (Char.ofNat b.val) r h.1 h.2)
  rw [core.char.convert.FromCharU8.value,digit_eq] at val
  exact ⟨_,o,rfl,call,val⟩

private theorem append_exact (v : Std.U64) (r d : Std.U32) :
    ∃ o, append v r d = ok o ∧ o.map UScalar.val = fit (v.val * r.val + d.val) := by
  have wide : ∀ x : Std.U32, (core.convert.num.FromU64U32.from x).val = x.val := fun x => by simp
  have top : Std.U64.max = 2^64 - 1 := by simp [Std.U64.max,Std.U64.numBits]
  unfold append fit
  simp only [lift,bind_ok]
  have mul := U64.checked_mul_bv_spec v (core.convert.num.FromU64U32.from r)
  cases h : U64.checked_mul v (core.convert.num.FromU64U32.from r) with
  | none =>
    rw [h] at mul; dsimp only at mul; rw [wide] at mul
    refine ⟨none,by simp [core.option.Try.branch],?_⟩
    rw [ite_eq_right (by omega)]; rfl
  | some z =>
    rw [h] at mul; dsimp only at mul; rw [wide] at mul
    refine ⟨_,by simp [core.option.Try.branch]; rfl,?_⟩
    have add := U64.checked_add_bv_spec z (core.convert.num.FromU64U32.from d)
    cases k : U64.checked_add z (core.convert.num.FromU64U32.from d) with
    | none =>
      rw [k] at add; dsimp only at add; rw [wide] at add
      rw [ite_eq_right (by omega)]; rfl
    | some y =>
      rw [k] at add; dsimp only at add; rw [wide] at add
      rw [ite_eq_left (by omega)]; simp; omega

private theorem number_snoc (r : Nat) (ds : List Std.U8) (b : Std.U8) : number r (ds ++ [b]) = number r ds * r + digit b := by
  simp [number]

private theorem slice_at (t : Slice Std.U8) (i : Std.Usize) (b : Std.U8) (h : t.val[i.val]? = some b) :
    Slice.index_usize t i = ok b := by
  simp [Slice.index_usize,h]

/-- The digits at the start of a text, their number, and whether it fits. -/
theorem leading_exact (t : Slice Std.U8) (r : Std.U32) (hr : 2 ≤ r.val ∧ r.val ≤ 36) :
    ∃ v n, leading_digits t r = ok (v,n) ∧ n.val = (run r.val t.val).length ∧
      v.map UScalar.val = fit (number r.val (run r.val t.val)) := by
  have go : ∀ (rest seen : List Std.U8) (v : Option Std.U64) (n : Std.Usize), t.val = seen ++ rest → n.val = seen.length →
      (∀ b ∈ seen, digit b < r.val) → v.map UScalar.val = fit (number r.val seen) →
      ∃ v' n', leading_digits_loop t r v n = ok (v',n') ∧ n'.val = (run r.val t.val).length ∧
        v'.map UScalar.val = fit (number r.val (run r.val t.val)) := by
    intro rest
    induction rest with
    | nil =>
      intro seen v n e len all val
      refine ⟨v,n,?_,?_,?_⟩
      · unfold leading_digits_loop
        refine LoopRounds.last ?_
        have : ¬ n < Slice.len t := by simp [e,len]
        simp [leading_digits_loop.body,this]
      · rw [e,run_append all]; simp [run,len]
      · rw [e,run_append all]; simpa [run] using val
    | cons b rest ih =>
      intro seen v n e len all val
      have inside : n < Slice.len t := by simp [e,len]
      have here : t.val[n.val]? = some b := by rw [e,len]; simp
      obtain ⟨c,o,isC,isO,oval⟩ := to_digit b r hr
      by_cases d : digit b < r.val
      · rw [ite_eq_left d] at oval
        obtain ⟨g,rfl,gval⟩ := Option.map_eq_some_iff.mp oval
        obtain ⟨m,add1,add2,isM⟩ := Straight.plusSize n 1#usize (by
          have := t.property; rw [e] at this; simp at this; simp; omega)
        have next : ∃ w : Option Std.U64, (match (generalizing := false) v with
            | none => ok none
            | some value2 => append value2 r g) = ok w ∧ w.map UScalar.val = fit (number r.val (seen ++ [b])) := by
          rw [number_snoc]
          cases v with
          | none =>
            refine ⟨none,rfl,?_⟩
            unfold fit at val ⊢
            split at val
            · simp at val
            · have := Nat.le_mul_of_pos_right (number r.val seen) (show 0 < r.val by omega)
              rw [ite_eq_right (by omega)]; rfl
          | some v =>
            unfold fit at val; split at val
            · simp only [Option.map_some,Option.some.injEq] at val
              obtain ⟨w,call,wval⟩ := append_exact v r g
              exact ⟨w,call,by rw [wval,val,gval]⟩
            · simp at val
        obtain ⟨w,call,wval⟩ := next
        obtain ⟨v',n',done,rest'⟩ := ih (seen ++ [b]) w m (by simp [e]) (by simp [isM,len])
          (by simpa [or_imp,forall_and] using ⟨all,d⟩) wval
        refine ⟨v',n',?_,rest'⟩
        rw [← done]
        unfold leading_digits_loop
        refine LoopRounds.more (y := (w,m)) ?_
        simp only [leading_digits_loop.body,inside,↓reduceIte,slice_at t n b here,bind_ok,isC,isO,add1,add2,lift]
        exact Straight.pass call _
      · rw [ite_eq_right d] at oval
        have : o = none := by simpa using oval
        subst this
        have stop : run r.val (b :: rest) = [] := by simp [run,d]
        refine ⟨v,n,?_,by rw [e,run_append all,stop]; simp [len],by rw [e,run_append all,stop]; simpa using val⟩
        unfold leading_digits_loop
        refine LoopRounds.last ?_
        simp only [leading_digits_loop.body,inside,↓reduceIte,slice_at t n b here,bind_ok,isC,isO]
  unfold leading_digits
  exact go t.val [] (some 0#u64) 0#usize rfl rfl (by simp) (by simp [fit,number])

theorem run_exact (t : Slice Std.U8) (r : Std.U32) (hr : 2 ≤ r.val ∧ r.val ≤ 36) :
    ∃ n, digit_run t r = ok n ∧ n.val = (run r.val t.val).length := by
  obtain ⟨v,n,call,len,_⟩ := leading_exact t r hr
  exact ⟨n,by simp [digit_run,call],len⟩

theorem strtoul_exact (t : Slice Std.U8) (r : Std.U32) (hr : 2 ≤ r.val ∧ r.val ≤ 36) :
    ∃ v, bald_script_number.strtoul t r = ok v ∧ v.val = ScriptTokens.strtoul r.val t.val := by
  obtain ⟨v,n,call,_,val⟩ := leading_exact t r hr
  refine ⟨_,by simp only [bald_script_number.strtoul,call,bind_ok]; rfl,?_⟩
  unfold ScriptTokens.strtoul fit at *
  cases v with
  | none =>
    split at val
    · simp at val
    · have top : core.num.U64.MAX.val = 2^64 - 1 := by decide
      simp only [core.option.Option.unwrap_or,top]; omega
  | some v =>
    split at val
    · simp at val; simp [core.option.Option.unwrap_or]; omega
    · simp at val

/-! # Pieces of the source -/

private theorem get_index {α : Type} (s : Slice α) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get]

private theorem upto (s : Slice Std.U8) (n : Std.Usize) (h : n.val ≤ s.val.length) : ∃ t : Slice Std.U8, t.val = s.val.take n.val ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s { «end» := n } = ok t := by
  refine ⟨_,?_,by simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,h]; rfl⟩
  simp

private theorem from_ (s : Slice Std.U8) (n : Std.Usize) (h : n.val ≤ s.val.length) : ∃ t : Slice Std.U8, t.val = s.val.drop n.val ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s { start := n } = ok t :=
  ⟨s.drop n,by simp,by simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,h]⟩

private theorem between (s : Slice Std.U8) (m n : Std.Usize) (lo : m.val ≤ n.val) (h : n.val ≤ s.val.length) :
    ∃ t : Slice Std.U8, t.val = (s.val.take n.val).drop m.val ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s { start := m, «end» := n } = ok t := by
  refine ⟨_,?_,by simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,h,lo]; rfl⟩
  simp [List.slice,List.drop_take]

private theorem byte (x : Std.U8) (n : Std.U8) : (x = n) = (x.val = n.val) := propext (UScalar.eq_equiv x n)

private theorem first_is (s : Slice Std.U8) (a b : Std.U8) (l : List Std.U8) (e : s.val = a :: l) : core.slice.Slice.first s = ok (some a) ∧
    core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) (some a) (some b) = ok (decide (a = b)) := by
  simp [core.slice.Slice.first,core.option.PartialEqOption.eq,e,byte]

private theorem prefix_exact (s : Slice Std.U8) : ∃ b, hex_prefix s = ok b ∧ (b = true ↔ ∃ x u, isX x ∧ s.val = 48#u8 :: x :: u) := by
  have two : ∀ y : Std.U8, ((Array.to_slice (Array.make 2#usize [48#u8,y])).val.map UScalar.val).isPrefixOf (s.val.map UScalar.val) = true ↔
      ∃ u, s.val = 48#u8 :: y :: u := by
    intro y
    match h : s.val with
    | [] => simp [Array.to_slice,Array.make]
    | [a] => simp [Array.to_slice,Array.make]
    | a :: b :: l => simp [Array.to_slice,Array.make,byte,@eq_comm _ (48 : Nat),@eq_comm _ y.val]
  unfold hex_prefix
  simp only [lift,bind_ok,core.slice.Slice.starts_with_u8]
  split
  · rename_i h; obtain ⟨u,e⟩ := (two _).mp h
    exact ⟨_,rfl,by simpa using ⟨_,.inl rfl,u,e⟩⟩
  · rename_i h
    refine ⟨_,rfl,(two _).trans ⟨fun ⟨u,e⟩ => ⟨_,u,.inr rfl,e⟩,?_⟩⟩
    rintro ⟨x,u,hx | hx,e⟩
    · cases (UScalar.eq_of_val_eq hx : x = 120#u8); exact absurd ((two _).mpr ⟨u,e⟩) h
    · cases (UScalar.eq_of_val_eq hx : x = 88#u8); exact ⟨u,e⟩

private theorem scale_exact (o : Option Std.U8) : ∃ r, scale o = ok r ∧ r.map UScalar.val = o.bind kilo := by
  cases o with
  | none => exact ⟨none,rfl,rfl⟩
  | some b =>
    unfold scale kilo
    simp only [Option.bind_some]
    split <;> try exact ⟨_,rfl,by decide⟩
    rename_i h1 h2 h3 h4
    simp only [imp_false,byte] at h1 h2 h3 h4
    refine ⟨_,rfl,?_⟩
    have k : ¬ (b.val = 75 ∨ b.val = 107) := not_or.mpr ⟨h1,h2⟩
    have m : ¬ (b.val = 77 ∨ b.val = 109) := not_or.mpr ⟨h3,h4⟩
    rw [ite_eq_right k,ite_eq_right m]; rfl

/-! # The three tokens of GNU ld -/

private theorem shifted (v : Std.U64) (s : Std.U32) (h : s.val < 64) :
    (core.num.U64.wrapping_shl v s).val = v.val * 2^s.val % 2^64 := by
  have : (core.num.U64.wrapping_shl v s).val = (v.bv <<< s.val).toNat := by
    show (v.bv.shiftLeft (s.val % 64)).toNat = _
    rw [Nat.mod_eq_of_lt h]; rfl
  rw [this,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]; rfl

private theorem small {o : Option Std.U32} {k : Option Std.U8} {f : Std.U8 → Option Nat} (e : o.map UScalar.val = k.bind f)
    (h : ∀ b s, f b = some s → s < 64) : ∀ s, o = some s → s.val < 64 := by
  rintro s rfl
  obtain ⟨b,_,fb⟩ := Option.bind_eq_some_iff.mp e.symm
  exact h b _ fb

private theorem kilo_small (b : Std.U8) (s : Nat) (h : kilo b = some s) : s < 64 := by
  unfold kilo at h; split_ifs at h <;> cases h <;> omega

private theorem giga_small (b : Std.U8) (s : Nat) (h : giga b = some s) : s < 64 := by
  unfold giga at h; split at h
  · cases h; omega
  · exact kilo_small b s h

private theorem giga_exact (o : Option Std.U8) : ∃ r, scale_or_giga o = ok r ∧ r.map UScalar.val = o.bind giga := by
  obtain ⟨r,call,val⟩ := scale_exact o
  cases o with
  | none => exact ⟨r,call,val⟩
  | some b =>
    unfold scale_or_giga giga
    dsimp only [Option.bind_some] at val ⊢
    split <;> try exact ⟨_,rfl,by decide⟩
    rename_i h1 h2
    simp only [imp_false,byte] at h1 h2
    have g : ¬ (b.val = 71 ∨ b.val = 103) := not_or.mpr ⟨h1,h2⟩
    exact ⟨r,call,by rw [ite_eq_right g,val]⟩

/-- The end and the shift of a number whose digits end at `e`. -/
private theorem past_exact (src : Slice Std.U8) (e : Std.Usize) (o : Option Std.U32) (f : Std.U8 → Option Nat) (inside : e.val ≤ src.val.length)
    (ov : o.map UScalar.val = src.val[e.val]?.bind f) (low : ∀ b s, f b = some s → s < 64) :
    ∃ n s, past_scale e o = ok (n,s) ∧ s.val < 64 ∧ n.val ≤ src.val.length ∧
      match src.val[e.val]?.bind f with
      | some k => n.val = e.val + 1 ∧ s.val = k
      | none => n.val = e.val ∧ s.val = 0 := by
  rw [← ov]
  cases o with
  | none => exact ⟨e,0#u32,rfl,by decide,inside,rfl,rfl⟩
  | some s =>
    obtain ⟨c,here,_⟩ := Option.bind_eq_some_iff.mp ov.symm
    have inside := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨n,add1,add2,nv⟩ := Straight.plusSize e 1#usize (by have := src.property; simp; omega)
    have nv : n.val = e.val + 1 := nv
    exact ⟨n,s,by simp only [past_scale,add1,add2,lift,bind_ok],small ov low s rfl,by omega,nv,rfl⟩

private theorem drop_head {l : List Std.U8} {n : Nat} {hd u : List Std.U8} (e : l = hd ++ u) :
    (l.take (hd.length + n)).drop hd.length = u.take n ∧ l[hd.length + n]? = u[n]? := by
  subst e
  exact ⟨by simp [List.take_append],by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]⟩

/-- The longest C number at the start of a text that begins with a digit. -/
theorem c_exact (src : Slice Std.U8) (some_ : run 10 src.val ≠ []) :
    ∃ v n, c_form src = ok (v,n) ∧ Longest CToken src.val v.val n.val := by
  obtain ⟨b,isB,hex⟩ := prefix_exact src
  have hexes : ∃ k : Std.Usize, (if b = true then do
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) src { start := 2#usize }
        digit_run s 16#u32
      else ok 0#usize) = ok k ∧ (0 < k.val → ∃ x u, isX x ∧ src.val = 48#u8 :: x :: u ∧ k.val = (run 16 u).length) ∧
      (k.val = 0 → ∀ x u, isX x → src.val = 48#u8 :: x :: u → run 16 u = []) := by
    by_cases h : b = true
    · obtain ⟨x,u,isx,e⟩ := hex.mp h
      obtain ⟨t,tv,cut⟩ := from_ src 2#usize (by simp [e])
      obtain ⟨k,call,len⟩ := run_exact t 16#u32 (by decide)
      have : t.val = u := by rw [tv,e]; rfl
      rw [this] at len
      refine ⟨k,by rw [ite_eq_left h,cut]; exact (Straight.pass rfl _).trans call,fun _ => ⟨x,u,isx,e,len⟩,fun z x' u' _ e' => ?_⟩
      rw [e] at e'; cases e'
      exact List.length_eq_zero_iff.mp (len.symm.trans z)
    · refine ⟨0#usize,by rw [ite_eq_right h],fun z => by simp at z,fun _ x u isx e => absurd (hex.mpr ⟨x,u,isx,e⟩) h⟩
  obtain ⟨k,isK,yes,no⟩ := hexes
  -- The digits, their radix and the byte after them settle the rest.
  have tail : ∀ (r : Std.U32) (a e : Std.Usize), 2 ≤ r.val ∧ r.val ≤ 36 → a.val ≤ e.val → e.val ≤ src.val.length →
      ∃ v n, (do
        let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) src e
        let o1 ← scale_or_giga o
        let (len,shift) ← past_scale e o1
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) src { start := a, «end» := e }
        let i ← bald_script_number.strtoul s r
        let i1 ← lift (core.num.U64.wrapping_shl i shift)
        ok (i1,len)) = ok (v,n) ∧ ∃ m s, (src.val[e.val]?.bind giga = none ∧ m = 0 ∧ s = 0 ∨ src.val[e.val]?.bind giga = some s ∧ m = 1) ∧
        v.val = ScriptTokens.strtoul r.val ((src.val.take e.val).drop a.val) * 2^s % 2^64 ∧ n.val = e.val + m := by
    intro r a e rad lo hi
    obtain ⟨t,tv,cut⟩ := between src a e lo hi
    obtain ⟨w,call,wv⟩ := strtoul_exact t r rad
    obtain ⟨o,scaled,ov⟩ := giga_exact src.val[e.val]?
    obtain ⟨n,s,isEnd,fits,_,which⟩ := past_exact src e o giga hi ov giga_small
    rw [tv] at wv
    refine ⟨core.num.U64.wrapping_shl w s,n,by simp only [cut,call,get_index,scaled,bind_ok,isEnd,uncurry,lift],?_⟩
    rw [shifted w s fits,wv]
    cases k : src.val[e.val]?.bind giga with
    | none => rw [k] at which; exact ⟨0,0,.inl ⟨rfl,rfl,rfl⟩,by rw [which.2],which.1⟩
    | some i => rw [k] at which; exact ⟨1,i,.inr ⟨rfl,rfl⟩,by rw [which.2],which.1⟩
  have le : ∀ r, (run r src.val).length ≤ src.val.length := fun r => (List.takeWhile_prefix _).length_le
  by_cases pos : k > 0#usize
  · obtain ⟨x,u,isx,e,len⟩ := yes (by simpa using pos)
    have short : (run 16 u).length ≤ u.length := (List.takeWhile_prefix _).length_le
    obtain ⟨j,add1,add2,jv⟩ := Straight.plusSize 2#usize k (by have := src.property; rw [e] at this; simp at this; simp; omega)
    have jv : j.val = 2 + (run 16 u).length := by rw [jv,len]; rfl
    obtain ⟨v,n,call,m,s,next,vv,nv⟩ := tail 16#u32 2#usize j (by decide) (by rw [jv]; simp) (by rw [jv,e]; simp; omega)
    refine ⟨v,n,?_,?_⟩
    · unfold c_form
      refine (Straight.pass isB _).trans ((Straight.pass isK _).trans ((Straight.pass (x := (16#u32,2#usize,j)) ?_ _).trans call))
      simp only [pos,↓reduceIte,add1,add2,lift,bind_ok]
    have cut := drop_head (l := src.val) (n := (run 16 u).length) (hd := [48#u8,x]) (u := u) (by rw [e]; rfl)
    have two : [48#u8,x].length = 2 := rfl
    rw [two,run_take] at cut
    have full : run 16 u ≠ [] := List.length_pos_iff.mp (by have : 0 < k.val := by simpa using pos
                                                            omega)
    have := c_hex x u isx full
    rw [← e] at this
    rw [jv,cut.2] at next
    rw [jv] at vv nv
    rw [show (2#usize).val = 2 from rfl,cut.1] at vv
    rcases next with ⟨no,rfl,rfl⟩ | ⟨yes,rfl⟩
    · simp only [scaledAt,no] at this
      rw [vv,nv]; simpa using this
    · simp only [scaledAt,yes] at this
      rw [vv,nv]; simpa [Nat.add_assoc] using this
  · have none_ := no (by simpa using pos)
    obtain ⟨j,call10,jv⟩ := run_exact src 10#u32 (by decide)
    have jv : j.val = (run 10 src.val).length := jv
    have some' := List.length_pos_iff.mpr some_
    obtain ⟨c,l,shape⟩ : ∃ c l, src.val = c :: l := by
      cases h : src.val with
      | nil => rw [h] at some_; simp [run] at some_
      | cons c l => exact ⟨c,l,rfl⟩
    have lead : (run 10 src.val).head? = some c := by
      have := List.takeWhile_prefix (fun b => decide (digit b < 10)) (l := src.val)
      obtain ⟨rest,e⟩ := this
      change run 10 src.val ++ rest = _ at e
      cases h : run 10 src.val with
      | nil => exact absurd h some_
      | cons a m => rw [h,shape] at e; simp at e; simp [e.1]
    have radix : ∃ r : Std.U32, (if j > 1#usize then do
            let i2 ← Slice.index_usize src 0#usize
            let i3 ← if i2 = 48#u8 then ok 8#u32 else ok 10#u32
            ok (i3,j)
          else ok (10#u32,j)) = ok (r,j) ∧ (2 ≤ r.val ∧ r.val ≤ 36) ∧
          r.val = if 1 < (run 10 src.val).length ∧ (run 10 src.val).head? = some 48#u8 then 8 else 10 := by
      have zero := slice_at src 0#usize c (by simp [shape])
      by_cases h : j > 1#usize
      · have h' : 1 < (run 10 src.val).length := by rw [← jv]; simpa using h
        simp only [h,h',↓reduceIte,zero,bind_ok,lead,true_and,Option.some.injEq]
        by_cases z : c = 48#u8
        · exact ⟨8#u32,by simp [z],by decide,by simp [z]⟩
        · exact ⟨10#u32,by simp [z],by decide,by simp [z]⟩
      · have h' : ¬ 1 < (run 10 src.val).length := by rw [← jv]; simpa using h
        exact ⟨10#u32,by simp [h],by decide,by simp [h']⟩
    obtain ⟨r,isR,rad,rv⟩ := radix
    obtain ⟨v,n,call,m,s,next,vv,nv⟩ := tail r 0#usize j rad (by simp) (by rw [jv]; exact le 10)
    refine ⟨v,n,?_,?_⟩
    · unfold c_form
      refine (Straight.pass isB _).trans ((Straight.pass isK _).trans ((Straight.pass (x := (r,0#usize,j)) ?_ _).trans call))
      simp only [pos,↓reduceIte,call10,bind_ok]
      exact Straight.pass isR _
    have := c_decimal src.val some_ none_
    rw [jv] at next nv vv
    rw [show (0#usize).val = 0 from rfl,List.drop_zero,run_take,rv] at vv
    unfold decimal at this
    rcases next with ⟨no,rfl,rfl⟩ | ⟨yes,rfl⟩
    · simp only [scaledAt,no] at this
      rw [vv,nv]; exact this
    · simp only [scaledAt,yes] at this
      rw [vv,nv]; exact this

private theorem inner_test (x : Std.U8) :
    radix_hex_digit.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut () x = ok (inner x,()) := by
  unfold radix_hex_digit.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut
  split <;> try rfl
  rename_i h1 h2 h3 h4
  simp only [imp_false,byte] at h1 h2 h3 h4
  have : inner x = false := decide_eq_false (by rintro (h | h | h | h); exacts [h1 h,h2 h,h3 h,h4 h])
  rw [this]

/-- The last `b` or `d` that has a digit before it. -/
theorem inner_exact (t : Slice Std.U8) : ∃ n, radix_hex_digit t = ok n ∧ n.val ≤ t.val.length ∧
    (n.val = 0 ∨ 2 ≤ n.val ∧ ∃ c, t.val[n.val - 1]? = some c ∧ inner c = true) ∧
    ∀ i c, n.val ≤ i → 1 ≤ i → t.val[i]? = some c → inner c = false := by
  obtain ⟨r,next,call,last,_⟩ := core.slice.iter.IteratorSliceIter.rposition.spec
    radix_hex_digit.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool ()
    (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT Std.U8)
    (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Std.U8)
    inner ⟨t,0⟩ (fun x _ => inner_test x)
  rw [List.drop_zero] at last
  unfold radix_hex_digit
  simp only [core.slice.Slice.iter,call,bind_ok]
  cases r with
  | none => exact ⟨0#usize,rfl,Nat.zero_le _,.inl rfl,fun i c _ _ h => last c (List.mem_of_getElem? h)⟩
  | some k =>
    obtain ⟨before,x,after,shape,pos,hit,miss⟩ := last
    have late : ∀ i c, k.val + 1 ≤ i → t.val[i]? = some c → inner c = false := fun i c le h => by
      refine miss c (List.mem_of_getElem? (i := i - (before.length + 1)) ?_)
      rw [shape,List.getElem?_append_right (by omega),List.getElem?_cons,ite_eq_right (by omega)] at h
      rw [← h]; congr 1
    have size : k.val < t.val.length := by rw [shape,pos]; simp
    by_cases zero : k > 0#usize
    · have zero' : 0 < k.val := by simpa using zero
      obtain ⟨n,add1,add2,nv⟩ := Straight.plusSize k 1#usize (by have := t.property; simp; omega)
      have nv : n.val = k.val + 1 := nv
      refine ⟨n,?_,by omega,.inr ⟨by omega,x,by rw [nv,shape,pos]; simp,hit⟩,fun i c le _ h => late i c (by omega) h⟩
      show (if k > 0#usize then _ else _) = _
      rw [ite_eq_left zero]
      first | exact add1 | exact congrArg ok add2
    · have : k.val = 0 := by simpa using zero
      exact ⟨0#usize,ite_eq_right zero,Nat.zero_le _,.inl rfl,fun i c _ one h => late i c (by omega) h⟩

private theorem radix_exact (b : Std.U8) (r : Nat) (h : letter b = some r) : ∃ v, suffix_radix b = ok v ∧ v.val = r ∧ 2 ≤ r ∧ r ≤ 36 := by
  unfold suffix_radix
  split <;> first | (cases h; exact ⟨_,rfl,rfl,by decide,by decide⟩) | skip
  rename_i h1 h2 h3 h4 h5 h6 h7 h8
  have none_ : ∀ n : Std.U8, (b = n → False) → b.val ≠ n.val := fun n h e => h (UScalar.eq_of_val_eq e)
  have h1 := none_ _ h1; have h2 := none_ _ h2; have h3 := none_ _ h3; have h4 := none_ _ h4
  have h5 := none_ _ h5; have h6 := none_ _ h6; have h7 := none_ _ h7; have h8 := none_ _ h8
  change _ ≠ 72 at h1; change _ ≠ 104 at h2; change _ ≠ 88 at h3; change _ ≠ 120 at h4
  change _ ≠ 79 at h5; change _ ≠ 111 at h6; change _ ≠ 66 at h7; change _ ≠ 98 at h8
  have : r = 10 := by
    unfold letter at h; split_ifs at h <;> first | omega | (cases h; rfl)
  subst this; exact ⟨_,rfl,rfl,by decide,by decide⟩

/-- A letter that is no digit. -/
private theorem outer (b : Std.U8) (r : Nat) (h : letter b = some r) (d : ¬ digit b < 16) :
    b = 72#u8 ∨ b = 104#u8 ∨ b = 88#u8 ∨ b = 120#u8 ∨ b = 79#u8 ∨ b = 111#u8 := by
  have no : ¬ (b.val = 66 ∨ b.val = 98 ∨ b.val = 68 ∨ b.val = 100) := fun e => d ((inner_iff b r h).mp (decide_eq_true e))
  have : b.val = 72 ∨ b.val = 104 ∨ b.val = 88 ∨ b.val = 120 ∨ b.val = 79 ∨ b.val = 111 := by
    unfold letter at h; split_ifs at h <;> omega
  simp only [byte]; exact this

/-- The end of the longest suffix token, or zero without one. -/
theorem length_exact (src : Slice Std.U8) (some_ : run 16 src.val ≠ []) : ∃ n, suffix_len src = ok n ∧
    (∀ t w, t <+: src.val → SuffixToken t w → t.length ≤ n.val) ∧
    (n.val = 0 ∨ ∃ c r, Digits 16 (src.val.take (n.val - 1)) ∧ src.val[n.val - 1]? = some c ∧ letter c = some r) := by
  obtain ⟨k,isK,kv⟩ := run_exact src 16#u32 (by decide)
  have kv : k.val = (run 16 src.val).length := kv
  have short : (run 16 src.val).length ≤ src.val.length := (List.takeWhile_prefix _).length_le
  have pos := List.length_pos_iff.mpr some_
  by_cases out : ∃ c r, src.val[k.val]? = some c ∧ letter c = some r ∧ ¬ digit c < 16
  · obtain ⟨c,r,here,rad,big⟩ := out
    have inside := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨n,add1,add2,nv⟩ := Straight.plusSize k 1#usize (by have := src.property; simp; omega)
    have nv : n.val = k.val + 1 := nv
    refine ⟨n,?_,fun t w pre tok => ?_,.inr ⟨c,r,?_,by rw [nv]; exact here,rad⟩⟩
    · unfold suffix_len
      refine (Straight.pass isK _).trans ?_
      simp only [get_index,here,bind_ok]
      rcases outer c r rad big with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact add1 | exact congrArg ok add2
    · rcases suffix_parts pre tok with ⟨_,_,_,_,_,len⟩ | ⟨c,_,at_,_⟩
      · omega
      · have := (List.getElem?_eq_some_iff.mp at_).1; omega
    · rw [nv,Nat.add_sub_cancel,kv,run_take]; exact ⟨some_,run_digits _ _⟩
  · obtain ⟨t,tv,cut⟩ := upto src k (by omega)
    rw [kv,run_take] at tv
    obtain ⟨n,call,top,found,later⟩ := inner_exact t
    rw [tv] at top found later
    refine ⟨n,?_,fun t w pre tok => ?_,?_⟩
    · unfold suffix_len
      refine (Straight.pass isK _).trans ?_
      simp only [get_index,bind_ok,cut]
      split
      · exact call
      · rename_i b here
        have no : ∀ r, letter b = some r → digit b < 16 := fun r h => by
          by_contra d; exact out ⟨b,r,here,h,d⟩
        split <;> first | exact call | exact absurd (no _ rfl) (by decide)
    · rcases suffix_parts pre tok with ⟨c,r,here,big,rad,_⟩ | ⟨c,two,at_,hit⟩
      · exact absurd ⟨c,r,by rw [kv]; exact here,rad,big⟩ out
      · by_contra long
        have := later _ c (by omega) (by omega) at_
        rw [hit] at this; cases this
    · rcases found with z | ⟨two,c,at_,hit⟩
      · exact .inl z
      · obtain ⟨r,rad⟩ := inner_letter c hit
        have prefix_ := List.takeWhile_prefix (fun b => decide (digit b < 16)) (l := src.val)
        obtain ⟨rest,e⟩ := prefix_
        change run 16 src.val ++ rest = _ at e
        have inside := (List.getElem?_eq_some_iff.mp at_).1
        refine .inr ⟨c,r,⟨fun h => ?_,fun b mem => ?_⟩,?_,rad⟩
        · have := congrArg List.length h; rw [List.length_take,List.length_nil] at this; omega
        · refine run_digits 16 src.val b (List.mem_of_mem_take (i := n.val - 1) ?_)
          rwa [← e,List.take_append_of_le_length (by omega)] at mem
        · rw [← e,List.getElem?_append_left inside]; exact at_

/-- The longest suffix token at the start of a text that begins with a digit. -/
theorem suffix_exact (src : Slice Std.U8) (some_ : run 16 src.val ≠ []) : ∃ r, suffix_form src = ok r ∧
    match r with
    | none => ∀ t w, t <+: src.val → ¬ SuffixToken t w
    | some (v,n) => Longest SuffixToken src.val v.val n.val := by
  obtain ⟨n,isN,last,found⟩ := length_exact src some_
  unfold suffix_form
  by_cases z : n = 0#usize
  · refine ⟨none,by simp only [isN,bind_ok,z,↓reduceIte],fun t w pre tok => ?_⟩
    have := last t w pre tok
    obtain ⟨ds,c,_,rfl,_⟩ := tok
    simp [z] at this
  · have pos : 1 ≤ n.val := by
      by_contra h; exact z (UScalar.eq_of_val_eq (show n.val = 0 by omega))
    obtain ⟨c,r,d,here,rad⟩ := found.resolve_left (by omega)
    obtain ⟨m,sub1,sub2,mv⟩ := Straight.minusSize n 1#usize pos
    have mv : m.val = n.val - 1 := mv
    rw [← mv] at d here
    have inside := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨t,tv,cut⟩ := upto src m (by omega)
    obtain ⟨q,isQ,qv,lo,hi⟩ := radix_exact c r rad
    obtain ⟨v,isV,vv⟩ := strtoul_exact t q (by omega)
    refine ⟨some (v,n),by simp only [isN,bind_ok,z,↓reduceIte,sub1,sub2,lift,slice_at src m c here,isQ,cut,isV],?_⟩
    have := suffix_longest src.val m.val c r d here rad (fun t w pre tok => by have := last t w pre tok; omega)
    show Longest _ _ _ _
    rwa [vv,qv,tv,show n.val = m.val + 1 by omega]

private theorem letters : ALPHANUMERIC = 36#u32 := by unfold ALPHANUMERIC; rfl

private theorem symbol_exact (b : Std.U8) : symbol_char b = ok (symbol b) := by
  obtain ⟨c,o,isC,isO,oval⟩ := to_digit b ALPHANUMERIC (by rw [letters]; decide)
  rw [show ALPHANUMERIC.val = 36 from congrArg UScalar.val letters] at oval
  unfold symbol_char
  simp only [core.char.methods.Char.is_digit,isC,isO,bind_ok]
  by_cases d : digit b < 36
  · rw [ite_eq_left d] at oval
    obtain ⟨g,rfl,_⟩ := Option.map_eq_some_iff.mp oval
    simp [symbol,d]
  · rw [ite_eq_right d] at oval
    cases o with
    | some g => simp at oval
    | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      split <;> try rfl
      rename_i h1 h2 h3 h4
      simp only [imp_false,byte] at h1 h2 h3 h4
      congr 1; symm
      exact decide_eq_false (by rintro (h | h | h | h | h); exacts [d h,h1 h,h2 h,h3 h,h4 h])

/-- Every byte of a `$` number could be a symbol's. -/
theorem dollar_symbols {t : List Std.U8} {w : Nat} (h : DollarToken t w) : ∀ b ∈ t, symbol b = true := by
  obtain ⟨_,rfl,ds,m,s,rfl,d,tail,_⟩ := h
  have low : ∀ b, digit b < 36 → symbol b = true := fun b h => decide_eq_true (.inl h)
  intro b mem
  rcases List.mem_cons.mp mem with rfl | mem
  · decide
  rcases List.mem_append.mp mem with mem | mem
  · exact low b (by have := d.2 b mem; omega)
  · rcases tail with ⟨rfl,_⟩ | ⟨k,rfl,ks⟩
    · cases mem
    · cases List.mem_singleton.mp mem
      apply low; unfold kilo at ks; unfold digit; split_ifs at ks <;> split_ifs <;> omega

/-- The bytes at the start of a text that a symbol's name would take. -/
def name_ (l : List Std.U8) : List Std.U8 := l.takeWhile symbol

private theorem name_least {l t : List Std.U8} (pre : t <+: l) (all : ∀ b ∈ t, symbol b = true) : t.length ≤ (name_ l).length := by
  obtain ⟨rest,rfl⟩ := pre
  unfold name_; rw [List.takeWhile_append_of_pos all]; simp

private theorem name_most {l : List Std.U8} {n : Nat} (h : ∀ b, l[n]? = some b → symbol b = false) : (name_ l).length ≤ n := by
  by_contra long
  have inside : n < (name_ l).length := by omega
  obtain ⟨rest,e⟩ := List.takeWhile_prefix symbol (l := l)
  change name_ l ++ rest = l at e
  have at_ : l[n]? = some (name_ l)[n] := by
    conv_lhs => rw [← e]
    rw [List.getElem?_append_left inside,List.getElem?_eq_getElem inside]
  have yes : symbol (name_ l)[n] = true := List.all_eq_true.mp (List.all_takeWhile (p := symbol) (l := l)) _ (List.getElem_mem inside)
  rw [h _ at_] at yes; cases yes

/-- A `$` starts a number if the longest one is no shorter than the symbol's name there. -/
theorem dollar_exact (src : Slice Std.U8) (u : List Std.U8) (e : src.val = 36#u8 :: u) : ∃ r, dollar_form src = ok r ∧
    match r with
    | some (v,n) => Longest DollarToken src.val v.val n.val ∧ (name_ src.val).length ≤ n.val
    | none => ∀ t w, t <+: src.val → DollarToken t w → t.length < (name_ src.val).length := by
  have room := src.property
  rw [e,List.length_cons] at room
  have short : (run 16 u).length ≤ u.length := (List.takeWhile_prefix _).length_le
  obtain ⟨t,tv,cut⟩ := from_ src 1#usize (by simp [e])
  have tv : t.val = u := by rw [tv,e]; rfl
  obtain ⟨k,isK,kv⟩ := run_exact t 16#u32 (by decide)
  rw [tv] at kv
  have kv : k.val = (run 16 u).length := kv
  obtain ⟨j,add1,add2,jv⟩ := Straight.plusSize 1#usize k (by simp; omega)
  have jv : j.val = 1 + k.val := jv
  unfold dollar_form
  by_cases one : j = 1#usize
  · refine ⟨none,by simp only [cut,isK,add1,add2,lift,bind_ok,one,↓reduceIte],?_⟩
    rintro t w pre ⟨u',rfl,ds,m,s,rfl,d,_⟩
    have nil : run 16 u = [] := by
      rw [one] at jv; have : (1#usize).val = 1 := rfl
      exact List.length_eq_zero_iff.mp (by omega)
    rw [e] at pre
    obtain ⟨rest,e'⟩ := (List.cons_prefix_cons.mp pre).2
    rw [← e',List.append_assoc,run_append d.2] at nil
    exact absurd (List.append_eq_nil_iff.mp nil).1 d.1
  have full : run 16 u ≠ [] := by
    intro nil; rw [nil] at kv; exact one (UScalar.eq_of_val_eq (by rw [jv,kv]; rfl))
  have := (scaled_longest 16 kilo (ScriptTokens.strtoul 16) u full (kilo_apart 16 (by omega))).after [36#u8]
  have longest : Longest DollarToken src.val (ScriptTokens.strtoul 16 (run 16 u) * 2^(scaledAt 16 kilo u).2 % 2^64) (1 + (scaledAt 16 kilo u).1) := by
    rw [e]; exact this
  have piece := drop_head (l := src.val) (n := (run 16 u).length) (hd := [36#u8]) (u := u) (by rw [e]; rfl)
  rw [show [36#u8].length = 1 from rfl,run_take] at piece
  rw [kv] at jv
  obtain ⟨o,isO,ov⟩ := scale_exact src.val[j.val]?
  obtain ⟨n,s,isEnd,fits,inside,which⟩ := past_exact src j o kilo (by rw [jv,e]; simp; omega) ov kilo_small
  rw [jv,piece.2] at which
  have ends : n.val = 1 + (scaledAt 16 kilo u).1 ∧ s.val = (scaledAt 16 kilo u).2 := by
    unfold scaledAt
    cases k : u[(run 16 u).length]?.bind kilo with
    | none => rw [k] at which; exact which
    | some i => rw [k] at which; exact ⟨by dsimp only; omega,which.2⟩
  obtain ⟨nv,sv⟩ := ends
  have test : core.option.Option.is_some_and dollar_form.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool src.val[n.val]? () =
      ok (src.val[n.val]?.any symbol) := by
    cases h : src.val[n.val]? with
    | none => rfl
    | some b =>
      simp [core.option.Option.is_some_and,dollar_form.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once,symbol_exact]
  rw [← nv] at longest
  by_cases more : src.val[n.val]?.any symbol = true
  · refine ⟨none,?_,fun t w pre tok => ?_⟩
    · simp only [cut,isK,add1,add2,lift,bind_ok,one,↓reduceIte,get_index,isO]
      refine (Straight.pass isEnd _).trans ?_
      simp only [uncurry,get_index,bind_ok,test,more,↓reduceIte]
    · obtain ⟨b,here,yes⟩ : ∃ b, src.val[n.val]? = some b ∧ symbol b = true := by
        cases q : src.val[n.val]? with
        | none => rw [q] at more; cases more
        | some b => rw [q] at more; exact ⟨b,rfl,more⟩
      have all : ∀ c ∈ src.val.take (n.val + 1), symbol c = true := by
        rw [List.take_add_one,here]
        intro c mem
        rcases List.mem_append.mp mem with mem | mem
        · exact dollar_symbols longest.token c mem
        · cases List.mem_singleton.mp mem; exact yes
      have := name_least (List.take_prefix _ _) all
      have := (longest.longest t w pre tok).1
      have := (List.getElem?_eq_some_iff.mp here).1
      rw [List.length_take] at *
      omega
  · obtain ⟨p,pv,part⟩ := between src 1#usize j (by rw [jv]; simp) (by rw [jv,e]; simp; omega)
    have pv : p.val = run 16 u := by rw [pv,jv]; exact piece.1
    obtain ⟨v,isV,vv⟩ := strtoul_exact p 16#u32 (by decide)
    rw [pv] at vv
    refine ⟨some (core.num.U64.wrapping_shl v s,n),?_,?_,name_most fun b h => ?_⟩
    · simp only [cut,isK,add1,add2,lift,bind_ok,one,↓reduceIte,get_index,isO]
      refine (Straight.pass isEnd _).trans ?_
      simp only [uncurry,get_index,bind_ok,test,more,↓reduceIte,part,isV,Bool.false_eq_true]
    · rw [shifted v s fits,vv,sv]; exact longest
    · rw [h] at more; simpa using more

/-! # What GNU ld reads -/

/-- GNU ld reads the longest text that is a C number or digits and a radix letter. -/
theorem gnu_exact (src : Slice Std.U8) (b : Std.U8) (l : List Std.U8) (e : src.val = b :: l) (first : digit b < 10) :
    ∃ v n, scan_for src .Gnu = ok (.Ok (some (v,n))) ∧
      Longest (fun t w => CToken t w ∨ SuffixToken t w) src.val v.val n.val := by
  have no : b ≠ 36#u8 := by rintro rfl; exact absurd first (by decide)
  obtain ⟨v,n,isC,c⟩ := c_exact src (by rw [e]; exact run_nonempty first)
  obtain ⟨r,isS,suffix⟩ := suffix_exact src (by rw [e]; exact run_nonempty (by omega))
  have start : ∀ {x}, (match r with
      | none => ok (some (v,n))
      | some (_,i) => if i > n then ok r else ok (some (v,n))) = ok x → scan_for src .Gnu = ok (.Ok x) := by
    intro x h
    have : scan src = ok x := by
      unfold scan
      simp only [(first_is src b 36#u8 l e).1,(first_is src b 36#u8 l e).2,bind_ok,decide_eq_true_eq,no,↓reduceIte,isC,isS]
      cases r <;> exact h
    simp only [scan_for,this,bind_ok]
  match r, suffix with
  | none, none_ => exact ⟨v,n,start rfl,c.either fun t w pre tok => absurd tok (none_ t w pre)⟩
  | some (w,m), s =>
    have s : Longest SuffixToken src.val w.val m.val := s
    by_cases h : m > n
    · refine ⟨w,m,start (ite_eq_left h),?_⟩
      have h : n.val < m.val := by simpa using h
      exact (s.either fun t w pre tok => by have := (c.longest t w pre tok).1; omega).congr fun t w _ => or_comm
    · refine ⟨v,n,start (ite_eq_right h),c.either fun t w pre tok => ?_⟩
      have h : ¬ n.val < m.val := by simpa using h
      have := (s.longest t w pre tok).1
      by_contra same
      exact apart (List.take_prefix n.val src.val) pre (by have := c.within; rw [List.length_take]; omega) c.token tok

/-- After a `$` the number wins only when a symbol's name would not be longer. -/
theorem gnu_dollar (src : Slice Std.U8) (l : List Std.U8) (e : src.val = 36#u8 :: l) : ∃ r, scan_for src .Gnu = ok (.Ok r) ∧
    match r with
    | some (v,n) => Longest DollarToken src.val v.val n.val ∧ (name_ src.val).length ≤ n.val
    | none => ∀ t w, t <+: src.val → DollarToken t w → t.length < (name_ src.val).length := by
  obtain ⟨r,call,spec⟩ := dollar_exact src l e
  refine ⟨r,?_,spec⟩
  have : scan src = ok r := by
    unfold scan
    simp only [(first_is src _ 36#u8 l e).1,(first_is src _ 36#u8 l e).2,bind_ok,decide_true,↓reduceIte,call]
  simp only [scan_for,this,bind_ok]

/-! # What lld reads -/

/-- The messages of the errors do not matter, only that there are some. -/
def Messages (σ : Type) [Foreign σ] : Prop := (∀ t, ∃ m, malformed t = ok m) ∧ ∀ t, ∃ m, overflow t = ok m

private theorem no_digits : ∃ m, core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str
    (toStr "hex number has no digits") = ok m := by
  have same : Str.utf8 (toStr "hex number has no digits") = "hex number has no digits".toByteArray := by decide +kernel
  obtain ⟨m,call,_⟩ := Straight.result (Str.Insts.AllocBorrowToOwnedString.to_owned.spec (toStr "hex number has no digits")
    (same ▸ String.isValidUTF8 _))
  exact ⟨m,call⟩

theorem digits_exact (messages : Messages σ) (t : Slice Std.U8) (r : Std.U32) (hr : 2 ≤ r.val ∧ r.val ≤ 36) : ∃ q, digits t r = ok q ∧
    match q with
    | .Ok v => (∀ b ∈ t.val, digit b < r.val) ∧ fit (number r.val t.val) = some v.val
    | .Err _ => ∀ v, ¬ ((∀ b ∈ t.val, digit b < r.val) ∧ fit (number r.val t.val) = some v) := by
  obtain ⟨v,n,call,nv,val⟩ := leading_exact t r hr
  have split_ := List.takeWhile_prefix (fun b => decide (digit b < r.val)) (l := t.val)
  change run r.val t.val <+: t.val at split_
  unfold digits
  simp only [call,bind_ok,uncurry]
  by_cases h : n < Slice.len t
  · obtain ⟨m,msg⟩ := messages.1 t
    refine ⟨.Err m,by simp only [h,↓reduceIte,msg,bind_ok],fun v ⟨all,_⟩ => ?_⟩
    rw [run_all all] at nv
    have : n.val < t.val.length := by simpa using h
    omega
  · have : ¬ n.val < t.val.length := by simpa using h
    have whole := split_.eq_of_length_le (by omega)
    rw [whole] at val
    rw [ite_eq_right h]
    cases v with
    | some v => exact ⟨.Ok v,rfl,by rw [← whole]; exact run_digits _ _,val.symm⟩
    | none =>
      obtain ⟨m,msg⟩ := messages.2 t
      refine ⟨.Err m,?_,fun v ⟨_,f⟩ => by rw [← val] at f; cases f⟩
      simp only [core.option.Option.ok_or_else,digits.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once,msg,bind_ok]

/-- lld takes the longest run of letters and digits, and stops with an error if it is no number that `parseInt` reads. -/
theorem lld_exact (messages : Messages σ) (src : Slice Std.U8) (b : Std.U8) (l : List Std.U8) (e : src.val = b :: l) (first : digit b < 10) :
    ∃ q, scan_for src .Lld = ok q ∧
    match q with
    | .Ok (some (v,n)) => n.val = (run 36 src.val).length ∧ LldToken (run 36 src.val) v.val
    | .Ok none => False
    | .Err _ => ∀ v, ¬ LldToken (run 36 src.val) v := by
  have no : b ≠ 36#u8 := by rintro rfl; exact absurd first (by decide)
  obtain ⟨n,isN,nv⟩ := run_exact src ALPHANUMERIC (by rw [letters]; decide)
  rw [show ALPHANUMERIC.val = 36 from congrArg UScalar.val letters] at nv
  have short : (run 36 src.val).length ≤ src.val.length := (List.takeWhile_prefix _).length_le
  obtain ⟨t,tv,cut⟩ := upto src n (by omega)
  rw [nv,run_take] at tv
  have lead : run 36 src.val = b :: run 36 l := by rw [e]; simp [run,show digit b < 36 by omega]
  obtain ⟨ds,z,shape⟩ : ∃ ds z, run 36 src.val = ds ++ [z] :=
    ⟨_,_,(List.dropLast_concat_getLast (by rw [lead]; simp)).symm⟩
  have last : t.val.getLast? = some z := by rw [tv,shape]; simp
  have long : ¬ digit z < 10 → ds ≠ [] := by
    rintro h rfl; rw [shape] at lead; exact h ((List.cons.inj lead).1 ▸ first)
  have size : n.val = ds.length + 1 := by rw [nv,shape]; simp
  obtain ⟨m,sub1,sub2,mv⟩ := Straight.minusSize n 1#usize (by simp; omega)
  have mv : m.val = ds.length := by rw [mv]; simp [size]
  obtain ⟨p,pv,part⟩ := upto t m (by rw [tv,shape,mv]; simp)
  have pv : p.val = ds := by rw [pv,tv,shape,mv]; simp
  obtain ⟨x,isX_,hex⟩ := prefix_exact t
  rw [tv] at hex last
  -- The digits settle each case.
  have finish : ∀ (d : Slice Std.U8) (r : Std.U32) (f : Std.U64 → Std.U64) (P : Nat → Prop), 2 ≤ r.val ∧ r.val ≤ 36 →
      (∀ v, P v ↔ ∃ w : Nat, ((∀ b ∈ d.val, digit b < r.val) ∧ fit (number r.val d.val) = some w) ∧ ∀ u : Std.U64, u.val = w → v = (f u).val) →
      ∃ q, (do
        let r ← digits d r
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val => ok (core.result.Result.Ok (some (f val,n)))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (Option (Std.U64 × Std.Usize))
            (core.convert.FromSame String) residual) = ok q ∧
      match q with
      | .Ok (some (v,n)) => n.val = (run 36 src.val).length ∧ P v.val
      | .Ok none => False
      | .Err _ => ∀ v, ¬ P v := by
    intro d r f P hr same
    obtain ⟨q,isQ,spec⟩ := digits_exact messages d r hr
    cases q with
    | Ok v =>
      exact ⟨.Ok (some (f v,n)),by simp [isQ,core.result.Result.Insts.CoreOpsTry.branch],nv,(same _).mpr ⟨v.val,spec,fun u h => by rw [UScalar.eq_of_val_eq h]⟩⟩
    | Err m =>
      exact ⟨.Err m,by
        simp [isQ,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],fun v h => by obtain ⟨w,good,_⟩ := (same v).mp h; exact spec w good⟩
  have same : ∀ (P : Nat → Prop) (d : List Std.U8) (r : Nat), (∀ v, P v ↔ (∀ b ∈ d, digit b < r) ∧ fit (number r d) = some v) →
      ∀ v, P v ↔ ∃ w : Nat, ((∀ b ∈ d, digit b < r) ∧ fit (number r d) = some w) ∧ ∀ u : Std.U64, u.val = w → v = u.val := by
    intro P d r h v
    rw [h]
    constructor
    · rintro good; exact ⟨v,good,fun u e => e.symm⟩
    · rintro ⟨w,good,all⟩
      have small : w < 2^64 := by
        have := good.2; unfold fit at this; split at this <;> cases this; assumption
      rw [all (UScalar.ofNatCore w small) rfl]; exact good
  have isLast : core.slice.Slice.last t = ok (some z) := congrArg ok (tv ▸ last)
  have start : ∀ {q} (h : Bool), h = decide (z.val = 72 ∨ z.val = 104) → (if h = true then _ else _) = ok q → scan_for src .Lld = ok q :=
    fun {q} h is run_ => by
      unfold scan_for scan_lld
      simp only [(first_is src b 36#u8 l e).1,(first_is src b 36#u8 l e).2,bind_ok,decide_eq_true_eq,no,↓reduceIte,isN,cut,isLast]
      refine (Straight.pass (x := h) ?_ _).trans run_
      rw [is]
      split
      · rfl
      · rfl
      · rename_i h1 h2
        simp only [imp_false,byte] at h1 h2
        exact congrArg ok (decide_eq_false (not_or.mpr ⟨h2,h1⟩)).symm
  by_cases h : z.val = 72 ∨ z.val = 104
  · have big : ¬ digit z < 10 := by unfold digit; split_ifs <;> omega
    obtain ⟨q,call,spec⟩ := finish p 16#u32 id (LldToken (run 36 src.val)) (by decide)
      (same _ _ _ fun v => by rw [shape,pv]; exact lld_h ds z h (long big) v)
    refine ⟨q,start true (decide_eq_true h).symm ?_,spec⟩
    rw [ite_eq_left rfl]
    simp only [sub1,sub2,lift,bind_ok,part]
    exact call
  have h' : false = decide (z.val = 72 ∨ z.val = 104) := (decide_eq_false h).symm
  by_cases hx : x = true
  · obtain ⟨y,u,isy,word⟩ := hex.mp hx
    have iffs := lld_x y u isy (by rw [← word,last]; rintro _ ⟨⟩; exact h)
    have len : t.val.length = u.length + 2 := by rw [tv,word]; rfl
    by_cases empty : Slice.len t = 2#usize
    · have : u = [] := by
        have : t.val.length = 2 := by simpa using congrArg UScalar.val empty
        exact List.length_eq_zero_iff.mp (by omega)
      obtain ⟨m,msg⟩ := no_digits
      refine ⟨.Err m,start false h' ?_,fun v tok => ?_⟩
      · rw [ite_eq_right (by decide)]
        simp only [isX_,bind_ok,hx,↓reduceIte,empty]
        exact Straight.pass msg _
      · rw [word,iffs] at tok; exact tok.1 this
    · obtain ⟨d,dv,rest⟩ := from_ t 2#usize (by rw [len]; simp)
      have dv : d.val = u := by rw [dv,tv,word]; rfl
      have some_ : u ≠ [] := by
        rintro rfl; exact empty (UScalar.eq_of_val_eq (by simpa using len))
      obtain ⟨q,call,spec⟩ := finish d 16#u32 id (LldToken (run 36 src.val)) (by decide)
        (same _ _ _ fun v => by rw [word,dv,iffs]; exact and_iff_right some_)
      refine ⟨q,start false h' ?_,spec⟩
      rw [ite_eq_right (by decide)]
      simp only [isX_,bind_ok,hx,↓reduceIte,empty,rest]
      exact call
  have plain : ∀ y u, ScriptTokens.isX y → run 36 src.val ≠ 48#u8 :: y :: u := fun y u isy e => hx (hex.mpr ⟨y,u,isy,e⟩)
  obtain ⟨o,isO,ov⟩ := scale_exact (some z)
  rw [Option.bind_some] at ov
  cases o with
  | none =>
    obtain ⟨q,call,spec⟩ := finish t 10#u32 id (LldToken (run 36 src.val)) (by decide)
      (same _ _ _ fun v => by
        rw [tv]
        exact lld_plain _ (by rw [lead]; simp) (by rw [last]; rintro _ ⟨⟩; exact ⟨h,ov.symm⟩) plain v)
    refine ⟨q,start false h' ?_,spec⟩
    rw [ite_eq_right (by decide)]
    simp only [isX_,bind_ok,hx,Bool.false_eq_true,↓reduceIte,isO]
    exact call
  | some s =>
    have ks : kilo z = some s.val := ov.symm
    have fits := kilo_small z s.val ks
    rw [shape] at plain
    obtain ⟨q,call,spec⟩ := finish p 10#u32 (fun v => core.num.U64.wrapping_shl v s) (LldToken (run 36 src.val)) (by decide) (fun v => by
      rw [shape,pv,lld_scaled ds z s.val ks plain (long (kilo_apart 10 (by omega) z _ ks))]
      constructor
      · rintro ⟨w,all,f,rfl⟩; exact ⟨w,⟨all,f⟩,fun u h => by rw [shifted u s fits,h]⟩
      · rintro ⟨w,⟨all,f⟩,every⟩
        have small : w < 2^64 := by unfold fit at f; split at f <;> cases f; assumption
        exact ⟨w,all,f,by rw [every (UScalar.ofNatCore w small) rfl,shifted _ s fits]; rfl⟩)
    refine ⟨q,start false h' ?_,spec⟩
    rw [ite_eq_right (by decide)]
    simp only [isX_,bind_ok,hx,Bool.false_eq_true,↓reduceIte,isO,sub1,sub2,lift,part]
    exact call

/-- After a `$` it reads no number. -/
theorem lld_dollar (src : Slice Std.U8) (l : List Std.U8) (e : src.val = 36#u8 :: l) : scan_for src .Lld = ok (.Ok none) := by
  unfold scan_for scan_lld
  simp only [(first_is src _ 36#u8 l e).1,(first_is src _ 36#u8 l e).2,bind_ok,decide_true,↓reduceIte]

#print axioms leading_exact
#print axioms strtoul_exact
#print axioms c_exact
#print axioms inner_exact
#print axioms suffix_exact
#print axioms dollar_exact
#print axioms gnu_exact
#print axioms gnu_dollar
#print axioms digits_exact
#print axioms lld_exact
#print axioms lld_dollar
end ScriptNumbers
