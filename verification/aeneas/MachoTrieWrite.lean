import MachoTrieNode
import MachoOctets
import MachoLinkTablesTrie

/-! Bytes that the trie's writers put at a position of a buffer. -/
open Aeneas Aeneas.Std Result
open CoreLink (padded)
open MachoLink.Tables (uleb spare)
open MachoOctets (octet octets step)
namespace MachoTrieWrite
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- `l` is written from `p` up to `q`, and the rest stays. -/
structure Wrote (out out' : List Std.U8) (p q : Nat) (l : List UInt8) : Prop where
  stop : q = p + l.length
  room : q ≤ out.length
  is : octets out' = (octets out).take p ++ l ++ (octets out).drop q

theorem Wrote.same {a b p q l} (h : Wrote a b p q l) : b.length = a.length := by
  have := congrArg List.length h.is
  have := h.stop; have := h.room
  simp only [octets,List.length_map,List.length_append,List.length_take,List.length_drop] at *
  omega

theorem Wrote.trans {a b c p q r l m} (h : Wrote a b p q l) (k : Wrote b c q r m) : Wrote a c p r (l ++ m) := by
  have s := h.same
  obtain ⟨rfl,room,is⟩ := h
  obtain ⟨rfl,room',is'⟩ := k
  refine ⟨by simp [Nat.add_assoc],by omega,?_⟩
  have front : (List.take p (octets a) ++ l).length = p + l.length := by simp; omega
  rw [is',← List.drop_drop,is,List.take_left' front,List.drop_left' front,List.drop_drop]
  simp [List.append_assoc]

theorem Wrote.none (a : List Std.U8) (p : Nat) (h : p ≤ a.length) : Wrote a a p p [] := ⟨rfl,h,by simp⟩

theorem Wrote.one {out r : Slice Std.U8} {i : Std.Usize} {x : Std.U8} (run : Slice.update out i x = ok r) :
    Wrote out.val r.val i.val (i.val+1) [octet x] := by
  have less : i.val < out.val.length := by
    by_contra h
    have : ¬ i.val < out.length := h
    simp only [Slice.update] at run
    split at run
    · simp at run
    · rename_i e
      have := (List.getElem?_eq_some_iff.mp e).1
      omega
  obtain ⟨r',run',e⟩ := Straight.result (Slice.update_spec out i x (by simpa using less))
  rw [run'] at run
  obtain rfl : r' = r := by simpa using run
  refine ⟨rfl,less,?_⟩
  rw [e]
  have h : (out.set i x).val = out.val.set i.val x := by simp
  rw [h,octets,List.map_set,List.set_eq_take_append_cons_drop,ite_eq_left (by simpa using less)]
  simp

private theorem spare_least {n j : Nat} (h : j < spare n) : ¬ n < 128 ^ (j+1) := by
  unfold spare at h
  cases e : (List.range 9).find? fun k => decide (n < 128^(k+1)) with
  | none =>
    rw [e] at h
    have := List.find?_eq_none.mp e j (by simpa using h)
    simpa using this
  | some k =>
    rw [e] at h
    have := (List.find?_range_eq_some.mp e).2.2 j (by simpa using h)
    simpa using this

theorem uleb_small {n : Nat} (h : n < 128) : uleb n = [UInt8.ofNat n] := by
  have : spare n = 0 := by
    by_contra g
    exact spare_least (n := n) (j := 0) (by omega) (by omega)
  rw [uleb,this]; rfl

theorem uleb_big {n : Nat} (h : 128 ≤ n) (bound : n < 2 ^ 64) : uleb n = UInt8.ofNat (n%128+128) :: uleb (n/128) := by
  have a := (MachoLink.Tables.spare_fits bound).1
  have b := (MachoLink.Tables.spare_fits (n := n/128) (by omega)).1
  have same : spare n = spare (n/128) + 1 := by
    rcases Nat.lt_trichotomy (spare n) (spare (n/128) + 1) with g | g | g
    · exfalso
      cases e : spare n with
      | zero => rw [e] at a; omega
      | succ k =>
        rw [e] at a g
        apply spare_least (n := n/128) (j := k) (by omega)
        rw [Nat.pow_succ] at a
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact a)
    · exact g
    · exfalso
      apply spare_least g
      rw [Nat.pow_succ]
      omega
  rw [uleb,same]; rfl

private theorem digit (v : Std.U64) :
    octet ((UScalar.cast .U8 v) ||| 128#u8) = UInt8.ofNat (v.val%128+128) := by
  apply UInt8.toNat_inj.mp
  change (v.bv.setWidth 8 ||| 128#8).toNat = (v.bv.toNat%128+128)%256
  have high : ∀ b : BitVec 8, (b ||| 128#8).toNat = b.toNat % 128 + 128 := by decide
  rw [high,BitVec.toNat_setWidth]
  omega

private theorem last (v : Std.U64) : octet (UScalar.cast .U8 v) = UInt8.ofNat v.val := by
  apply UInt8.toNat_inj.mp
  change (v.bv.setWidth 8).toNat = _
  rw [BitVec.toNat_setWidth]; rfl

theorem plus {x y : Std.Usize} (h : x.val + y.val ≤ Std.Usize.max) :
    ∃ z : Std.Usize, z.val = x.val + y.val ∧ x + y = ok z ∧ Std.Usize.wrapping_add x y = z := by
  obtain ⟨z,run,e⟩ := Straight.result (Std.Usize.add_spec (x := x) (y := y) h)
  refine ⟨z,e,run,?_⟩
  apply UScalar.eq_of_val_eq
  rw [Std.Usize.wrapping_add_val_eq,e]
  apply Nat.mod_eq_of_lt
  have := z.hBounds
  rw [e] at this; rwa [UScalar.size_def]

/-- What the loop writes, and the number that is left. -/
private theorem loop_ok (out r : Slice Std.U8) (at_ q : Std.Usize) (v w : Std.U64)
    (run : bald_macho_trie_node.put_uleb_loop out at_ v = ok (r,q,w)) : w.val < 128 ∧
      ∃ l, uleb v.val = l ++ uleb w.val ∧ (q = at_ ∧ l = [] ∧ r = out ∨ Wrote out.val r.val at_.val q.val l) := by
  rw [bald_macho_trie_node.put_uleb_loop,loop.eq_def] at run
  obtain ⟨c,turn,run⟩ := step run
  change bald_macho_trie_node.put_uleb_loop.body out at_ v = _ at turn
  unfold bald_macho_trie_node.put_uleb_loop.body at turn
  by_cases big : v.val < 128
  · rw [ite_eq_right (by scalar_tac)] at turn
    obtain rfl : _ = c := by simpa using turn
    simp only [ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    exact ⟨big,[],rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  · rw [ite_eq_left (by scalar_tac)] at turn
    simp only [lift,bind_ok] at turn
    obtain ⟨s,h1,turn⟩ := step turn
    have one := Wrote.one h1
    have top := out.property
    have room := one.room
    obtain ⟨j,j1,j2,j3⟩ := plus (x := at_) (y := 1#usize) (by simp; omega)
    have less : (⟨v.bv >>> 7⟩ : Std.U64).val = v.val / 128 := OrFields.high v.bv 7
    obtain rfl : .cont (s,j,⟨v.bv >>> 7⟩) = c := by
      first
        | (rw [j2,Straight.shr v 7#i32 (by decide)] at turn; simpa using turn)
        | (rw [j3,Straight.shrU64 v 7#i32 (by decide)] at turn; simpa using turn)
    simp only at run
    change bald_macho_trie_node.put_uleb_loop s j ⟨v.bv >>> 7⟩ = _ at run
    obtain ⟨small,l,is,rest⟩ := loop_ok s r j q _ w run
    refine ⟨small,UInt8.ofNat (v.val%128+128) :: l,?_,.inr ?_⟩
    · rw [uleb_big (by omega) v.hBounds,← less,is]; rfl
    · rw [digit] at one
      have j1 : j.val = at_.val+1 := by simpa using j1
      rcases rest with ⟨rfl,rfl,rfl⟩ | rest
      · rw [j1]; exact one
      · rw [j1] at rest; exact one.trans rest
termination_by v.val
decreasing_by rw [less]; omega

theorem put_uleb {out r : Slice Std.U8} {at_ q : Std.Usize} {v : Std.U64}
    (run : bald_macho_trie_node.put_uleb out at_ v = ok (q,r)) : Wrote out.val r.val at_.val q.val (uleb v.val) := by
  unfold bald_macho_trie_node.put_uleb at run
  obtain ⟨⟨a,j,w⟩,h1,run⟩ := step run
  simp only [lift,bind_ok,uncurry_apply_pair] at run
  obtain ⟨b,h2,run⟩ := step run
  obtain ⟨small,l,is,rest⟩ := loop_ok _ _ _ _ _ _ h1
  have one := Wrote.one h2
  have top := a.property
  have room := one.room
  obtain ⟨k,k1,k2,k3⟩ := plus (x := j) (y := 1#usize) (by simp; omega)
  obtain ⟨rfl,rfl⟩ : k = q ∧ b = r := by simpa [k2,k3] using run
  rw [last,← uleb_small small] at one
  have k1 : k.val = j.val+1 := by simpa using k1
  rw [k1,is]
  rcases rest with ⟨rfl,rfl,rfl⟩ | rest
  · exact one
  · exact rest.trans one

theorem put_wide {out r : Slice Std.U8} {at_ q : Std.Usize} {v : Std.U64}
    (run : bald_macho_trie_node.put_wide out at_ v = ok (q,r)) : Wrote out.val r.val at_.val q.val (padded 5 v.val) := by
  have form : padded 5 v.val = [UInt8.ofNat (v.val%128+128)] ++ ([UInt8.ofNat (v.val/2^7%128+128)] ++
      ([UInt8.ofNat (v.val/2^14%128+128)] ++ ([UInt8.ofNat (v.val/2^21%128+128)] ++ [UInt8.ofNat (v.val/2^28)]))) := by
    simp [padded,Nat.div_div_eq_div_mul]
  have c7 : (⟨v.bv >>> 7⟩ : Std.U64).val = v.val / 2^7 := OrFields.high v.bv 7
  have c14 : (⟨v.bv >>> 14⟩ : Std.U64).val = v.val / 2^14 := OrFields.high v.bv 14
  have c21 : (⟨v.bv >>> 21⟩ : Std.U64).val = v.val / 2^21 := OrFields.high v.bv 21
  have c28 : (⟨v.bv >>> 28⟩ : Std.U64).val = v.val / 2^28 := OrFields.high v.bv 28
  unfold bald_macho_trie_node.put_wide at run
  simp only [lift,bind_ok] at run
  obtain ⟨o1,h1,run⟩ := step run
  have w1 := Wrote.one h1
  have top := out.property
  have r1 := w1.room
  first
    | simp only [Straight.shr v 7#i32 (by decide),Straight.shr v 14#i32 (by decide),Straight.shr v 21#i32 (by decide),
        Straight.shr v 28#i32 (by decide),bind_ok] at run
    | simp only [Straight.shrU64 v 7#i32 (by decide),Straight.shrU64 v 14#i32 (by decide),Straight.shrU64 v 21#i32 (by decide),
        Straight.shrU64 v 28#i32 (by decide),lift,bind_ok] at run
  obtain ⟨j1,p1,a1,b1⟩ := plus (x := at_) (y := 1#usize) (by simp; omega)
  have p1 : j1.val = at_.val + 1 := by simpa using p1
  first | simp only [a1,bind_ok] at run | simp only [b1,bind_ok] at run
  obtain ⟨o2,h2,run⟩ := step run
  have w2 := Wrote.one h2
  have r2 := w2.room
  have t2 := o1.property
  obtain ⟨j2,p2,a2,b2⟩ := plus (x := at_) (y := 2#usize) (by simp; omega)
  have p2 : j2.val = at_.val + 2 := by simpa using p2
  first | simp only [a2,bind_ok] at run | simp only [b2,bind_ok] at run
  obtain ⟨o3,h3,run⟩ := step run
  have w3 := Wrote.one h3
  have r3 := w3.room
  have t3 := o2.property
  obtain ⟨j3,p3,a3,b3⟩ := plus (x := at_) (y := 3#usize) (by simp; omega)
  have p3 : j3.val = at_.val + 3 := by simpa using p3
  first | simp only [a3,bind_ok] at run | simp only [b3,bind_ok] at run
  obtain ⟨o4,h4,run⟩ := step run
  have w4 := Wrote.one h4
  have r4 := w4.room
  have t4 := o3.property
  obtain ⟨j4,p4,a4,b4⟩ := plus (x := at_) (y := 4#usize) (by simp; omega)
  have p4 : j4.val = at_.val + 4 := by simpa using p4
  first | simp only [a4,bind_ok] at run | simp only [b4,bind_ok] at run
  obtain ⟨o5,h5,run⟩ := step run
  have w5 := Wrote.one h5
  have r5 := w5.room
  have t5 := o4.property
  obtain ⟨j5,p5,a5,b5⟩ := plus (x := at_) (y := 5#usize) (by simp; omega)
  have p5 : j5.val = at_.val + 5 := by simpa using p5
  obtain ⟨rfl,rfl⟩ : j5 = q ∧ o5 = r := by first | simpa [a5] using run | simpa [b5,lift] using run
  rw [digit] at w1
  rw [digit,p1] at w2
  rw [digit,p2] at w3
  rw [digit,p3] at w4
  rw [last,p4] at w5
  rw [show (⟨v.bv >>> (7#i32).toNat⟩ : Std.U64).val = _ from c7] at w2
  rw [show (⟨v.bv >>> (14#i32).toNat⟩ : Std.U64).val = _ from c14] at w3
  rw [show (⟨v.bv >>> (21#i32).toNat⟩ : Std.U64).val = _ from c21] at w4
  rw [show (⟨v.bv >>> (28#i32).toNat⟩ : Std.U64).val = _ from c28] at w5
  rw [form,p5]
  exact w1.trans (w2.trans (w3.trans (w4.trans w5)))

/-- A sum that ran, unless it wrapped to less than it started from. -/
theorem sum_ran {x y z : Std.Usize} (h : x + y = ok z ∨ lift (Std.Usize.wrapping_add x y) = ok z) (up : x.val ≤ z.val) :
    z.val = x.val + y.val := by
  by_cases g : x.val + y.val ≤ Std.Usize.max
  · obtain ⟨w,e,a,b⟩ := plus g
    obtain rfl : w = z := by
      rcases h with h | h
      · rw [a] at h; simpa using h
      · rw [b] at h; simpa [lift] using h
    exact e
  · exfalso
    rcases h with h | h
    · have := UScalar.add_equiv x y
      rw [h] at this
      have sum : z.val = x.val + y.val := by
        change _ ∧ _ ∧ _ at this
        exact this.2.1
      scalar_tac
    · obtain rfl : _ = z := by simpa [lift] using h
      rw [Std.Usize.wrapping_add_val_eq] at up
      have a := y.hBounds
      have b := x.hBounds
      have top : Std.Usize.max + 1 = UScalar.size .Usize := by
        rw [Std.Usize.max_def,UScalar.size_def]
        have := Nat.two_pow_pos Std.Usize.numBits
        rw [Std.Usize.numBits_def] at *
        omega
      rw [UScalar.size_def] at up top
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at up
      omega

theorem put_bytes {out r l : Slice Std.U8} {at_ q : Std.Usize}
    (run : bald_macho_trie_node.put_bytes out at_ l = ok (q,r)) : Wrote out.val r.val at_.val q.val (octets l.val) := by
  unfold bald_macho_trie_node.put_bytes at run
  obtain ⟨e,h1,run⟩ := step run
  obtain ⟨⟨s,back⟩,h2,run⟩ := step run
  simp only [uncurry_apply_pair] at run
  obtain ⟨t,h3,run⟩ := step run
  obtain ⟨rfl,rfl⟩ : e = q ∧ back t = r := by simpa using run
  rw [core.slice.index.Slice.index_mut] at h2
  change core.slice.index.SliceIndexRangeUsizeSlice.index_mut _ _ = _ at h2
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at h2
  split at h2
  case isFalse => simp at h2
  rename_i fit
  obtain ⟨rfl,rfl⟩ : _ = s ∧ _ = back := by simpa using h2
  unfold core.slice.Slice.copy_from_slice at h3
  split at h3
  case isFalse => simp at h3
  obtain rfl : l = t := by simpa using h3
  obtain ⟨low,high⟩ := fit
  have low : at_.val ≤ e.val := by simpa using low
  have high : e.val ≤ out.val.length := by simpa using high
  have stop : e.val = at_.val + l.val.length := by
    have := sum_ran (z := e) (by first | exact .inl h1 | exact .inr h1) low
    simpa using this
  refine ⟨by simp [octets,stop],high,?_⟩
  have fits : min l.val.length (out.val.length - at_.val) = l.val.length := by omega
  simp only [Slice.from_val,List.setSlice!,fits,List.take_length,octets,List.map_append,List.map_take,List.map_drop,stop]

#print axioms put_uleb
#print axioms put_wide

end MachoTrieWrite
