import UnwindPrune

/-! The section that Bald makes of an input's `__eh_frame` has the kept records, whole and in order, and each function's record leads to its CIE. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write bald_macho_unwind
open LeFields (word)
open UnwindSpans UnwindPrune
namespace UnwindPruned

set_option linter.unusedSimpArgs false

/-- How long the records before the `k`th are, of those that stay. -/
def before (d : List Std.U8) (rs : List Plain) (keep : List Bool) (k : Nat) : Nat := (packed d (rs.take k) (keep.take k)).length

/-- The records after pruning, from `p` on. The last one has `pad` more bytes. -/
def moved (pad : Nat) : List Plain → List Bool → Nat → List Plain
  | r :: rs, b :: bs, p => if b then
      let e := p+(r.2.1-r.1)+if bs.any id then 0 else pad
      (p,e,r.2.2) :: moved pad rs bs e
    else moved pad rs bs p
  | _, _, _ => []

theorem part_length {d : List Std.U8} {r : Plain} (s : Sound d r) : (part d r).length = r.2.1-r.1 := by
  have := s.fits; have := s.long
  unfold part; rw [List.length_take,List.length_drop]; omega

theorem before_next {d : List Std.U8} {rs : List Plain} {bs : List Bool} (len : rs.length = bs.length) {n : Nat} {r : Plain} {b : Bool} (hr : rs[n]? = some r) (hb : bs[n]? = some b) (s : Sound d r) :
    before d rs bs (n+1) = before d rs bs n+if b then r.2.1-r.1 else 0 := by
  unfold before
  rw [packed_next d len hr hb,List.length_append]
  cases b <;> simp [part_length s]

theorem before_le {d : List Std.U8} {rs : List Plain} {bs : List Bool} (len : rs.length = bs.length) (all : ∀ r ∈ rs, Sound d r) {i j : Nat} (h : i ≤ j) : before d rs bs i ≤ before d rs bs j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    refine Nat.le_trans ih ?_
    by_cases lt : j < rs.length
    · rw [before_next len (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem (len ▸ lt)) (all _ (List.getElem_mem lt))]; omega
    · unfold before; rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega),List.take_of_length_le (i := j+1) (by omega),List.take_of_length_le (i := j+1) (by omega)]

/-- A kept record is where the ones before it end. -/
theorem packed_at {d : List Std.U8} {rs : List Plain} {bs : List Bool} (len : rs.length = bs.length) {k : Nat} {r : Plain} (hr : rs[k]? = some r) (hb : bs[k]? = some true) (s : Sound d r) {i : Nat}
    (hi : i < r.2.1-r.1) : (packed d rs bs)[before d rs bs k+i]? = d[r.1+i]? := by
  have is := packed_next d len hr hb
  have split_ : packed d rs bs = packed d (rs.take (k+1)) (bs.take (k+1)) ++ packed d (rs.drop (k+1)) (bs.drop (k+1)) := by
    rw [← packed_append _ _ _ _ _ (by simp [len]),List.take_append_drop,List.take_append_drop]
  rw [split_,is]
  simp only [ite_true]
  have size := part_length s
  unfold before
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left (by omega)]
  unfold part
  rw [List.getElem?_take_of_lt hi,List.getElem?_drop]

/-- Where the records of `moved` come from. -/
theorem moved_mem {d : List Std.U8} {pad : Nat} : ∀ {rs : List Plain} {bs : List Bool} {p : Nat}, rs.length = bs.length → (∀ r ∈ rs, Sound d r) → ∀ q ∈ moved pad rs bs p,
    ∃ (k : Nat) (r : Plain), rs[k]? = some r ∧ bs[k]? = some true ∧ q = (p+before d rs bs k,p+before d rs bs k+(r.2.1-r.1)+(if (bs.drop (k+1)).any id then 0 else pad),r.2.2)
  | [], bs, p, _, _, q, m => by simp [moved] at m
  | r :: rs, [], _, h, _, _, _ => by simp at h
  | r :: rs, b :: bs, p, len, all, q, m => by
    have len' : rs.length = bs.length := by simpa using len
    have all' : ∀ r ∈ rs, Sound d r := fun r m => all r (List.mem_cons_of_mem _ m)
    have first : ∀ k, before d (r::rs) (b::bs) (k+1) = (if b then r.2.1-r.1 else 0)+before d rs bs k := fun k => by
      unfold before
      simp only [List.take_succ_cons,packed,List.length_append]
      cases b <;> simp [part_length (all r List.mem_cons_self)]
    unfold moved at m
    cases b with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at m
      obtain ⟨k,s,hs,hb,is⟩ := moved_mem len' all' q m
      exact ⟨k+1,s,by simpa using hs,by simpa using hb,by rw [first,is]; simp⟩
    | true =>
      simp only [ite_true] at m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨0,r,rfl,rfl,by simp [before,packed]⟩
      · obtain ⟨k,s,hs,hb,is⟩ := moved_mem len' all' q m
        have some_ : bs.any id = true := List.any_eq_true.mpr ⟨true,List.mem_of_getElem? hb,rfl⟩
        refine ⟨k+1,s,by simpa using hs,by simpa using hb,?_⟩
        rw [first,is,some_]
        simp only [ite_true,Nat.add_zero,List.drop_succ_cons,← Nat.add_assoc]

theorem moved_has {d : List Std.U8} {pad : Nat} : ∀ {rs : List Plain} {bs : List Bool} {p : Nat}, rs.length = bs.length → (∀ r ∈ rs, Sound d r) → ∀ (k : Nat) (r : Plain), rs[k]? = some r → bs[k]? = some true →
    (p+before d rs bs k,p+before d rs bs k+(r.2.1-r.1)+(if (bs.drop (k+1)).any id then 0 else pad),r.2.2) ∈ moved pad rs bs p
  | [], _, _, _, _, k, r, h, _ => by simp at h
  | r :: rs, [], _, h, _, _, _, _, _ => by simp at h
  | r :: rs, b :: bs, p, len, all, k, s, hs, hb => by
    have len' : rs.length = bs.length := by simpa using len
    have all' : ∀ r ∈ rs, Sound d r := fun r m => all r (List.mem_cons_of_mem _ m)
    unfold moved
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hs hb
      subst hs; subst hb
      simp [before,packed]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hs hb
      have first : before d (r::rs) (b::bs) (k+1) = (if b then r.2.1-r.1 else 0)+before d rs bs k := by
        unfold before
        simp only [List.take_succ_cons,packed,List.length_append]
        cases b <;> simp [part_length (all r List.mem_cons_self)]
      rw [first]
      have some_ : bs.any id = true := List.any_eq_true.mpr ⟨true,List.mem_of_getElem? hb,rfl⟩
      cases b with
      | false =>
        have := moved_has (pad := pad) (p := p) len' all' k s hs hb
        simpa using this
      | true =>
        have := moved_has (pad := pad) (p := p+(r.2.1-r.1)) len' all' k s hs hb
        simp only [ite_true,some_,Nat.add_zero,List.drop_succ_cons]
        refine List.mem_cons_of_mem _ ?_
        rw [← Nat.add_assoc]; exact this

theorem zeros_tile {d : List Std.U8} (n : Nat) : ∀ i, d.length-i ≤ n → (∀ k, i ≤ k → (h : k < d.length) → d[k].val = 0) → Tiles d i [] := by
  induction n with
  | zero => exact fun i small zeros => .done (by omega) zeros
  | succ n ih =>
    intro i small zeros
    by_cases few : d.length < i+4
    · exact .done few zeros
    · refine .zero (by omega) ?_ (ih (i+4) (by omega) fun k h => zeros k (by omega))
      have : word d i = word (List.replicate (i+4) 0#u8) i := by
        refine word_congr fun j low high => ?_
        rw [List.getElem?_eq_getElem (by omega),List.getElem?_replicate,ite_eq_left (by omega)]
        exact congrArg some (UScalar.eq_of_val_eq (zeros j low (by omega)))
      rw [this]
      unfold word
      rw [List.drop_replicate,List.take_replicate,show min 4 (i+4-i) = 4 by omega]
      rfl

theorem moved_tiles {d : List Std.U8} {pad : Nat} : ∀ {rs : List Plain} {bs : List Bool} {p : Nat}, rs.length = bs.length →
    (∀ q ∈ moved pad rs bs p, 4 < word d q.1 ∧ word d q.1 < 0xfffffff0 ∧ q.2.1 = q.1+4+word d q.1 ∧ q.2.1 ≤ d.length ∧ q.2.2 = (word d (q.1+4) == 0)) →
    (∀ i, p ≤ i → (∀ q ∈ moved pad rs bs p, q.2.1 ≤ i) → (h : i < d.length) → d[i].val = 0) → Tiles d p (moved pad rs bs p)
  | [], bs, p, _, _, zeros => by
    have e : moved pad [] bs p = [] := by simp [moved]
    rw [e] at zeros ⊢
    exact zeros_tile _ p (Nat.le_refl _) fun k low h => zeros k low (by simp) h
  | r :: rs, [], _, h, _, _ => by simp at h
  | r :: rs, b :: bs, p, len, all, zeros => by
    have len' : rs.length = bs.length := by simpa using len
    unfold moved at all zeros ⊢
    cases b with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at all zeros ⊢
      exact moved_tiles len' all zeros
    | true =>
      simp only [ite_true] at all zeros ⊢
      generalize e : p+(r.2.1-r.1)+(if bs.any id then 0 else pad) = f at all zeros ⊢
      obtain ⟨long,small,is,fits,cie⟩ := all _ List.mem_cons_self
      simp only at long small is fits cie
      rw [cie]
      subst is
      exact .record long small fits (moved_tiles len' (fun q m => all q (List.mem_cons_of_mem _ m)) fun i low ends h => zeros i (by omega) (fun q m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact low
        · exact ends q m) h)

/-- **What Bald makes of an input's `__eh_frame`.** `mid` is the section after Bald has corrected the fields for relocations, which changes neither
lengths nor CIE marks, and has the zeros at the end of the input after it. -/
theorem pruned {d mid new : Slice Std.U8} {v : Slice Span} {old keep : Slice Bool} {out grown : alloc.vec.Vec Std.U8} {places : alloc.vec.Vec Std.Usize} {last : Nat} {at_ align : Std.Usize}
    (t : Tiles d.val 0 (v.val.map plain)) (size : d.val.length+align.val < 0xfffffff0) (flags : old.val.length = v.val.length)
    (cies : prune.keep_cies d v old = ok (true,keep)) (pack : prune.pack d v keep = ok (out,places))
    (stays : keep.val[last]? = some true) (final : ∀ k, last < k → keep.val[k]? ≠ some true) (place : places.val[last]? = some at_) (grow : prune.grow out at_ align = ok grown)
    (whole : grown.val.length ≤ mid.val.length) (room : mid.val.length < 2^32) (ends : ∀ i, grown.val.length ≤ i → (h : i < mid.val.length) → mid.val[i].val = 0)
    (fields : ∀ (k : Nat) x m, v.val[k]? = some x → keep.val[k]? = some true → places.val[k]? = some m → ∀ i, m.val ≤ i → i < m.val+4 ∨ x.is_cie = true ∧ i < m.val+8 → mid.val[i]? = grown.val[i]?)
    (run : prune.repoint d v keep places.deref mid = ok new) :
    ∃ pad < align.val, Tiles new.val 0 (moved pad (v.val.map plain) keep.val 0) ∧ grown.val.length%align.val = 0 ∧
      -- What the records say is what `mid` says, apart from the way to their CIEs.
      (∀ i : Nat, (∀ (k : Nat) x m, v.val[k]? = some x → x.is_cie = false → keep.val[k]? = some true → places.val[k]? = some m → i < m.val+4 ∨ m.val+8 ≤ i) → new.val[i]? = mid.val[i]?) ∧
      ∀ (k : Nat) x, v.val[k]? = some x → x.is_cie = false → keep.val[k]? = some true → old.val[k]? = some true ∧ ∃ (m c : Std.Usize) (j : Nat) (y : Span), places.val[k]? = some m ∧
        v.val[j]? = some y ∧ y.is_cie = true ∧ keep.val[j]? = some true ∧ places.val[j]? = some c ∧ y.start.val+word d.val (x.start.val+4) = x.start.val+4 ∧ c.val+word new.val (m.val+4) = m.val+4 := by
  obtain ⟨sound,order⟩ := t.sound
  have sound : ∀ r ∈ v.val.map plain, Sound d.val r := fun r m => (sound r m).2
  have starts : Starts v.val := by
    refine (List.pairwise_map.mp order).imp_of_mem fun {a b} ma _ le => ?_
    have := (sound _ (List.mem_map_of_mem ma)).long
    simp only [plain] at le this; omega
  have fits : ∀ x ∈ v.val, x.start.val+8 ≤ d.val.length := fun x m => by
    have s := sound _ (List.mem_map_of_mem m)
    have := s.long; have := s.fits
    simp only [plain] at *; omega
  have keeps := keep_cies_run starts fits cies
  have len : keep.val.length = v.val.length := by rw [keeps.length]; exact flags
  have len' : (v.val.map plain).length = keep.val.length := by simp [len]
  obtain ⟨outs,count,where_⟩ := pack_run len pack
  have size_ : ∀ (k : Nat) x, v.val[k]? = some x → x.start.val+8 < x.end.val ∧ x.end.val ≤ d.val.length ∧ x.end.val = x.start.val+4+word d.val x.start.val ∧ x.is_cie = (word d.val (x.start.val+4) == 0) := fun k x h => by
    have s := sound _ (List.mem_map_of_mem (List.mem_of_getElem? h))
    exact ⟨s.long,s.fits,s.length,s.cie⟩
  have hr : ∀ (k : Nat) x, v.val[k]? = some x → (v.val.map plain)[k]? = some (plain x) := fun k x h => by rw [List.getElem?_map,h]; rfl
  let B := before d.val (v.val.map plain) keep.val
  have next_ : ∀ (k : Nat) x b, v.val[k]? = some x → keep.val[k]? = some b → B (k+1) = B k+if b then x.end.val-x.start.val else 0 := fun k x b hx hb =>
    before_next len' (hr k x hx) hb (sound _ (List.mem_map_of_mem (List.mem_of_getElem? hx)))
  have mono : ∀ {i j : Nat}, i ≤ j → B i ≤ B j := fun h => before_le len' sound h
  -- Nothing moves up.
  have down : ∀ (k : Nat) x, v.val[k]? = some x → B k ≤ x.start.val := by
    intro k
    induction k with
    | zero => intro x _; simp [B,before,packed]
    | succ k ih =>
      intro x hx
      have lt := (List.getElem?_eq_some_iff.mp hx).1
      have hy : v.val[k]? = some v.val[k] := List.getElem?_eq_getElem (by omega)
      have hb : keep.val[k]? = some keep.val[k] := List.getElem?_eq_getElem (by omega)
      have := ih _ hy
      have le := List.pairwise_iff_getElem.mp order k (k+1) (by simp; omega) (by simpa using lt) (by omega)
      have s := (size_ k _ hy).1
      obtain rfl : v.val[k+1] = x := (List.getElem?_eq_some_iff.mp hx).2
      simp only [List.getElem_map,plain] at le
      rw [next_ k _ _ hy hb]
      split <;> omega
  have hlast : ∃ z, v.val[last]? = some z := ⟨_,List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp stays).1; omega)⟩
  obtain ⟨z,hz⟩ := hlast
  have sz := size_ last z hz
  have at_is : at_.val = B last := where_ last at_ place
  have total : out.val.length = B (last+1) := by
    have all_ : out.val.length = B v.val.length := by
      simp only [B,before]; rw [outs,List.take_of_length_le (by simp),List.take_of_length_le (by omega)]
    have flat : ∀ n, last+1+n ≤ v.val.length → B (last+1+n) = B (last+1) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro h
        have hy : v.val[last+1+n]? = some v.val[last+1+n] := List.getElem?_eq_getElem (by omega)
        have hb : keep.val[last+1+n]? = some false := by
          have e : keep.val[last+1+n]? = some keep.val[last+1+n] := List.getElem?_eq_getElem (by omega)
          have := final (last+1+n) (by omega)
          rw [e] at this ⊢
          cases c : keep.val[last+1+n] with
          | true => rw [c] at this; simp at this
          | false => rfl
        have := next_ _ _ _ hy hb
        simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at this
        rw [show last+1+(n+1) = last+1+n+1 by omega,this,ih (by omega)]
    have lt := (List.getElem?_eq_some_iff.mp hz).1
    have := flat (v.val.length-(last+1)) (by omega)
    rw [show last+1+(v.val.length-(last+1)) = v.val.length by omega] at this
    rw [all_,this]
  have last_next := next_ last z true hz stays
  simp only [ite_true] at last_next
  have low := down last z hz
  -- A byte of a kept record.
  have copied : ∀ (k : Nat) x, v.val[k]? = some x → keep.val[k]? = some true → ∀ i, i < x.end.val-x.start.val → out.val[B k+i]? = d.val[x.start.val+i]? := fun k x hx hk i hi => by
    rw [outs]; exact packed_at len' (hr k x hx) hk (sound _ (List.mem_map_of_mem (List.mem_of_getElem? hx))) hi
  have words : ∀ (k : Nat) x, v.val[k]? = some x → keep.val[k]? = some true → ∀ o, o+4 ≤ 8 → word out.val (B k+o) = word d.val (x.start.val+o) := fun k x hx hk o ho => by
    unfold word
    congr 1
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take,List.getElem?_take]
    split
    · rw [List.getElem?_drop,List.getElem?_drop,Nat.add_assoc,Nat.add_assoc]; exact copied k x hx hk _ (by have := (size_ k x hx).1; omega)
    · rfl
  have small_ : 2^32-1 ≤ Std.Usize.max := UnwindPad.big
  obtain ⟨pad,g⟩ := grow_run (by rw [at_is,total,last_next]; omega) (by have := words last z hz stays 0 (by omega); simp only [Nat.add_zero] at this; rw [at_is,this]; omega)
    (by rw [total,last_next]; omega) grow
  rw [at_is] at g
  have inside : ∀ (k : Nat) x, v.val[k]? = some x → keep.val[k]? = some true → k ≤ last ∧ B k+(x.end.val-x.start.val) ≤ out.val.length ∧ (k ≠ last → B k+(x.end.val-x.start.val) ≤ B last) := fun k x hx hk => by
    have le : k ≤ last := Nat.le_of_not_lt fun h => final k h hk
    have := next_ k x true hx hk
    simp only [ite_true] at this
    refine ⟨le,?_,fun ne => ?_⟩
    · rw [total,← this]; exact mono (by omega)
    · rw [← this]; exact mono (by omega)
  have place_of : ∀ (k : Nat) x, v.val[k]? = some x → ∃ m, places.val[k]? = some m ∧ m.val = B k := fun k x hx => by
    have : k < places.val.length := by have := (List.getElem?_eq_some_iff.mp hx).1; omega
    exact ⟨_,List.getElem?_eq_getElem this,where_ k _ (List.getElem?_eq_getElem this)⟩
  -- The words of a record after growing, and in `mid`.
  have length_ : ∀ (k : Nat) x, v.val[k]? = some x → keep.val[k]? = some true → word mid.val (B k) = word d.val x.start.val+if k = last then pad else 0 := fun k x hx hk => by
    obtain ⟨m,hm,ms⟩ := place_of k x hx
    obtain ⟨le,fit,other⟩ := inside k x hx hk
    have s := size_ k x hx
    rw [word_congr (r := grown.val) fun i a b => fields k x m hx hk hm i (by omega) (.inl (by omega))]
    have w := words k x hx hk 0 (by omega)
    simp only [Nat.add_zero] at w
    by_cases e : k = last
    · subst e; rw [g.word,w]; simp
    · rw [word_congr (r := out.val) fun i a b => g.other i (by omega) (.inl (by have := other e; omega)),w]; simp [e]
  have mark : ∀ (k : Nat) x, v.val[k]? = some x → keep.val[k]? = some true → x.is_cie = true → word mid.val (B k+4) = 0 := fun k x hx hk c => by
    obtain ⟨m,hm,ms⟩ := place_of k x hx
    obtain ⟨le,fit,other⟩ := inside k x hx hk
    have s := size_ k x hx
    rw [word_congr (r := grown.val) fun i a b => fields k x m hx hk hm i (by omega) (.inr ⟨c,by omega⟩),
      word_congr (r := out.val) fun i a b => g.other i (by omega) (by by_cases e : k = last; · subst e; omega
                                                                      · have := other e; omega),words k x hx hk 4 (by omega)]
    have := s.2.2.2
    rw [c] at this
    exact eq_of_beq this.symm
  have view : places.deref.val = places.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  -- The CIE of a function's record comes before it.
  have earlier : ∀ (k : Nat) x j, v.val[k]? = some x → x.is_cie = false → prune.cie_of d v x = ok (some j) → ∃ y, v.val[j.val]? = some y ∧ y.is_cie = true ∧
      y.start.val+word d.val (x.start.val+4) = x.start.val+4 ∧ j.val < k := fun k x j hx fde cie => by
    obtain ⟨y,hy,c,back⟩ := cie_of_run starts (fits x (List.mem_of_getElem? hx)) cie
    refine ⟨y,hy,c,back,?_⟩
    have s := size_ k x hx
    have some_ : word d.val (x.start.val+4) ≠ 0 := fun h => by have := s.2.2.2; rw [fde,h] at this; simp at this
    rcases Nat.lt_trichotomy j.val k with lt | e | gt
    · exact lt
    · rw [e,hx] at hy; cases hy; rw [fde] at c; cases c
    · have a := (List.getElem?_eq_some_iff.mp hx); have b := (List.getElem?_eq_some_iff.mp hy)
      have := List.pairwise_iff_getElem.mp order k j.val (by simpa using a.1) (by simpa using b.1) gt
      simp only [List.getElem_map,a.2,b.2,plain] at this
      omega
  have rep := repoint_run room (fun k x m hx hk hm => by
      rw [view] at hm
      obtain ⟨m',hm',ms⟩ := place_of k x hx
      rw [hm] at hm'; cases hm'
      have := (inside k x hx hk).2.1; have := (size_ k x hx).1; have := g.length; omega)
    (fun k i x y m c lt hx hy hk _ hm hc => by
      rw [view] at hm hc
      have a := where_ k m hm; have b := where_ i c hc
      have := next_ k x true hx hk
      simp only [ite_true] at this
      have := mono (show k+1 ≤ i by omega); have := (size_ k x hx).1
      change m.val = B k at a; change c.val = B i at b
      omega)
    (fun k x m j c hx fde _ hm cie hc => by
      rw [view] at hm hc
      have a := where_ k m hm; have b := where_ j.val c hc
      obtain ⟨_,_,_,_,lt⟩ := earlier k x j hx fde cie
      have := mono (Nat.le_of_lt lt)
      change m.val = B k at a; change c.val = B j.val at b
      omega) run
  rw [view] at rep
  -- The first word of a record stays, and the second of a CIE.
  have away : ∀ (k : Nat) x, v.val[k]? = some x → keep.val[k]? = some true → ∀ i, B k ≤ i → i < B k+4 ∨ x.is_cie = true ∧ i < B k+8 → new.val[i]? = mid.val[i]? := fun k x hx hk i low high => by
    refine rep.other i fun l y m _ hy fde hl hm => ?_
    have a := where_ l m hm
    change m.val = B l at a
    have sx := (size_ k x hx).1; have sy := (size_ l y hy).1
    have nx := next_ k x true hx hk; have ny := next_ l y true hy hl
    simp only [ite_true] at nx ny
    rcases Nat.lt_trichotomy k l with lt | rfl | lt
    · have := mono (show k+1 ≤ l by omega); omega
    · rw [hx] at hy; cases hy; rw [fde] at high; simp at high; omega
    · have := mono (show l+1 ≤ k by omega); omega
  have linked : ∀ (k : Nat) x, v.val[k]? = some x → x.is_cie = false → keep.val[k]? = some true → old.val[k]? = some true ∧ ∃ (m c : Std.Usize) (j : Nat) (y : Span), places.val[k]? = some m ∧
        v.val[j]? = some y ∧ y.is_cie = true ∧ keep.val[j]? = some true ∧ places.val[j]? = some c ∧ y.start.val+word d.val (x.start.val+4) = x.start.val+4 ∧ c.val+word new.val (m.val+4) = m.val+4 ∧ c.val ≤ m.val := fun k x hx fde hk => by
    have lt := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨j,cie,hj⟩ := keeps.cies k x lt hx fde hk
    obtain ⟨y,hy,c,back,before_⟩ := earlier k x j hx fde cie
    obtain ⟨m,hm,ms⟩ := place_of k x hx
    obtain ⟨c',hc,cs⟩ := place_of j.val y hy
    refine ⟨by rw [← keeps.same k x hx fde]; exact hk,m,c',j.val,y,hm,hy,c,hj,hc,back,?_,by rw [ms,cs]; exact mono (Nat.le_of_lt before_)⟩
    rw [Nat.add_comm]; exact rep.back k x m lt hx fde hk hm j cie c' hc
  refine ⟨pad,g.few,moved_tiles len' (fun q mq => ?_) (fun i _ past h => ?_),g.whole,fun i free => rep.other i fun k x m _ => free k x m,fun k x hx fde hk => ?_⟩
  · obtain ⟨k,r,hr',hk,rfl⟩ := moved_mem len' sound q mq
    rw [List.getElem?_map] at hr'
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hr'
    have s := size_ k x hx
    obtain ⟨le,fit,other⟩ := inside k x hx hk
    have first : word new.val (B k) = word d.val x.start.val+if k = last then pad else 0 := by
      rw [← length_ k x hx hk]; exact word_congr fun i a b => away k x hx hk i a (.inl b)
    have tail_ : ((keep.val.drop (k+1)).any id = true) ↔ k ≠ last := by
      constructor
      · rintro some_ rfl
        obtain ⟨b,mb,is⟩ := List.any_eq_true.mp some_
        simp only [id] at is; subst is
        obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp mb
        rw [List.getElem?_drop] at hn
        exact final (k+1+n) (by omega) hn
      · intro ne
        refine List.any_eq_true.mpr ⟨true,List.mem_of_getElem? (i := last-(k+1)) ?_,rfl⟩
        rw [List.getElem?_drop,show k+1+(last-(k+1)) = last by omega]; exact stays
    have extra : (if (keep.val.drop (k+1)).any id then 0 else pad) = if k = last then pad else 0 := by
      by_cases e : k = last
      · rw [ite_eq_right fun h => tail_.mp h e,ite_eq_left e]
      · rw [ite_eq_left (tail_.mpr e),ite_eq_right e]
    have glen := g.length; have mlen := rep.length; have gfew := g.few
    simp only [Nat.zero_add]
    change 4 < word new.val (B k) ∧ word new.val (B k) < 0xfffffff0 ∧ B k+(x.end.val-x.start.val)+_ = B k+4+word new.val (B k) ∧ B k+(x.end.val-x.start.val)+_ ≤ new.val.length ∧ x.is_cie = (word new.val (B k+4) == 0)
    rw [extra,first]
    refine ⟨by omega,by split <;> omega,by split <;> omega,by split <;> omega,?_⟩
    cases c : x.is_cie with
    | true =>
      rw [word_congr (r := mid.val) fun i a b => away k x hx hk i (by omega) (.inr ⟨c,by omega⟩),mark k x hx hk c]; rfl
    | false =>
      obtain ⟨_,m,c',_,_,hm,_,_,_,_,_,back,le_⟩ := linked k x hx c hk
      have a := where_ k m hm
      change m.val = B k at a
      rw [← a]
      have : word new.val (m.val+4) ≠ 0 := by omega
      simp [this]
  · have := past _ (moved_has len' sound last (plain z) (hr last z hz) stays)
    have none_ : (keep.val.drop (last+1)).any id = false := by
      rw [List.any_eq_false]
      intro b mb is
      simp only [id] at is; subst is
      obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp mb
      rw [List.getElem?_drop] at hn
      exact final (last+1+n) (by omega) hn
    rw [none_] at this
    simp only [Bool.false_eq_true,ite_false,Nat.zero_add] at this
    change B last+(z.end.val-z.start.val)+pad ≤ i at this
    have glen := g.length; have mlen := rep.length
    have same : new.val[i]? = mid.val[i]? := rep.other i fun k x m _ hx _ hk hm => .inr (by
      have a := where_ k m hm
      change m.val = B k at a
      have := (inside k x hx hk).2.1; have := (size_ k x hx).1; omega)
    rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem (by omega)] at same
    rw [Option.some.inj same]
    exact ends i (by omega) (by omega)
  · obtain ⟨a,m,c,j,y,h1,h2,h3,h4,h5,h6,h7,-⟩ := linked k x hx fde hk
    exact ⟨a,m,c,j,y,h1,h2,h3,h4,h5,h6,h7⟩

#print axioms pruned
end UnwindPruned
