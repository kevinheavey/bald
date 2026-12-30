import TbdLines

/-! Where the documents of a text stub start and end, for Bald and for the Lean linker. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_macho_tbd_lines
open SliceScan RustText MachoLink.Yaml MachoLink.Bald
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- An offset and some more. -/
theorem plus_ {t : Slice Std.U8} {r : Result Std.Usize} {n k m : Std.Usize} (e : r = ok m) (lt : n.val+k.val ≤ t.val.length)
    (via : r = n + k ∨ r = lift (Std.Usize.wrapping_add n k) := by first | exact .inl rfl | exact .inr rfl) : m.val = n.val+k.val := by
  have room := t.property
  obtain ⟨z,z1,z2,z3⟩ := adds n k (by scalar_tac)
  rcases via with rfl | rfl
  · cases ParseRun.same (z1.symm.trans e); exact z3
  · cases ParseRun.same e; rw [show Std.Usize.wrapping_add n k = z from z2]; exact z3

theorem index_ok {t : Slice Std.U8} {i : Std.Usize} {b} (h : Slice.index_usize t i = ok b) : ∃ r, t.val.drop i.val = b::r := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i x e
    have := ParseRun.same h
    subst this
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp (show t.val[i.val]? = some x from e)
    exact ⟨t.val.drop (i.val+1),by rw [List.drop_eq_getElem_cons lt,← e]⟩

theorem starts_ok {t : Slice Std.U8} {i : Std.Usize} {x : Std.U8} {b} (h : starts t i x = ok b) : b = true ↔ ∃ r, t.val.drop i.val = x::x::x::r := by
  unfold starts at h
  have len : (Slice.len t).val = t.val.length := by simp [Slice.len]
  have short (s : t.val.length < i.val+3) : ¬ ∃ r, t.val.drop i.val = x::x::x::r := by
    rintro ⟨r,e⟩
    have := congrArg List.length e
    simp only [List.length_drop,List.length_cons] at this
    omega
  rcases ParseRun.tested h with ⟨c1,h⟩ | ⟨c1,h⟩
  swap
  · obtain rfl := ParseRun.same h
    have c1 : ¬ i.val < (Slice.len t).val := c1
    simp only [Bool.false_eq_true,false_iff]; exact short (by omega)
  have c1 : i.val < (Slice.len t).val := c1
  peel h with d hd
  have d1 : d.val = (Slice.len t).val-i.val := minus_ (a := Slice.len t) (b := i) hd (by omega)
  rcases ParseRun.tested h with ⟨c2,h⟩ | ⟨c2,h⟩
  swap
  · obtain rfl := ParseRun.same h
    have c2 : ¬ d.val ≥ 3 := c2
    simp only [Bool.false_eq_true,false_iff]; exact short (by omega)
  have c2 : d.val ≥ 3 := c2
  peel h with x1 h1
  obtain ⟨r1,e1⟩ := index_ok h1
  rcases ParseRun.tested h with ⟨c3,h⟩ | ⟨c3,h⟩
  swap
  · obtain rfl := ParseRun.same h
    simp only [Bool.false_eq_true,false_iff]; rintro ⟨r,e⟩; rw [e1] at e; injection e with e _; exact c3 e
  subst c3
  peel h with i4 h4
  have p4 : i4.val = i.val+1 := one (t := t) (n := i) h4 (by omega)
  peel h with x2 h2
  obtain ⟨r2,e2⟩ := index_ok h2
  have r1_ : r1 = x2::r2 := by rw [← drop_past (s := [x1]) e1 p4]; exact e2
  subst r1_
  rcases ParseRun.tested h with ⟨c4,h⟩ | ⟨c4,h⟩
  swap
  · obtain rfl := ParseRun.same h
    simp only [Bool.false_eq_true,false_iff]; rintro ⟨r,e⟩; rw [e1] at e; injection e with _ e; injection e with e _; exact c4 e
  subst c4
  peel h with i6 h6
  have p6 : i6.val = i.val+2 := plus_ (t := t) (n := i) (k := 2#usize) h6 (by show i.val+2 ≤ _; omega)
  peel h with x3 h3
  obtain ⟨r3,e3⟩ := index_ok h3
  have r2_ : r2 = x3::r3 := by rw [← drop_past (s := [x2]) e2 (show i6.val = i4.val+1 by rw [p6,p4])]; exact e3
  subst r2_
  have := ParseRun.same h
  subst this
  rw [e1]
  constructor
  · intro y; exact ⟨r3,by rw [show x3 = x2 by simpa using y]⟩
  · rintro ⟨r,e⟩; injection e with _ e; injection e with _ e; injection e with e _; simp [e]

/-- What the Lean linker calls the version of a document. -/
def tagOf (version : Nat) : String := if version = 1 then "" else if version = 2 then "!tapi-tbd-v2" else if version = 3 then "!tapi-tbd-v3" else "!tapi-tbd"

/-- The tag after three dashes. -/
def tagIn (b : Bytes) : String := spelled (((b.takeWhile (· != 10)).dropWhile space).reverse.dropWhile space).reverse

theorem while_raw (l : List Std.U8) : (raw l).takeWhile (· != 10) = raw (l.takeWhile fun b => !decide (b = 10#u8)) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [raw_cons,List.takeWhile_cons,List.takeWhile_cons,ih]
    by_cases e : b = 10#u8
    · subst e; rfl
    · have : (toU b != 10) = true := by
        rw [bne_iff_ne,show (10 : UInt8) = toU 10#u8 from by decide]; exact fun k => e (toU_inj k)
      rw [this]; simp only [e,decide_false,Bool.not_false,ite_true]; rfl

theorem past_raw (l : List Std.U8) : (raw l).dropWhile (· != 10) = raw (l.dropWhile fun b => !decide (b = 10#u8)) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [raw_cons,List.dropWhile_cons,List.dropWhile_cons,ih]
    by_cases e : b = 10#u8
    · subst e; rfl
    · have : (toU b != 10) = true := by
        rw [bne_iff_ne,show (10 : UInt8) = toU 10#u8 from by decide]; exact fun k => e (toU_inj k)
      rw [this]; simp [e]

theorem all_while {q : Std.U8 → Bool} {a b : List Std.U8} (h : ∀ x ∈ a, q x = true) : (a++b).takeWhile q = a++b.takeWhile q ∧ (a++b).dropWhile q = b.dropWhile q := by
  induction a with
  | nil => exact ⟨rfl,rfl⟩
  | cons x a ih =>
    obtain ⟨i,j⟩ := ih fun y m => h y (List.mem_cons_of_mem _ m)
    rw [List.cons_append,List.takeWhile_cons,List.dropWhile_cons,h x List.mem_cons_self,i,j]
    exact ⟨rfl,rfl⟩

theorem raw_reverse (l : List Std.U8) : (raw l).reverse = raw l.reverse := by unfold raw; rw [List.map_reverse]

theorem trimmed {r w z : List Std.U8} (clean : Clean r) (e : r.dropWhile sp = w++10#u8::z) (nl : 10#u8 ∉ w) (last : ∀ x ∈ w.getLast?, x ≠ 32#u8) :
    tagIn (raw r) = spelled (raw w) ∧ ((raw r).dropWhile (· != 10)).drop 1 = raw z := by
  have r_ : r = (r.takeWhile sp++w)++10#u8::z := by rw [List.append_assoc,← e,List.takeWhile_append_dropWhile]
  have no : ∀ x ∈ r.takeWhile sp++w, (!decide (x = 10#u8)) = true := by
    intro x m
    simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    rintro rfl
    rcases List.mem_append.mp m with m | m
    · exact absurd (List.mem_takeWhile_imp m) (by decide)
    · exact nl m
  have t1 : r.takeWhile (fun b => !decide (b = 10#u8)) = r.takeWhile sp++w := by
    conv => lhs; rw [r_]
    rw [(all_while no).1]; simp
  have t2 : r.dropWhile (fun b => !decide (b = 10#u8)) = 10#u8::z := by
    conv => lhs; rw [r_]
    rw [(all_while no).2]; simp
  have cw : Clean w := fun b m => clean b (by rw [r_]; simp [m])
  have w1 : w.dropWhile sp = w := by
    cases w with
    | nil => rfl
    | cons b w => rw [List.dropWhile_cons,show sp b = false from decide_eq_false (after_spaces e)]; rfl
  have w2 : w.reverse.dropWhile sp = w.reverse := by
    cases x : w.reverse with
    | nil => rfl
    | cons b v =>
      have : b ≠ 32#u8 := last b (by rw [List.getLast?_eq_head?_reverse,x]; rfl)
      rw [List.dropWhile_cons,show sp b = false from decide_eq_false this]; rfl
  refine ⟨?_,by rw [past_raw,t2]; rfl⟩
  unfold tagIn
  have cr : Clean (r.takeWhile sp++w) := fun b m => clean b (by rw [r_]; exact List.mem_append.mpr (.inl m))
  rw [while_raw,t1,skip_spaces cr,(all_while fun x m => List.mem_takeWhile_imp m).2,w1,raw_reverse,skip_spaces (fun b m => cw b (List.mem_reverse.mp m)),w2,raw_reverse,List.reverse_reverse]

theorem line_end_at {t : Slice Std.U8} {i n : Std.Usize} (le : i.val ≤ t.val.length) (h : scan.line_end t i = ok (some n)) :
    i.val < n.val ∧ n.val ≤ t.val.length ∧ (t.val.drop i.val).dropWhile sp = 10#u8::t.val.drop n.val := by
  unfold scan.line_end at h
  obtain ⟨m,run,m1,m2,_,m3⟩ := spaces_run t i le
  simp only [run,bind_ok,bind_tc_ok] at h
  peel h with o got
  pick h with b e
  subst e
  obtain ⟨r,at_⟩ := get_ok got
  have lt := room_ (s := [b]) at_ (by simp)
  simp only [List.length_singleton] at lt
  rcases ParseRun.tested h with ⟨yes,h⟩ | ⟨_,h⟩
  swap; · simp at h
  peel h with k e1
  have e2 := one e1 lt
  obtain rfl := Option.some.inj (ParseRun.same h)
  refine ⟨by omega,by omega,?_⟩
  rw [← m3,at_,yes,drop_past (s := [b]) at_ e2]

/-- The first line of a document. -/
theorem header_ok {t : Str} (clean : Clean t.val) {i n : Std.Usize} {ver : Std.U32} (le : i.val+3 ≤ t.val.length) (h : header t i = ok (some (ver,n))) :
    (ver.val = 1 ∨ ver.val = 2 ∨ ver.val = 3 ∨ ver.val = 4) ∧ i.val+3 < n.val ∧ n.val ≤ t.val.length ∧
      tagIn (raw (t.val.drop (i.val+3))) = tagOf ver.val ∧ ((raw (t.val.drop (i.val+3))).dropWhile (· != 10)).drop 1 = raw (t.val.drop n.val) := by
  unfold header at h
  peel h with tt et
  obtain rfl : t = tt := ParseRun.same et
  peel h with j hj
  have j_ : j.val = i.val+3 := plus_ (t := t) (n := i) (k := 3#usize) hj le
  rw [← j_] at le ⊢
  peel h with o got
  cases o with
  | some k =>
    simp only at h
    have h := ParseRun.same h
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨n1,n2,n3⟩ := line_end_at le got
    obtain ⟨t1,t2⟩ := trimmed (w := []) (clean.drop _) n3 (by simp) (by simp)
    exact ⟨.inl rfl,n1,n2,t1.trans (by decide +kernel),t2⟩
  | none =>
  simp only at h
  obtain ⟨m,run,m1,m2,_,m3⟩ := spaces_run t j le
  simp only [run,bind_ok,bind_tc_ok] at h
  peel h with s hs
  obtain ⟨_,s_⟩ := from_ok hs
  peel h with o1 got1
  peel h with cf cfe
  rcases ParseRun.tried.mp cfe with ⟨k,rfl,rfl⟩ | ⟨_,rfl⟩
  swap
  · simp [core.option.FromResidual.from_residual] at h
  simp only at h
  obtain ⟨w,r,e,len,no⟩ := memchr_ok got1
  rw [s_] at e
  have room := room_ (s := w++[10#u8]) (r := r) (by rw [e]; simp) (by simp)
  simp only [List.length_append,List.length_singleton] at room
  peel h with stop hstop
  have stop_ : stop.val = m.val+k.val := plus_ (t := t) (n := m) (k := k) hstop (by omega)
  peel h with s1 h1
  have word_ : S s1 = spelled (raw w) := by
    unfold S; rw [(cut_ok h1).2.1,part_is (s := w) e (by omega)]
  -- The rest once the word is known.
  have finish {lit : String} {v : Std.U32} {i1 : Std.Usize} (y : S s1 = lit) (last : ∀ x ∈ w.getLast?, x ≠ 32#u8) (hi : i1.val = stop.val+1) :
      j.val < i1.val ∧ i1.val ≤ t.val.length ∧ tagIn (raw (t.val.drop j.val)) = lit ∧ ((raw (t.val.drop j.val)).dropWhile (· != 10)).drop 1 = raw (t.val.drop i1.val) := by
    obtain ⟨t1,t2⟩ := trimmed (w := w) (z := r) (clean.drop _) (m3.symm.trans e) no last
    refine ⟨by omega,by omega,t1.trans (word_.symm.trans y),t2.trans ?_⟩
    rw [← drop_past (s := w++[10#u8]) (r := r) (i := m.val) (j := i1.val) (by rw [e]; simp) (by simp; omega)]
  have last_ {lit : String} (y : S s1 = lit) (c : lit.toList.getLast? ≠ some ' ') : ∀ x ∈ w.getLast?, x ≠ 32#u8 := by
    intro x m
    rintro rfl
    apply c
    rw [← y,word_]
    have : (spelled (raw w)).toList = w.map fun b => Char.ofNat b.val := by
      simp only [spelled,CoreLink.spell,CoreLink.ofLetters,String.toList_ofList,raw,List.map_map]; rfl
    rw [this,List.getLast?_map,m]; rfl
  have room' : stop.val+1 ≤ t.val.length := by omega
  have try_ {lit : String} {hl} (ascii : spelled (raw (bytes lit)) = lit) (c : lit.toList.getLast? ≠ some ' ') {b1} (hb : core.str.traits.PartialEqStr.eq s1 (toStr lit hl) = ok b1) (y : b1 = true) {i1 : Std.Usize} (hi : i1.val = stop.val+1) :
      j.val < i1.val ∧ i1.val ≤ t.val.length ∧ tagIn (raw (t.val.drop j.val)) = lit ∧ ((raw (t.val.drop j.val)).dropWhile (· != 10)).drop 1 = raw (t.val.drop i1.val) := by
    rw [is_lit _ _ _ ascii] at hb
    have : S s1 = lit := by have := (ParseRun.same hb).trans y; simpa using this
    exact finish (v := 0#u32) this (last_ this c) hi
  peel h with b1 hb
  rcases ParseRun.tested h with ⟨y,h⟩ | ⟨_,h⟩
  · peel h with i1 hi
    have h := ParseRun.same h
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨.inr (.inr (.inr rfl)),try_ (by decide +kernel) (by decide) hb y (one hi room')⟩
  peel h with b1 hb
  rcases ParseRun.tested h with ⟨y,h⟩ | ⟨_,h⟩
  · peel h with i1 hi
    have h := ParseRun.same h
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨.inr (.inl rfl),try_ (by decide +kernel) (by decide) hb y (one hi room')⟩
  peel h with b1 hb
  rcases ParseRun.tested h with ⟨y,h⟩ | ⟨_,h⟩
  · peel h with i1 hi
    have h := ParseRun.same h
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨.inr (.inr (.inl rfl)),try_ (by decide +kernel) (by decide) hb y (one hi room')⟩
  · simp at h

end bald_macho_tbd_lines
