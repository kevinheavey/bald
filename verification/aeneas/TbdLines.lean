import TbdRows

/-! The lines of a text stub: the Lean linker reads the same ones as Bald. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_macho_tbd_lines
open SliceScan RustText MachoLink.Yaml MachoLink.Bald
open bald_macho_tbd_syntax.schema (SymbolKey Section)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]

theorem indentation_is : ∀ (l : List Std.U8) (n : Nat), indentation n (raw l) = (n+(l.takeWhile sp).length,raw (l.dropWhile sp))
  | [], n => rfl
  | b::l, n => by
    rw [raw_cons,List.takeWhile_cons,List.dropWhile_cons]
    by_cases e : b = 32#u8
    · subst e
      rw [u32,indentation]
      simp only [show sp 32#u8 = true from by decide,ite_true,List.length_cons]
      rw [indentation_is l (n+1)]
      congr 1; omega
    · rw [show sp b = false from decide_eq_false e]
      simp only [Bool.false_eq_true,ite_false,List.length_nil,Nat.add_zero]
      rw [indentation]
      · rfl
      · intro r k; rw [← u32] at k; injection k with k _; exact e (toU_inj k)

/-- The first byte after spaces. -/
theorem after_spaces {l : List Std.U8} {b r} (h : l.dropWhile sp = b::r) : b ≠ 32#u8 := by
  have := List.head?_dropWhile_not sp l
  rw [h] at this
  simp only [List.head?_cons] at this
  rintro rfl; exact absurd this (by decide)

/-- A value means that the line doesn't end there. -/
theorem Whole.goes {t : Slice Std.U8} (clean : Clean t.val) {j n : Std.Usize} {v : Node} (w : Whole t j v n) : ends (raw (t.val.drop j.val)) = none := by
  obtain ⟨_,_,w⟩ := w
  have w := w (t.val.length+1) (by omega)
  rw [ends_is (clean.drop _)]
  cases e : (t.val.drop j.val).dropWhile sp with
  | nil => rw [e] at w; cases w
  | cons b r =>
    by_cases k : b = 10#u8
    · subst k
      rw [e,raw_cons,readWhole,readValue] at w
      simp only [show (toU 10#u8 == 39 || toU 10#u8 == 34) = false from by decide,show (toU 10#u8 == 91) = false from by decide,
        show "{}&*!|>%`,]#@\n".toList.contains (Char.ofNat (toU 10#u8).toNat) = true from by decide,Bool.false_eq_true,ite_false,ite_true] at w
      cases w
    · simp [k]

/-- What a line says after its spaces and dashes. -/
theorem content_value {t : Slice Std.U8} (clean : Clean t.val) {i c j n : Std.Usize} (le : i.val ≤ t.val.length) (hk : scan.key t i = ok (some c)) (hj : j.val = c.val+1) {v : Node}
    (w : Whole t j v n) {size : Nat} (big : size > t.val.length) (m : Nat) :
    readContent size m (raw (t.val.drop i.val)) = .ok (.row m (spelled (raw (part t.val i.val c.val))) (some v),raw (t.val.drop n.val)) := by
  obtain ⟨_,_,_,k⟩ := key_ok le hk
  unfold readContent
  rw [(k j hj).2]
  simp only [bind_ok_]
  rw [w.goes clean,skip_spaces (clean.drop _),w.2.2 size big]
  rfl

theorem content_none {t : Slice Std.U8} (clean : Clean t.val) {i c j n : Std.Usize} (le : i.val ≤ t.val.length) (hk : scan.key t i = ok (some c)) (hj : j.val = c.val+1)
    (w : scan.line_end t j = ok (some n)) {size : Nat} (m : Nat) :
    j.val < n.val ∧ n.val ≤ t.val.length ∧
      readContent size m (raw (t.val.drop i.val)) = .ok (.row m (spelled (raw (part t.val i.val c.val))) none,raw (t.val.drop n.val)) := by
  obtain ⟨_,_,_,k⟩ := key_ok le hk
  obtain ⟨l1,l2,l3⟩ := line_end_ok clean (k j hj).1 w
  refine ⟨l1,l2,?_⟩
  unfold readContent
  rw [(k j hj).2]
  simp only [bind_ok_]
  rw [l3]
  rfl

/-- From `i`, Bald and the Lean linker read these lines, and the next one starts at `n`. -/
def Took (t : Slice Std.U8) (i : Std.Usize) (ls : List Line) (n : Std.Usize) : Prop :=
  i.val < n.val ∧ n.val ≤ t.val.length ∧ ∀ size > t.val.length, ∀ fuel acc, readLines size (fuel+1) acc (raw (t.val.drop i.val)) = readLines size fuel (ls.reverse++acc) (raw (t.val.drop n.val))

/-- A line with something on it. -/
theorem took_line {t : Slice Std.U8} (clean : Clean t.val) {i m n : Std.Usize} {ls : List Line} (le : i.val ≤ m.val) (fits : m.val ≤ t.val.length) (lt : m.val < n.val) (fits' : n.val ≤ t.val.length)
    (spaces_ : (t.val.drop i.val).takeWhile sp = part t.val i.val m.val) (rest_ : t.val.drop m.val = (t.val.drop i.val).dropWhile sp) {b r} (first : t.val.drop m.val = b::r) (nl : b ≠ 10#u8)
    (apart : separates (raw (t.val.drop i.val)) = false)
    (line : ∀ size > t.val.length, ∀ acc, readLine size 16 (m.val-i.val) acc (raw (t.val.drop m.val)) = .ok (ls.reverse++acc,raw (t.val.drop n.val))) : Took t i ls n := by
  refine ⟨by omega,fits',fun size big fuel acc => ?_⟩
  have width : ((t.val.drop i.val).takeWhile sp).length = m.val-i.val := by rw [spaces_]; simp [part]; omega
  cases e : raw (t.val.drop i.val) with
  | nil =>
    have : t.val.drop i.val = [] := by simpa [raw] using e
    rw [rest_,this] at first; cases first
  | cons c cs =>
  rw [readLines]
  · rw [← e,indentation_is,width,← rest_]
    simp only
    have e1 : ends (32::raw (t.val.drop m.val)) = none := by
      rw [← u32,← raw_cons,ends_is (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ⟨by decide,by decide,by decide⟩; exact clean.drop _ x hx),List.dropWhile_cons]
      simp only [show sp 32#u8 = true from by decide,ite_true]
      have : (t.val.drop m.val).dropWhile sp = b::r := by
        rw [first,List.dropWhile_cons,show sp b = false from decide_eq_false (after_spaces (rest_.symm.trans first))]; rfl
      rw [this]; simp [nl]
    rw [e1]
    simp only
    rw [apart]
    have e2 : ((raw (t.val.drop m.val)).head? != some 9) = true := by
      rw [first,raw_cons]
      have : b ≠ 9#u8 := (clean b (List.mem_of_mem_drop (by rw [first]; simp))).1
      rw [bne_iff_ne]
      simp only [List.head?_cons]
      rw [← u9]
      exact fun k => this (toU_inj (Option.some.inj k))
    rw [show 0+(m.val-i.val) = m.val-i.val by omega,line size big acc]
    simp only [Bool.false_eq_true,ite_false,e2]
    rfl
  · intro h; cases h

theorem took_blank {t : Slice Std.U8} (clean : Clean t.val) {i m n : Std.Usize} (le : i.val ≤ m.val) (rest_ : t.val.drop m.val = (t.val.drop i.val).dropWhile sp) {r}
    (first : t.val.drop m.val = 10#u8::r) (hn : n.val = m.val+1) : Took t i [] n := by
  have lt := room_ (s := [10#u8]) first (by simp)
  simp only [List.length_singleton] at lt
  refine ⟨by omega,by omega,fun size big fuel acc => ?_⟩
  cases e : raw (t.val.drop i.val) with
  | nil =>
    have : t.val.drop i.val = [] := by simpa [raw] using e
    rw [rest_,this] at first; cases first
  | cons c cs =>
  rw [readLines]
  · rw [← e,indentation_is,← rest_]
    simp only
    have e1 : ends (32::raw (t.val.drop m.val)) = some (raw (t.val.drop n.val)) := by
      rw [← u32,← raw_cons,ends_is (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ⟨by decide,by decide,by decide⟩; exact clean.drop _ x hx),List.dropWhile_cons]
      simp only [show sp 32#u8 = true from by decide,ite_true]
      have : (t.val.drop m.val).dropWhile sp = 10#u8::r := by
        rw [first,List.dropWhile_cons,show sp 10#u8 = false from by decide]; rfl
      rw [this]
      simp only [ite_true]
      rw [drop_past (s := [10#u8]) first hn]
    rw [e1]
    rfl
  · intro h; cases h

theorem line_plain {size f m : Nat} {acc : List Line} {b : Std.U8} {r : List Std.U8} (h : b ≠ 45#u8) {x : Line} {rest : Bytes} (c : readContent size m (raw (b::r)) = .ok (x,rest)) :
    readLine size (f+1) m acc (raw (b::r)) = .ok (x::acc,rest) := by
  rw [readLine]
  · simp only [c,bind_ok_]
    rfl
  · intro cs k
    rw [raw_cons,← u45] at k
    injection k with k _; exact absurd (toU_inj k) h

theorem key_start {t : Slice Std.U8} {i c : Std.Usize} (le : i.val ≤ t.val.length) (hk : scan.key t i = ok (some c)) : ∃ b r, t.val.drop i.val = b::r ∧ keyed b = true := by
  obtain ⟨k1,k2,k3,_⟩ := key_ok le hk
  have lt : i.val < t.val.length := by omega
  refine ⟨t.val[i.val],_,List.drop_eq_getElem_cons lt,k3 _ ?_⟩
  rw [part_cons k1 (by omega)]; simp

theorem key_colon {t : Slice Std.U8} {i c : Std.Usize} (h : scan.key t i = ok (some c)) : ∃ r, t.val.drop c.val = 58#u8::r := by
  unfold scan.key at h
  peel h with m hm
  rcases ParseRun.tested h with ⟨_,h⟩ | ⟨_,h⟩
  swap; · simp at h
  peel h with o got
  pick h with x e
  subst e
  obtain ⟨r,at_⟩ := get_ok got
  rcases ParseRun.tested h with ⟨isc,h⟩ | ⟨_,h⟩
  swap; · simp at h
  peel h with j e1
  peel h with o2 got2
  pick h with y e3
  peel h with b hb
  rcases ParseRun.tested h with ⟨_,h⟩ | ⟨_,h⟩
  · rw [← Option.some.inj (ParseRun.same h),← isc]; exact ⟨r,at_⟩
  · simp at h

/-- After a dash, what follows may look like another dash, but no key does. -/
theorem key_line {t : Slice Std.U8} (clean : Clean t.val) {i c j n : Std.Usize} (le : i.val ≤ t.val.length) (hk : scan.key t i = ok (some c)) (hj : j.val = c.val+1) {v : Node}
    (w : Whole t j v n) {size : Nat} (big : size > t.val.length) (m f : Nat) (acc : List Line) :
    readLine size (f+1) m acc (raw (t.val.drop i.val)) = .ok (.row m (spelled (raw (part t.val i.val c.val))) (some v)::acc,raw (t.val.drop n.val)) := by
  have content := content_value clean le hk hj w big m
  obtain ⟨b,r,e,k⟩ := key_start le hk
  by_cases d : b = 45#u8
  · -- The key itself starts with a dash.
    subst d
    obtain ⟨k1,k2,k3,_⟩ := key_ok le hk
    have second : ∃ x r', r = x::r' ∧ x ≠ 32#u8 ∧ x ≠ 10#u8 := by
      have lt : i.val+1 < t.val.length := by omega
      have r1 : t.val.drop (i.val+1) = r := drop_past (s := [45#u8]) e (by simp)
      refine ⟨t.val[i.val+1],_,by rw [← r1,List.drop_eq_getElem_cons lt],?_⟩
      by_cases last : i.val+1 = c.val
      · obtain ⟨r2,colon⟩ := key_colon hk
        rw [← last,List.drop_eq_getElem_cons lt] at colon
        injection colon with colon _
        rw [colon]; decide
      · have := k3 t.val[i.val+1] (by rw [part_cons k1 (by omega),part_cons (by omega : i.val+1 < c.val) (by omega)]; simp)
        exact ⟨fun e => by rw [e] at this; exact absurd this (by decide),fun e => by rw [e] at this; exact absurd this (by decide)⟩
    obtain ⟨x,r',rfl,n1,n2⟩ := second
    have a1 : (toU x == 32) = false := by rw [← u32,same_byte,beq_eq_false_iff_ne]; exact n1
    have a2 : (toU x == 10) = false := by rw [← u10,same_byte,beq_eq_false_iff_ne]; exact n2
    rw [e,raw_cons,raw_cons,u45] at content ⊢
    rw [readLine]
    simp only [List.head?_cons,Option.all_some,a1,a2,Bool.or_self,Bool.false_eq_true,ite_false,content,bind_ok_]
    rfl
  · rw [e] at content ⊢
    exact line_plain d content

theorem apart_ {b : Std.U8} {r : List Std.U8} (h : b ≠ 45#u8 ∧ b ≠ 46#u8 ∨ r.head? ≠ some b) : separates (raw (b::r)) = false := by
  cases r with
  | nil => rfl
  | cons c r => cases r with
    | nil => rfl
    | cons d r =>
      rw [raw_cons,raw_cons,raw_cons,separates]
      rcases h with ⟨h1,h2⟩ | h
      · have a1 : (toU b == 45) = false := by rw [← u45,same_byte,beq_eq_false_iff_ne]; exact h1
        have a2 : (toU b == 46) = false := by rw [show (46 : UInt8) = toU 46#u8 from rfl,same_byte,beq_eq_false_iff_ne]; exact h2
        simp [a1,a2]
      · have : (toU b == toU c) = false := by
          rw [same_byte,beq_eq_false_iff_ne]; rintro rfl; exact h rfl
        simp [this]

/-- A line with a key doesn't separate documents. -/
theorem apart_line {t : Slice Std.U8} {i m : Std.Usize} (m1 : i.val ≤ m.val) (m2 : m.val ≤ t.val.length) (m3 : part t.val i.val m.val = (t.val.drop i.val).takeWhile sp)
    (m4 : t.val.drop m.val = (t.val.drop i.val).dropWhile sp) {c : Std.U8} {r : List Std.U8} (at_ : t.val.drop m.val = c::r) (h : c ≠ 45#u8 ∧ c ≠ 46#u8 ∨ r.head? ≠ some c) :
    separates (raw (t.val.drop i.val)) = false := by
  rcases Nat.lt_or_eq_of_le m1 with lt | same_
  · have : t.val.drop i.val = part t.val i.val m.val ++ t.val.drop m.val := by rw [m3,m4,List.takeWhile_append_dropWhile]
    rw [this,part_cons lt (by omega)]
    have : sp t.val[i.val] = true := by
      have : t.val[i.val] ∈ (t.val.drop i.val).takeWhile sp := by rw [← m3,part_cons lt (by omega)]; simp
      exact List.mem_takeWhile_imp this
    rw [of_decide_eq_true this]
    exact apart_ (.inl ⟨by decide,by decide⟩)
  · rw [same_,at_]; exact apart_ h

theorem next_ {t : Slice Std.U8} {c : Std.Usize} (h : c.val < t.val.length) : ∃ j : Std.Usize, j.val = c.val+1 := by
  have := t.property
  obtain ⟨j,_,_,hj⟩ := adds c 1#usize (by scalar_tac)
  exact ⟨j,hj⟩

/-- An offset minus an earlier one. -/
theorem minus_ {r : Result Std.Usize} {a b c : Std.Usize} (e : r = ok c) (le : b.val ≤ a.val)
    (via : r = a - b ∨ r = lift (Std.Usize.wrapping_sub a b) := by first | exact .inl rfl | exact .inr rfl) : c.val = a.val-b.val := by
  obtain ⟨z,z1,z2,z3⟩ := subs a b le
  rcases via with rfl | rfl
  · cases ParseRun.same (z1.symm.trans e); exact z3
  · cases ParseRun.same e; rw [show Std.Usize.wrapping_sub a b = z from z2]; exact z3

/-- The first line of an entry, for the Lean linker. -/
theorem item_line {t : Slice Std.U8} (clean : Clean t.val) {m m2 m3 c j n : Std.Usize} {r r2 : List Std.U8} (dash_ : t.val.drop m.val = 45#u8::r) (h2 : m2.val = m.val+1)
    (gap_ : t.val.drop m2.val = 32#u8::r2) (h3 : scan.spaces t m2 = ok m3) (hk : scan.key t m3 = ok (some c)) (hj : j.val = c.val+1) {v : Node} (w : Whole t j v n)
    {size : Nat} (big : size > t.val.length) (k f : Nat) (acc : List Line) :
    m2.val < m3.val ∧ readLine size (f+2) k acc (raw (t.val.drop m.val)) =
      .ok (.row (k+(m3.val-m.val)) (spelled (raw (part t.val m3.val c.val))) (some v)::.dash k::acc,raw (t.val.drop n.val)) := by
  have lt := room_ (s := [32#u8]) gap_ (by simp)
  simp only [List.length_singleton] at lt
  obtain ⟨m3',run,a1,a2,a3,a4⟩ := spaces_run t m2 (by omega)
  obtain rfl : m3' = m3 := ParseRun.same (run.symm.trans h3)
  have more_ : m2.val < m3'.val := by
    rcases Nat.lt_or_eq_of_le a1 with h | h
    · exact h
    · rw [← h,part_self,gap_] at a3; simp [show sp 32#u8 = true from by decide] at a3
  refine ⟨more_,?_⟩
  obtain ⟨b,r3,first,kb⟩ := key_start a2 hk
  have r_ : r = t.val.drop m2.val := (drop_past (s := [45#u8]) dash_ (by simpa using h2)).symm
  have ends_ : ends (raw r) = none := by
    rw [r_,ends_is (clean.drop _),← a4,first]
    have : b ≠ 10#u8 := by rintro rfl; exact absurd kb (by decide)
    simp [this]
  have width : ((t.val.drop m2.val).takeWhile sp).length = m3'.val-m2.val := by rw [← a3]; simp [part]; omega
  rw [dash_,raw_cons,u45,readLine]
  have hd : ((raw r).head?.all fun d => d == 32 || d == 10) = true := by rw [r_,gap_]; rfl
  simp only [hd,ite_true,ends_]
  rw [r_,indentation_is,width,← a4]
  simp only
  rw [key_line clean a2 hk hj w big,show k+1+(m3'.val-m2.val) = k+(m3'.val-m.val) by omega]

set_option maxHeartbeats 2000000 in
/-- One line of a stub. -/
theorem line_ok {K : Type} {keeper : Keep K} {keep : K} {asked rt} (asks : Asks keeper keep asked rt) (quiet : Quiet rt asked) (versions : Versions σ) {want : targets.Want} {b : Before} {d d' : Document}
    {stub stub' : Stub} {s : Stub.State} (h : Stands want b d stub s) {t : Str} (clean : Clean t.val) {i n : Std.Usize} (le : i.val ≤ t.val.length)
    (run : Document.line (σ := σ) keeper d stub want keep t i = ok (some n,d',stub')) :
    ∃ (es : List Stub.Event) (s' : Stub.State), Took t i (es.flatMap Stub.Event.lines) n ∧ s.run (aim want asked) es = some s' ∧ Stands want b d' stub' s' ∧ ∀ e ∈ es, e.fine := by
  unfold Document.line at run
  peel run with tt et
  obtain rfl : t = tt := ParseRun.same et
  obtain ⟨m,mrun,m1,m2,m3,m4⟩ := spaces_run t i le
  simp only [mrun,bind_ok,bind_tc_ok] at run
  peel run with o got
  peel run with cf cfe
  rcases ParseRun.tried.mp cfe with ⟨c,rfl,rfl⟩ | ⟨_,rfl⟩
  swap
  · simp [core.option.FromResidual.from_residual] at run
  simp only at run
  obtain ⟨r,at_⟩ := get_ok got
  have lt := room_ (s := [c]) at_ (by simp)
  simp only [List.length_singleton] at lt
  rcases ParseRun.tested run with ⟨nl,run⟩ | ⟨nl,run⟩
  · peel run with j hj
    have e := ParseRun.same run
    simp only [Prod.mk.injEq,Option.some.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    subst nl
    exact ⟨[],s,took_blank clean m1 m4 at_ (one (t := t) hj (by omega)),rfl,h,by simp⟩
  have nl : c ≠ 10#u8 := nl
  -- A key with `m - i` spaces before it, and no dash.
  have plain_ {key_ j : Std.Usize} {v : Node} (nd : c ≠ 45#u8) (hk : scan.key t m = ok (some key_)) (hj : j.val = key_.val+1) (w : Whole t j v n) :
      Took t i [.row (m.val-i.val) (spelled (raw (part t.val m.val key_.val))) (some v)] n := by
    obtain ⟨k1,k2,_⟩ := key_ok m2 hk
    refine took_line clean m1 m2 (by have := w.1; omega) w.2.1 m3.symm m4 at_ nl ?_ (fun size big acc => key_line clean m2 hk hj w big _ 15 acc)
    obtain ⟨b',r',e,kb⟩ := key_start m2 hk
    rw [at_] at e
    injection e with e _
    subst e
    exact apart_line m1 m2 m3 m4 at_ (.inl ⟨nd,by rintro rfl; exact absurd kb (by decide)⟩)
  have field_ {sec : Section} (hs : d.section = some sec) (nd : c ≠ 45#u8) {q : Result Std.Usize} (hq : ∀ x, q = ok x → x.val = m.val-i.val) (r : (if d.open then do
        let i1 ← q
        if i1 != d.column then ok (none,d,stub) else Document.field keeper d stub want keep sec t m
      else ok (none,d,stub)) = ok (some n,d',stub')) : ∃ (es : List Stub.Event) (s' : Stub.State), Took t i (es.flatMap Stub.Event.lines) n ∧ s.run (aim want asked) es = some s' ∧
        Stands want b d' stub' s' ∧ ∀ e ∈ es, e.fine := by
    rcases ParseRun.tested r with ⟨op,r⟩ | ⟨_,r⟩
    swap; · simp at r
    peel r with x hx
    have hx := hq x hx
    rcases ParseRun.tested r with ⟨_,r⟩ | ⟨col,r⟩
    · simp at r
    have col : x = d.column := UScalar.eq_of_val_eq (by simpa using col)
    obtain ⟨c',k,v,s',hk,name_,whole,step,st⟩ := field_ok asks quiet h clean m2 r
    obtain ⟨_,_,_,kj⟩ := key_ok m2 hk
    have cl : c'.val < t.val.length := (key_ok m2 hk).2.1
    obtain ⟨j,hj⟩ := next_ cl
    have so : s.opened = true := by rw [← h.opened]; exact op
    have width : m.val-i.val = s.column := by rw [← h.column so,← col,hx]
    refine ⟨[.field (m.val-i.val) (S k) v],s',?_,?_,st,by simp [Stub.Event.fine]⟩
    · rw [name_]; exact plain_ nd hk hj (whole j hj)
    · have hsec : s.section_ = some (sectionName sec) := by rw [← h.section_,hs]; rfl
      simp only [Stub.State.run,List.foldlM_cons,List.foldlM_nil,Stub.State.step,hsec,so,width]
      simp [step]
  have item_ {sec : Section} (hs : d.section = some sec) (cd : c = 45#u8) {dash_ p2 p3 col : Std.Usize} {x : Std.U8} {live : Bool} (hd : dash_.val = m.val-i.val) (hm : p2.val = m.val+1)
      (gx : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) t p2 = ok (some x)) (hx : x = 32#u8) (hopen : d.open = true → dash_ = d.dash)
      (hl : Document.library_applies d = ok (some live)) (h3 : scan.spaces t p2 = ok p3) (hc : col.val = p3.val-i.val)
      (r : Document.field keeper { d with «open» := true, dash := dash_, column := col, first := true, live, clients := true } stub want keep sec t p3 = ok (some n,d',stub')) :
      ∃ (es : List Stub.Event) (s' : Stub.State), Took t i (es.flatMap Stub.Event.lines) n ∧ s.run (aim want asked) es = some s' ∧ Stands want b d' stub' s' ∧ ∀ e ∈ es, e.fine := by
    subst hx cd
    obtain ⟨r2,gap_⟩ := get_ok gx
    have lt2 := room_ (s := [32#u8]) gap_ (by simp)
    simp only [List.length_singleton] at lt2
    obtain ⟨p3',run3,_,b2,_⟩ := spaces_run t p2 (by omega)
    obtain rfl : p3' = p3 := ParseRun.same (run3.symm.trans h3)
    have h1 : Stands want b { d with «open» := true, dash := dash_, column := col, first := true, live, clients := true } stub
        { s with live := live, counts := true, first := true, dash := dash_.val, opened := true, column := col.val } :=
      { h with opened := rfl, dash := fun _ => rfl, column := fun _ => rfl, first := rfl, live := rfl, counts := rfl }
    obtain ⟨c',k,v,s',hk,name_,whole,step,st⟩ := field_ok asks quiet h1 clean b2 r
    have cl : c'.val < t.val.length := (key_ok b2 hk).2.1
    obtain ⟨j,hj⟩ := next_ cl
    have line size (big : size > t.val.length) acc := item_line clean at_ hm gap_ h3 hk hj (whole j hj) big (m.val-i.val) 14 acc
    have more_ := (line _ (Nat.lt_succ_self _) []).1
    have w := whole j hj
    have before_ := (key_ok b2 hk).1
    have right : m.val-i.val+(p3'.val-m.val) = col.val := by omega
    refine ⟨[.item (m.val-i.val) col.val (S k) v],s',?_,?_,st,by simp [Stub.Event.fine]; omega⟩
    · refine took_line clean m1 m2 (by have := w.1; omega) w.2.1 m3.symm m4 at_ nl ?_ (fun size big acc => ?_)
      · exact apart_line m1 m2 m3 m4 at_ (.inr (by rw [← drop_past (s := [45#u8]) at_ (by simpa using hm),gap_]; exact fun e => absurd (Option.some.inj e) (by decide)))
      · rw [(line size big acc).2,right,name_]; rfl
    · have hsec : s.section_ = some (sectionName sec) := by rw [← h.section_,hs]; rfl
      have same_ : (s.opened && (m.val-i.val) != s.dash) = false := by
        cases o : s.opened with
        | false => rfl
        | true =>
          have := h.dash o
          rw [← hopen (by rw [h.opened,o]),hd] at this
          simp [this]
      have hl := here_ok (asked := asked) h hl
      rw [hd,hsec] at step
      have stepped : Stub.State.step (aim want asked) s (.item (m.val-i.val) col.val (S k) v) = some s' := by
        unfold Stub.State.step
        simp only [hsec,Option.bind_eq_bind,Option.bind_some,same_,Bool.false_eq_true,ite_false,hl]
        exact step
      simp only [Stub.State.run,List.foldlM_cons,List.foldlM_nil,stepped]
      rfl
  -- Bald looks at the parts of an entry's first line one after the other.
  have entry_ {sec : Section} (hs : d.section = some sec) (cd : c = 45#u8) {q1 q2 : Result Std.Usize} {q3 : Std.Usize → Result Std.Usize} (h1 : ∀ x, q1 = ok x → x.val = m.val-i.val)
      (h2 : ∀ x, q2 = ok x → x.val = m.val+1) (h3 : ∀ y x, q3 y = ok x → i.val ≤ y.val → x.val = y.val-i.val) (r : (do
        let dash ← q1
        let start1 ← q2
        let o1 ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) t start1
        let cf2 ← core.option.Try.branch o1
        match cf2 with
        | .Continue val2 =>
          if val2 != 32#u8 then ok (none,d,stub)
          else if d.open then
            if dash != d.dash then ok (none,d,stub) else do
              let o2 ← Document.library_applies d
              let cf3 ← core.option.Try.branch o2
              match cf3 with
              | .Continue val3 => do
                let start2 ← scan.spaces t start1
                let i1 ← q3 start2
                Document.field keeper { d with dash, column := i1, first := true, live := val3, clients := true } stub want keep sec t start2
              | .Break residual => do
                let o3 ← core.option.FromResidual.from_residual Std.Usize residual
                ok (o3,d,stub)
          else do
            let o2 ← Document.library_applies d
            let cf3 ← core.option.Try.branch o2
            match cf3 with
            | .Continue val3 => do
              let start2 ← scan.spaces t start1
              let i1 ← q3 start2
              Document.field keeper { d with «open» := true, dash, column := i1, first := true, live := val3, clients := true } stub want keep sec t start2
            | .Break residual => do
              let o3 ← core.option.FromResidual.from_residual Std.Usize residual
              ok (o3,d,stub)
        | .Break residual => do
          let o2 ← core.option.FromResidual.from_residual Std.Usize residual
          ok (o2,d,stub)) = ok (some n,d',stub')) :
      ∃ (es : List Stub.Event) (s' : Stub.State), Took t i (es.flatMap Stub.Event.lines) n ∧ s.run (aim want asked) es = some s' ∧ Stands want b d' stub' s' ∧ ∀ e ∈ es, e.fine := by
    peel r with dash_ e1
    peel r with p2 e2
    peel r with o1 gx
    peel r with cf cfe
    rcases ParseRun.tried.mp cfe with ⟨x,rfl,rfl⟩ | ⟨_,rfl⟩
    swap
    · simp [core.option.FromResidual.from_residual] at r
    simp only at r
    rcases ParseRun.tested r with ⟨_,r⟩ | ⟨hx,r⟩
    · simp at r
    have hx : x = 32#u8 := UScalar.eq_of_val_eq (by simpa using hx)
    have w2 := h2 p2 e2
    obtain ⟨_,g2⟩ := get_ok gx
    have lt2 := room_ (s := [x]) g2 (by simp)
    simp only [List.length_singleton] at lt2
    obtain ⟨p3,run3,b1,_⟩ := spaces_run t p2 (by omega)
    rcases ParseRun.tested r with ⟨op,r⟩ | ⟨op,r⟩
    · rcases ParseRun.tested r with ⟨_,r⟩ | ⟨hd,r⟩
      · simp at r
      have hd : dash_ = d.dash := UScalar.eq_of_val_eq (by simpa using hd)
      peel r with o2 hl
      peel r with cf cfe
      rcases ParseRun.tried.mp cfe with ⟨live,rfl,rfl⟩ | ⟨_,rfl⟩
      swap
      · simp [core.option.FromResidual.from_residual] at r
      simp only [run3,bind_ok,bind_tc_ok] at r
      peel r with col hc
      exact item_ hs cd (h1 _ e1) w2 gx hx (fun _ => hd) hl run3 (h3 _ _ hc (by omega)) (by rw [op] at r; exact r)
    · peel r with o2 hl
      peel r with cf cfe
      rcases ParseRun.tried.mp cfe with ⟨live,rfl,rfl⟩ | ⟨_,rfl⟩
      swap
      · simp [core.option.FromResidual.from_residual] at r
      simp only [run3,bind_ok,bind_tc_ok] at r
      peel r with col hc
      exact item_ hs cd (h1 _ e1) w2 gx hx (fun o => absurd o op) hl run3 (h3 _ _ hc (by omega)) r
  rcases ParseRun.tested run with ⟨here_,run⟩ | ⟨_,run⟩
  swap
  · peel run with cf cfe
    rcases ParseRun.tried.mp cfe with ⟨sec,hs,rfl⟩ | ⟨_,rfl⟩
    swap
    · simp [core.option.FromResidual.from_residual] at run
    simp only at run
    rcases ParseRun.tested run with ⟨nd,run⟩ | ⟨cd,run⟩
    · exact field_ hs (by simpa using nd) (fun x hx => minus_ hx m1) run
    · exact entry_ hs (UScalar.eq_of_val_eq (by simpa using cd)) (fun x hx => minus_ hx m1) (fun x hx => one (t := t) hx (by omega)) (fun y x hx le => minus_ hx le) run
  rcases ParseRun.tested run with ⟨nd,run⟩ | ⟨_,run⟩
  swap
  · peel run with cf cfe
    rcases ParseRun.tried.mp cfe with ⟨sec,hs,rfl⟩ | ⟨_,rfl⟩
    swap
    · simp [core.option.FromResidual.from_residual] at run
    simp only at run
    rcases ParseRun.tested run with ⟨nd,run⟩ | ⟨cd,run⟩
    · exact field_ hs (by simpa using nd) (fun x hx => minus_ hx m1) run
    · exact entry_ hs (UScalar.eq_of_val_eq (by simpa using cd)) (fun x hx => minus_ hx m1) (fun x hx => one (t := t) hx (by omega)) (fun y x hx le => minus_ hx le) run
  subst here_
  have nd : c ≠ 45#u8 := by rintro rfl; simp at nd
  obtain ⟨c',k,hk,name_,more_⟩ := row_ok versions h clean m2 run
  have cl : c'.val < t.val.length := (key_ok m2 hk).2.1
  obtain ⟨j,hj⟩ := next_ cl
  rcases more_ with ⟨l,sec_,st⟩ | ⟨v,s',w,row_,st⟩
  · refine ⟨[.start (S k)],_,?_,by simp only [Stub.State.run,List.foldlM_cons,List.foldlM_nil,Stub.State.step,sec_,ite_true]; rfl,st,by simp [Stub.Event.fine]⟩
    obtain ⟨l1,l2,_⟩ := content_none (size := 0) clean m2 hk hj (l j hj) 0
    obtain ⟨b',r',e,kb⟩ := key_start m2 hk
    have before_ := (key_ok m2 hk).1
    refine took_line clean m1 m2 (by omega) l2 m3.symm m4 at_ nl ?_ (fun size big acc => ?_)
    · rw [at_] at e
      injection e with e _
      subst e
      exact apart_line m1 m2 m3 m4 at_ (.inl ⟨nd,by rintro rfl; exact absurd kb (by decide)⟩)
    · have := (content_none (size := size) clean m2 hk hj (l j hj) 0).2.2
      rw [Nat.sub_self,name_]
      rw [at_] at this ⊢
      exact line_plain nd this
  · refine ⟨[.row (S k) v],s',?_,?_,st,by simp [Stub.Event.fine]⟩
    · have := plain_ nd hk hj (w j hj)
      rw [Nat.sub_self,← name_] at this
      exact this
    · simp only [Stub.State.run,List.foldlM_cons,List.foldlM_nil,Stub.State.step,row_]
      rfl
end bald_macho_tbd_lines
