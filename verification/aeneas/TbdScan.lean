import MachoTbdLines
import SliceScan
import Mathlib.Data.List.TakeWhile
import MachoLinkReadYaml

/-! The words of a text stub, as Bald and the Lean linker find them. A text has no comments, tabs or carriage returns here. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_macho_tbd_lines
open SliceScan RustText MachoLink.Yaml
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

/-- A byte of the Lean linker. -/
def toU (b : Std.U8) : UInt8 := ⟨b.bv⟩
def raw (l : List Std.U8) : Bytes := l.map toU

theorem toU_inj {a b : Std.U8} (h : toU a = toU b) : a = b := by
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat (congrArg UInt8.toBitVec h))

theorem raw_append (a b) : raw (a++b) = raw a ++ raw b := List.map_append
theorem raw_cons (a b) : raw (a::b) = toU a :: raw b := rfl

/-- Comparing with a known byte. -/
theorem same_byte (b m : Std.U8) : (toU b == toU m) = (b == m) := by
  by_cases h : b = m
  · subst h; simp
  · have : toU b ≠ toU m := fun k => h (toU_inj k)
    rw [beq_eq_false_iff_ne.mpr this,beq_eq_false_iff_ne.mpr h]

theorem beq_is (b m : Std.U8) : (b == m) = decide (b = m) := by
  by_cases h : b = m
  · subst h; simp
  · rw [beq_eq_false_iff_ne.mpr h,decide_eq_false h]

theorem u9 : toU 9#u8 = 9 := rfl
theorem u10 : toU 10#u8 = 10 := rfl
theorem u32 : toU 32#u8 = 32 := rfl
theorem u34 : toU 34#u8 = 34 := rfl
theorem u35 : toU 35#u8 = 35 := rfl
theorem u39 : toU 39#u8 = 39 := rfl
theorem u44 : toU 44#u8 = 44 := rfl
theorem u45 : toU 45#u8 = 45 := rfl
theorem u58 : toU 58#u8 = 58 := rfl
theorem u91 : toU 91#u8 = 91 := rfl
theorem u92 : toU 92#u8 = 92 := rfl
theorem u93 : toU 93#u8 = 93 := rfl

def Clean (l : List Std.U8) : Prop := ∀ b ∈ l, b ≠ 9#u8 ∧ b ≠ 35#u8 ∧ b ≠ 13#u8

theorem Clean.drop {l} (h : Clean l) (n : Nat) : Clean (l.drop n) := fun b m => h b (List.mem_of_mem_drop m)

def sp (b : Std.U8) : Bool := decide (b = 32#u8)
/-- What separates the items of a list. -/
def sep (b : Std.U8) : Bool := decide (b = 32#u8) || decide (b = 10#u8)

theorem sep_iff {b : Std.U8} : sep b = true ↔ b = 32#u8 ∨ b = 10#u8 := by
  unfold sep; rw [Bool.or_eq_true,decide_eq_true_iff,decide_eq_true_iff]

theorem Clean.dropWhile {l} (h : Clean l) (q) : Clean (l.dropWhile q) := fun b m => h b ((List.dropWhile_sublist q).subset m)

theorem space_is {b : Std.U8} (h : b ≠ 9#u8) : space (toU b) = sp b := by
  unfold space sp
  rw [← u32,← u9,same_byte,same_byte,beq_eq_false_iff_ne.mpr h,Bool.or_false]
  exact beq_is b _

theorem skip_spaces : ∀ {l : List Std.U8}, Clean l → (raw l).dropWhile space = raw (l.dropWhile sp)
  | [], _ => rfl
  | b::l, h => by
    rw [raw_cons,List.dropWhile_cons,List.dropWhile_cons,space_is (h b (by simp)).1]
    split
    · exact skip_spaces fun x m => h x (List.mem_cons_of_mem _ m)
    · rfl

theorem gap_is {l : List Std.U8} (h : Clean l) : gap (raw l) = raw (l.dropWhile sp) := by
  cases l with
  | nil => rfl
  | cons b l =>
    have h' : Clean l := fun x m => h x (List.mem_cons_of_mem _ m)
    rw [raw_cons]
    unfold gap
    simp only
    rw [space_is (h b (by simp)).1,skip_spaces h',List.dropWhile_cons]
    split
    · cases e : l.dropWhile sp with
      | nil => rfl
      | cons c r =>
        have : c ≠ 35#u8 := (h'.dropWhile sp c (by rw [e]; simp)).2.1
        rw [raw_cons]
        split
        · rename_i k; rw [← u35] at k; injection k with k _; exact absurd (toU_inj k) this
        · rfl
    · rfl

theorem ends_is {l : List Std.U8} (h : Clean l) : ends (raw l) = match l.dropWhile sp with | [] => some [] | b::r => if b = 10#u8 then some (raw r) else none := by
  unfold ends
  rw [gap_is h]
  cases l.dropWhile sp with
  | nil => rfl
  | cons b r =>
    rw [raw_cons]
    by_cases e : b = 10#u8
    · subst e; rfl
    · simp only [e,ite_false]
      split
      · rename_i k; cases k
      · rename_i k; rw [← u10] at k; injection k with k _; exact absurd (toU_inj k) e
      · rfl

theorem blank_is : ∀ {l : List Std.U8} (_ : Clean l) (fresh : Bool), blank fresh false (raw l) = raw (l.dropWhile sep)
  | [], _, _ => rfl
  | b::l, h, fresh => by
    have hb := h b (by simp)
    rw [raw_cons,blank,space_is hb.1,← u10,← u35,same_byte,same_byte,beq_eq_false_iff_ne.mpr hb.2.1,List.dropWhile_cons]
    have both : (sp b || b == 10#u8) = sep b := by rw [beq_is]; rfl
    rw [both]
    simp only [Bool.false_and,Bool.false_eq_true,ite_false]
    split
    · exact blank_is (fun x m => h x (List.mem_cons_of_mem _ m)) true
    · rfl

/-! Bald's loops -/

theorem at_byte (t : Slice Std.U8) (i : Std.Usize) (h : i.val < t.val.length) : Slice.index_usize t i = ok t.val[i.val] := by
  simp [Slice.index_usize,h]

theorem spaces_run (t : Slice Std.U8) (i : Std.Usize) (h : i.val ≤ t.val.length) :
    ∃ j, scan.spaces t i = ok j ∧ i.val ≤ j.val ∧ j.val ≤ t.val.length ∧ part t.val i.val j.val = (t.val.drop i.val).takeWhile sp ∧ t.val.drop j.val = (t.val.drop i.val).dropWhile sp := by
  have len : (Slice.len t).val = t.val.length := by simp [Slice.len]
  have room := t.property
  obtain ⟨m,m1,m2,m3,m4,m5⟩ := ahead (q := sp) t.val (Slice.len t) (by omega) (body := scan.spaces_loop.body t)
    (fun i h k => by
      obtain ⟨j,j1,j2,j3⟩ := adds i 1#usize (by scalar_tac)
      have j2 : Std.Usize.wrapping_add i 1#usize = j := j2
      have h' : i < Slice.len t := h
      exact ⟨j,by simp only [scan.spaces_loop.body,h',↓reduceIte,at_byte t i (by omega),bind_ok,bind_tc_ok,j1,j2,lift]; exact ite_eq_left (of_decide_eq_true k),j3⟩)
    (fun i h k => by
      have h' : i < Slice.len t := h
      simp only [scan.spaces_loop.body,h',↓reduceIte,at_byte t i (by omega),bind_ok,bind_tc_ok]
      exact ite_eq_right (of_decide_eq_false k))
    (fun i h => by
      have h' : ¬ i < Slice.len t := h
      simp only [scan.spaces_loop.body,h',↓reduceIte]) i (by omega)
  rw [len] at m3 m4 m5
  rw [part_full] at m4
  rw [part_full,part_full] at m5
  exact ⟨m,m1,m2,m3,m4,m5⟩

theorem blank_run (t : Slice Std.U8) (i : Std.Usize) (h : i.val ≤ t.val.length) :
    ∃ j, scan.blank t i = ok j ∧ i.val ≤ j.val ∧ j.val ≤ t.val.length ∧ t.val.drop j.val = (t.val.drop i.val).dropWhile sep := by
  have len : (Slice.len t).val = t.val.length := by simp [Slice.len]
  have room := t.property
  obtain ⟨m,m1,m2,m3,_,m5⟩ := ahead (q := sep) t.val (Slice.len t) (by omega) (body := scan.blank_loop.body t)
    (fun i h k => by
      obtain ⟨j,j1,j2,j3⟩ := adds i 1#usize (by scalar_tac)
      have j2 : Std.Usize.wrapping_add i 1#usize = j := j2
      have h' : i < Slice.len t := h
      refine ⟨j,?_,j3⟩
      simp only [scan.blank_loop.body,h',↓reduceIte,at_byte t i (by omega),bind_ok,bind_tc_ok,j1,j2,lift]
      by_cases e : t.val[i.val] = 32#u8
      · exact ite_eq_left e
      · exact (ite_eq_right e).trans (ite_eq_left ((sep_iff.mp k).resolve_left e)))
    (fun i h k => by
      have h' : i < Slice.len t := h
      have k := fun e => (Bool.eq_false_iff.mp k) (sep_iff.mpr e)
      simp only [scan.blank_loop.body,h',↓reduceIte,at_byte t i (by omega),bind_ok,bind_tc_ok]
      exact (ite_eq_right fun e => k (.inl e)).trans (ite_eq_right fun e => k (.inr e)))
    (fun i h => by
      have h' : ¬ i < Slice.len t := h
      simp only [scan.blank_loop.body,h',↓reduceIte]) i (by omega)
  rw [len] at m3 m5
  rw [part_full,part_full] at m5
  exact ⟨m,m1,m2,m3,m5⟩

theorem trim_run (t : Slice Std.U8) (a e : Std.Usize) (h : a.val ≤ e.val) (le : e.val ≤ t.val.length) :
    ∃ m, scan.trim t a e = ok m ∧ a.val ≤ m.val ∧ m.val ≤ e.val ∧ part t.val a.val m.val = ((part t.val a.val e.val).reverse.dropWhile sp).reverse := by
  refine back (q := sp) t.val a (body := scan.trim_loop.body t a)
    (fun i lt le k => ?_) (fun i lt le k => ?_) (fun i h => ?_) e h le
  · obtain ⟨j,j1,j2,j3⟩ := subs i 1#usize (by scalar_tac)
    have j2 : Std.Usize.wrapping_sub i 1#usize = j := j2
    have lt' : i > a := lt
    have same : t.val[j.val]'(by scalar_tac) = t.val[i.val-1] := by simp only [j3]; rfl
    exact ⟨j,by simp only [scan.trim_loop.body,lt',↓reduceIte,bind_ok,bind_tc_ok,j1,j2,lift,at_byte t j (by scalar_tac)]; exact ite_eq_left (same.trans (of_decide_eq_true k)),j3⟩
  · obtain ⟨j,j1,j2,j3⟩ := subs i 1#usize (by scalar_tac)
    have j2 : Std.Usize.wrapping_sub i 1#usize = j := j2
    have lt' : i > a := lt
    have same : t.val[j.val]'(by scalar_tac) = t.val[i.val-1] := by simp only [j3]; rfl
    simp only [scan.trim_loop.body,lt',↓reduceIte,bind_ok,bind_tc_ok,j1,j2,lift,at_byte t j (by scalar_tac)]
    exact ite_eq_right fun e => of_decide_eq_false k (same.symm.trans e)
  · have h' : ¬ i > a := h
    simp only [scan.trim_loop.body,h',↓reduceIte]

/-! Finding a byte -/

/-- What a search for one of some bytes finds. -/
theorem found {l : List Std.U8} {q : Std.U8 → Bool} (h : l.findIdx q < l.length) :
    ∃ s b r, l = s++b::r ∧ s.length = l.findIdx q ∧ q b = true ∧ ∀ x ∈ s, q x = false := by
  refine ⟨l.take (l.findIdx q),l[l.findIdx q],l.drop (l.findIdx q+1),?_,?_,List.findIdx_getElem,?_⟩
  · rw [← List.drop_eq_getElem_cons h,List.take_append_drop]
  · rw [List.length_take]; omega
  · intro x m
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    rw [List.length_take] at hi
    rw [List.getElem_take]
    exact List.not_of_lt_findIdx (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _))

theorem memchr_ok {x : Std.U8} {s : Slice Std.U8} {k} (h : memchr_1.memchr.memchr x s = ok (some k)) :
    ∃ a r, s.val = a++x::r ∧ a.length = k.val ∧ x ∉ a := by
  unfold memchr_1.memchr.memchr at h
  split at h
  · rename_i lt
    simp only [ok.injEq,Option.some.injEq] at h
    obtain ⟨a,b,r,e,len,yes,no⟩ := found lt
    have : b = x := by simpa using yes
    subst this
    exact ⟨a,r,e,by rw [len,← h]; rfl,fun m => by simpa using no _ m⟩
  · simp at h

theorem memchr2_none {x y : Std.U8} {s : Slice Std.U8} (h : memchr_1.memchr.memchr2 x y s = ok none) : x ∉ s.val ∧ y ∉ s.val := by
  unfold memchr_1.memchr.memchr2 at h
  split at h
  · simp at h
  · rename_i no
    have no : s.val.findIdx (fun b => b == x || b == y) = s.val.length := Nat.le_antisymm List.findIdx_le_length (by omega)
    have := List.findIdx_eq_length.mp no
    exact ⟨fun m => by simpa using this _ m,fun m => by simpa using this _ m⟩

theorem memchr3_ok {x y z : Std.U8} {s : Slice Std.U8} {k} (h : memchr_1.memchr.memchr3 x y z s = ok (some k)) :
    ∃ a b r, s.val = a++b::r ∧ a.length = k.val ∧ (b = x ∨ b = y ∨ b = z) ∧ ∀ c ∈ a, c ≠ x ∧ c ≠ y ∧ c ≠ z := by
  unfold memchr_1.memchr.memchr3 at h
  split at h
  · rename_i lt
    simp only [ok.injEq,Option.some.injEq] at h
    obtain ⟨a,b,r,e,len,yes,no⟩ := found lt
    exact ⟨a,b,r,e,by rw [len,← h]; rfl,by simpa [or_assoc] using yes,fun c m => by simpa [and_assoc] using no c m⟩
  · simp at h

theorem from_ok {t s : Slice Std.U8} {i : Std.Usize} (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) t { start := i } = ok s) :
    i.val ≤ t.val.length ∧ s.val = t.val.drop i.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · rename_i le
    exact ⟨le,by rw [← ParseRun.same h]; simp [Slice.drop]⟩
  · simp at h

theorem range_ok {t s : Slice Std.U8} {i j : Std.Usize} (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) t { start := i, «end» := j } = ok s) :
    i.val ≤ j.val ∧ j.val ≤ t.val.length ∧ s.val = part t.val i.val j.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i le
    exact ⟨le.1,le.2,by rw [← ParseRun.same h]; simp [part,List.slice]⟩
  · simp at h

theorem at_ok {t : Slice Std.U8} {i : Std.Usize} {b} (h : Slice.index_usize t i = ok b) : ∃ r, t.val.drop i.val = b::r := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i x e
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp e
    exact ⟨t.val.drop (i.val+1),by rw [List.drop_eq_getElem_cons lt,← ParseRun.same h,← e]⟩

theorem get_ok {t : Slice Std.U8} {i : Std.Usize} {b} (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) t i = ok (some b)) : ∃ r, t.val.drop i.val = b::r := by
  simp only [core.slice.Slice.get,core.slice.index.Usize.get,ok.injEq] at h
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨t.val.drop (i.val+1),by rw [List.drop_eq_getElem_cons lt,← e]⟩

/-- Read on after `s`. -/
theorem drop_past {l s r : List Std.U8} {i j : Nat} (h : l.drop i = s++r) (e : j = i+s.length) : l.drop j = r := by
  rw [e,← List.drop_drop,h,List.drop_left]

theorem part_is {l s r : List Std.U8} {i j : Nat} (h : l.drop i = s++r) (e : j = i+s.length) : part l i j = s := by
  unfold part
  rw [h,e,show i+s.length-i = s.length by omega,List.take_left]

theorem room_ {l s r : List Std.U8} {i : Nat} (h : l.drop i = s++r) (n : s ≠ []) : i+s.length ≤ l.length := by
  have := congrArg List.length h
  rw [List.length_drop,List.length_append] at this
  have : 0 < s.length := List.length_pos_iff.mpr n
  omega

/-- A quoted text without escapes. -/
theorem quoted_ok {t : Slice Std.U8} {i n : Std.Usize} (h : scan.quoted t i = ok (some n)) :
    ∃ q s r, t.val.drop i.val = q::(s++q::r) ∧ n.val = i.val+s.length+2 ∧ s ≠ [] ∧ q ∉ s ∧ 92#u8 ∉ s ∧ 10#u8 ∉ s := by
  unfold scan.quoted at h
  have room := t.property
  have len : (Slice.len t).val = t.val.length := by simp [Slice.len]
  peel h with z e1
  peel h with q eq_
  obtain ⟨r0,at0⟩ := at_ok eq_
  have lt : i.val+1 ≤ t.val.length := by have := room_ (s := [q]) at0 (by simp); simpa using this
  have z3 : z.val = i.val+1 := by sum e1 under Slice.len t
  peel h with s1 f1
  obtain ⟨_,f1⟩ := from_ok f1
  peel h with o m1
  pick h with k ok_
  subst ok_
  obtain ⟨a,r,m2,m3,m4⟩ := memchr_ok m1
  rw [f1,drop_past (s := [q]) at0 (by simpa using z3)] at m2
  subst m2
  have whole : z.val+a.length+1 ≤ t.val.length := by
    have := congrArg List.length at0
    simp at this; omega
  peel h with e y
  have y3 : e.val = z.val+k.val := by sum y under Slice.len t
  rcases ParseRun.tested h with ⟨_,h⟩ | ⟨ne,h⟩
  · simp at h
  peel h with s2 f2
  obtain ⟨_,_,f2⟩ := range_ok f2
  peel h with o2 m5
  rcases ParseRun.tested h with ⟨_,h⟩ | ⟨no,h⟩
  · simp at h
  cases o2 with
  | some => exact absurd rfl no
  | none =>
    peel h with n' x
    have x3 : n'.val = e.val+1 := by sum x under Slice.len t
    obtain rfl := Option.some.inj (ParseRun.same h)
    obtain ⟨n1,n2⟩ := memchr2_none m5
    have at1 : t.val.drop z.val = a++q::r := drop_past (s := [q]) at0 (by simpa using z3)
    rw [f2,part_is at1 (by omega)] at n1 n2
    refine ⟨q,a,r,at0,by omega,?_,m4,n1,n2⟩
    rintro rfl
    exact ne (UScalar.eq_of_val_eq (by rw [y3,← m3]; rfl))

/-! What the Lean linker makes of the same bytes -/

theorem raw_ne {l : List Std.U8} {m : Std.U8} (h : m ∉ l) : ∀ b ∈ raw l, (b == toU m) = false := by
  intro b k
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp k
  rw [same_byte,beq_eq_false_iff_ne]
  rintro rfl; exact h mc

theorem quoted_is {q : Std.U8} : ∀ {s r : List Std.U8}, q ∉ s → 92#u8 ∉ s → 10#u8 ∉ s → r.head? ≠ some q → quoted (toU q) (raw (s++q::r)) = some (raw s,raw r)
  | [], [], _, _, _, _ => by simp [raw,quoted]
  | [], d::r, _, _, _, h => by
    have : (toU d == toU q) = false := by rw [same_byte,beq_eq_false_iff_ne]; rintro rfl; exact h rfl
    simp [raw,quoted,this]
  | c::s, r, h1, h2, h3, h4 => by
    have ih := quoted_is (r := r) (fun m => h1 (List.mem_cons_of_mem _ m)) (fun m => h2 (List.mem_cons_of_mem _ m)) (fun m => h3 (List.mem_cons_of_mem _ m)) h4
    have c1 := raw_ne h1 (toU c) (by simp [raw])
    have c2 := raw_ne h2 (toU c) (by simp [raw])
    have c3 := raw_ne h3 (toU c) (by simp [raw])
    rw [u92] at c2
    rw [u10] at c3
    cases e : raw (s++q::r) with
    | nil => simp [raw] at e
    | cons d ds =>
      rw [e] at ih
      rw [List.cons_append,raw_cons,e,quoted,c1,c2,c3]
      simp only [Bool.false_and,Bool.false_eq_true,ite_false,ih,Option.map_some]
      rfl

theorem unescape_is : ∀ {s : List Std.U8}, 92#u8 ∉ s → unescape s.length (raw s) = .ok (raw s)
  | [], _ => rfl
  | c::s, h => by
    have ih := unescape_is (s := s) (fun m => h (List.mem_cons_of_mem _ m))
    have c2 := raw_ne h (toU c) (by simp [raw])
    rw [u92,beq_eq_false_iff_ne] at c2
    rw [raw_cons,List.length_cons,unescape]
    · rw [ih]; rfl
    · intro d cs e _; exact c2 e

theorem read_quoted {q : Std.U8} {s r : List Std.U8} (h1 : q ∉ s) (h2 : 92#u8 ∉ s) (h3 : 10#u8 ∉ s) (h4 : r.head? ≠ some q) :
    readQuoted (toU q) (raw (s++q::r)) = .ok (raw s,raw r) := by
  unfold readQuoted
  rw [quoted_is h1 h2 h3 h4]
  have : (raw s).length = s.length := by simp [raw]
  simp only [this,unescape_is h2]
  split <;> rfl

/-- A scalar without quotes. -/
theorem plain_is {listed : Bool} : ∀ {w : List Std.U8} {c : Std.U8} {r : List Std.U8} (fresh : Bool) (acc : Bytes), 10#u8 ∉ w → 35#u8 ∉ w → (listed = true → 44#u8 ∉ w ∧ 93#u8 ∉ w) →
    (c = 10#u8 ∨ listed = true ∧ (c = 44#u8 ∨ c = 93#u8)) → plain listed fresh acc (raw (w++c::r)) = ((raw w).reverse++acc,raw (c::r))
  | [], c, r, fresh, acc, _, _, _, h => by
    have : (toU c == 10 || listed && (toU c == 44 || toU c == 93)) = true := by
      rcases h with rfl | ⟨rfl,rfl | rfl⟩
      · cases listed <;> decide
      · decide
      · decide
    rw [List.nil_append,raw_cons,plain,this]
    simp [raw]
  | b::w, c, r, fresh, acc, h1, h2, h3, h4 => by
    have b1 := raw_ne h1 (toU b) (by simp [raw])
    have b2 := raw_ne h2 (toU b) (by simp [raw])
    have b3 : (listed && (toU b == 44 || toU b == 93)) = false := by
      cases listed with
      | false => rfl
      | true =>
        have := raw_ne (h3 rfl).1 (toU b) (by simp [raw])
        have := raw_ne (h3 rfl).2 (toU b) (by simp [raw])
        rw [u44,u93] at *
        simp [*]
    rw [u10] at b1
    rw [u35] at b2
    rw [List.cons_append,raw_cons,plain,b1,b2,b3]
    simp only [Bool.or_self,Bool.false_and,Bool.false_eq_true,ite_false]
    rw [plain_is _ _ (fun m => h1 (List.mem_cons_of_mem _ m)) (fun m => h2 (List.mem_cons_of_mem _ m))
      (fun l => ⟨fun m => (h3 l).1 (List.mem_cons_of_mem _ m),fun m => (h3 l).2 (List.mem_cons_of_mem _ m)⟩) h4]
    simp [raw]

/-- What a scalar without quotes may start with. -/
theorem plain_start {b : Std.U8} (h : scan.plain b = ok true) (n : b ≠ 35#u8) :
    (toU b == 39 || toU b == 34) = false ∧ (toU b == 91) = false ∧ (toU b == 93) = false ∧ (toU b == 44) = false ∧ (toU b == 10) = false ∧
      "{}&*!|>%`,]#@\n".toList.contains (Char.ofNat (toU b).toNat) = false := by
  have all : ∀ n : Fin 256, n.val ∉ [35,10,91,93,123,125,44,38,42,33,124,62,37,96,64,45,63,58,39,34] → let c : UInt8 := ⟨BitVec.ofFin n⟩
      (c == 39 || c == 34) = false ∧ (c == 91) = false ∧ (c == 93) = false ∧ (c == 44) = false ∧ (c == 10) = false ∧ "{}&*!|>%`,]#@\n".toList.contains (Char.ofNat c.toNat) = false := by
    decide +kernel
  refine all b.bv.toFin fun m => ?_
  have m : b.val ∈ [35,10,91,93,123,125,44,38,42,33,124,62,37,96,64,45,63,58,39,34] := m
  have is_ (k : Std.U8) (e : b.val = k.val) : b = k := UScalar.eq_of_val_eq e
  unfold scan.plain at h
  peel h with v ve
  split at ve
  all_goals try (cases ParseRun.same ve; exact absurd (ParseRun.same h) (by decide))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · have := is_ 35#u8 e; contradiction
  · have := is_ 10#u8 e; contradiction
  · have := is_ 91#u8 e; contradiction
  · have := is_ 93#u8 e; contradiction
  · have := is_ 123#u8 e; contradiction
  · have := is_ 125#u8 e; contradiction
  · have := is_ 44#u8 e; contradiction
  · have := is_ 38#u8 e; contradiction
  · have := is_ 42#u8 e; contradiction
  · have := is_ 33#u8 e; contradiction
  · have := is_ 124#u8 e; contradiction
  · have := is_ 62#u8 e; contradiction
  · have := is_ 37#u8 e; contradiction
  · have := is_ 96#u8 e; contradiction
  · have := is_ 64#u8 e; contradiction
  · have := is_ 45#u8 e; contradiction
  · have := is_ 63#u8 e; contradiction
  · have := is_ 58#u8 e; contradiction
  · have := is_ 39#u8 e; contradiction
  · have := is_ 34#u8 e; contradiction

theorem trim_raw {l : List Std.U8} (h : Clean l) : ((raw l).reverse.dropWhile space).reverse = raw (l.reverse.dropWhile sp).reverse := by
  have : (raw l).reverse = raw l.reverse := by simp [raw]
  rw [this,skip_spaces (fun b m => h b (List.mem_reverse.mp m))]
  simp [raw]

/-- A scalar between quotes. -/
theorem value_quoted {size depth : Nat} {listed : Bool} {q : Std.U8} {s r : List Std.U8} (isq : q = 39#u8 ∨ q = 34#u8) (h1 : q ∉ s) (h2 : 92#u8 ∉ s) (h3 : 10#u8 ∉ s)
    (h4 : r.head? ≠ some q) : readValue size (depth+1) listed (raw (q::(s++q::r))) = .ok (.text (spelled (raw s)),raw r) := by
  have : (toU q == 39 || toU q == 34) = true := by rcases isq with rfl | rfl <;> decide
  rw [raw_cons,readValue]
  simp only [this,ite_true,read_quoted h1 h2 h3 h4]
  rfl

theorem value_plain {size depth : Nat} {listed : Bool} {b c : Std.U8} {w r : List Std.U8} (h : scan.plain b = ok true) (clean : Clean (b::w)) (h1 : 10#u8 ∉ w)
    (h3 : listed = true → 44#u8 ∉ w ∧ 93#u8 ∉ w) (h4 : c = 10#u8 ∨ listed = true ∧ (c = 44#u8 ∨ c = 93#u8)) :
    readValue size (depth+1) listed (raw (b::w++c::r)) = .ok (.text (spelled (raw ((b::w).reverse.dropWhile sp).reverse)),raw (c::r)) := by
  obtain ⟨p1,p2,_,_,_,p3⟩ := plain_start h (clean b (by simp)).2.1
  rw [List.cons_append,raw_cons,readValue]
  simp only [p1,p2,p3,Bool.false_eq_true,ite_false]
  rw [plain_is _ _ h1 (fun m => (clean _ (List.mem_cons_of_mem _ m)).2.1 rfl) h3 h4,← trim_raw clean]
  have : (raw w).reverse ++ [toU b] = (raw (b::w)).reverse := by simp [raw]
  rw [this]
  rfl

/-- The next offset, with and without overflow checks. -/
theorem one {t : Slice Std.U8} {r : Result Std.Usize} {n m : Std.Usize} (e : r = ok m) (lt : n.val+1 ≤ t.val.length)
    (via : r = n + 1#usize ∨ r = lift (Std.Usize.wrapping_add n 1#usize) := by first | exact .inl rfl | exact .inr rfl) : m.val = n.val+1 := by
  have room := t.property
  obtain ⟨z,z1,z2,z3⟩ := adds n 1#usize (by scalar_tac)
  rcases via with rfl | rfl
  · cases ParseRun.same (z1.symm.trans e); exact z3
  · cases ParseRun.same e; rw [show Std.Usize.wrapping_add n 1#usize = z from z2]; exact z3

theorem less {r : Result Std.Usize} {n m : Std.Usize} (e : r = ok m) (lt : 1 ≤ n.val)
    (via : r = n - 1#usize ∨ r = lift (Std.Usize.wrapping_sub n 1#usize) := by first | exact .inl rfl | exact .inr rfl) : m.val = n.val-1 := by
  obtain ⟨z,z1,z2,z3⟩ := subs n 1#usize (by scalar_tac)
  rcases via with rfl | rfl
  · cases ParseRun.same (z1.symm.trans e); exact z3
  · cases ParseRun.same e; rw [show Std.Usize.wrapping_sub n 1#usize = z from z2]; exact z3

/-- What follows an item: a comma, which is passed, or the last bracket. -/
def Goes (t : Slice Std.U8) (stop next : Nat) : Prop :=
  (stop < next ∧ next ≤ t.val.length) ∧ (t.val.drop stop).dropWhile sep = 44#u8::t.val.drop next ∨
    stop ≤ next ∧ (t.val.drop stop).dropWhile sep = t.val.drop next ∧ ∃ r, t.val.drop next = 93#u8::r

theorem after_ok {t : Slice Std.U8} {a e stop : Std.Usize} {p : scan.Piece} (le : stop.val ≤ t.val.length)
    {more : Std.Usize → Result Std.Usize} (one_ : ∀ n m : Std.Usize, more n = ok m → n.val+1 ≤ t.val.length → m.val = n.val+1)
    (h : (do
      let after ← scan.blank t stop
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) t after
      let cf ← core.option.Try.branch o
      match cf with
      | .Continue b => match b with
        | 44#uscalar => do
          let i ← more after
          ok (some { start := a, «end» := e, next := i })
        | 93#uscalar => ok (some { start := a, «end» := e, next := after })
        | _ => ok none
      | .Break r => core.option.FromResidual.from_residual scan.Piece r) = ok (some p)) :
    p.start = a ∧ p.end = e ∧ Goes t stop.val p.next.val := by
  have room := t.property
  have len : (Slice.len t).val = t.val.length := by simp [Slice.len]
  obtain ⟨n,run,n1,n2,n3⟩ := blank_run t stop le
  simp only [run,bind_ok,bind_tc_ok] at h
  peel h with o got
  pick h with b ob
  subst ob
  obtain ⟨r,at_⟩ := get_ok got
  have lt := room_ (s := [b]) at_ (by simp)
  simp only [List.length_singleton] at lt
  split at h
  · peel h with m e1
    have e2 := one_ _ _ e1 lt
    obtain rfl := Option.some.inj (ParseRun.same h)
    exact ⟨rfl,rfl,.inl ⟨by show stop.val < m.val ∧ m.val ≤ _; omega,by rw [← n3,at_]; congr 1; exact (drop_past (s := [44#u8]) at_ e2).symm⟩⟩
  · obtain rfl := Option.some.inj (ParseRun.same h)
    exact ⟨rfl,rfl,.inr ⟨n1,n3.symm,r,at_⟩⟩
  · simp at h

/-- What is before a comma or bracket was not the start of a quote. -/
theorem Goes.not {t : Slice Std.U8} {stop next : Nat} (h : Goes t stop next) {q : Std.U8} (isq : q = 39#u8 ∨ q = 34#u8) : (t.val.drop stop).head? ≠ some q := by
  intro e
  cases l : t.val.drop stop with
  | nil => rw [l] at e; cases e
  | cons b r =>
    rw [l] at e; cases e
    have : (q::r).dropWhile sep = q::r := by
      rw [List.dropWhile_cons]
      have : sep q = false := by rcases isq with rfl | rfl <;> decide
      rw [this]; rfl
    rcases h with ⟨_,h⟩ | ⟨_,h,r',e⟩
    · rw [l,this] at h
      injection h with h _
      rw [h] at isq; exact absurd isq (by decide)
    · rw [l,this,e] at h
      injection h with h _
      rw [h] at isq; exact absurd isq (by decide)

theorem not_sep {l : List Std.U8} {b r} (h : l.dropWhile sep = b::r) : b ≠ 32#u8 ∧ b ≠ 10#u8 := by
  have : (l.dropWhile sep).head? = some b := by rw [h]; rfl
  have := List.head?_dropWhile_not sep l
  rw [h] at this
  simp only [List.head?_cons] at this
  exact ⟨fun e => by rw [e] at this; exact absurd this (by decide),fun e => by rw [e] at this; exact absurd this (by decide)⟩

/-- The word at a piece of the text. -/
def word (t : Slice Std.U8) (p : scan.Piece) : String := spelled (raw (part t.val p.start.val p.end.val))

/-- An item of a list, or the end of the list. -/
theorem item_ok {t : Slice Std.U8} (clean : Clean t.val) {i : Std.Usize} (le : i.val ≤ t.val.length) {p} (h : scan.item t i = ok (some p)) :
    (p.start = p.end ∧ (t.val.drop i.val).dropWhile sep = 93#u8::t.val.drop p.next.val ∧ i.val < p.next.val ∧ p.next.val ≤ t.val.length) ∨
    (p.start.val < p.end.val ∧ p.end.val ≤ t.val.length ∧ ((t.val.drop i.val).dropWhile sep).head? ≠ some 93#u8 ∧ ∃ stop, i.val < stop ∧ Goes t stop p.next.val ∧
      ∀ size depth, readValue size (depth+1) true (raw ((t.val.drop i.val).dropWhile sep)) = .ok (.text (word t p),raw (t.val.drop stop))) := by
  have room := t.property
  have len : (Slice.len t).val = t.val.length := by simp [Slice.len]
  obtain ⟨n,run,n1,n2,n3⟩ := blank_run t i le
  unfold scan.item at h
  simp only [run,bind_ok,bind_tc_ok] at h
  rw [← n3]
  peel h with o got
  pick h with c oc
  subst oc
  obtain ⟨r,at_⟩ := get_ok got
  have lt := room_ (s := [c]) at_ (by simp)
  simp only [List.length_singleton] at lt
  have quote (isq : c = 39#u8 ∨ c = 34#u8) {n' a e : Std.Usize} (hq : scan.quoted t n = ok (some n')) (ha : a.val = n.val+1) (he : e.val = n'.val-1)
      (goes : Goes t n'.val p.next.val) (e1 : p.start = a) (e2 : p.end = e) : p.start.val < p.end.val ∧ p.end.val ≤ t.val.length ∧ (t.val.drop n.val).head? ≠ some 93#u8 ∧ ∃ stop, i.val < stop ∧ Goes t stop p.next.val ∧
        ∀ size depth, readValue size (depth+1) true (raw (t.val.drop n.val)) = .ok (.text (word t p),raw (t.val.drop stop)) := by
    obtain ⟨q,s,r',hq,hn,ne,q1,q2,q3⟩ := quoted_ok hq
    obtain rfl : c = q := by rw [at_] at hq; injection hq
    have pos : 0 < s.length := List.length_pos_iff.mpr ne
    have at1 : t.val.drop (n.val+1) = s++c::r' := drop_past (s := [c]) hq (by simp)
    have rest_ : t.val.drop n'.val = r' := drop_past (s := s++[c]) (i := n.val+1) (by rw [at1]; simp) (by simp; omega)
    have fits := room_ (s := s++[c]) (r := r') (i := n.val+1) (by rw [at1]; simp) (by simp)
    simp only [List.length_append,List.length_singleton] at fits
    subst e1 e2
    refine ⟨by omega,by omega,?_,n'.val,by omega,goes,fun size depth => ?_⟩
    · rw [hq]; rcases isq with rfl | rfl <;> exact fun e => absurd (Option.some.inj e) (by decide)
    · rw [hq,value_quoted isq q1 q2 q3 (by rw [← rest_]; exact goes.not isq),rest_]
      unfold word
      rw [ha,part_is at1 (by omega)]
  rcases ParseRun.tested h with ⟨last,h⟩ | ⟨c1,h⟩
  · peel h with m e1
    have := one e1 lt
    obtain rfl := Option.some.inj (ParseRun.same h)
    subst last
    exact .inl ⟨rfl,by rw [at_]; congr 1; exact (drop_past (s := [93#u8]) at_ this).symm,by show i.val < m.val; omega,by show m.val ≤ _; omega⟩
  right
  rcases ParseRun.tested h with ⟨isq,h⟩ | ⟨c2,h⟩
  · peel h with o1 e1
    pick h with n' e2
    subst e2
    peel h with a ha
    peel h with e he
    obtain ⟨q,s,r',hq,hn,_⟩ := quoted_ok e1
    have fits := room_ (s := q::(s++[q])) (r := r') (i := n.val) (by rw [hq]; simp) (by simp)
    simp only [List.length_cons,List.length_append,List.length_nil] at fits
    obtain ⟨g1,g2,g3⟩ := after_ok (by omega) (fun n m e lt => one e lt) h
    exact quote (.inl isq) e1 (one ha lt) (less he (by omega)) g3 g1 g2
  rcases ParseRun.tested h with ⟨isq,h⟩ | ⟨c3,h⟩
  · peel h with o1 e1
    pick h with n' e2
    subst e2
    peel h with a ha
    peel h with e he
    obtain ⟨q,s,r',hq,hn,_⟩ := quoted_ok e1
    have fits := room_ (s := q::(s++[q])) (r := r') (i := n.val) (by rw [hq]; simp) (by simp)
    simp only [List.length_cons,List.length_append,List.length_nil] at fits
    obtain ⟨g1,g2,g3⟩ := after_ok (by omega) (fun n m e lt => one e lt) h
    exact quote (.inr isq) e1 (one ha lt) (less he (by omega)) g3 g1 g2
  peel h with b isp
  rcases ParseRun.tested h with ⟨yes,h⟩ | ⟨_,h⟩
  swap; · simp at h
  subst yes
  peel h with s1 f1
  obtain ⟨_,f1⟩ := from_ok f1
  peel h with o1 m1
  pick h with k e2
  subst e2
  obtain ⟨w,b,r',m2,m3,m4,m5⟩ := memchr3_ok m1
  rw [f1] at m2
  obtain ⟨p1,p2,p3,p4,p5,_⟩ := plain_start isp (clean c (List.mem_of_mem_drop (by rw [at_]; simp))).2.1
  rw [← u93,same_byte,beq_eq_false_iff_ne] at p3
  rw [← u44,same_byte,beq_eq_false_iff_ne] at p4
  rw [← u10,same_byte,beq_eq_false_iff_ne] at p5
  cases w with
  | nil =>
    rw [at_] at m2
    injection m2 with m2 _
    subst m2
    rcases m4 with h | h | h
    · exact absurd h p4
    · exact absurd h p3
    · exact absurd h p5
  | cons c' w =>
  obtain rfl : c = c' := by rw [at_] at m2; injection m2
  have fits := room_ (s := c::w++[b]) (r := r') (i := n.val) (by rw [m2]; simp) (by simp)
  simp only [List.length_cons,List.length_append,List.length_nil] at fits m3
  peel h with stop s1'
  have s2 : stop.val = n.val+k.val := by sum s1' under Slice.len t
  obtain ⟨e,trun,t1,t2,t3⟩ := trim_run t n stop (by omega) (by omega)
  simp only [trun,bind_ok,bind_tc_ok] at h
  obtain ⟨g1,g2,g3⟩ := after_ok (by omega) (fun n m e lt => one e lt) h
  have at1 : t.val.drop stop.val = b::r' := drop_past m2 (by simp only [List.length_cons]; omega)
  have p0 : part t.val n.val stop.val = c::w := part_is m2 (by simp only [List.length_cons]; omega)
  rw [p0] at t3
  have clean' : Clean (c::w) := fun x m => clean x (List.mem_of_mem_drop (by rw [m2]; exact List.mem_append_left _ m))
  have space_ := (not_sep (n3.symm.trans at_)).1
  have full : n.val < e.val := by
    rcases Nat.lt_or_eq_of_le t1 with h | h
    · exact h
    · rw [← h,part_self] at t3
      have := List.dropWhile_eq_nil_iff.mp (List.reverse_eq_nil_iff.mp t3.symm) c (by simp)
      exact absurd (of_decide_eq_true this) space_
  subst g1 g2
  refine ⟨full,by omega,?_,stop.val,by omega,g3,fun size depth => ?_⟩
  · rw [m2]; exact fun e => p3 (Option.some.inj e)
  · rw [m2,value_plain isp clean' (fun m => (m5 _ (List.mem_cons_of_mem _ m)).2.2 rfl) (fun _ => ⟨fun m => (m5 _ (List.mem_cons_of_mem _ m)).1 rfl,fun m => (m5 _ (List.mem_cons_of_mem _ m)).2.1 rfl⟩)
      (by rcases m4 with h | h | h; exact .inr ⟨rfl,.inl h⟩; exact .inr ⟨rfl,.inr h⟩; exact .inl h),at1,word,t3]
#print axioms item_ok

/-- `next` leads from `s` to `s'` by way of these words. -/
def Steps {S : Type} (next : S → String → S → Prop) : S → List String → S → Prop
  | s, [], s' => s = s'
  | s, w::ws, s' => ∃ m, next s w m ∧ Steps next m ws s'

theorem line_end_ok {t : Slice Std.U8} (clean : Clean t.val) {i n : Std.Usize} (le : i.val ≤ t.val.length) (h : scan.line_end t i = ok (some n)) :
    i.val < n.val ∧ n.val ≤ t.val.length ∧ ends (raw (t.val.drop i.val)) = some (raw (t.val.drop n.val)) := by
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
  rw [ends_is (clean.drop _),← m3,at_]
  simp only [yes,ite_true]
  rw [drop_past (s := [b]) at_ e2]

theorem bind_ok_ {α β : Type} (x : α) (f : α → CoreLink.Result β) : ((Except.ok x : CoreLink.Result α) >>= f) = f x := rfl

/-- A loop over the items of a list, which ends with `r`. -/
theorem items_ok {t : Slice Std.U8} (clean : Clean t.val) {d : Nat} {S R : Type} {body : S → Result (ControlFlow S R)} (pos : S → Std.Usize) (good : R → Prop)
    (next : S → String → S → Prop) (last : S → Std.Usize → R → Prop)
    (step : ∀ s x, (pos s).val ≤ t.val.length → body s = ok x → (∃ r, x = .done r ∧ ¬ good r) ∨ ∃ p, scan.item t (pos s) = ok (some p) ∧
      (p.start = p.end ∧ (∃ r, x = .done r ∧ last s p.next r) ∨ p.start ≠ p.end ∧ ∃ s', x = .cont s' ∧ pos s' = p.next ∧ next s (word t p) s')) :
    ∀ (n : Nat) (s : S) (r : R), t.val.length-(pos s).val < n → (pos s).val ≤ t.val.length → loop body s = ok r → good r →
      ∃ ws s' e, Steps next s ws s' ∧ last s' e r ∧ (pos s).val < e.val ∧ e.val ≤ t.val.length ∧
        ∀ size, ∀ fuel ≥ n, ∀ fresh acc, readItems (readValue size (d+1) true) fuel fresh acc (raw (t.val.drop (pos s).val)) = .ok (.list (acc.reverse ++ ws.map .text),raw (t.val.drop e.val)) := by
  intro n
  induction n with
  | zero => intro s r h; omega
  | succ n ih =>
    intro s r small_ le run ok_
    rw [loop.eq_1] at run
    peel run with x bx
    rcases step s x le bx with ⟨r',rfl,bad⟩ | ⟨p,ip,⟨same_,r',rfl,l⟩ | ⟨ne,s',rfl,at_,nx⟩⟩
    · obtain rfl := ParseRun.same run; exact absurd ok_ bad
    · obtain rfl := ParseRun.same run
      rcases item_ok clean le ip with ⟨_,e1,e2,e3⟩ | ⟨lt,_⟩
      · refine ⟨[],s,p.next,rfl,l,e2,e3,fun size fuel big fresh acc => ?_⟩
        obtain ⟨fuel,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
        rw [readItems,blank_is (clean.drop _),e1,raw_cons,u93]
        simp
      · rw [same_] at lt; omega
    · simp only at run
      rcases item_ok clean le ip with ⟨e,_⟩ | ⟨lt,fits,head,stop,s1,goes,value⟩
      · exact absurd e ne
      have fits' : p.next.val ≤ t.val.length := by
        rcases goes with ⟨g,_⟩ | ⟨_,_,r',g⟩
        · exact g.2
        · have := room_ (s := [93#u8]) g (by simp); simp at this; omega
      have ahead_ : (pos s).val < p.next.val := by rcases goes with ⟨g,_⟩ | ⟨g,_⟩ <;> omega
      obtain ⟨ws,s2,e,st,la,e1,e2,lean⟩ := ih s' r (by rw [at_]; omega) (by rw [at_]; exact fits') run ok_
      refine ⟨word t p::ws,s2,e,⟨s',nx,st⟩,la,by rw [at_] at e1; omega,e2,fun size fuel big fresh acc => ?_⟩
      obtain ⟨fuel,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
      have lean := lean size fuel (by omega) false (.text (word t p)::acc)
      rw [at_] at lean
      rw [readItems,blank_is (clean.drop _)]
      have not_end : ∀ r', raw ((t.val.drop (pos s).val).dropWhile sep) ≠ 93::r' := by
        intro r' k
        cases l : (t.val.drop (pos s).val).dropWhile sep with
        | nil => rw [l] at k; cases k
        | cons b bs =>
          rw [l,raw_cons,← u93] at k
          injection k with k _
          exact head (by rw [l,toU_inj k]; rfl)
      split
      · rename_i k; exact absurd k (not_end _)
      rw [value]
      simp only [bind_ok_,blank_is (clean.drop _)]
      rcases goes with ⟨_,g⟩ | ⟨_,g,r',g'⟩
      · rw [g,raw_cons,u44]
        simp only
        rw [lean]
        simp
      · rw [g,g',raw_cons,u93]
        simp only
        rw [g'] at lean
        cases fuel with
        | zero => omega
        | succ fuel =>
          rw [readItems,blank_is (by rw [← g']; exact clean.drop _),List.dropWhile_cons] at lean
          simp only [show sep 93#u8 = false from by decide,Bool.false_eq_true,ite_false,raw_cons,u93] at lean
          simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at lean ⊢
          exact lean
#print axioms items_ok
end bald_macho_tbd_lines
