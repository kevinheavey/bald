import CliText
import LiteralText
import PeLinkOptions

/-! Words that both the Lean linker and Bald read: a `String` there, bytes here. -/
open Aeneas Aeneas.Std Result
open PeLink.Link (fields)
namespace WordText

/-- `a` holds the text `w`. -/
def Spells (a : Str) (w : String) : Prop := w.toByteArray.data.toList = a.val.map fun b => b.val.toUInt8

theorem byte_back (b : Std.U8) : b.val.toUInt8.toNat = b.val := Nat.mod_eq_of_lt (by scalar_tac)

private theorem back {l m : List Std.U8} (h : (l.map fun b => b.val.toUInt8) = m.map fun b => b.val.toUInt8) : l = m := by
  refine List.map_injective_iff.mpr (fun a b e => UScalar.eq_of_val_eq ?_) h
  rw [← byte_back a,← byte_back b]
  exact congrArg UInt8.toNat e

theorem Spells.literal (w : String) (h) : Spells (toStr w h) w := by
  unfold Spells
  rw [LiteralText.toStr_val,List.map_map]
  conv => lhs; rw [← List.map_id w.toByteArray.data.toList]
  exact List.map_congr_left fun b _ => UInt8.toNat_inj.mp (byte_back ⟨b.toBitVec⟩).symm

theorem Spells.same {a b : Str} {w : String} (h : Spells a w) (k : Spells b w) : a = b := Slice.ext a b (back (h.symm.trans k))

/-- The bytes of a text are those of its characters. -/
theorem bytes_chars (w : String) : w.toByteArray.data.toList = w.toList.flatMap String.utf8EncodeChar := by
  conv => lhs; rw [← String.ofList_toList (s := w)]
  rw [String.toByteArray_ofList,List.utf8Encode]
  simp

theorem small_char {c : Char} (h : c.toNat < 128) : String.utf8EncodeChar c = [c.toNat.toUInt8] := by
  have : c.val.toNat ≤ 127 := by change c.toNat ≤ 127; omega
  unfold String.utf8EncodeChar
  simp only [this,↓reduceIte]
  rfl

theorem large_char {c : Char} (h : 128 ≤ c.toNat) : ∀ b ∈ String.utf8EncodeChar c, 128 ≤ b.toNat := by
  intro u m
  have big : ¬ c.val.toNat ≤ 0x7f := by change ¬ c.toNat ≤ 127; omega
  simp only [String.utf8EncodeChar,big,ite_false] at m
  split at m
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> simp only [UInt8.toNat_ofNat'] <;> omega
  split at m <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  · rcases m with rfl | rfl | rfl <;> simp only [UInt8.toNat_ofNat'] <;> omega
  · rcases m with rfl | rfl | rfl | rfl <;> simp only [UInt8.toNat_ofNat'] <;> omega

/-- An ASCII character that a text does not have is not among its bytes either. -/
theorem byte_absent {cs : List Char} {c : Char} (small : c.toNat < 128) (no : c ∉ cs) : c.toNat.toUInt8 ∉ cs.flatMap String.utf8EncodeChar := by
  intro m
  obtain ⟨d,mem,m⟩ := List.mem_flatMap.mp m
  have value : c.toNat.toUInt8.toNat = c.toNat := Nat.mod_eq_of_lt (by omega)
  by_cases low : d.toNat < 128
  · rw [small_char low,List.mem_singleton] at m
    have := congrArg UInt8.toNat m
    rw [value,show d.toNat.toUInt8.toNat = d.toNat from Nat.mod_eq_of_lt (by omega)] at this
    exact no (Char.toNat_inj.mp this ▸ mem)
  · have := large_char (by omega) _ m
    omega

/-! ### Splitting -/

private theorem unmapped {a : List Std.U8} {l r : List UInt8} (h : l ++ r = a.map fun b => b.val.toUInt8) :
    ∃ x y, a = x ++ y ∧ l = x.map (fun b => b.val.toUInt8) ∧ r = y.map fun b => b.val.toUInt8 := by
  obtain ⟨x,y,e,rfl,rfl⟩ := List.append_eq_map_iff.mp h
  exact ⟨x,y,e,rfl,rfl⟩

/-- **`split_once` at an ASCII character.** -/
theorem split_once {a : Str} {w : String} (t : Spells a w) {c : Char} {b : Std.U8} (byte : core.str.pattern.character c = [b])
    (value : b.val = c.toNat) (small : c.toNat < 128) :
    (c ∉ w.toList → core.str.Str.split_once core.str.pattern.PatternChar a c = ok none) ∧
    ∀ l r, w.toList = l ++ c :: r → c ∉ l → ∃ x y, core.str.Str.split_once core.str.pattern.PatternChar a c = ok (some (x,y)) ∧
      Spells x (String.ofList l) ∧ Spells y (String.ofList r) := by
  obtain ⟨v,run,is⟩ := CliText.split a c b byte
  have one : b.val.toUInt8 = c.toNat.toUInt8 := by rw [value]
  have member (x : List Std.U8) : b ∈ x ↔ c.toNat.toUInt8 ∈ x.map fun b => b.val.toUInt8 := by
    rw [← one]
    refine ⟨fun m => List.mem_map_of_mem m,fun m => ?_⟩
    obtain ⟨d,m,e⟩ := List.mem_map.mp m
    have := congrArg UInt8.toNat e
    rw [byte_back,byte_back] at this
    exact UScalar.eq_of_val_eq this ▸ m
  have raw := t
  unfold Spells at raw
  rw [bytes_chars] at raw
  constructor
  · intro no
    have : b ∉ CliText.bytes a := by
      rw [member,← raw]; exact byte_absent small no
    rw [run]
    unfold CliText.partition at is
    rw [ite_eq_right this] at is
    cases v with
    | none => rfl
    | some => cases is
  · intro l r e no
    rw [e,List.flatMap_append,List.flatMap_cons,small_char small] at raw
    obtain ⟨x,y,cut,hx,hy⟩ := unmapped raw
    cases y with
    | nil => cases hy
    | cons d y =>
      rw [List.map_cons,List.singleton_append,List.cons.injEq] at hy
      have hd : d = b := by
        have := congrArg UInt8.toNat hy.1
        rw [← one,byte_back,byte_back] at this
        exact (UScalar.eq_of_val_eq this).symm
      subst hd
      have clean : d ∉ x := by rw [member,← hx]; exact byte_absent small no
      have has : d ∈ CliText.bytes a := by change d ∈ a.val; rw [cut]; simp
      have front : (CliText.bytes a).takeWhile (· != d) = x ∧ (CliText.bytes a).dropWhile (· != d) = d :: y := by
        change a.val.takeWhile _ = x ∧ a.val.dropWhile _ = _
        have all : ∀ z ∈ x, (z != d) = true := fun z m => by simp only [bne_iff_ne]; rintro rfl; exact clean m
        rw [cut,List.takeWhile_append_of_pos all,List.dropWhile_append_of_pos all]
        simp
      unfold CliText.partition at is
      rw [ite_eq_left has,front.1,front.2] at is
      cases v with
      | none => cases is
      | some p =>
        obtain ⟨p,q⟩ := p
        simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,List.drop_succ_cons,List.drop_zero] at is
        refine ⟨p,q,run,?_,?_⟩
        · unfold Spells; rw [bytes_chars,String.toList_ofList,hx]; exact congrArg _ is.1.symm
        · unfold Spells; rw [bytes_chars,String.toList_ofList,hy.2]; exact congrArg _ is.2.symm

private theorem first_of {c : Char} : ∀ {cs : List Char}, c ∈ cs → ∃ l r, cs = l ++ c :: r ∧ c ∉ l
  | d :: cs, m => by
    by_cases e : c = d
    · subst e; exact ⟨[],cs,rfl,by simp⟩
    · obtain ⟨l,r,rfl,no⟩ := first_of ((List.mem_cons.mp m).resolve_left e)
      exact ⟨d :: l,r,rfl,by simp [e,no]⟩

private theorem apart {l : List Char} {c : Char} (no : c ∉ l) : ∀ x ∈ l, (x == c) = false :=
  fun _ m => beq_eq_false_iff_ne.mpr fun e => no (e ▸ m)

private theorem splits {l r : List Char} {c : Char} (no : c ∉ l) : (l ++ c :: r).splitOn c = l :: r.splitOn c := by
  rw [List.splitOn_eq_splitOnP,List.splitOnP_append_cons_of_forall_mem (apart no) c (by simp),List.splitOn_eq_splitOnP]

/-- One part means that the character does not occur, and two that it occurs once. -/
theorem fields_one {w x : String} {c : Char} (h : fields w c = [x]) : c ∉ w.toList ∧ x = w := by
  unfold fields at h
  by_cases m : c ∈ w.toList
  · obtain ⟨l,r,e,no⟩ := first_of m
    rw [e,splits no] at h
    have := List.splitOn_ne_nil c r
    cases q : r.splitOn c <;> simp_all
  · rw [List.splitOn_eq_splitOnP,List.splitOnP_eq_singleton (apart m)] at h
    simp only [List.map_cons,List.map_nil,String.ofList_toList,List.cons.injEq,and_true] at h
    exact ⟨m,h.symm⟩

theorem fields_two {w x y : String} {c : Char} (h : fields w c = [x,y]) : w.toList = x.toList ++ c :: y.toList ∧ c ∉ x.toList ∧ c ∉ y.toList := by
  by_cases m : c ∈ w.toList
  · obtain ⟨l,r,e,no⟩ := first_of m
    unfold fields at h
    rw [e,splits no,List.map_cons,List.cons.injEq] at h
    have one : fields (String.ofList r) c = [y] := by unfold fields; rw [String.toList_ofList]; exact h.2
    obtain ⟨no',is⟩ := fields_one one
    rw [String.toList_ofList] at no'
    rw [is,← h.1,String.toList_ofList,String.toList_ofList]
    exact ⟨e,no,no'⟩
  · unfold fields at h
    rw [List.splitOn_eq_splitOnP,List.splitOnP_eq_singleton (apart m)] at h
    cases h

/-! ### Case -/

private theorem lower_char (c : Char) : String.utf8EncodeChar c.toLower =
    (String.utf8EncodeChar c).map fun b => (core.str.lowerAscii (⟨b.toBitVec⟩ : Std.U8)).toUInt8 := by
  by_cases small : c.toNat < 128
  · have table : ∀ n : Fin 128, String.utf8EncodeChar (Char.ofNat n.val).toLower =
        (String.utf8EncodeChar (Char.ofNat n.val)).map fun b => (core.str.lowerAscii (⟨b.toBitVec⟩ : Std.U8)).toUInt8 := by decide +kernel
    have := table ⟨c.toNat,small⟩
    simpa using this
  · have same : c.toLower = c := by
      unfold Char.toLower
      rw [dite_eq_right]
      intro h
      have := h.2
      have : c.toNat ≤ 90 := by simpa [UInt32.le_iff_toNat_le] using this
      omega
    rw [same]
    conv => lhs; rw [← List.map_id (String.utf8EncodeChar c)]
    refine List.map_congr_left fun b m => ?_
    have big := large_char (by omega) b m
    have value : (⟨b.toBitVec⟩ : Std.U8).val = b.toNat := rfl
    refine UInt8.toNat_inj.mp ?_
    unfold core.str.lowerAscii
    rw [value,ite_eq_right (by omega)]
    simp

/-- Both programs make a text lower case in the same way. -/
theorem Spells.lower {a : Str} {w : String} (t : Spells a w) :
    w.toLower.toByteArray.data.toList.map UInt8.toNat = (Slice.val a).map core.str.lowerAscii := by
  have chars : w.toLower.toList = w.toList.map Char.toLower := by simp [String.toLower]
  have step : ∀ cs : List Char, (cs.map Char.toLower).flatMap String.utf8EncodeChar =
      (cs.flatMap String.utf8EncodeChar).map fun b => (core.str.lowerAscii (⟨b.toBitVec⟩ : Std.U8)).toUInt8 := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.map_append,ih,lower_char]
  rw [bytes_chars,chars,step,← bytes_chars,t,List.map_map,List.map_map]
  refine List.map_congr_left fun b _ => ?_
  have same : (⟨(b.val.toUInt8).toBitVec⟩ : Std.U8) = b := UScalar.eq_of_val_eq (byte_back b)
  simp only [Function.comp_def,same]
  refine Nat.mod_eq_of_lt ?_
  unfold core.str.lowerAscii
  split <;> scalar_tac

/-- A word that is `lit` in lower case. -/
theorem Spells.is_lower {a : Str} {w lit : String} (t : Spells a w) (h) (e : w.toLower = lit) :
    (Slice.val a).map core.str.lowerAscii = (Slice.val (toStr lit h)).map (·.val) := by
  subst e
  rw [← t.lower,LiteralText.toStr_val,List.map_map]
  rfl

/-- Comparing without case with a word in lower case. -/
theorem Spells.ignoring {a : Str} {w lit : String} (t : Spells a w) (h) (plain : lit.toLower = lit) :
    core.str.Str.eq_ignore_ascii_case a (toStr lit h) = ok (decide (w.toLower = lit)) := by
  have other := (Spells.literal lit h).lower
  rw [plain] at other
  unfold core.str.Str.eq_ignore_ascii_case
  rw [← t.lower,← other]
  congr 1
  refine decide_eq_decide.mpr ⟨fun e => ?_,fun e => by rw [e]⟩
  have e := List.map_injective_iff.mpr (fun a b h => UInt8.toNat_inj.mp h) e
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp e))

/-! ### Numbers -/

/-- The bytes of an ASCII text are its characters. -/
theorem Spells.codes {a : Str} {w : String} (t : Spells a w) (small : ∀ c ∈ w.toList, c.toNat < 128) :
    (Slice.val a).map UScalar.val = w.toList.map Char.toNat := by
  have one : ∀ cs : List Char, (∀ c ∈ cs, c.toNat < 128) → cs.flatMap String.utf8EncodeChar = cs.map (·.toNat.toUInt8) := by
    intro cs small
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.flatMap_cons,small_char (small c (by simp)),ih fun d m => small d (by simp [m])]; rfl
  have t' := t
  unfold Spells at t'
  rw [bytes_chars,one _ small] at t'
  have both := congrArg (List.map UInt8.toNat) t'
  simp only [List.map_map,Function.comp_def,byte_back] at both
  rw [← both]
  exact List.map_congr_left fun c m => Nat.mod_eq_of_lt (Nat.lt_trans (small c m) (by decide))

open PeLink.Link (digitOf inBase) in
theorem digit_same {c : Char} {d : Nat} (h : digitOf c = some d) : c.toNat < 128 ∧ (d < 36 → core.num.radix.digit c.toNat = d) := by
  have small : c.toNat < 128 := by
    unfold digitOf at h
    refine Decidable.byContradiction fun big => ?_
    have no (e : Char) (low : e.toNat < 128) : ¬ c ≤ e := fun le => by
      have : c.toNat ≤ e.toNat := UInt32.le_iff_toNat_le.mp le
      omega
    simp [no '9' (by decide),no 'f' (by decide),no 'F' (by decide)] at h
  refine ⟨small,fun _ => ?_⟩
  have table : ∀ n : Fin 128, ∀ d : Fin 36, digitOf (Char.ofNat n.val) = some d.val → core.num.radix.digit n.val = d.val := by decide +kernel
  exact table ⟨c.toNat,small⟩ ⟨d,by assumption⟩ (by simpa using h)

open PeLink.Link (digitOf inBase) in
theorem inBase_value {b n : Nat} (top : b ≤ 36) {cs : List Char} (h : inBase b cs = some n) :
    cs ≠ [] ∧ (∀ c ∈ cs, c.toNat < 128) ∧ core.num.radix.value b 0 (cs.map Char.toNat) = some n := by
  unfold inBase at h
  split at h
  · cases h
  rename_i full
  refine ⟨by rintro rfl; simp at full,?_⟩
  have run : ∀ (cs : List Char) (a : Nat), cs.foldlM (fun n c => (digitOf c).bind fun d => if d < b then some (n*b+d) else none) a = some n →
      (∀ c ∈ cs, c.toNat < 128) ∧ core.num.radix.value b a (cs.map Char.toNat) = some n := by
    intro cs
    induction cs with
    | nil => intro a h; exact ⟨by simp,h⟩
    | cons c cs ih =>
      intro a h
      rw [List.foldlM_cons] at h
      cases e : digitOf c with
      | none => simp [e] at h
      | some d =>
        rw [e,Option.bind_some] at h
        by_cases low : d < b
        · rw [ite_eq_left low] at h
          obtain ⟨s1,s2⟩ := ih _ h
          obtain ⟨small,same⟩ := digit_same e
          refine ⟨List.forall_mem_cons.mpr ⟨small,s1⟩,?_⟩
          rw [List.map_cons,core.num.radix.value,same (by omega),ite_eq_left low]
          exact s2
        · rw [ite_eq_right low] at h; cases h
  exact run cs 0 h

open PeLink.Link (digitOf inBase) in
theorem inBase_digits {b n : Nat} {cs : List Char} (h : inBase b cs = some n) : ∀ c ∈ cs, (digitOf c).isSome := by
  unfold inBase at h
  split at h
  · cases h
  have run : ∀ (cs : List Char) (a : Nat), cs.foldlM (fun n c => (digitOf c).bind fun d => if d < b then some (n*b+d) else none) a = some n →
      ∀ c ∈ cs, (digitOf c).isSome := by
    intro cs
    induction cs with
    | nil => intro a _ c m; cases m
    | cons c cs ih =>
      intro a h
      rw [List.foldlM_cons] at h
      cases e : digitOf c with
      | none => simp [e] at h
      | some d =>
        rw [e,Option.bind_some] at h
        by_cases low : d < b
        · rw [ite_eq_left low] at h
          exact List.forall_mem_cons.mpr ⟨by rw [e]; rfl,ih _ h⟩
        · rw [ite_eq_right low] at h; cases h
  exact run cs 0 h

/-- No number has a comma. -/
theorem number_comma {w : String} {n : Nat} (h : PeLink.Link.number w = .ok n) : ',' ∉ w.toList := by
  unfold PeLink.Link.number at h
  dsimp only at h
  split at h
  case h_2 => cases h
  rename_i found
  intro m
  split at found
  · rename_i e; rw [e] at m; have := inBase_digits found ','; simp at m; exact absurd (this m) (by decide)
  · rename_i e; rw [e] at m; have := inBase_digits found ','; simp at m; exact absurd (this m) (by decide)
  · rename_i e; rw [e] at m; have := inBase_digits found ','; simp at m; exact absurd (this (by simpa using m)) (by decide)
  · exact absurd (inBase_digits found ',' m) (by decide)

end WordText
