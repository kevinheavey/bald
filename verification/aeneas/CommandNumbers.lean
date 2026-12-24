import CommandRead
import CliText

/-! Numbers in options: Bald's `number` and `address` read what the reference reads. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandRead core.num.radix
namespace CommandNumbers

abbrev hexes : List Char := "0123456789abcdef".toList

/-- A digit has the same value in both programs. -/
theorem digit_same {c : Char} (h : hexes.idxOf c.toLower < 16) : c.toNat < 128 ∧ digit c.toNat = hexes.idxOf c.toLower := by
  have small : c.toNat < 128 := by
    by_contra big
    have same : c.toLower = c := by
      unfold Char.toLower
      rw [dite_eq_right]
      rintro ⟨_,top⟩
      have : c.val.toNat ≤ 90 := top
      change ¬c.val.toNat < 128 at big
      omega
    rw [same] at h
    have member : c ∈ hexes := List.idxOf_lt_length_iff.mp h
    simp only [hexes,show "0123456789abcdef".toList = ['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f'] by
      decide +kernel,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact big (by decide)
  have table : (List.range 128).all (fun n => !(hexes.idxOf (Char.ofNat n).toLower < 16) ||
      digit n == hexes.idxOf (Char.ofNat n).toLower) = true := by decide +kernel
  have row := List.all_eq_true.mp table c.toNat (List.mem_range.mpr small)
  rw [Char.ofNat_toNat] at row
  exact ⟨small,by simpa [h] using row⟩

/-- The loop of `number`, for a body that adds one digit or fails. -/
theorem loop_value {base : Nat} (top : base ≤ 16) {f : Char → Nat → LinkObjects.ResultOf (ForInStep Nat)}
    (step : ∀ c v r, f c v = .ok r → hexes.idxOf c.toLower < base ∧ v * base + hexes.idxOf c.toLower < 2^64 ∧
      r = .yield (v * base + hexes.idxOf c.toLower)) : ∀ {cs : List Char} {v n : Nat}, v < 2^64 → forIn cs v f = .ok n →
    value base v (cs.map Char.toNat) = some n ∧ (∀ c ∈ cs, c.toNat < 128) ∧ n < 2^64 := by
  intro cs
  induction cs with
  | nil => intro v n small h; cases h; exact ⟨rfl,nofun,small⟩
  | cons c cs ih =>
    intro v n small h
    rw [List.forIn_cons] at h
    obtain ⟨r,first,h⟩ := CommandOptions.then_ok h
    obtain ⟨good,fits,rfl⟩ := step c v r first
    obtain ⟨one,two,three⟩ := ih fits h
    obtain ⟨ascii,same⟩ := digit_same (c := c) (by omega)
    refine ⟨?_,by simpa using ⟨ascii,two⟩,three⟩
    rw [List.map_cons,value,same,ite_eq_left good]
    exact one

/-- The body of the loop does so. -/
local macro "adds" : tactic => `(tactic| (
  intro c v r e
  simp only [ge_iff_le] at e
  repeat' split at e
  all_goals first
    | (cases e; done)
    | (cases e; exact ⟨by simp only [hexes]; omega,by simp only [hexes]; omega,rfl⟩)))

theorem hex_text {s x : String} {n : Nat} (form : s = "0x" ++ x ∨ s = "0X" ++ x) (h : numeral s = .ok n) :
    value 16 0 (x.toList.map Char.toNat) = some n ∧ (∀ c ∈ x.toList, c.toNat < 128) ∧ n < 2^64 ∧ x ≠ "" := by
  have start : (s.startsWith "0x" || s.startsWith "0X") = true := by
    rcases form with rfl | rfl <;> simp [String.startsWith_string_iff]
  have rest : (s.drop 2).toString = x := by
    rcases form with rfl | rfl <;> exact String.toList_inj.mp (by simp)
  unfold numeral at h
  simp only [start,rest,↓reduceIte,Bool.not_true,Bool.false_and,Bool.or_false] at h
  by_cases e : x.isEmpty = true
  · simp only [e,↓reduceIte] at h; cases h
  simp only [e,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨m,h,e'⟩ := CommandOptions.then_ok h
  cases e'
  obtain ⟨one,two,three⟩ := loop_value (base := 16) (by decide) (by adds) (by decide : 0 < 2^64) h
  exact ⟨one,two,three,by rintro rfl; exact e rfl⟩

theorem decimal_text {s : String} {n : Nat} (form : (s.startsWith "0x" || s.startsWith "0X") = false) (h : numeral s = .ok n) :
    value 10 0 (s.toList.map Char.toNat) = some n ∧ (∀ c ∈ s.toList, c.toNat < 128) ∧ n < 2^64 ∧ s ≠ "" ∧
      (s.startsWith "0" = true → s.length ≤ 1) := by
  unfold numeral at h
  simp only [form,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_and] at h
  by_cases e : (s.isEmpty || decide (s.length > 1) && s.startsWith "0") = true
  · simp only [e,↓reduceIte] at h; cases h
  simp only [e,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨m,h,e'⟩ := CommandOptions.then_ok h
  cases e'
  obtain ⟨one,two,three⟩ := loop_value (base := 10) (by decide) (by adds) (by decide : 0 < 2^64) h
  refine ⟨one,two,three,by rintro rfl; exact e rfl,fun zero => ?_⟩
  by_contra long
  exact e (by simp [zero]; omega)

/-- The bytes of an ASCII text are its characters. -/
theorem ascii_bytes {cs : List Char} (small : ∀ c ∈ cs, c.toNat < 128) :
    (String.ofList cs).toByteArray.data.toList = cs.map (·.toNat.toUInt8) := by
  have one : ∀ c : Char, c.toNat < 128 → String.utf8EncodeChar c = [c.toNat.toUInt8] := by
    intro c h
    have : c.val.toNat ≤ 127 := by change c.toNat ≤ 127; omega
    unfold String.utf8EncodeChar
    simp only [this,↓reduceIte]
    rfl
  rw [String.toByteArray_ofList,List.utf8Encode]
  simp only [List.data_toByteArray,List.toList_toArray]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,one c (small c List.mem_cons_self),ih fun d m => small d (List.mem_cons_of_mem _ m)]
    rfl

theorem text_values {a : Str} {w : String} (t : Text a w) (small : ∀ c ∈ w.toList, c.toNat < 128) :
    a.val.map UScalar.val = w.toList.map Char.toNat := by
  have b := t.bytes
  rw [← String.ofList_toList (s := w),ascii_bytes small] at b
  have back : ∀ x : Std.U8, x.val.toUInt8.toNat = x.val := fun x => Nat.mod_eq_of_lt (by scalar_tac)
  have both := congrArg (List.map UInt8.toNat) b
  simp only [List.map_map,Function.comp_def,back] at both
  rw [← both]
  refine List.map_congr_left fun c m => ?_
  exact Nat.mod_eq_of_lt (Nat.lt_trans (small c m) (by decide))

/-- Bald reads the same digits. -/
theorem digits_ok {a : Str} {w : String} {n : Nat} {r : Std.U32} (t : Text a w) (radix : 2 ≤ r.val ∧ r.val ≤ 16)
    (h : value r.val 0 (w.toList.map Char.toNat) = some n) (small : ∀ c ∈ w.toList, c.toNat < 128) (fits : n < 2^64)
    (some_ : w ≠ "") : ∃ v : Std.U64, bald_args_tables.number.digits a r = ok (some v) ∧ v.val = n := by
  have values := text_values t small
  rw [← values] at h
  have full : a.val ≠ [] := by
    intro no
    rw [no] at values
    exact some_ (String.toList_inj.mp (List.map_eq_nil_iff.mp values.symm))
  obtain ⟨b,rest,shape⟩ := List.exists_cons_of_ne_nil full
  have plus : b.val ≠ 43 := by
    intro is
    rw [shape,List.map_cons,value,is] at h
    simp only [show digit 43 = 36 from rfl,show ¬36 < r.val by omega,↓reduceIte] at h
    cases h
  refine ⟨UScalar.ofNatCore n fits,?_,UScalar.ofNatCore_val_eq ..⟩
  have start : core.str.Str.starts_with core.str.pattern.PatternChar a '+' = ok false := by
    rw [CliText.startsChar,show core.str.pattern.character '+' = [43#u8] by decide +kernel]
    have : (43#u8 : Std.U8) ≠ b := by rintro rfl; exact plus rfl
    simp [CliText.bytes,shape,List.isPrefixOf,this]
  have read : unsigned r.val (a.val.map UScalar.val) = .Ok (UScalar.ofNatCore n fits) := by
    have loop := (accumulate_iff r.val (by omega) 0#u64 (UScalar.ofNatCore n fits) (a.val.map UScalar.val)).mpr
      (by simpa [UScalar.ofNatCore_val_eq] using h)
    rw [shape,List.map_cons] at loop ⊢
    unfold unsigned
    split
    · rename_i e; cases e
    · rename_i e; exact (plus (List.cons.inj e).1).elim
    · rename_i e; exact (plus (List.cons.inj e).1).elim
    · exact loop
  unfold bald_args_tables.number.digits
  simp only [start,bind_ok,Bool.false_eq_true,↓reduceIte,core.num.U64.from_str_radix,radix.1,
    show r.val ≤ 36 by omega,and_self,read]
  rfl

theorem strip_eq (a p : Str) : core.str.Str.strip_prefix core.str.pattern.PatternStr a p =
    ok (if p.val.isPrefixOf a.val then some (Str.dropBytes a p.val.length) else none) := by
  simp only [core.str.Str.strip_prefix,core.str.pattern.width,List.find?_cons,List.find?_nil]
  cases p.val.isPrefixOf a.val <;> rfl

/-- What follows a short text at the start of a word. -/
theorem stripped {a : Str} {w x : String} (short : w.toByteArray.size ≤ U32.max) (t : Text a (w ++ x)) :
    ∃ v, core.str.Str.strip_prefix core.str.pattern.PatternStr a (str w) = ok (some v) ∧ Text v x := by
  have b := t.bytes
  rw [String.toByteArray_append,ByteArray.data_append,Array.toList_append] at b
  obtain ⟨l,r,e,el,er⟩ := List.map_eq_append_iff.mp b.symm
  have el : l = (str w).val := List.map_injective_iff.mpr (fun _ _ => byte) (el.trans (text_str short).bytes)
  subst el
  have rest : (Str.dropBytes a (str w).val.length).val = r := by
    rw [Str.dropBytes,Slice.from_val,e,List.drop_left]
  refine ⟨_,?_,text_of_bytes (by rw [rest]; exact er)⟩
  rw [strip_eq,ite_eq_left (List.isPrefixOf_iff_prefix.mpr ⟨r,e.symm⟩)]

theorem marks_ : (str "0x").val = [48#u8,120#u8] ∧ (str "0X").val = [48#u8,88#u8] := by
  rw [str_lit (by decide +kernel),str_lit (by decide +kernel)]
  decide +kernel

theorem hexadecimal_none {a : Str} {w : String} {base n : Nat} (t : Text a w) (h : value base 0 (w.toList.map Char.toNat) = some n)
    (top : base ≤ 16) (small : ∀ c ∈ w.toList, c.toNat < 128) : bald_args_tables.number.hexadecimal a = ok none := by
  rw [← text_values t small] at h
  have no {b : Std.U8} (x : digit b.val = 33) : ([48#u8,b] : List Std.U8).isPrefixOf a.val = false := by
    rw [Bool.eq_false_iff]
    intro front
    obtain ⟨r,e⟩ := List.isPrefixOf_iff_prefix.mp front
    rw [← e] at h
    simp only [List.cons_append,List.nil_append,List.map_cons,value,x,show ¬33 < base by omega,↓reduceIte] at h
    split at h <;> cases h
  simp only [bald_args_tables.number.hexadecimal,toStr_str,strip_eq,marks_.1,marks_.2,no (b := 120#u8) rfl,
    no (b := 88#u8) rfl,Bool.false_eq_true,↓reduceIte,bind_ok]

theorem hexadecimal_some {a : Str} {w x : String} (form : w = "0x" ++ x ∨ w = "0X" ++ x) (t : Text a w) :
    ∃ v, bald_args_tables.number.hexadecimal a = ok (some v) ∧ Text v x := by
  have max : 64 ≤ U32.max := by rw [U32.max_eq]; omega
  rcases form with rfl | rfl
  · obtain ⟨v,e,tv⟩ := stripped (Nat.le_trans (by decide +kernel) max) t
    exact ⟨v,by simp only [bald_args_tables.number.hexadecimal,toStr_str,e,bind_ok],tv⟩
  · obtain ⟨v,e,tv⟩ := stripped (Nat.le_trans (by decide +kernel) max) t
    refine ⟨v,?_,tv⟩
    have front := e
    rw [strip_eq,marks_.2] at front
    have other : ([48#u8,120#u8] : List Std.U8).isPrefixOf a.val = false := by
      rw [Bool.eq_false_iff]
      intro p
      have q : ([48#u8,88#u8] : List Std.U8).isPrefixOf a.val = true := by
        by_contra no
        simp [no] at front
      obtain ⟨r,e1⟩ := List.isPrefixOf_iff_prefix.mp p
      obtain ⟨s,e2⟩ := List.isPrefixOf_iff_prefix.mp q
      rw [← e1] at e2
      simp at e2
    simp only [bald_args_tables.number.hexadecimal,toStr_str,strip_eq (p := str "0x"),marks_.1,other,Bool.false_eq_true,
      ↓reduceIte,bind_ok,e]

theorem prefixed {w : String} (h : (w.startsWith "0x" || w.startsWith "0X") = true) : ∃ x, w = "0x" ++ x ∨ w = "0X" ++ x := by
  simp only [Bool.or_eq_true,String.startsWith_string_iff] at h
  rcases h with ⟨r,e⟩ | ⟨r,e⟩
  · exact ⟨String.ofList r,.inl (String.toList_inj.mp (by simp [← e]))⟩
  · exact ⟨String.ofList r,.inr (String.toList_inj.mp (by simp [← e]))⟩

/-- **Numbers.** Bald reads every number that the reference accepts. -/
theorem number_ok {a : Str} {w : String} {n : Nat} (t : Text a w) (h : numeral w = .ok n) :
    ∃ v : Std.U64, bald_args_tables.number.number a = ok (some v) ∧ v.val = n := by
  cases form : w.startsWith "0x" || w.startsWith "0X" with
  | true =>
    obtain ⟨x,form⟩ := prefixed form
    obtain ⟨one,small,fits,full⟩ := hex_text form h
    obtain ⟨v,e,tv⟩ := hexadecimal_some form t
    obtain ⟨u,read,same⟩ := digits_ok (r := 16#u32) tv (by decide) one small fits full
    exact ⟨u,by simp only [bald_args_tables.number.number,e,bind_ok,read],same⟩
  | false =>
    obtain ⟨one,small,fits,full,zero⟩ := decimal_text form h
    obtain ⟨u,read,same⟩ := digits_ok (r := 10#u32) t (by decide) one small fits full
    refine ⟨u,?_,same⟩
    have start : core.str.Str.starts_with core.str.pattern.PatternChar a '0' = ok (([48#u8] : List Std.U8).isPrefixOf a.val) := by
      rw [CliText.startsChar,show core.str.pattern.character '0' = [48#u8] by decide +kernel]
    simp only [bald_args_tables.number.number,hexadecimal_none t one (by decide) small,bind_ok,start]
    cases first : ([48#u8] : List Std.U8).isPrefixOf a.val with
    | false => simp only [Bool.false_eq_true,↓reduceIte,read]
    | true =>
      obtain ⟨r,e⟩ := List.isPrefixOf_iff_prefix.mp first
      have values := text_values t small
      rw [← e] at values
      cases l : w.toList with
      | nil => rw [l] at values; simp at values
      | cons c cs =>
        rw [l] at values
        simp only [List.singleton_append,List.map_cons,List.cons.injEq] at values
        obtain rfl : c = '0' := Char.toNat_inj.mp values.1.symm
        have len := zero (by rw [String.startsWith_string_iff,l]; exact ⟨cs,rfl⟩)
        rw [← String.length_toList,l,List.length_cons] at len
        obtain rfl : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
        obtain rfl : w = "0" := String.toList_inj.mp l
        have is : a = str "0" := t.eq (text_str (by rw [U32.max_eq]; decide +kernel))
        have same_ : core.cmp.impls.PartialEqShared.ne core.cmp.PartialEqStr a (toStr "0") = ok false := by
          rw [toStr_str,← is]
          simp [core.cmp.impls.PartialEqShared.ne]
        simp only [↓reduceIte,same_,bind_ok,Bool.false_eq_true,read]

theorem address_ok {a : Str} {w : String} {n : Nat} (t : Text a w) (h : hexadecimal w = .ok n) :
    ∃ v : Std.U64, bald_args_tables.number.address a = ok (some v) ∧ v.val = n := by
  unfold hexadecimal at h
  cases form : w.startsWith "0x" || w.startsWith "0X" with
  | true =>
    simp only [form,↓reduceIte] at h
    obtain ⟨x,form⟩ := prefixed form
    obtain ⟨one,small,fits,full⟩ := hex_text form h
    obtain ⟨v,e,tv⟩ := hexadecimal_some form t
    obtain ⟨u,read,same⟩ := digits_ok (r := 16#u32) tv (by decide) one small fits full
    exact ⟨u,by simp only [bald_args_tables.number.address,e,bind_ok,core.option.Option.unwrap_or,lift,read],same⟩
  | false =>
    simp only [form,Bool.false_eq_true,↓reduceIte] at h
    obtain ⟨one,small,fits,full⟩ := hex_text (.inl rfl) h
    obtain ⟨u,read,same⟩ := digits_ok (r := 16#u32) t (by decide) one small fits full
    exact ⟨u,by simp only [bald_args_tables.number.address,hexadecimal_none t one (by decide) small,bind_ok,
      core.option.Option.unwrap_or,lift,read],same⟩

#print axioms number_ok
#print axioms address_ok
end CommandNumbers
