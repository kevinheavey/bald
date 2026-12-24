import ArgsValues

/-! The operand of `-Ttext`, `--section-start` and the like: a hexadecimal address. -/
open Aeneas Aeneas.Std Result
open core.str.pattern core.num.radix
namespace bald_args_values
set_option linter.unusedSimpArgs false
attribute [local implicit_reducible] Str

abbrev Bytes := List Std.U8

/-- The number that hexadecimal digits spell, however large. No digits spell nothing. -/
def hex (digits : Bytes) : Option Nat := if digits = [] then none else value 16 0 (digits.map (·.val))

def after (literal text : Bytes) : Option Bytes := if literal <+: text then some (text.drop literal.length) else none

/-- C's `isspace`. -/
def space (b : Std.U8) : Bool := b.val = 32 || (9 ≤ b.val && b.val ≤ 13)

/-- LLD takes digits after an optional `0x`, up to 64 bits. -/
def lldAddress (text : Bytes) : Option Nat :=
  (hex ((after [48#u8,120#u8] text).getD text)).bind fun n => if n < 2 ^ 64 then some n else none

/-- GNU ld calls `strtoull`: space, a sign, `0x` in either case and digits. A value that is too large becomes the
largest one, and a minus sign negates any other in 64 bits. Nothing at all is zero, and nothing may follow. -/
def gnuAddress (text : Bytes) : Option Nat :=
  if text = [] then some 0 else
  let body := text.dropWhile space
  let (negative,body) := match body with
    | b :: rest => if b = 45#u8 then (true,rest) else if b = 43#u8 then (false,rest) else (false,body)
    | [] => (false,body)
  let digits := ((after [48#u8,120#u8] body).or (after [48#u8,88#u8] body)).getD body
  (hex digits).map fun n => if 2 ^ 64 ≤ n then 2 ^ 64 - 1 else if negative then (2 ^ 64 - n) % 2 ^ 64 else n

private theorem trimmed (text : Str) : ∃ body, core.str.Str.trim_start_matches (PatternArrayChar 6#usize) text
    (Array.make 6#usize [' ','\t','\n','\r','\x0b','\x0c']) = ok body ∧ Slice.val body = (Slice.val text).dropWhile space := by
  have literals : (PatternArrayChar 6#usize).literals (Array.make 6#usize [' ','\t','\n','\r','\x0b','\x0c']) =
      [[32#u8],[9#u8],[10#u8],[13#u8],[11#u8],[12#u8]] := by
    simp [PatternArrayChar,Array.make]
    decide +kernel
  have cut : ∀ l : Bytes, l.drop (skip [[32#u8],[9#u8],[10#u8],[13#u8],[11#u8],[12#u8]] l) = l.dropWhile space := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      have one : width [[32#u8],[9#u8],[10#u8],[13#u8],[11#u8],[12#u8]] (b :: l) = if space b then some 1 else none := by
        by_cases h1 : b = 32#u8
        · subst h1; simp [width,List.find?_cons,space]
        by_cases h2 : b = 9#u8
        · subst h2; simp [width,List.find?_cons,space]
        by_cases h3 : b = 10#u8
        · subst h3; simp [width,List.find?_cons,space]
        by_cases h4 : b = 13#u8
        · subst h4; simp [width,List.find?_cons,space]
        by_cases h5 : b = 11#u8
        · subst h5; simp [width,List.find?_cons,space]
        by_cases h6 : b = 12#u8
        · subst h6; simp [width,List.find?_cons,space]
        have not_ : space b = false := by
          simp only [space,Bool.or_eq_false_iff,decide_eq_false_iff_not,Bool.and_eq_false_iff]
          constructor <;> scalar_tac
        simp [width,List.find?_cons,not_,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h5,Ne.symm h6]
      cases h : space b <;> simp [skip,one,h,ih,List.dropWhile]
  refine ⟨_,by unfold core.str.Str.trim_start_matches; rfl,?_⟩
  rw [literals]
  simp [Str.dropBytes,cut]

private theorem stripped (text literal : Str) : ∃ r, core.str.Str.strip_prefix PatternStr text literal = ok r ∧
    r.map Slice.val = after (Slice.val literal) (Slice.val text) := by
  by_cases h : Slice.val literal <+: Slice.val text
  · have t : (Slice.val literal).isPrefixOf (Slice.val text) = true := List.isPrefixOf_iff_prefix.mpr h
    exact ⟨some (Str.dropBytes text (Slice.val literal).length),by simp [core.str.Str.strip_prefix,width,t],by simp [after,h,Str.dropBytes]⟩
  · have t : (Slice.val literal).isPrefixOf (Slice.val text) = false := by
      rw [Bool.eq_false_iff]; exact fun c => h (List.isPrefixOf_iff_prefix.mp c)
    exact ⟨none,by simp [core.str.Str.strip_prefix,width,t],by simp [after,h]⟩

private theorem sign (text : Str) (c : Char) (b : Std.U8) (byte : character c = [b]) :
    ∃ r, core.str.Str.strip_prefix PatternChar text c = ok r ∧
      r.map Slice.val = match Slice.val text with | x :: rest => if x = b then some rest else none | [] => none := by
  cases h : Slice.val text with
  | nil => exact ⟨none,by simp [core.str.Str.strip_prefix,byte,width,h],rfl⟩
  | cons x rest =>
    by_cases e : x = b
    · subst e
      exact ⟨some (Str.dropBytes text 1),by simp [core.str.Str.strip_prefix,byte,width,h],by simp [Str.dropBytes,h]⟩
    · exact ⟨none,by simp [core.str.Str.strip_prefix,byte,width,h,Ne.symm e],by simp [e]⟩

private theorem signs (text : Str) : ∃ rest, signed text = ok ((match Slice.val text with
      | b :: _ => decide (b = 45#u8) | [] => false),rest) ∧
    Slice.val rest = match Slice.val text with
      | b :: rest => if b = 45#u8 ∨ b = 43#u8 then rest else b :: rest
      | [] => [] := by
  obtain ⟨m,minus,hm⟩ := sign text '-' 45#u8 (by decide +kernel)
  obtain ⟨p,plus,hp⟩ := sign text '+' 43#u8 (by decide +kernel)
  unfold signed
  rw [minus,plus]
  simp only [bind_ok,bind_tc_ok]
  cases h : Slice.val text with
  | nil =>
    simp only [h] at hm hp
    obtain rfl : m = none := by simpa using hm
    obtain rfl : p = none := by simpa using hp
    exact ⟨text,rfl,h⟩
  | cons b rest =>
    simp only [h] at hm hp
    by_cases a : b = 45#u8
    · simp only [a,ite_true] at hm
      cases m with
      | none => simp at hm
      | some r => exact ⟨r,by simp [a],by simpa [a] using hm⟩
    · simp only [a,ite_false] at hm
      obtain rfl : m = none := by simpa using hm
      by_cases c : b = 43#u8
      · simp only [c,ite_true] at hp
        cases p with
        | none => simp at hp
        | some r => exact ⟨r,by simp [a],by simpa [c] using hp⟩
      · simp only [c,ite_false] at hp
        obtain rfl : p = none := by simpa using hp
        exact ⟨text,by simp [a],by simp [a,c,h]⟩

private theorem digits (b : Std.U8) : (48 ≤ b.val ∧ b.val ≤ 57 ∨ 65 ≤ b.val ∧ b.val ≤ 70 ∨ 97 ≤ b.val ∧ b.val ≤ 102) ↔ digit b.val < 16 := by
  unfold digit
  split_ifs <;> omega

private theorem spelled (l : Bytes) : ∀ a, (value 16 a (l.map (·.val))).isSome = l.all fun b => decide (digit b.val < 16) := by
  induction l with
  | nil => intro a; simp [value]
  | cons b l ih =>
    intro a
    by_cases h : digit b.val < 16 <;> simp [value,h,ih]

/-- What Rust's conversion makes of digits that all pass the test. -/
private theorem converted (l : Bytes) (n : Nat) (some_ : l ≠ []) (h : value 16 0 (l.map (·.val)) = some n) :
    if n < 2 ^ 64 then ∃ v : Std.U64, unsigned 16 (l.map (·.val)) = .Ok v ∧ v.val = n
    else ∃ e, unsigned 16 (l.map (·.val)) = .Err e := by
  have plain : unsigned 16 (l.map (·.val)) = accumulate 16 0#u64 (l.map (·.val)) := by
    cases l with
    | nil => exact absurd rfl some_
    | cons b l =>
      have first : b.val ≠ 43 := by
        intro e
        rw [List.map_cons,e] at h
        simp [value,digit] at h
      unfold unsigned
      split <;> simp_all
  rw [plain]
  have both := accumulate_iff 16 (by decide) 0#u64
  split
  · rename_i small
    refine ⟨UScalar.ofNatCore n small,(both _ _).mpr ?_,by simp⟩
    simpa using h
  · rename_i large
    cases r : accumulate 16 0#u64 (l.map (·.val)) with
    | Err e => exact ⟨e,rfl⟩
    | Ok v =>
      have := (both v _).mp r
      simp only [UScalar.ofNatCore_val_eq] at this
      have e : n = v.val := by simpa [h] using this
      exact absurd (e ▸ v.bv.isLt) large

private theorem checked (l : Str) : core.str.iter.IteratorBytes.all
    parse_section_address.closure_1.Insts.CoreOpsFunctionFnMutTupleU8Bool ⟨Slice.val l⟩ () =
      ok ((Slice.val l).all fun b => decide (digit b.val < 16),⟨core.str.iter.Bytes.afterAll (fun b => decide (digit b.val < 16)) (Slice.val l)⟩) := by
  refine core.str.iter.IteratorBytes.all_eq _ _ _ _ fun b => ?_
  simp only [parse_section_address.closure_1.Insts.CoreOpsFunctionFnMutTupleU8Bool,
    parse_section_address.closure_1.Insts.CoreOpsFunctionFnMutTupleU8Bool.call_mut,core.num.U8.is_ascii_hexdigit,bind_ok,bind_tc_ok]
  rw [decide_eq_decide.mpr (digits b)]

/-- A result agrees with the reference's number, or keeps the whole operand for the message. -/
def Agrees (text : Str) : Option Nat → core.result.Result Std.U64 bald_layout_control.InvalidSectionAddress → Prop
  | some n,.Ok v => v.val = n
  | none,.Err e => e = ⟨text,none⟩
  | _,_ => False

private theorem negated (v : Std.U64) : ∃ w, core.num.U64.wrapping_neg v = ok w ∧ w.val = (2 ^ 64 - v.val) % 2 ^ 64 := by
  refine ⟨⟨-v.bv⟩,rfl,?_⟩
  exact BitVec.toNat_neg v.bv

/-- For any operand, and for either linker. -/
theorem parsed (text : Str) (lld : Bool) : ∃ r, parse_section_address text lld = ok r ∧
    Agrees text (if lld then lldAddress (Slice.val text) else gnuAddress (Slice.val text)) r := by
  have lower : Slice.val (toStr "0x") = [48#u8,120#u8] := by decide +kernel
  have upper : Slice.val (toStr "0X") = [48#u8,88#u8] := by decide +kernel
  have made_ : ∀ t : Str, bald_layout_control.InvalidSectionAddress.new t = ok ⟨t,none⟩ := fun t => by
    simp [bald_layout_control.InvalidSectionAddress.new,core.convert.IntoFrom.into,BoxStr.Insts.CoreConvertFromShared0Str,alloc.boxed.FromStr.from]
  have radix_ : ∀ l : Str, core.num.U64.from_str_radix l 16#u32 = ok (unsigned 16 ((Slice.val l).map (·.val))) := fun l => by
    simp [core.num.U64.from_str_radix]
  unfold parse_section_address
  cases lld with
  | true =>
    obtain ⟨o,strip,ho⟩ := stripped text (toStr "0x")
    have or_ : core.option.Option.or_else parse_section_address.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1Str o (true,text) = ok o := by
      cases o <;> simp [core.option.Option.or_else,parse_section_address.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1Str.call_once]
    simp only [ite_true,bind_ok,bind_tc_ok,uncurry,strip,or_,lift]
    obtain ⟨h,is,same⟩ : ∃ h, core.option.Option.unwrap_or o text = h ∧ Slice.val h = (after [48#u8,120#u8] (Slice.val text)).getD (Slice.val text) := by
      refine ⟨_,rfl,?_⟩
      rw [← lower,← ho]
      cases o <;> rfl
    rw [is]
    unfold lldAddress
    rw [← same]
    simp only [core.str.Str.is_empty,core.str.Str.bytes,bind_ok,bind_tc_ok,made_,checked,radix_,uncurry]
    by_cases empty : Slice.val h = []
    · exact ⟨.Err ⟨text,none⟩,by simp [empty],by simp [Agrees,hex,empty]⟩
    · have some_ := spelled (Slice.val h) 0
      cases v : value 16 0 ((Slice.val h).map (·.val)) with
      | none =>
        rw [v] at some_
        exact ⟨.Err ⟨text,none⟩,by simp [empty,← some_],by simp [Agrees,hex,empty,v]⟩
      | some n =>
        rw [v] at some_
        have made := converted _ n empty v
        by_cases small : n < 2 ^ 64
        · simp only [small,ite_true] at made
          obtain ⟨w,run,eq⟩ := made
          exact ⟨.Ok w,by simp [empty,← some_,run],by simp only [Agrees,hex,empty,v,small,ite_true,ite_false,Option.bind_some]; exact eq⟩
        · simp only [small,ite_false] at made
          obtain ⟨e,run⟩ := made
          exact ⟨.Err ⟨text,none⟩,by simp [empty,← some_,run],by simp only [Agrees,hex,empty,v,small,ite_false,Option.bind_some]⟩
  | false =>
    obtain ⟨body,trim,cut⟩ := trimmed text
    obtain ⟨rest,sgn,left⟩ := signs body
    obtain ⟨o,strip,ho⟩ := stripped rest (toStr "0x")
    obtain ⟨p,strip',hp⟩ := stripped rest (toStr "0X")
    have or_ : core.option.Option.or_else parse_section_address.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1Str o (false,rest) = ok (o.or p) := by
      cases o <;> simp [core.option.Option.or_else,parse_section_address.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1Str.call_once,strip']
    simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,uncurry,trim,sgn,strip,or_,lift]
    obtain ⟨h,is,same⟩ : ∃ h, core.option.Option.unwrap_or (o.or p) rest = h ∧ Slice.val h =
        ((after [48#u8,120#u8] (Slice.val rest)).or (after [48#u8,88#u8] (Slice.val rest))).getD (Slice.val rest) := by
      refine ⟨_,rfl,?_⟩
      rw [← lower,← upper,← ho,← hp]
      cases o <;> cases p <;> rfl
    rw [is]
    generalize flag : (match Slice.val body with | b :: _ => decide (b = 45#u8) | [] => false) = negative
    have shape : gnuAddress (Slice.val text) = if Slice.val text = [] then some 0 else
        (hex (Slice.val h)).map fun n => if 2 ^ 64 ≤ n then 2 ^ 64 - 1 else if negative then (2 ^ 64 - n) % 2 ^ 64 else n := by
      unfold gnuAddress
      rw [← cut,same,left,← flag]
      cases Slice.val body with
      | nil => rfl
      | cons b l =>
        by_cases a : b = 45#u8
        · simp [a]
        · by_cases c : b = 43#u8 <;> simp [a,c]
    rw [shape]
    simp only [core.str.Str.is_empty,core.str.Str.bytes,bind_ok,bind_tc_ok,made_,checked,radix_,uncurry]
    by_cases nothing : Slice.val text = []
    · exact ⟨.Ok 0#u64,by simp [nothing],by simp [Agrees,nothing]⟩
    by_cases empty : Slice.val h = []
    · exact ⟨.Err ⟨text,none⟩,by simp [nothing,empty],by simp [Agrees,hex,nothing,empty]⟩
    · have some_ := spelled (Slice.val h) 0
      cases v : value 16 0 ((Slice.val h).map (·.val)) with
      | none =>
        rw [v] at some_
        exact ⟨.Err ⟨text,none⟩,by simp [nothing,empty,← some_],by simp [Agrees,hex,nothing,empty,v]⟩
      | some n =>
        rw [v] at some_
        have made := converted _ n empty v
        by_cases small : n < 2 ^ 64
        · simp only [small,ite_true] at made
          obtain ⟨w,run,eq⟩ := made
          obtain ⟨m,neg,val⟩ := negated w
          have fits : ¬ 2 ^ 64 ≤ n := Nat.not_le_of_lt small
          cases negative with
          | false =>
            exact ⟨.Ok w,by simp [nothing,empty,← some_,run],by
              simp only [Agrees,hex,nothing,empty,v,fits,ite_false,Option.map_some,Bool.false_eq_true]; exact eq⟩
          | true =>
            exact ⟨.Ok m,by simp [nothing,empty,← some_,run,neg],by
              simp only [Agrees,hex,nothing,empty,v,fits,ite_false,ite_true,Option.map_some]; rw [val,eq]⟩
        · simp only [small,ite_false] at made
          obtain ⟨e,run⟩ := made
          have large : 2 ^ 64 ≤ n := Nat.le_of_not_lt small
          exact ⟨.Ok core.num.U64.MAX,by simp [nothing,empty,← some_,run],by
            simp only [Agrees,hex,nothing,empty,v,large,ite_false,ite_true,Option.map_some]; decide⟩

#print axioms parsed
end bald_args_values
