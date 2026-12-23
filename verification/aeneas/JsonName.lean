import Timing
import Straight

/-! A name written into a JSON string reads back as it was. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_timing
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def digit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48) else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55) else none

/-- The characters of RFC 8259's short escapes. -/
def short : Char → Option Char
  | '"' => some '"'
  | '\\' => some '\\'
  | '/' => some '/'
  | 'b' => some '\x08'
  | 'f' => some '\x0c'
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | _ => none

/-- Read what lies between the quotes of a JSON string. Raw quotes and controls are errors, as are surrogates, which no
writer here needs. -/
def unescape : List Char → Option (List Char)
  | [] => some []
  | '\\' :: 'u' :: a :: b :: c :: d :: rest => do
    let a ← digit a
    let b ← digit b
    let c ← digit c
    let d ← digit d
    let v := ((a * 16 + b) * 16 + c) * 16 + d
    if 0xd800 ≤ v ∧ v < 0xe000 then none else (Char.ofNat v :: ·) <$> unescape rest
  | '\\' :: e :: rest => do
    let e ← short e
    (e :: ·) <$> unescape rest
  | c :: rest => if c = '"' ∨ c = '\\' ∨ c.toNat < 32 then none else (c :: ·) <$> unescape rest

/-- Writes that succeed add their characters to the text so far. `fine` says that no write fails. -/
structure Adds {W : Type} (inst : core.fmt.Write W) (text : W → List Char) (fine : Prop) : Prop where
  str : ∀ w s h, ∃ r w', inst.write_str w (toStr s h) = ok (r,w') ∧ (fine → r = .Ok ()) ∧ (r = .Ok () → text w' = text w ++ s.toList)
  char : ∀ w c, ∃ r w', inst.write_char w c = ok (r,w') ∧ (fine → r = .Ok ()) ∧ (r = .Ok () → text w' = text w ++ [c])

private def nibble (n : Nat) : Char := "0123456789abcdef".toList[n]!

private def escape (c : Char) : List Char :=
  if c = '"' then ['\\','"'] else if c = '\\' then ['\\','\\'] else if c = '\n' then ['\\','n'] else if c = '\t' then ['\\','t']
  else if c.toNat < 32 then ['\\','u','0','0',nibble (c.toNat / 16),nibble (c.toNat % 16)] else [c]

private theorem reads_one (c : Char) (rest : List Char) : unescape (escape c ++ rest) = (c :: ·) <$> unescape rest := by
  unfold escape
  split
  · subst c; simp [unescape,short]
  split
  · subst c; simp [unescape,short]
  split
  · subst c; simp [unescape,short]
  split
  · subst c; simp [unescape,short]
  split
  · next low =>
    have all : ∀ n < 32, digit '0' = some 0 ∧ digit (nibble (n / 16)) = some (n / 16) ∧ digit (nibble (n % 16)) = some (n % 16) := by
      decide +kernel
    obtain ⟨z,a,b⟩ := all c.toNat low
    have v : ((0 * 16 + 0) * 16 + c.toNat / 16) * 16 + c.toNat % 16 = c.toNat := by omega
    simp only [List.cons_append,List.nil_append,unescape,z,a,b,Option.bind_eq_bind,Option.bind_some,v]
    rw [ite_eq_right (by omega),Char.ofNat_toNat]
  · next q b _ _ low => simp [unescape,q,b,low]

private theorem reads (name_ : List Char) : unescape (name_.flatMap escape) = some name_ := by
  induction name_ with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons,reads_one,ih]; rfl

private theorem code (c : Char) : U32.Insts.CoreConvertFromChar.from c = ok ⟨BitVec.ofNat 32 c.toNat⟩ ∧
    (⟨BitVec.ofNat 32 c.toNat⟩ : Std.U32).val = c.toNat := by
  refine ⟨rfl,?_⟩
  change (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (by have := c.valid; rcases this with h | h <;> [exact h.trans (by decide); exact h.2])
    (by decide : 0x110000 < 2 ^ 32))

private theorem pick (n : Nat) (i : Std.Usize) (is : i.val = n) (small : n < 16) : ∃ b, Array.index_usize json_escape.HEX i = ok b ∧
    core.char.convert.FromCharU8.from b = ok (nibble n) := by
  have all : ∀ n < 16, Char.ofNat (json_escape.HEX.val[n]!).val = nibble n := by decide +kernel
  refine ⟨json_escape.HEX.val[n]!,?_,congrArg ok (all n small)⟩
  have len : json_escape.HEX.val.length = 16 := by simp
  simp [Array.index_usize,is,List.getElem?_eq_getElem (show n < json_escape.HEX.val.length by omega),
    getElem!_pos json_escape.HEX.val n (by omega)]

private theorem word : 32 ≤ UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with h|h <;> simp [UScalarTy.numBits,h]

private theorem shr4 (x : Std.Usize) : ∃ z, x >>> 4#i32 = ok z ∧
    Std.Usize.wrapping_shr x (IScalar.hcast .U32 4#i32) = z ∧ z.val = x.val / 16 := by
  have w := word
  refine ⟨⟨x.bv >>> 4⟩,Straight.shr x 4#i32 ⟨by decide,by change 4 < _; omega⟩,?_,?_⟩
  · refine (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.ushiftRight ?_)
    exact Nat.mod_eq_of_lt (by change 4 < _; omega)
  · change (x.bv >>> 4).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rfl

section
variable {N W I : Type} (chars : core.iter.traits.collect.IntoIterator N Char I) (inst : core.fmt.Write W) (text : W → List Char) (fine : Prop)

/-- One character is written whole, or a write fails and ends the loop. -/
private theorem one (adds : Adds inst text fine) (i j : I) (c : Char) (next : chars.iteratorInst.next i = ok (some c,j)) (out : W) :
    ∃ out', (json_escape_loop.body chars inst i out = ok (cont (j,out')) ∧ text out' = text out ++ escape c) ∨
      (¬ fine ∧ ∃ e, json_escape_loop.body chars inst i out = ok (done (.Err e,out'))) := by
  obtain ⟨number,is⟩ := code c
  unfold json_escape_loop.body escape
  by_cases q : c = '"'
  · obtain ⟨r,w,run,good,put⟩ := adds.str out "\\\"" (by rw [U32.max_eq]; decide +kernel)
    refine ⟨w,?_⟩
    rcases r with _ | e
    · exact .inl (by simpa [next,U32.Insts.CoreConvertFromChar.from,q,run,core.result.Result.Insts.CoreOpsTry.branch] using put)
    · exact .inr ⟨fun f => by simpa using good f,e,by simp [next,U32.Insts.CoreConvertFromChar.from,q,run,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
  by_cases b : c = '\\'
  · obtain ⟨r,w,run,good,put⟩ := adds.str out "\\\\" (by rw [U32.max_eq]; decide +kernel)
    refine ⟨w,?_⟩
    rcases r with _ | e
    · exact .inl (by simpa [next,U32.Insts.CoreConvertFromChar.from,b,run,core.result.Result.Insts.CoreOpsTry.branch] using put)
    · exact .inr ⟨fun f => by simpa using good f,e,by simp [next,U32.Insts.CoreConvertFromChar.from,b,run,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
  by_cases n : c = '\n'
  · obtain ⟨r,w,run,good,put⟩ := adds.str out "\\n" (by rw [U32.max_eq]; decide +kernel)
    refine ⟨w,?_⟩
    rcases r with _ | e
    · exact .inl (by simpa [next,U32.Insts.CoreConvertFromChar.from,n,run,core.result.Result.Insts.CoreOpsTry.branch] using put)
    · exact .inr ⟨fun f => by simpa using good f,e,by simp [next,U32.Insts.CoreConvertFromChar.from,n,run,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
  by_cases t : c = '\t'
  · obtain ⟨r,w,run,good,put⟩ := adds.str out "\\t" (by rw [U32.max_eq]; decide +kernel)
    refine ⟨w,?_⟩
    rcases r with _ | e
    · exact .inl (by simpa [next,U32.Insts.CoreConvertFromChar.from,t,run,core.result.Result.Insts.CoreOpsTry.branch] using put)
    · exact .inr ⟨fun f => by simpa using good f,e,by simp [next,U32.Insts.CoreConvertFromChar.from,t,run,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
  have control : (⟨BitVec.ofNat 32 c.toNat⟩ : Std.U32) < 32#u32 ↔ c.toNat < 32 := by
    change (⟨BitVec.ofNat 32 c.toNat⟩ : Std.U32).val < 32 ↔ _
    rw [is]
  by_cases low : c.toNat < 32
  · obtain ⟨r,w,run,good,put⟩ := adds.str out "\\u00" (by rw [U32.max_eq]; decide +kernel)
    rcases r with _ | e
    rotate_left
    · exact ⟨w,.inr ⟨fun f => by simpa using good f,e,by simp [next,number,q,b,n,t,is,low,run,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩⟩
    obtain ⟨wide,wide_,wv⟩ : ∃ wide : Std.Usize, UScalar.cast .Usize (⟨BitVec.ofNat 32 c.toNat⟩ : Std.U32) = wide ∧ wide.val = c.toNat :=
      ⟨_,rfl,by rw [UScalar.cast_val_eq,is]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le low (by scalar_tac))⟩
    obtain ⟨high,shift,shifted,hv⟩ := shr4 wide
    obtain ⟨x,at1,d1⟩ := pick (c.toNat / 16) high (by rw [hv,wv]) (by omega)
    obtain ⟨y,at2,d2⟩ := pick (c.toNat % 16) (wide &&& 15#usize)
      (by rw [UScalar.val_and,wv]; exact Nat.and_two_pow_sub_one_eq_mod _ 4) (by omega)
    obtain ⟨r1,w1,run1,good1,put1⟩ := adds.char w (nibble (c.toNat / 16))
    rcases r1 with _ | e
    rotate_left
    · exact ⟨w1,.inr ⟨fun f => by simpa using good1 f,e,by simp [next,number,q,b,n,t,is,low,run,lift,wide_,shift,shifted,at1,d1,run1,
        core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩⟩
    obtain ⟨r2,w2,run2,good2,put2⟩ := adds.char w1 (nibble (c.toNat % 16))
    refine ⟨w2,?_⟩
    rcases r2 with _ | e
    · refine .inl ⟨by simp [next,number,q,b,n,t,is,low,run,lift,wide_,shift,shifted,at1,d1,run1,at2,d2,run2,core.result.Result.Insts.CoreOpsTry.branch],?_⟩
      rw [put2 rfl,put1 rfl,put rfl]
      simp [q,b,n,t,low]
    · exact .inr ⟨fun f => by simpa using good2 f,e,by simp [next,number,q,b,n,t,is,low,run,lift,wide_,shift,shifted,at1,d1,run1,at2,d2,
        run2,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
  · obtain ⟨r,w,run,good,put⟩ := adds.char out c
    refine ⟨w,?_⟩
    rcases r with _ | e
    · exact .inl (by simpa [next,number,q,b,n,t,is,low,run,core.result.Result.Insts.CoreOpsTry.branch] using put)
    · exact .inr ⟨fun f => by simpa using good f,e,by simp [next,number,q,b,n,t,is,low,run,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩

private theorem scan (adds : Adds inst text fine) (cs : List Char) (i : I) (yields : chars.iteratorInst.Yields i cs) (out : W) :
    ∃ r out', json_escape_loop chars inst i out = ok (r,out') ∧ (fine → r = .Ok ()) ∧
      (r = .Ok () → text out' = text out ++ cs.flatMap escape) := by
  induction yields generalizing out with
  | nil stop =>
    refine ⟨.Ok (),out,?_,fun _ => rfl,by simp⟩
    unfold json_escape_loop
    rw [loop.eq_def]
    simp [json_escape_loop.body,stop]
  | cons next _ ih =>
    unfold json_escape_loop
    rw [loop.eq_def]
    obtain ⟨out',⟨run,put⟩ | ⟨bad,e,run⟩⟩ := one chars inst text fine adds _ _ _ next out
    · obtain ⟨r,last,more,good,is⟩ := ih out'
      refine ⟨r,last,?_,good,fun ok_ => by rw [is ok_,put]; simp⟩
      simp only [run,bind_ok]
      exact more
    · exact ⟨.Err e,out',by simp only [run,bind_ok],fun f => absurd f bad,by simp⟩

/-- What is written between the quotes for any characters reads back as just those characters. Only a failed write can
end it early. -/
theorem escaped_name_reads_back (adds : Adds inst text fine) (name_ : N) (i : I) (cs : List Char) (out : W)
    (start : chars.into_iter name_ = ok i) (yields : chars.iteratorInst.Yields i cs) :
    ∃ r out', json_escape chars inst name_ out = ok (r,out') ∧ (fine → r = .Ok ()) ∧
      (r = .Ok () → ∃ added, text out' = text out ++ added ∧ unescape added = some cs) := by
  obtain ⟨r,out',run,good,put⟩ := scan chars inst text fine adds cs i yields out
  refine ⟨r,out',?_,good,fun ok_ => ⟨_,put ok_,reads cs⟩⟩
  simp only [json_escape,start,bind_ok]
  exact run
end

#print axioms escaped_name_reads_back
end bald_timing
