import LebSignedReference
import LebShort
import WasmParse

/-! The LEB128 readers as this crate translates them again, with its own type of errors. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Here := bald_wasm_parse.bald_binary_read.leb128.Leb128Error
abbrev There := bald_binary_read.leb128.Leb128Error

def same : There → Here
  | .Truncated => .Truncated
  | .Overflow => .Overflow
  | .TooLong => .TooLong

def carry {T : Type} : core.result.Result T There → core.result.Result T Here
  | .Ok v => .Ok v
  | .Err e => .Err (same e)

theorem byte_same (d : Slice Std.U8) (p : Std.Usize) :
    bald_wasm_parse.bald_binary_read.leb128.byte d p = (do let (r,q) ← bald_binary_read.leb128.byte d p; ok (carry r,q)) := by
  unfold bald_wasm_parse.bald_binary_read.leb128.byte bald_binary_read.leb128.byte
  by_cases h : p.val < d.val.length
  · have cap := d.property
    obtain ⟨q,add,wadd,-⟩ := Straight.plusSize p 1#usize (by change _ + 1 ≤ _; omega)
    simp [core.slice.Slice.get,core.slice.index.Usize.get,h,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.ok_or,
      add,wadd,lift,carry]
  · simp [core.slice.Slice.get,core.slice.index.Usize.get,h,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,carry,same]

private theorem small (k : Nat) (h : k < 10) : 0 ≤ (bald_binary_read.shift k).val ∧ (bald_binary_read.shift k).toNat < 64 := by
  have sv := bald_binary_read.shift_val k h
  refine ⟨by omega,?_⟩
  change (bald_binary_read.shift k).val.toNat < 64
  omega

private theorem unsigned_step (d : Slice Std.U8) (k : Nat) (hk : k ≤ 10) (p : Std.Usize) (v : Std.U64) :
    (∃ r q, bald_binary_read.leb128.read_uleb128_loop.body d (bald_binary_read.shifts k) p v = ok (done (r,q)) ∧
      bald_wasm_parse.bald_binary_read.leb128.read_uleb128_loop.body d (bald_binary_read.shifts k) p v = ok (done (carry r,q))) ∨
    (k < 10 ∧ ∃ q w, bald_binary_read.leb128.read_uleb128_loop.body d (bald_binary_read.shifts k) p v = ok (cont (bald_binary_read.shifts (k+1),q,w)) ∧
      bald_wasm_parse.bald_binary_read.leb128.read_uleb128_loop.body d (bald_binary_read.shifts k) p v = ok (cont (bald_binary_read.shifts (k+1),q,w))) := by
  unfold bald_binary_read.leb128.read_uleb128_loop.body bald_wasm_parse.bald_binary_read.leb128.read_uleb128_loop.body
  rcases Nat.lt_or_ge k 10 with h | h
  · rw [bald_binary_read.next_shift k h,byte_same]
    simp only [bind_ok]
    by_cases room : p.val < d.val.length
    · rw [(bald_binary_read.byte_at d p room).1]
      generalize bald_binary_read.after p = q
      generalize d.val[p.val] = b
      obtain ⟨w,moved⟩ : ∃ w, core.convert.num.FromU64U8.from (b &&& 127#u8) <<< bald_binary_read.shift k = ok w :=
        ⟨_,Straight.shl _ _ (t := .U64) (small k h)⟩
      by_cases last : bald_binary_read.shift k = 63#i32 <;> (try rw [last] at moved) <;> by_cases big : core.convert.num.FromU64U8.from (b &&& 127#u8) > 1#u64 <;>
        by_cases stop : b &&& 128#u8 = 0#u8 <;>
        simp only [bind_ok,uncurry,carry,core.result.Result.Insts.CoreOpsTry.branch,lift,moved,last,big,stop,ite_true,ite_false,h] <;>
        first | exact .inl ⟨_,_,rfl,rfl⟩ | exact .inr ⟨trivial,_,_,rfl,rfl⟩
    · rw [bald_binary_read.no_byte d p (by omega)]
      left
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,carry,same]
  · obtain rfl : k = 10 := by omega
    rw [bald_binary_read.no_shift]
    left
    simp [carry,same]

private theorem signed_step (d : Slice Std.U8) (k : Nat) (hk : k ≤ 10) (p : Std.Usize) (v : Std.I64) :
    (∃ r q, bald_binary_read.leb128.read_sleb128_loop.body d (bald_binary_read.shifts k) p v = ok (done (r,q)) ∧
      bald_wasm_parse.bald_binary_read.leb128.read_sleb128_loop.body d (bald_binary_read.shifts k) p v = ok (done (carry r,q))) ∨
    (k < 10 ∧ ∃ q w, bald_binary_read.leb128.read_sleb128_loop.body d (bald_binary_read.shifts k) p v = ok (cont (bald_binary_read.shifts (k+1),q,w)) ∧
      bald_wasm_parse.bald_binary_read.leb128.read_sleb128_loop.body d (bald_binary_read.shifts k) p v = ok (cont (bald_binary_read.shifts (k+1),q,w))) := by
  unfold bald_binary_read.leb128.read_sleb128_loop.body bald_wasm_parse.bald_binary_read.leb128.read_sleb128_loop.body
  rcases Nat.lt_or_ge k 10 with h | h
  · rw [bald_binary_read.next_shift k h,byte_same]
    simp only [bind_ok]
    by_cases room : p.val < d.val.length
    · rw [(bald_binary_read.byte_at d p room).1]
      generalize bald_binary_read.after p = q
      generalize d.val[p.val] = b
      have sv := bald_binary_read.shift_val k h
      have seven : (7#i32 : Std.I32).val = 7 := rfl
      have max : IScalar.max .I32 = 2 ^ 31 - 1 := by simp [IScalar.max_def]
      have min : IScalar.min .I32 = -2 ^ 31 := by simp [IScalar.min_def]
      obtain ⟨c,add,wadd,cv⟩ : ∃ c : Std.I32, bald_binary_read.shift k + 7#i32 = ok c ∧ Std.I32.wrapping_add (bald_binary_read.shift k) 7#i32 = c ∧
          c.val = 7 * k + 7 := by
        have run := Straight.addI (bald_binary_read.shift k) 7#i32 (by rw [sv,seven,min]; omega) (by rw [sv,seven,max]; omega)
        have is := IScalar.add_equiv (bald_binary_read.shift k) 7#i32
        rw [run] at is
        exact ⟨_,run,rfl,by rw [is.2.1,sv,seven]⟩
      obtain ⟨e,wide⟩ : ∃ e, bald_wasm_parse.I64.Insts.CoreConvertFromU8.from (b &&& 127#u8) = ok e ∧
          bald_binary_read.I64.Insts.CoreConvertFromU8.from (b &&& 127#u8) = ok e := ⟨_,rfl,rfl⟩
      obtain ⟨w,moved⟩ : ∃ w, e <<< bald_binary_read.shift k = ok w := ⟨_,Straight.sal _ _ (t := .I64) (small k h)⟩
      obtain ⟨x,extend⟩ : ∃ x, c < 64#i32 → (-1)#i64 <<< c = ok x := by
        by_cases lt : c < 64#i32
        · have lt' : c.val < 64 := lt
          exact ⟨_,fun _ => Straight.sal _ _ (t := .I64) ⟨by omega,by change c.val.toNat < 64; omega⟩⟩
        · exact ⟨0#i64,fun h => absurd h lt⟩
      by_cases last : bald_binary_read.shift k = 63#i32 <;> (try rw [last] at moved add wadd) <;> by_cases zero : (e != 0#i64) = true <;>
        by_cases ones : (e != 127#i64) = true <;> by_cases stop : b &&& 128#u8 = 0#u8 <;> by_cases short : c < 64#i32 <;>
        by_cases sign : (b &&& 64#u8 != 0#u8) = true <;>
        simp only [bind_ok,uncurry,carry,core.result.Result.Insts.CoreOpsTry.branch,lift,wide,moved,add,wadd,last,zero,ones,stop,short,sign,extend,
          ite_true,ite_false,h,Bool.false_eq_true] <;>
        first | exact .inl ⟨_,_,rfl,rfl⟩ | exact .inr ⟨trivial,_,_,rfl,rfl⟩
    · rw [bald_binary_read.no_byte d p (by omega)]
      left
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,carry,same]
  · obtain rfl : k = 10 := by omega
    rw [bald_binary_read.no_shift]
    left
    simp [carry,same]

private theorem unsigned_loop (d : Slice Std.U8) : ∀ (left k : Nat), k + left = 10 → ∀ (p : Std.Usize) (v : Std.U64),
    bald_wasm_parse.bald_binary_read.leb128.read_uleb128_loop (bald_binary_read.shifts k) d p v =
      (do let (r,q) ← bald_binary_read.leb128.read_uleb128_loop (bald_binary_read.shifts k) d p v; ok (carry r,q))
  | left, k, h, p, v => by
    unfold bald_wasm_parse.bald_binary_read.leb128.read_uleb128_loop bald_binary_read.leb128.read_uleb128_loop
    rw [loop.eq_def,loop.eq_def]
    rcases unsigned_step d k (by omega) p v with ⟨r,q,a,b⟩ | ⟨more,q,w,a,b⟩
    · simp only [a,b,bind_ok]; rfl
    · simp only [a,b,bind_ok]
      match left with
      | 0 => omega
      | left+1 => exact unsigned_loop d left (k+1) (by omega) q w

private theorem signed_loop (d : Slice Std.U8) : ∀ (left k : Nat), k + left = 10 → ∀ (p : Std.Usize) (v : Std.I64),
    bald_wasm_parse.bald_binary_read.leb128.read_sleb128_loop (bald_binary_read.shifts k) d p v =
      (do let (r,q) ← bald_binary_read.leb128.read_sleb128_loop (bald_binary_read.shifts k) d p v; ok (carry r,q))
  | left, k, h, p, v => by
    unfold bald_wasm_parse.bald_binary_read.leb128.read_sleb128_loop bald_binary_read.leb128.read_sleb128_loop
    rw [loop.eq_def,loop.eq_def]
    rcases signed_step d k (by omega) p v with ⟨r,q,a,b⟩ | ⟨more,q,w,a,b⟩
    · simp only [a,b,bind_ok]; rfl
    · simp only [a,b,bind_ok]
      match left with
      | 0 => omega
      | left+1 => exact signed_loop d left (k+1) (by omega) q w

/-- The unsigned reader finds what the reference's does, or neither finds a number. -/
theorem unsigned_reference (d : Slice Std.U8) (p : Std.Usize) : ∃ r q, bald_wasm_parse.bald_binary_read.leb128.read_uleb128 d p = ok (r,q) ∧
    (CoreLink.getUnsigned 64 (LinkBytes.bytes d.val) p.val).toOption = match r with | .Ok v => some (v.val,q.val) | .Err _ => none := by
  obtain ⟨r,q,run,is⟩ := bald_binary_read.uleb_reference d p
  refine ⟨carry r,q,?_,by rw [is]; cases r <;> rfl⟩
  unfold bald_wasm_parse.bald_binary_read.leb128.read_uleb128
  unfold bald_binary_read.leb128.read_uleb128 at run
  refine (Straight.pass rfl _).trans ?_
  refine (Straight.pass (bald_binary_read.first_shifts 0 0#i32 (by decide) rfl) _).trans ?_
  have run : bald_binary_read.leb128.read_uleb128_loop (bald_binary_read.shifts 0) d p 0#u64 = ok (r,q) := by
    rw [← run]
    symm
    refine (Straight.pass rfl _).trans ?_
    exact Straight.pass (bald_binary_read.first_shifts 0 0#i32 (by decide) rfl) _
  rw [unsigned_loop d 10 0 rfl,run]
  simp

/-- And so does the signed one. -/
theorem signed_reference (d : Slice Std.U8) (p : Std.Usize) : ∃ r q, bald_wasm_parse.bald_binary_read.leb128.read_sleb128 d p = ok (r,q) ∧
    (CoreLink.getSigned 64 (LinkBytes.bytes d.val) p.val).toOption = match r with | .Ok v => some (v.val,q.val) | .Err _ => none := by
  obtain ⟨r,q,run,is⟩ := bald_binary_read.sleb_reference d p
  refine ⟨carry r,q,?_,by rw [is]; cases r <;> rfl⟩
  suffices same_ : bald_wasm_parse.bald_binary_read.leb128.read_sleb128 d p =
      (do let (r,q) ← bald_binary_read.leb128.read_sleb128 d p; ok (carry r,q)) by rw [same_,run]; simp
  unfold bald_wasm_parse.bald_binary_read.leb128.read_sleb128 bald_binary_read.leb128.read_sleb128
  rw [byte_same]
  by_cases room : p.val < d.val.length
  · rw [(bald_binary_read.byte_at d p room).1]
    generalize bald_binary_read.after p = q
    generalize d.val[p.val] = b
    obtain ⟨e,wide⟩ : ∃ e, bald_wasm_parse.I64.Insts.CoreConvertFromU8.from (b &&& 127#u8) = ok e ∧
        bald_binary_read.I64.Insts.CoreConvertFromU8.from (b &&& 127#u8) = ok e := ⟨_,rfl,rfl⟩
    have range : core.ops.range.RangeInclusive.new 7#i32 63#i32 = ok ⟨7#i32,63#i32,false⟩ := rfl
    have shifts := bald_binary_read.first_shifts 1 7#i32 (by decide) rfl
    obtain ⟨x,left⟩ : ∃ x, b <<< 1#i32 = ok x := ⟨_,Straight.shl b 1#i32 (t := .U8) (by decide)⟩
    obtain ⟨y,right⟩ : ∃ y, (UScalar.hcast .I8 x : Std.I8) >>> 1#i32 = ok y := ⟨_,Straight.sar _ 1#i32 (t := .I8) (by decide)⟩
    by_cases stop : b &&& 128#u8 = 0#u8 <;>
      simp only [bind_ok,uncurry,carry,core.result.Result.Insts.CoreOpsTry.branch,lift,wide,left,right,stop,range,shifts,signed_loop d 9 1 rfl,
        ite_true,ite_false]
  · rw [bald_binary_read.no_byte d p (by omega)]
    simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,carry,same]

#print axioms unsigned_reference
#print axioms signed_reference
end WasmParse
