import LebReference
import MachoIncrExports
import MachoLinkTablesExport

/-! The numbers in an export trie. The patch's crate translates the LEB128 reader again, with its own type of errors. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace MachoExportFind
set_option linter.unusedSimpArgs false

abbrev Here := bald_macho_incr_exports.bald_binary_read.leb128.Leb128Error
abbrev There := bald_binary_read.leb128.Leb128Error

def same : There → Here
  | .Truncated => .Truncated
  | .Overflow => .Overflow
  | .TooLong => .TooLong

def carry {T : Type} : core.result.Result T There → core.result.Result T Here
  | .Ok v => .Ok v
  | .Err e => .Err (same e)

theorem byte_same (d : Slice Std.U8) (p : Std.Usize) :
    bald_macho_incr_exports.bald_binary_read.leb128.byte d p =
      (do let (r,q) ← bald_binary_read.leb128.byte d p; ok (carry r,q)) := by
  unfold bald_macho_incr_exports.bald_binary_read.leb128.byte bald_binary_read.leb128.byte
  by_cases h : p.val < d.val.length
  · have cap := d.property
    obtain ⟨q,add,wadd,-⟩ := Straight.plusSize p 1#usize (by change _ + 1 ≤ _; omega)
    simp [core.slice.Slice.get,core.slice.index.Usize.get,h,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.ok_or,
      add,wadd,lift,carry]
  · simp [core.slice.Slice.get,core.slice.index.Usize.get,h,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,carry,same]

/-- One step of the reader, which either ends or goes on to the next shift. -/
theorem step_same (d : Slice Std.U8) (k : Nat) (hk : k ≤ 10) (p : Std.Usize) (v : Std.U64) :
    (∃ r q, bald_binary_read.leb128.read_uleb128_loop.body d (bald_binary_read.shifts k) p v = ok (done (r,q)) ∧
      bald_macho_incr_exports.bald_binary_read.leb128.read_uleb128_loop.body d (bald_binary_read.shifts k) p v = ok (done (carry r,q))) ∨
    (k < 10 ∧ ∃ q w, bald_binary_read.leb128.read_uleb128_loop.body d (bald_binary_read.shifts k) p v = ok (cont (bald_binary_read.shifts (k+1),q,w)) ∧
      bald_macho_incr_exports.bald_binary_read.leb128.read_uleb128_loop.body d (bald_binary_read.shifts k) p v = ok (cont (bald_binary_read.shifts (k+1),q,w))) := by
  unfold bald_binary_read.leb128.read_uleb128_loop.body bald_macho_incr_exports.bald_binary_read.leb128.read_uleb128_loop.body
  rcases Nat.lt_or_ge k 10 with h | h
  · rw [bald_binary_read.next_shift k h,byte_same]
    simp only [bind_ok]
    by_cases room : p.val < d.val.length
    · rw [(bald_binary_read.byte_at d p room).1]
      have small : 0 ≤ (bald_binary_read.shift k).val ∧ (bald_binary_read.shift k).toNat < 64 := by
        have sv := bald_binary_read.shift_val k h
        refine ⟨by omega,?_⟩
        change (bald_binary_read.shift k).val.toNat < 64
        omega
      generalize bald_binary_read.after p = q
      generalize d.val[p.val] = b
      obtain ⟨w,moved⟩ : ∃ w, core.convert.num.FromU64U8.from (b &&& 127#u8) <<< bald_binary_read.shift k = ok w :=
        ⟨_,Straight.shl _ _ (t := .U64) small⟩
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

theorem loop_same (d : Slice Std.U8) : ∀ (left k : Nat), k + left = 10 → ∀ (p : Std.Usize) (v : Std.U64),
    bald_macho_incr_exports.bald_binary_read.leb128.read_uleb128_loop (bald_binary_read.shifts k) d p v =
      (do let (r,q) ← bald_binary_read.leb128.read_uleb128_loop (bald_binary_read.shifts k) d p v; ok (carry r,q))
  | left, k, h, p, v => by
    unfold bald_macho_incr_exports.bald_binary_read.leb128.read_uleb128_loop bald_binary_read.leb128.read_uleb128_loop
    rw [loop.eq_def,loop.eq_def]
    rcases step_same d k (by omega) p v with ⟨r,q,a,b⟩ | ⟨more,q,w,a,b⟩
    · simp only [a,b,bind_ok]; rfl
    · simp only [a,b,bind_ok]
      match left with
      | 0 => omega
      | left+1 => exact loop_same d left (k+1) (by omega) q w

/-- The reference finds the same number and end, or both refuse. -/
theorem number_read (d : Slice Std.U8) (p : Std.Usize) : ∃ r q, bald_macho_incr_exports.uleb d p = ok (r,q) ∧
    (MachoLink.Tables.readUleb (LinkBytes.bytes d.val) p.val).toOption = r.map fun v => (v.val,q.val) := by
  obtain ⟨r,q,run,is⟩ := bald_binary_read.uleb_reference d p
  have again : bald_macho_incr_exports.bald_binary_read.leb128.read_uleb128 d p = ok (carry r,q) := by
    unfold bald_macho_incr_exports.bald_binary_read.leb128.read_uleb128
    unfold bald_binary_read.leb128.read_uleb128 at run
    refine (Straight.pass rfl _).trans ?_
    refine (Straight.pass (bald_binary_read.first_shifts 0 0#i32 (by decide) rfl) _).trans ?_
    have run : bald_binary_read.leb128.read_uleb128_loop (bald_binary_read.shifts 0) d p 0#u64 = ok (r,q) := by
      rw [← run]
      symm
      refine (Straight.pass rfl _).trans ?_
      exact Straight.pass (bald_binary_read.first_shifts 0 0#i32 (by decide) rfl) _
    rw [loop_same d 10 0 rfl,run]
    simp
  unfold bald_macho_incr_exports.uleb
  rw [again]
  change ∃ _ _, _ ∧ (CoreLink.getUnsigned 64 _ _).toOption = _
  rw [is]
  cases r with
  | Ok v => exact ⟨some v,q,by simp [carry,core.result.Result.ok],rfl⟩
  | Err e => exact ⟨none,q,by simp [carry,core.result.Result.ok],rfl⟩

#print axioms number_read
end MachoExportFind
