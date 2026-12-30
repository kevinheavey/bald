import LebReference
import LinkFields
import LoopRounds
import MachoUnwindWrite
import MachoLinkRuntimePadding

/-! The LEB128 numbers in `__eh_frame` as the reference reads them. This crate translates the reader again, with its own
type of errors. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write bald_macho_unwind
open CoreLink (getUnsigned getSigned Get)
open Relr.Elf (bytes)
open MachoLink.Runtime.Frames (byte_ok get_bind check_ok pure_get fail_get)
namespace UnwindFrames
set_option linter.unusedSimpArgs false

/-- The section holds `l` from `o` on. -/
structure Holds (b : ByteArray) (o : Nat) (l : List Std.U8) : Prop where
  room : o + l.length ≤ b.size
  same : ∀ k (h : k < l.length), bytes b (o+k) = l[k].val

theorem Holds.own (l : List Std.U8) : Holds (LinkBytes.bytes l) 0 l := by
  refine ⟨by simp,fun k h => ?_⟩
  have h' : k < (LinkBytes.bytes l).size := by simpa using h
  rw [Nat.zero_add,MachoLink.Tables.byte_getElem h']
  simp [LinkBytes.bytes,LinkBytes.raw]

theorem Holds.part {b : ByteArray} {l : List Std.U8} (h : Holds b o l) (i n : Nat) (fit : i+n ≤ l.length) :
    Holds b (o+i) ((l.drop i).take n) := by
  have := h.room
  refine ⟨by simp; omega,fun k lt => ?_⟩
  simp only [List.length_take,List.length_drop] at lt
  rw [Nat.add_assoc,h.same (i+k) (by omega)]
  simp

/-- A number takes the bytes up to the first without the high bit. -/
structure Ends (b : ByteArray) (p q : Nat) : Prop where
  low : p < q
  room : q ≤ b.size
  go : ∀ i, p ≤ i → i+1 < q → 128 ≤ bytes b i
  stop : bytes b (q-1) < 128

theorem unsigned_ends (bits : Nat) {b : ByteArray} {p v q : Nat} (h : getUnsigned bits b p = .ok (v,q)) : Ends b p q := by
  induction bits using Nat.strongRecOn generalizing p v q with
  | ind bits ih =>
    unfold getUnsigned at h
    rw [get_bind] at h
    obtain ⟨d,r,first,rest⟩ := h
    obtain ⟨room,rfl,is⟩ := byte_ok first
    split at rest
    next small =>
      rw [get_bind] at rest
      obtain ⟨_,_,k,e⟩ := rest
      obtain ⟨_,k⟩ := check_ok.mp k
      cases k; cases pure_get.mp e
      exact ⟨by omega,by omega,fun i _ _ => by omega,by simp only [Nat.add_sub_cancel]; omega⟩
    next large =>
      split at rest
      · cases fail_get rest
      next wide =>
        rw [get_bind] at rest
        obtain ⟨w,r,more,e⟩ := rest
        cases pure_get.mp e
        have ends := ih (bits-7) (by omega) more
        have := ends.low
        refine ⟨by omega,ends.room,fun i l r => ?_,ends.stop⟩
        rcases Nat.eq_or_lt_of_le l with rfl | l
        · omega
        · exact ends.go i (by omega) r

theorem signed_ends (bits : Nat) {b : ByteArray} {p q : Nat} {v : Int} (h : getSigned bits b p = .ok (v,q)) : Ends b p q := by
  induction bits using Nat.strongRecOn generalizing p v q with
  | ind bits ih =>
    unfold getSigned at h
    rw [get_bind] at h
    obtain ⟨d,r,first,rest⟩ := h
    obtain ⟨room,rfl,is⟩ := byte_ok first
    split at rest
    next small =>
      rw [get_bind] at rest
      obtain ⟨_,_,k,e⟩ := rest
      obtain ⟨_,k⟩ := check_ok.mp k
      cases k; cases pure_get.mp e
      exact ⟨by omega,by omega,fun i _ _ => by omega,by simp only [Nat.add_sub_cancel]; omega⟩
    next large =>
      split at rest
      · cases fail_get rest
      next wide =>
        rw [get_bind] at rest
        obtain ⟨w,r,more,e⟩ := rest
        cases pure_get.mp e
        have ends := ih (bits-7) (by omega) more
        have := ends.low
        refine ⟨by omega,ends.room,fun i l r => ?_,ends.stop⟩
        rcases Nat.eq_or_lt_of_le l with rfl | l
        · omega
        · exact ends.go i (by omega) r

theorem within_ok {T : Type} {g : Get T} {b : ByteArray} {stop p q : Nat} {v : T} (h : g.within stop b p = .ok (v,q)) :
    g b p = .ok (v,q) ∧ q ≤ stop := by
  simp only [Get.within,CoreLink.bind_ok,CoreLink.require_ok,decide_eq_true_eq] at h
  obtain ⟨⟨_,_⟩,run,_,fit,e⟩ := h
  cases e; exact ⟨run,fit⟩

/-- A number means the same wherever it stands. -/
theorem unsigned_moved (bits : Nat) {b c : ByteArray} {p r v q : Nat} (h : getUnsigned bits b p = .ok (v,q))
    (room : r+(q-p) ≤ c.size) (same : ∀ i, i < q-p → bytes c (r+i) = bytes b (p+i)) :
    getUnsigned bits c r = .ok (v,r+(q-p)) := by
  induction bits using Nat.strongRecOn generalizing p v q r with
  | ind bits ih =>
    have low := (unsigned_ends bits h).low
    unfold getUnsigned at h
    rw [get_bind] at h
    obtain ⟨d,s,first,rest⟩ := h
    obtain ⟨_,rfl,is⟩ := byte_ok first
    have again : Get.byte c r = .ok (d,r+1) := by
      have lt : r < c.size := by omega
      unfold Get.byte
      simp only [lt,_root_.dite_true]
      congr 2
      exact UInt8.toNat_inj.mp ((MachoLink.Runtime.Frames.getElem_bytes c lt).trans ((same 0 (by omega)).trans is.symm))
    unfold getUnsigned
    rw [get_bind]
    refine ⟨d,r+1,again,?_⟩
    split at rest
    next small =>
      rw [get_bind] at rest
      obtain ⟨_,_,k,e⟩ := rest
      obtain ⟨test,k⟩ := check_ok.mp k
      cases k; cases pure_get.mp e
      simp only [small,ite_true]
      exact get_bind.mpr ⟨(),r+1,check_ok.mpr ⟨test,rfl⟩,pure_get.mpr (by simp)⟩
    next large =>
      split at rest
      · cases fail_get rest
      next wide =>
        rw [get_bind] at rest
        obtain ⟨w,s,more,e⟩ := rest
        cases pure_get.mp e
        have := (unsigned_ends _ more).low
        simp only [large,wide,ite_false,_root_.dite_false]
        refine get_bind.mpr ⟨w,_,ih (bits-7) (by omega) (r := r+1) more (by omega) fun i l => ?_,pure_get.mpr ?_⟩
        · rw [Nat.add_assoc,Nat.add_assoc,Nat.add_comm 1 i]; exact same (i+1) (by omega)
        · congr 1; omega

theorem byte_get (s : Slice Std.U8) (p : Std.Usize) (h : p.val < s.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) s p = ok (some s.val[p.val]) := by
  simp [core.slice.Slice.get,core.slice.index.Usize.get,h]

/-- The end of a number of the reference. -/
theorem number_end_run {b : ByteArray} {o : Nat} {s : Slice Std.U8} (holds : Holds b o s.val) :
    ∀ (n : Nat) (p : Std.Usize) (q : Nat), q - p.val = n → Ends b (o+p.val) (o+q) → o+q ≤ o+s.val.length →
      ∃ r : Std.Usize, number_end s p = ok (some r) ∧ r.val = q := by
  intro n
  have cap := s.property
  induction n with
  | zero => intro p q size ends _; have := ends.low; omega
  | succ n ih =>
    intro p q size ends fit
    have low := ends.low
    have lt : p.val < s.val.length := by omega
    obtain ⟨p1,plus,wrap,is⟩ := Straight.plusSize p 1#usize (by change _+1 ≤ _; omega)
    have is : p1.val = p.val+1 := is
    have here := holds.same p.val lt
    unfold number_end number_end_loop
    by_cases last : p.val+1 = q
    · have small : ¬ s.val[p.val] ≥ 128#u8 := by
        have := ends.stop
        rw [show o+q-1 = o+p.val by omega,here] at this
        change ¬ 128 ≤ s.val[p.val].val; omega
      refine ⟨p1,LoopRounds.last ?_,by omega⟩
      simp only [number_end_loop.body,byte_get s p lt,bind_ok,core.option.Try.branch,small,ite_false,plus,wrap,lift]
    · have large : s.val[p.val] ≥ 128#u8 := by
        have := ends.go (o+p.val) (Nat.le_refl _) (by omega)
        rw [here] at this
        exact this
      obtain ⟨r,run,rs⟩ := ih p1 q (by omega) ⟨by omega,ends.room,fun i l => ends.go i (by omega),ends.stop⟩ fit
      refine ⟨r,?_,rs⟩
      rw [LoopRounds.more (y := p1)]
      · exact run
      · simp only [number_end_loop.body,byte_get s p lt,bind_ok,core.option.Try.branch,large,ite_true,plus,wrap,lift]

abbrev Here := bald_macho_unwind_write.bald_binary_read.leb128.Leb128Error
abbrev There := _root_.bald_binary_read.leb128.Leb128Error

def same : There → Here
  | .Truncated => .Truncated
  | .Overflow => .Overflow
  | .TooLong => .TooLong

def carry {T : Type} : core.result.Result T There → core.result.Result T Here
  | .Ok v => .Ok v
  | .Err e => .Err (same e)

theorem byte_same (d : Slice Std.U8) (p : Std.Usize) :
    bald_macho_unwind_write.bald_binary_read.leb128.byte d p =
      (do let (r,q) ← _root_.bald_binary_read.leb128.byte d p; ok (carry r,q)) := by
  unfold bald_macho_unwind_write.bald_binary_read.leb128.byte _root_.bald_binary_read.leb128.byte
  by_cases h : p.val < d.val.length
  · have cap := d.property
    obtain ⟨q,add,wadd,-⟩ := Straight.plusSize p 1#usize (by change _ + 1 ≤ _; omega)
    simp [core.slice.Slice.get,core.slice.index.Usize.get,h,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.ok_or,
      add,wadd,lift,carry]
  · simp [core.slice.Slice.get,core.slice.index.Usize.get,h,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,carry,same]

/-- One step of the reader, which either ends or goes on to the next shift. -/
theorem step_same (d : Slice Std.U8) (k : Nat) (hk : k ≤ 10) (p : Std.Usize) (v : Std.U64) :
    (∃ r q, _root_.bald_binary_read.leb128.read_uleb128_loop.body d (_root_.bald_binary_read.shifts k) p v = ok (done (r,q)) ∧
      bald_macho_unwind_write.bald_binary_read.leb128.read_uleb128_loop.body d (_root_.bald_binary_read.shifts k) p v = ok (done (carry r,q))) ∨
    (k < 10 ∧ ∃ q w, _root_.bald_binary_read.leb128.read_uleb128_loop.body d (_root_.bald_binary_read.shifts k) p v = ok (cont (_root_.bald_binary_read.shifts (k+1),q,w)) ∧
      bald_macho_unwind_write.bald_binary_read.leb128.read_uleb128_loop.body d (_root_.bald_binary_read.shifts k) p v = ok (cont (_root_.bald_binary_read.shifts (k+1),q,w))) := by
  unfold _root_.bald_binary_read.leb128.read_uleb128_loop.body bald_macho_unwind_write.bald_binary_read.leb128.read_uleb128_loop.body
  rcases Nat.lt_or_ge k 10 with h | h
  · rw [_root_.bald_binary_read.next_shift k h,byte_same]
    simp only [bind_ok]
    by_cases room : p.val < d.val.length
    · rw [(_root_.bald_binary_read.byte_at d p room).1]
      have small : 0 ≤ (_root_.bald_binary_read.shift k).val ∧ (_root_.bald_binary_read.shift k).toNat < 64 := by
        have sv := _root_.bald_binary_read.shift_val k h
        refine ⟨by omega,?_⟩
        change (_root_.bald_binary_read.shift k).val.toNat < 64
        omega
      generalize _root_.bald_binary_read.after p = q
      generalize d.val[p.val] = b
      obtain ⟨w,moved⟩ : ∃ w, core.convert.num.FromU64U8.from (b &&& 127#u8) <<< _root_.bald_binary_read.shift k = ok w :=
        ⟨_,Straight.shl _ _ (t := .U64) small⟩
      by_cases last : _root_.bald_binary_read.shift k = 63#i32 <;> (try rw [last] at moved) <;> by_cases big : core.convert.num.FromU64U8.from (b &&& 127#u8) > 1#u64 <;>
        by_cases stop : b &&& 128#u8 = 0#u8 <;>
        simp only [bind_ok,uncurry,carry,core.result.Result.Insts.CoreOpsTry.branch,lift,moved,last,big,stop,ite_true,ite_false,h] <;>
        first | exact .inl ⟨_,_,rfl,rfl⟩ | exact .inr ⟨trivial,_,_,rfl,rfl⟩
    · rw [_root_.bald_binary_read.no_byte d p (by omega)]
      left
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,carry,same]
  · obtain rfl : k = 10 := by omega
    rw [_root_.bald_binary_read.no_shift]
    left
    simp [carry,same]

theorem loop_same (d : Slice Std.U8) : ∀ (left k : Nat), k + left = 10 → ∀ (p : Std.Usize) (v : Std.U64),
    bald_macho_unwind_write.bald_binary_read.leb128.read_uleb128_loop (_root_.bald_binary_read.shifts k) d p v =
      (do let (r,q) ← _root_.bald_binary_read.leb128.read_uleb128_loop (_root_.bald_binary_read.shifts k) d p v; ok (carry r,q))
  | left, k, h, p, v => by
    unfold bald_macho_unwind_write.bald_binary_read.leb128.read_uleb128_loop _root_.bald_binary_read.leb128.read_uleb128_loop
    rw [loop.eq_def,loop.eq_def]
    rcases step_same d k (by omega) p v with ⟨r,q,a,b⟩ | ⟨more,q,w,a,b⟩
    · simp only [a,b,bind_ok]; rfl
    · simp only [a,b,bind_ok]
      match left with
      | 0 => omega
      | left+1 => exact loop_same d left (k+1) (by omega) q w

/-- The reader finds a number of the reference, wherever the section has it. -/
theorem number_run {b : ByteArray} {o : Nat} {s : Slice Std.U8} (holds : Holds b o s.val) (p : Std.Usize) {v q : Nat}
    (h : getUnsigned 64 b (o+p.val) = .ok (v,o+q)) (fit : q ≤ s.val.length) :
    ∃ (w : Std.U64) (r : Std.Usize), uleb s p = ok (some w,r) ∧ w.val = v ∧ r.val = q := by
  have low := (unsigned_ends 64 h).low
  have own := Holds.own s.val
  have here := unsigned_moved 64 (c := LinkBytes.bytes s.val) (r := p.val) h (by simp; omega) fun i l => by
    have one := own.same (p.val+i) (by omega)
    rw [Nat.zero_add] at one
    rw [one,Nat.add_assoc,holds.same (p.val+i) (by omega)]
  obtain ⟨r,x,run,is⟩ := _root_.bald_binary_read.uleb_reference s p
  rw [here] at is
  have again : bald_macho_unwind_write.bald_binary_read.leb128.read_uleb128 s p = ok (carry r,x) := by
    unfold bald_macho_unwind_write.bald_binary_read.leb128.read_uleb128
    unfold _root_.bald_binary_read.leb128.read_uleb128 at run
    refine (Straight.pass rfl _).trans ?_
    refine (Straight.pass (_root_.bald_binary_read.first_shifts 0 0#i32 (by decide) rfl) _).trans ?_
    have run : _root_.bald_binary_read.leb128.read_uleb128_loop (_root_.bald_binary_read.shifts 0) s p 0#u64 = ok (r,x) := by
      rw [← run]
      symm
      refine (Straight.pass rfl _).trans ?_
      exact Straight.pass (_root_.bald_binary_read.first_shifts 0 0#i32 (by decide) rfl) _
    rw [loop_same s 10 0 rfl,run]
    simp
  unfold uleb
  rw [again]
  cases r with
  | Ok w =>
    simp only [Except.toOption,Option.some.injEq,Prod.mk.injEq] at is
    exact ⟨w,x,by simp [carry,core.result.Result.ok],is.1.symm,by omega⟩
  | Err e => simp [Except.toOption] at is

#print axioms number_end_run
#print axioms number_run
end UnwindFrames
