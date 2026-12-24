import ElfReplaceOwn
import ScanOn
import ParseRun
import PartialLoop

/-! A section that names pin stays at one address only if every name in it keeps its address and room there, the place suits it,
one old range of the changed objects has all of it, and nothing that the patch placed before is there. -/
open Aeneas Aeneas.Std Result bald_elf_replace_own
namespace StaysPut
set_option linter.unusedSimpArgs false

abbrev Pin := bald_elf_replace_copies.entry.Pinned
abbrev Sec := bald_elf_replace_elf.Section
abbrev Seg := bald_elf_replace_elf.Segment

/-- The section wants to be written (`SHF_WRITE`) or run (`SHF_EXECINSTR`), and the segment allows it. -/
def Permits (s : Seg) (c : Sec) (base : Nat) : Prop :=
  s.kind = 1#u32 ∧ s.vaddr.val ≤ base ∧ base + c.size.val ≤ s.vaddr.val + s.memsz.val ∧
    (c.flags &&& 1#u64 ≠ 0#u64 → s.flags &&& 2#u32 ≠ 0#u32) ∧ (c.flags &&& 4#u64 ≠ 0#u64 → s.flags &&& 1#u32 ≠ 0#u32)

/-- The name at offset `o` of a section at `base` keeps its address, and what follows it has room. -/
def Keeps (c : Sec) (base : Nat) (p : Std.U64 × Pin) : Prop :=
  p.2.address.val = base + p.1.val ∧ p.1.val ≤ c.size.val ∧ c.size.val ≤ p.1.val + p.2.room.val

theorem write_flag : bald_elf_types.SHF_WRITE = ok 1#u64 := by unfold bald_elf_types.SHF_WRITE; rfl
theorem exec_flag : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by unfold bald_elf_types.SHF_EXECINSTR; rfl
theorem write_bit : bald_elf_types.PF_W = ok 2#u32 := by unfold bald_elf_types.PF_W; rfl
theorem exec_bit : bald_elf_types.PF_X = ok 1#u32 := by unfold bald_elf_types.PF_X; rfl
theorem load_kind : bald_elf_types.PT_LOAD = 1#u32 := by unfold bald_elf_types.PT_LOAD; rfl

variable {σ : Type} [Foreign σ] [Calls σ] {T : Type} (inst : core.ops.function.Fn T (Std.U64 × Std.U64) Bool)

theorem permits_ok (base stop : Std.U64) (c : Sec) (s : Seg) (fits : stop.val = base.val + c.size.val) :
    ∃ b, stays.closure.Insts.CoreOpsFunctionFnTupleShared7SegmentBool.call inst (base,stop,c) s = ok b ∧
      (b = true → Permits s c base.val) := by
  have sat : (core.num.U64.saturating_add s.vaddr s.memsz).val ≤ s.vaddr.val + s.memsz.val := by
    unfold core.num.U64.saturating_add UScalar.saturating_add
    rw [UScalar.max_def]
    change (BitVec.ofNat 64 (min (2^64 - 1) (s.vaddr.val + s.memsz.val))).toNat ≤ _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  unfold stays.closure.Insts.CoreOpsFunctionFnTupleShared7SegmentBool.call
  simp only [load_kind,write_flag,exec_flag,write_bit,exec_bit,lift,bind_ok]
  show ∃ b, (if s.kind = 1#u32 then _ else _) = ok b ∧ _
  by_cases a : s.kind = 1#u32
  case neg => exact ⟨false,by rw [ite_eq_right a],by simp⟩
  rw [ite_eq_left a]
  by_cases b : s.vaddr ≤ base
  case neg => exact ⟨false,by rw [ite_eq_right b],by simp⟩
  rw [ite_eq_left b]
  by_cases d : stop ≤ core.num.U64.saturating_add s.vaddr s.memsz
  case neg => exact ⟨false,by rw [ite_eq_right d],by simp⟩
  rw [ite_eq_left d]
  have low : s.vaddr.val ≤ base.val := b
  have high : stop.val ≤ (core.num.U64.saturating_add s.vaddr s.memsz).val := d
  have good : (c.flags &&& 1#u64 ≠ 0#u64 → s.flags &&& 2#u32 ≠ 0#u32) → (c.flags &&& 4#u64 ≠ 0#u64 → s.flags &&& 1#u32 ≠ 0#u32) →
      Permits s c base.val := fun w x => ⟨a,low,by omega,w,x⟩
  have run (h : c.flags &&& 1#u64 ≠ 0#u64 → s.flags &&& 2#u32 ≠ 0#u32) :
      ∃ b, (if c.flags &&& 4#u64 = 0#u64 then ok true else ok (s.flags &&& 1#u32 != 0#u32)) = ok b ∧ (b = true → Permits s c base.val) := by
    by_cases x : c.flags &&& 4#u64 = 0#u64
    · exact ⟨true,by rw [ite_eq_left x],fun _ => good h (fun n => absurd x n)⟩
    · exact ⟨_,by rw [ite_eq_right x],fun t => good h fun _ => bne_iff_ne.mp t⟩
  by_cases w : c.flags &&& 1#u64 = 0#u64
  · rw [ite_eq_left w]; exact run fun n => absurd w n
  · rw [ite_eq_right w]
    by_cases w' : (s.flags &&& 2#u32 != 0#u32) = true
    · rw [ite_eq_left w']; exact run fun _ => bne_iff_ne.mp w'
    · exact ⟨false,by rw [ite_eq_right w'],by simp⟩

theorem keeps_ok (base : Std.U64) (c : Sec) (p : Std.U64 × Pin) (fits : base.val + c.size.val < 2^64) :
    ∃ b, stays.closure_1.Insts.CoreOpsFunctionFnTupleShared6PairU64PinnedBool.call inst (base,c) p = ok b ∧
      (b = true → Keeps c base.val p) := by
  obtain ⟨v,p⟩ := p
  unfold stays.closure_1.Insts.CoreOpsFunctionFnTupleShared6PairU64PinnedBool.call
  simp only [lift,bind_ok]
  show ∃ b, (if p.address = _ then _ else _) = ok b ∧ _
  by_cases a : p.address = core.num.U64.wrapping_add base v
  case neg => exact ⟨false,by rw [ite_eq_right a],by simp⟩
  rw [ite_eq_left a]
  by_cases b : v ≤ c.size
  case neg => exact ⟨false,by rw [ite_eq_right b],by simp⟩
  rw [ite_eq_left b]
  have le : v.val ≤ c.size.val := b
  obtain ⟨z,run,wrap,val⟩ := Straight.minus64 c.size v le
  refine ⟨decide (z ≤ p.room),by simp only [run,wrap,lift,bind_ok],fun h => ⟨?_,le,?_⟩⟩
  · have := congrArg UScalar.val a
    rw [this]
    change (base.bv + v.bv).toNat = _
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change base.val + v.val < _; omega)
  · have : z.val ≤ p.room.val := of_decide_eq_true h
    simp only; omega

/-- **Where a section stays.** Each name in it keeps its address and room, its place is aligned and in a LOAD segment that allows
what the section needs, one old range has all of it, and nothing placed before meets it. -/
theorem stays_known (pins : Slice (Std.U64 × Pin)) (c : Sec) (segments : Slice Seg) (held : T) (taken : bald_elf_replace_spans.Taken (σ := σ))
    (base : Std.U64) (ran : stays inst pins c segments held taken = ok (some base)) :
    pins.val ≠ [] ∧ (∀ p ∈ pins.val, Keeps c base.val p) ∧ max c.align.val 1 ∣ base.val ∧ base.val + c.size.val < 2^64 ∧
      (∃ s ∈ segments.val, Permits s c base.val) ∧ inst.call held (base,c.size) = ok true ∧
      bald_elf_replace_spans.Taken.meets taken base c.size = ok false := by
  unfold stays at ran
  obtain ⟨o,first,ran⟩ := PartialLoop.bound ran
  cases o with
  | none =>
    obtain ⟨cf,h,ran⟩ := PartialLoop.bound ran
    simp only [core.option.Try.branch] at h
    obtain rfl := ParseRun.same h
    simp [core.option.FromResidual.from_residual] at ran
  | some first_ =>
  obtain ⟨v,pin⟩ := first_
  obtain ⟨cf,h,ran⟩ := PartialLoop.bound ran
  simp only [core.option.Try.branch] at h
  obtain rfl := ParseRun.same h
  have some_ : pins.val ≠ [] := by
    intro empty
    simp [core.slice.Slice.first,empty] at first
  obtain ⟨at_,_,ran⟩ := PartialLoop.bound ran
  obtain ⟨o1,h1,ran⟩ := PartialLoop.bound ran
  have add : U64.checked_add at_ c.size = o1 := ParseRun.same h1
  have sum := Std.U64.checked_add_bv_spec at_ c.size
  rw [add] at sum
  obtain ⟨cf,h,ran⟩ := PartialLoop.bound ran
  cases o1 with
  | none =>
    simp only [core.option.Try.branch] at h
    obtain rfl := ParseRun.same h
    simp [core.option.FromResidual.from_residual] at ran
  | some stop =>
  simp only [core.option.Try.branch] at h
  obtain rfl := ParseRun.same h
  simp only at sum
  have fits : at_.val + c.size.val < 2^64 := by have : stop.val < 2^64 := stop.bv.isLt; omega
  obtain ⟨m,h,ran⟩ := PartialLoop.bound ran
  obtain rfl := ParseRun.same h
  obtain ⟨i1,rem,ran⟩ := PartialLoop.bound ran
  obtain ⟨fit,ask,ran⟩ := PartialLoop.bound ran
  have yes : fit = true ∧ at_ = base := by
    cases fit <;> simp [core.bool.Bool.then_some] at ran
    exact ⟨rfl,ran⟩
  obtain ⟨rfl,rfl⟩ := yes
  -- Every test held.
  by_cases aligned : i1 = 0#u64
  case neg => rw [ite_eq_right aligned] at ask; simp at ask
  rw [ite_eq_left aligned] at ask
  have top : (core.cmp.impls.OrdU64.max c.align 1#u64).val = max c.align.val 1 := by
    unfold core.cmp.impls.OrdU64.max; split <;> scalar_tac
  have dvd : max c.align.val 1 ∣ at_.val := by
    have spec := Straight.result (UScalar.rem_spec at_ (y := core.cmp.impls.OrdU64.max c.align 1#u64) (by omega))
    obtain ⟨z,run,val⟩ := spec
    obtain rfl : z = i1 := ParseRun.same (run.symm.trans rem)
    rw [aligned,top] at val
    exact Nat.dvd_of_mod_eq_zero (by simpa using val.symm)
  obtain ⟨key,each⟩ : ∃ key : Std.U64 × Pin → Bool, ∀ p, stays.closure_1.Insts.CoreOpsFunctionFnTupleShared6PairU64PinnedBool.call inst (at_,c) p = ok (key p) ∧
      (key p = true → Keeps c at_.val p) := ⟨_,fun p => (keeps_ok inst at_ c p fits).choose_spec⟩
  obtain ⟨j,all⟩ := ScanOn.all (stays.closure_1.Insts.CoreOpsFunctionFnMutTupleShared6PairU64PinnedBool inst) (at_,c) key pins
    fun p _ => (Straight.pass (each p).1 _).trans rfl
  obtain ⟨key',each'⟩ : ∃ key : Seg → Bool, ∀ s, stays.closure.Insts.CoreOpsFunctionFnTupleShared7SegmentBool.call inst (at_,stop,c) s = ok (key s) ∧
      (key s = true → Permits s c at_.val) := ⟨_,fun s => (permits_ok inst at_ stop c s sum.2.1).choose_spec⟩
  obtain ⟨j',any⟩ := ScanOn.any (stays.closure.Insts.CoreOpsFunctionFnMutTupleShared7SegmentBool inst) (at_,stop,c) key' segments
    fun s _ => (Straight.pass (each' s).1 _).trans rfl
  obtain ⟨i2,iter,ask⟩ := PartialLoop.bound ask
  obtain rfl : (⟨pins,0⟩ : core.slice.iter.Iter _) = i2 := ParseRun.same iter
  rw [all] at ask
  simp only [bind_ok] at ask
  cases every : pins.val.all key with
  | false => simp [every] at ask
  | true =>
  rw [every] at ask
  obtain ⟨i3,iter,ask⟩ := PartialLoop.bound ask
  obtain rfl : (⟨segments,0⟩ : core.slice.iter.Iter _) = i3 := ParseRun.same iter
  rw [any] at ask
  simp only [bind_ok] at ask
  cases found : segments.val.any key' with
  | false => simp [found] at ask
  | true =>
  rw [found] at ask
  obtain ⟨b2,holds,ask⟩ := PartialLoop.bound ask
  cases b2 with
  | false => simp at ask
  | true =>
  simp only [ite_true] at ask
  obtain ⟨b3,meets,ask⟩ := PartialLoop.bound ask
  cases b3 with
  | true => simp at ask
  | false =>
  obtain ⟨s,mem,yes⟩ := List.any_eq_true.mp found
  exact ⟨some_,fun p hp => (each p).2 (List.all_eq_true.mp every p hp),dvd,fits,⟨s,mem,(each' s).2 yes⟩,holds,meets⟩

#print axioms stays_known

end StaysPut
