import ApplyValue

/-! The applier's fields hold what the reference's rules for x86-64 say. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- Rust allocates at most `isize::MAX` bytes. -/
def Roomy (s : Slice Std.U8) : Prop := s.val.length + 8 ≤ Std.Usize.max

theorem code {t : Std.U32} {n : Nat} (h : t.val = n) (small : n < 2 ^ 32) : t = ⟨BitVec.ofNat 32 n⟩ := by
  apply (UScalar.eq_equiv _ _).mpr
  rw [h]; exact (Nat.mod_eq_of_lt small).symm

theorem fits (s : Slice Std.U8) (k : Std.Usize) (t : Std.U32) (w : Std.Usize) (big : Roomy s)
    (width : bald_output_apply_util.reloc_width t = ok w) (small : w.val ≤ 8) (room : k.val + w.val ≤ s.val.length) :
    bald_output_apply_util.field_fits s k t = ok true := by
  unfold Roomy at big
  obtain ⟨m, add, wrap, is⟩ := Straight.plusSize k 8#usize (by simp; omega)
  obtain ⟨n, add', wrap', is'⟩ := Straight.plusSize k w (by omega)
  have a : k ≤ Slice.len s := by simp [UScalar.le_equiv]; omega
  have b : n ≤ Slice.len s := by simp [UScalar.le_equiv]; omega
  simp only [bald_output_apply_util.field_fits, a, add, wrap, width, add', wrap', b, lift, bind_ok, bind_tc_ok, ite_true, decide_true, ite_self]

/-- The write returned, and changed these bytes from `k` on. `call` says that it
also dealt with the next relocation. -/
def Wrote {ε} (r : Result (core.result.Result Bool ε × Slice Std.U8)) (s : Slice Std.U8) (k : Nat) (call : Bool)
    (bytes : List Std.U8) : Prop :=
  ∃ t, r = ok (.Ok call, t) ∧ t.val = s.val.setSlice! k bytes

variable (I : Bool) (s : Slice Std.U8) (i : ApplyInput (σ := σ)) {x : Int}

theorem abs64 (free : i.layout.applied_symbolic_word i.obj i.resolution i.job i.sym_idx = ok false)
    (v : Is (core.num.I64.wrapping_add i.symbol i.addend) x) (room : i.off.val + 8 ≤ s.val.length) :
    Wrote (basic.apply I s i .Absolute64) s i.off.val false (little 8 (CoreLink.Patch.word 8 x)) := by
  obtain ⟨t, run, is⟩ := write64 s i.off (IScalar.hcast .U64 (core.num.I64.wrapping_add i.symbol i.addend)) room
  refine ⟨t, ?_, by rw [is, v.word64]⟩
  simp only [basic.apply, free, run, lift, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_false]

theorem pc64 {t : Std.I64} (found : (if i.layout.lld then ok i.symbol else i.preemptible_ifunc_target i.symbol) = ok t)
    (v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add t i.addend) i.place) x) (room : i.off.val + 8 ≤ s.val.length) :
    Wrote (basic.apply I s i .PcRelative64) s i.off.val false (little 8 (CoreLink.Patch.word 8 x)) := by
  obtain ⟨u, run, is⟩ := write64 s i.off _ room
  refine ⟨u, ?_, by rw [is, v.word64]⟩
  simp only [basic.apply, found, run, lift, bind_ok, bind_tc_ok]

private theorem opened {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

/-- A 32-bit word that no record fills keeps its value. -/
theorem narrow (free : i.layout.symbolic_rela_word i.obj i.resolution i.job i.sym_idx = ok false) :
    i.layout.symbolic_rela_word32 i.obj i.resolution i.job i.sym_idx = ok false := by
  have loaded : i.layout.symbolic_loaded_word32 i.obj i.resolution i.job i.sym_idx = ok false := by
    simp only [bald_output_apply_types.RelocationLayout.symbolic_loaded_word32, free, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_false]
  unfold bald_output_apply_types.RelocationLayout.symbolic_rela_word32
  split
  · rename_i pie
    unfold bald_output_apply_types.RelocationLayout.symbolic_rela_word at free
    obtain ⟨id, id_, free⟩ := opened free
    obtain ⟨at_, at_is, free⟩ := opened free
    obtain ⟨_, _, free⟩ := opened free
    obtain ⟨_, _, free⟩ := opened free
    obtain ⟨_, _, free⟩ := opened free
    simp only [pie, ite_true] at free
    obtain ⟨sec, sec_, free⟩ := opened free
    obtain ⟨flag, flag_, free⟩ := opened free
    simp only [id_, at_is, sec_, flag_, loaded, lift, bind_ok, bind_tc_ok, ite_self]
  · rfl

theorem abs32 (free : i.layout.symbolic_rela_word i.obj i.resolution i.job i.sym_idx = ok false)
    (v : Is (core.num.I64.wrapping_add i.symbol i.addend) x) (fits : x % 2 ^ 64 < 2 ^ 32) (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (basic.apply I s i .Absolute32) s i.off.val false (little 4 (CoreLink.Patch.word 4 x)) := by
  obtain ⟨t, run, is⟩ := write32 s i.off (IScalar.hcast .U32 (core.num.I64.wrapping_add i.symbol i.addend)) room
  refine ⟨t, ?_, by rw [is, v.word32]⟩
  have low : ¬ (IScalar.hcast .U64 (core.num.I64.wrapping_add i.symbol i.addend) > UScalar.cast .U64 core.num.U32.MAX) := by
    rw [gt_iff_lt, UScalar.lt_equiv, v.word64]
    have top : (UScalar.cast .U64 core.num.U32.MAX : Std.U64).val = 2 ^ 32 - 1 := by decide +kernel
    rw [top]; simp only [CoreLink.Patch.word]; omega
  simp only [basic.apply, narrow i free, low, run, lift, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_false]

theorem signed32 (v : Is (core.num.I64.wrapping_add i.symbol i.addend) x) (fits : Small 32 (SystemLink.reduce .signed x))
    (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (basic.apply I s i .Signed32) s i.off.val false (little 4 (CoreLink.Patch.word 4 x)) := by
  obtain ⟨t, run, is⟩ := write32 s i.off (IScalar.hcast .U32 (core.num.I64.wrapping_add i.symbol i.addend)) room
  refine ⟨t, ?_, by rw [is, v.word32]⟩
  rw [← v.val] at fits
  simp only [basic.apply, check_i32, fits, core.result.Result.is_err, run, lift, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_true, ite_false]

theorem pc32 {t : Std.I64} (here : basic.loader_fills i = ok false) (found : basic.branch_target i = ok t)
    (straight : basic.threaded_jump i t = ok none)
    (v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add t i.addend) i.place) x) (fits : Small 32 (SystemLink.reduce .signed x))
    (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (basic.apply I s i .PcRelative32) s i.off.val false (little 4 (CoreLink.Patch.word 4 x)) := by
  obtain ⟨u, run, is⟩ := write32 s i.off _ room
  refine ⟨u, ?_, by rw [is, v.word32]⟩
  rw [← v.val] at fits
  simp only [basic.apply, here, found, straight, pc32_value _ _ _ fits, run, lift, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_false]

theorem abs16 (v : Is (core.num.I64.wrapping_add i.symbol i.addend) x)
    (fits : -2 ^ 15 ≤ SystemLink.reduce .signed x ∧ SystemLink.reduce .signed x < 2 ^ 16) (room : i.off.val + 2 ≤ s.val.length) :
    Wrote (basic.apply I s i .Absolute16) s i.off.val false (little 2 (CoreLink.Patch.word 2 x)) := by
  obtain ⟨t, run, is⟩ := put16 s i.off (IScalar.hcast .U16 (core.num.I64.wrapping_add i.symbol i.addend)) room
  refine ⟨t, ?_, by rw [is, v.word16]⟩
  rw [← v.val] at fits
  generalize eq : core.num.I64.wrapping_add i.symbol i.addend = w at *
  cases l : i.layout.lld <;>
    simp only [basic.apply, eq, l, inside (-32768)#i64 65536#i64 w (by simp; omega), inside (-65536)#i64 65536#i64 w (by simp; omega), run, lift, bind_ok, bind_tc_ok,
      Bool.false_eq_true, ite_true, ite_false]

theorem pc16 (v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place) x)
    (fits : Small 16 (SystemLink.reduce .signed x)) (room : i.off.val + 2 ≤ s.val.length) :
    Wrote (basic.apply I s i .PcRelative16) s i.off.val false (little 2 (CoreLink.Patch.word 2 x)) := by
  obtain ⟨t, run, is⟩ := put_signed16 s i.off
    (IScalar.cast .I16 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place)) room
  refine ⟨t, ?_, by rw [is, v.signed16]⟩
  rw [← v.val] at fits
  simp only [Small] at fits
  generalize eq : core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place = w at *
  cases l : i.layout.lld <;>
    simp only [basic.apply, eq, l, inside (-32768)#i64 32768#i64 w (by simp; omega),
      inside (-65536)#i64 65536#i64 w (by simp; omega), run, lift, bind_ok, bind_tc_ok, uncurry,
      Bool.false_eq_true, ite_true, ite_false]

theorem abs8 (v : Is (core.num.I64.wrapping_add i.symbol i.addend) x)
    (fits : -2 ^ 7 ≤ SystemLink.reduce .signed x ∧ SystemLink.reduce .signed x < 2 ^ 8) (room : i.off.val + 1 ≤ s.val.length) :
    Wrote (basic.apply I s i .Absolute8) s i.off.val false (little 1 (CoreLink.Patch.word 1 x)) := by
  obtain ⟨t, run, is⟩ := update s i.off (IScalar.hcast .U8 (core.num.I64.wrapping_add i.symbol i.addend)) (by omega)
  refine ⟨t, ?_, by rw [is, ← v.word8, little, little, byte_val]⟩
  rw [← v.val] at fits
  generalize eq : core.num.I64.wrapping_add i.symbol i.addend = w at *
  cases l : i.layout.lld <;>
    simp only [basic.apply, eq, l, inside (-128)#i64 256#i64 w (by simp; omega), inside (-256)#i64 256#i64 w (by simp; omega), run, lift, bind_ok, bind_tc_ok,
      Bool.false_eq_true, ite_true, ite_false]

theorem pc8 (v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place) x)
    (fits : Small 8 (SystemLink.reduce .signed x)) (room : i.off.val + 1 ≤ s.val.length) :
    Wrote (basic.apply I s i .PcRelative8) s i.off.val false (little 1 (CoreLink.Patch.word 1 x)) := by
  obtain ⟨t, run, is⟩ := update s i.off (IScalar.hcast .U8 (IScalar.cast .I8
    (core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place))) (by omega)
  refine ⟨t, ?_, by rw [is, ← v.signed8, little, little, byte_val]⟩
  rw [← v.val] at fits
  simp only [Small] at fits
  generalize eq : core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place = w at *
  have a : ¬ w < IScalar.cast .I64 core.num.I8.MIN := by
    rw [IScalar.lt_equiv, show (IScalar.cast .I64 core.num.I8.MIN : Std.I64).val = -2 ^ 7 by decide +kernel]; omega
  have b : ¬ w > IScalar.cast .I64 core.num.I8.MAX := by
    rw [gt_iff_lt, IScalar.lt_equiv, show (IScalar.cast .I64 core.num.I8.MAX : Std.I64).val = 2 ^ 7 - 1 by decide +kernel]; omega
  simp only [basic.apply, eq, a, b, run, lift, bind_ok, bind_tc_ok, ite_false]

/-- The size of the symbol, or zero where none is known. -/
def sized (o : Option Std.U64) (a : Std.I64) : Std.I64 :=
  match o with
  | none => 0#i64
  | some n => core.num.I64.wrapping_add (UScalar.hcast .I64 n) a

theorem size32 {o : Option Std.U64} (found : basic.size i = ok o) (v : Is (sized o i.addend) x)
    (low : i.layout.lld = true → SystemLink.reduce .signed x < 2 ^ 31) (fits : 0 ≤ SystemLink.reduce .signed x ∧ SystemLink.reduce .signed x < 2 ^ 32)
    (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (basic.apply I s i .Size32) s i.off.val false (little 4 (CoreLink.Patch.word 4 x)) := by
  obtain ⟨t, run, is⟩ := write32 s i.off (IScalar.hcast .U32 (sized o i.addend)) room
  refine ⟨t, ?_, by rw [is, v.word32]⟩
  rw [← v.val] at fits low
  have size : core.option.Option.map_or (basic.apply.closure.Insts.CoreOpsFunctionFnOnceTupleU64I64 I) o 0#i64 i.addend =
      ok (sized o i.addend) := by cases o <;> simp [core.option.Option.map_or, sized, basic.apply.closure.Insts.CoreOpsFunctionFnOnceTupleU64I64, basic.apply.closure.Insts.CoreOpsFunctionFnOnceTupleU64I64.call_once, lift]
  simp only [basic.apply, found, size, check_word32 _ _ fits low, core.result.Result.is_err, run, lift, bind_ok, bind_tc_ok,
    Bool.false_eq_true, ite_false]

theorem size64 {o : Option Std.U64} (found : basic.size i = ok o) (v : Is (sized o i.addend) x)
    (room : i.off.val + 8 ≤ s.val.length) :
    Wrote (basic.apply I s i .Size64) s i.off.val false (little 8 (CoreLink.Patch.word 8 x)) := by
  obtain ⟨t, run, is⟩ := write64 s i.off (IScalar.hcast .U64 (sized o i.addend)) room
  refine ⟨t, ?_, by rw [is, v.word64]⟩
  have size : core.option.Option.map_or (basic.apply.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64 I) o 0#u64 i.addend =
      ok (IScalar.hcast .U64 (sized o i.addend)) := by
    cases o with
    | none =>
      have zero : 0#u64 = IScalar.hcast .U64 0#i64 := (UScalar.eq_equiv _ _).mpr (by decide +kernel)
      simp [core.option.Option.map_or, sized, zero]
    | some n =>
      simp only [core.option.Option.map_or, sized, basic.apply.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64,
        basic.apply.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once]
      refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)
      change (UScalar.wrapping_add_signed n i.addend).bv = (n.bv.setWidth 64 + i.addend.bv).signExtend 64
      rw [UScalar.wrapping_add_signed_bv_eq, BitVec.setWidth_eq]; rw [BitVec.signExtend_eq]
      exact congrArg (n.bv + ·) (BitVec.signExtend_eq _)
  simp only [basic.apply, found, size, run, lift, bind_ok, bind_tc_ok]

/-- A GOT relocation starts by naming its symbol. -/
def Named (i : ApplyInput (σ := σ)) (target : bald_input_types.InputSymbolId) : Prop :=
  ∃ f n, bald_input_types.InputSectionId.impl.file i.job.section = ok f ∧
    bald_input_types.SymbolId.from_usize_unchecked i.sym_idx = ok n ∧ bald_input_types.InputSymbolId.new f n = ok target

variable {target : bald_input_types.InputSymbolId} (known : Named i target)
include known

theorem gotpc32 (v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add (UScalar.hcast .I64 i.layout.got_base) i.addend) i.place) x)
    (fits : Small 32 (SystemLink.reduce .signed x)) (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (got.apply I s i .GotPc32) s i.off.val false (little 4 (CoreLink.Patch.word 4 x)) := by
  obtain ⟨_, _, file, sym, new⟩ := known
  obtain ⟨t, run, is⟩ := write32 s i.off _ room
  refine ⟨t, ?_, by rw [is, v.word32]⟩
  rw [← v.val] at fits
  simp only [got.apply, file, sym, new, sap, check_i32, fits, core.result.Result.is_err, run, lift, bind_ok, bind_tc_ok,
    Bool.false_eq_true, ite_true, ite_false]

theorem gotpc64 (v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add (UScalar.hcast .I64 i.layout.got_base) i.addend) i.place) x)
    (room : i.off.val + 8 ≤ s.val.length) :
    Wrote (got.apply I s i .GotPc64) s i.off.val false (little 8 (CoreLink.Patch.word 8 x)) := by
  obtain ⟨_, _, file, sym, new⟩ := known
  obtain ⟨t, run, is⟩ := write64 s i.off _ room
  refine ⟨t, ?_, by rw [is, v.word64]⟩
  simp only [got.apply, file, sym, new, sap, run, lift, bind_ok, bind_tc_ok]

theorem gotoff64 (v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) (UScalar.hcast .I64 i.layout.got_base)) x)
    (room : i.off.val + 8 ≤ s.val.length) :
    Wrote (got.apply I s i .GotOffset64) s i.off.val false (little 8 (CoreLink.Patch.word 8 x)) := by
  obtain ⟨_, _, file, sym, new⟩ := known
  obtain ⟨t, run, is⟩ := write64 s i.off _ room
  refine ⟨t, ?_, by rw [is, v.word64]⟩
  simp only [got.apply, file, sym, new, sap, run, lift, bind_ok, bind_tc_ok]

theorem pltoff64 {t : Std.I64} (found : (if (i.symbol != 0#i64) = true then i.preemptible_plt_target i.symbol else i.plt_target i.symbol) = ok t)
    (v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add t i.addend) (UScalar.hcast .I64 i.layout.got_base)) x)
    (room : i.off.val + 8 ≤ s.val.length) :
    Wrote (got.apply I s i .PltOffset64) s i.off.val false (little 8 (CoreLink.Patch.word 8 x)) := by
  obtain ⟨_, _, file, sym, new⟩ := known
  obtain ⟨u, run, is⟩ := write64 s i.off _ room
  refine ⟨u, ?_, by rw [is, v.word64]⟩
  simp only [got.apply, file, sym, new, found, sap, run, lift, bind_ok, bind_tc_ok]

variable {slot : Std.U64} (has : bald_output_apply_routing.got_addr_offset i.obj i.resolution i.layout target = ok (.Ok slot))
include has

theorem got32 (v : Is (core.num.I64.wrapping_add (UScalar.hcast .I64 (core.num.U64.wrapping_sub
      (core.num.U64.wrapping_add i.layout.got_addr slot) i.layout.got_base)) i.addend) x)
    (fits : Small 32 (SystemLink.reduce .signed x)) (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (got.apply I s i .Got32) s i.off.val false (little 4 (CoreLink.Patch.word 4 x)) := by
  obtain ⟨_, _, file, sym, new⟩ := known
  obtain ⟨t, run, is⟩ := write32 s i.off _ room
  refine ⟨t, ?_, by rw [is, v.word32]⟩
  rw [← v.val] at fits
  simp only [got.apply, file, sym, new, has, core.result.Result.Insts.CoreOpsTry.branch, check_i32, fits,
    core.result.Result.is_err, run, lift, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_true, ite_false]

theorem got64 (v : Is (core.num.I64.wrapping_add (UScalar.hcast .I64 (core.num.U64.wrapping_sub
      (core.num.U64.wrapping_add i.layout.got_addr slot) i.layout.got_base)) i.addend) x)
    (room : i.off.val + 8 ≤ s.val.length) :
    Wrote (got.apply I s i .Got64) s i.off.val false (little 8 (CoreLink.Patch.word 8 x)) := by
  obtain ⟨_, _, file, sym, new⟩ := known
  obtain ⟨t, run, is⟩ := write64 s i.off (IScalar.hcast .U64 (core.num.I64.wrapping_add (UScalar.hcast .I64 (core.num.U64.wrapping_sub
      (core.num.U64.wrapping_add i.layout.got_addr slot) i.layout.got_base)) i.addend)) room
  refine ⟨t, ?_, by rw [is, v.word64]⟩
  have same (a : Std.U64) (b : Std.I64) : core.num.U64.wrapping_add a (IScalar.hcast .U64 b) =
      IScalar.hcast .U64 (core.num.I64.wrapping_add (UScalar.hcast .I64 a) b) := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    change a.bv + b.bv.signExtend 64 = (a.bv.setWidth 64 + b.bv).signExtend 64
    simp
  simp only [got.apply, file, sym, new, has, core.result.Result.Insts.CoreOpsTry.branch, same, run, lift, bind_ok, bind_tc_ok]

theorem gotpcrel64 (v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add (UScalar.hcast .I64
      (core.num.U64.wrapping_add i.layout.got_addr slot)) i.addend) i.place) x) (room : i.off.val + 8 ≤ s.val.length) :
    Wrote (got.apply I s i .GotPcRelative64) s i.off.val false (little 8 (CoreLink.Patch.word 8 x)) := by
  obtain ⟨_, _, file, sym, new⟩ := known
  obtain ⟨t, run, is⟩ := write64 s i.off _ room
  refine ⟨t, ?_, by rw [is, v.word64]⟩
  simp only [got.apply, file, sym, new, has, core.result.Result.Insts.CoreOpsTry.branch, sap, run, lift, bind_ok, bind_tc_ok]

omit known has

/-- The mode of the output, as the GOT rules see it. -/
def pic (i : ApplyInput (σ := σ)) : Bool := i.layout.pie || i.layout.shared

/-- What the applier does to the instruction before a GOTPCREL field. -/
def Relaxed (s : Slice Std.U8) (i : ApplyInput (σ := σ)) (done : Bool) (t : Slice Std.U8) : Prop :=
  ∃ flags use_ imm, (if i.layout.x86_relax then i.global_flags else ok none) = ok flags ∧
    got.got_use i flags (pic i) = ok use_ ∧ got.immediate i flags (pic i) use_ = ok imm ∧
    got.relax s i.off (i.rtype, use_) (pic i, imm) (i.layout.x86_call_nop.byte, i.layout.x86_call_nop.suffix)
      (i.symbol, i.addend, i.place) = ok (done, t)

omit [ForeignCalls σ] in
theorem picked (i : ApplyInput (σ := σ)) : (if i.layout.pie then ok true else ok i.layout.shared) = ok (pic i) := by
  unfold pic; cases i.layout.pie <;> rfl

include known in
theorem relaxed {t : Slice Std.U8} (h : Relaxed s i true t) : got.apply I s i .GotPcRelative = ok (.Ok false, t) := by
  obtain ⟨_, _, file, sym, new⟩ := known
  obtain ⟨_, _, _, a, b, c, d⟩ := h
  simp only [got.apply, file, sym, new, a, picked, b, c, d, bind_ok, bind_tc_ok, uncurry, ite_true]

include known has in
theorem gotpcrel (kept : Relaxed s i false s) (v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add (UScalar.hcast .I64
      (core.num.U64.wrapping_add i.layout.got_addr slot)) i.addend) i.place) x)
    (fits : Small 32 (SystemLink.reduce .signed x)) (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (got.apply I s i .GotPcRelative) s i.off.val false (little 4 (CoreLink.Patch.word 4 x)) := by
  obtain ⟨_, _, file, sym, new⟩ := known
  obtain ⟨_, _, _, a, b, c, d⟩ := kept
  obtain ⟨t, run, is⟩ := write32 s i.off _ room
  refine ⟨t, ?_, by rw [is, v.word32]⟩
  rw [← v.val] at fits
  simp only [got.apply, file, sym, new, a, picked, b, c, d, has, core.result.Result.Insts.CoreOpsTry.branch, sap, check_i32, fits,
    core.result.Result.is_err, run, lift, bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_true, ite_false]

/-- Offsets from the thread pointer or to a TLS slot. -/
theorem put_i32 {v : Std.I64} (h : Is v x) (fits : Small 32 (SystemLink.reduce .signed x)) (room : i.off.val + 4 ≤ s.val.length) :
    ∃ t, (∀ what, tls.put_i32 I s i v what = ok (.Ok (), t)) ∧ t.val = s.val.setSlice! i.off.val (little 4 (CoreLink.Patch.word 4 x)) := by
  obtain ⟨t, run, is⟩ := write32 s i.off (IScalar.hcast .U32 v) room
  refine ⟨t, fun what => ?_, by rw [is, h.word32]⟩
  rw [← h.val] at fits
  simp only [tls.put_i32, check_i32, fits, core.result.Result.is_err, run, lift, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_true, ite_false]

theorem tp32 {v : Std.I64} (found : tls.tp_offset i = ok v) (h : Is v x) (fits : Small 32 (SystemLink.reduce .signed x))
    (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (tls.apply I s i (.Offset .Tp32)) s i.off.val false (little 4 (CoreLink.Patch.word 4 x)) := by
  obtain ⟨t, run, is⟩ := put_i32 I s i h fits room
  exact ⟨t, by simp only [tls.apply, tls.apply_offset, found, run, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, uncurry], is⟩

theorem dtp32 {v : Std.I64} (found : tls.dtp_offset i = ok v) (h : Is v x) (fits : Small 32 (SystemLink.reduce .signed x))
    (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (tls.apply I s i (.Offset .Dtp32)) s i.off.val false (little 4 (CoreLink.Patch.word 4 x)) := by
  obtain ⟨t, run, is⟩ := put_i32 I s i h fits room
  exact ⟨t, by simp only [tls.apply, tls.apply_offset, found, run, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, uncurry], is⟩

theorem tp64 {v : Std.I64} (found : tls.tp_offset i = ok v) (h : Is v x) (room : i.off.val + 8 ≤ s.val.length) :
    Wrote (tls.apply I s i (.Offset .Tp64)) s i.off.val false (little 8 (CoreLink.Patch.word 8 x)) := by
  obtain ⟨t, run, is⟩ := write64 s i.off (IScalar.hcast .U64 v) room
  refine ⟨t, ?_, by rw [is, h.word64]⟩
  simp only [tls.apply, tls.apply_offset, found, run, core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok, bind_tc_ok, uncurry]

theorem dtp64 {v : Std.I64} (found : tls.dtp_offset i = ok v) (h : Is v x) (room : i.off.val + 8 ≤ s.val.length) :
    Wrote (tls.apply I s i (.Offset .Dtp64)) s i.off.val false (little 8 (CoreLink.Patch.word 8 x)) := by
  obtain ⟨t, run, is⟩ := write64 s i.off (IScalar.hcast .U64 v) room
  refine ⟨t, ?_, by rw [is, h.word64]⟩
  simp only [tls.apply, tls.apply_offset, found, run, core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok, bind_tc_ok, uncurry]

/-- TLSGD in an output that keeps the call to `__tls_get_addr`. -/
theorem tlsgd {e : Std.I64} (shared : i.layout.shared = true) (exec : tls.shared_initial_exec i = ok false)
    (found : tls.tls_entry i .Index = ok (.Ok e))
    (h : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add e i.addend) i.place) x)
    (fits : Small 32 (SystemLink.reduce .signed x)) (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (tls.apply I s i .GeneralDynamic) s i.off.val false (little 4 (CoreLink.Patch.word 4 x)) := by
  obtain ⟨t, run, is⟩ := put_i32 I s i h fits room
  refine ⟨t, ?_, is⟩
  simp only [tls.apply, tls.apply_general_dynamic, shared, exec, found, run, core.result.Result.Insts.CoreOpsTry.branch, lift,
    bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_true, ite_false]

theorem tlsld {o : Std.U64} {g p : Int} (place : Is i.place p) (shared : i.layout.shared = true) (found : bald_got_types.GotTable.offset_of i.layout.got .TlsLdIndex = ok (.Ok o))
    (small : i.layout.got_addr.val + o.val < 2 ^ 64) (at_ : i.layout.got_addr.val + o.val = g)
    (fits : Small 32 (SystemLink.reduce .signed (g + i.addend.val - p))) (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (tls.apply I s i .LocalDynamic) s i.off.val false (little 4 (CoreLink.Patch.word 4 (g + i.addend.val - p))) := by
  obtain ⟨e, add, add_w, e_is⟩ := Straight.plus64 i.layout.got_addr o (by scalar_tac)
  have here : Is (UScalar.hcast .I64 e) g := (Is.unsigned e).eq (by omega)
  obtain ⟨t, run, is⟩ := put_i32 I s i ((here.add (Is.self i.addend)).sub place) fits room
  refine ⟨t, ?_, is⟩
  simp only [tls.apply, tls.apply_local_dynamic, shared, found, add, add_w, run, core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok, bind_tc_ok,
    uncurry, ite_true]

theorem tlsdesc {e : Std.I64} (shared : i.layout.shared = true) (exec : tls.shared_initial_exec i = ok false)
    (found : tls.tls_entry i .Descriptor = ok (.Ok e))
    (h : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add e i.addend) i.place) x)
    (fits : Small 32 (SystemLink.reduce .signed x)) (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (tls.apply I s i .Descriptor) s i.off.val false (little 4 (CoreLink.Patch.word 4 x)) := by
  obtain ⟨t, run, is⟩ := put_i32 I s i h fits room
  refine ⟨t, ?_, is⟩
  simp only [tls.apply, tls.apply_descriptor, shared, exec, found, run, core.result.Result.Insts.CoreOpsTry.branch, lift,
    bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_true, ite_false]

/-- GOTTPOFF through its slot: the symbol can come from another module, or
the instruction has no form that takes the offset. -/
theorem gottpoff {e : Std.I64} (back : i.addend = (-4)#i64)
    (kept : i.layout.shared = true ∨ i.layout.shared = false ∧ (tls.imported i = ok true ∨
      tls.imported i = ok false ∧ tls.rewrite_got_tp_offset s i = ok (false, s)))
    (found : tls.tls_entry i .TpOff = ok (.Ok e))
    (h : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add e i.addend) i.place) x)
    (fits : Small 32 (SystemLink.reduce .signed x)) (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (tls.apply I s i .GotTpOffset) s i.off.val false (little 4 (CoreLink.Patch.word 4 x)) := by
  obtain ⟨t, run, is⟩ := put_i32 I s i h fits room
  refine ⟨t, ?_, is⟩
  rw [back] at run
  rcases kept with shared | ⟨shared, there | ⟨there, none_⟩⟩
  · simp only [tls.apply, tls.apply_got_tp_offset, shared, back, found, run, core.result.Result.Insts.CoreOpsTry.branch, lift,
      bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_true, bne_self_eq_false, ite_false]
  · simp only [tls.apply, tls.apply_got_tp_offset, shared, there, back, found, run, core.result.Result.Insts.CoreOpsTry.branch, lift,
      bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_true, bne_self_eq_false, ite_false]
  · simp only [tls.apply, tls.apply_got_tp_offset, shared, there, none_, back, found, run, core.result.Result.Insts.CoreOpsTry.branch, lift,
      bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_true, bne_self_eq_false, ite_false]

end Apply
