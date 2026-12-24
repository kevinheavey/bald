import ScanLoads
import ScanLocal
import LinkTlsLower
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! The scan of a relocation in a static link: the fields of its row, and
the symbols that no other module can take over. -/
namespace Scan.Static

private theorem bits {t} {x y : IScalar t} (h : x.bv = y.bv) : x = y := by
  cases x; cases y; cases h; rfl
open Scan.Forms
variable {σ : Type} [Foreign σ] [Calls σ]

theorem halves (i : Std.U64) (lt : i.val < 2^32) : ∃ y : Std.U32,
    (do let r ← core.convert.num.TryFromU32U64.try_from i
        core.result.Result.expect core.fmt.DebugTryFromIntError r s) = ok y ∧ y.val = i.val := by
  obtain ⟨r,go,fits,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec i)
  obtain ⟨y,rfl,same⟩ := fits (by scalar_tac)
  exact ⟨y,by simp only [go,bind_ok,bind_tc_ok,core.result.Result.expect],same⟩

/-- The row of a relocation, as the reference decodes it. -/
def row (r : bald_elf_abi.Rela) : LinkCrel.Record :=
  ⟨r.r_offset.val,r.r_info.val / 2^32,r.r_info.val % 2^32,r.r_addend.bv.toNat⟩

theorem code (r : bald_elf_abi.Rela) : ∃ t : Std.U32, bald_elf_abi.Rela.rtype r = ok t ∧ t.val = (row r).code := by
  have low : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = r.r_info.val % 2^32 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  obtain ⟨y,run,same⟩ := halves (s := toStr "masked ELF64 r_info half fits u32") _ (by rw [low]; exact Nat.mod_lt _ (by decide))
  exact ⟨y,by unfold bald_elf_abi.Rela.rtype; simp only [lift,bind_ok,bind_tc_ok]; exact run,by rw [same,low]; rfl⟩

theorem symbol (r : bald_elf_abi.Rela) : ∃ t : Std.U32, bald_elf_abi.Rela.sym r = ok t ∧ t.val = (row r).symbol := by
  have high : (⟨r.r_info.bv >>> 32⟩ : Std.U64).val = r.r_info.val / 2^32 := by
    change (r.r_info.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  obtain ⟨y,run,same⟩ := halves (s := toStr "upper ELF64 r_info half fits u32") ⟨r.r_info.bv >>> 32⟩
    (by rw [high]; have : r.r_info.val < 2^64 := r.r_info.hBounds; omega)
  refine ⟨y,?_,by rw [same,high]; rfl⟩
  unfold bald_elf_abi.Rela.sym
  first | rw [Straight.shr _ _ (by decide)] | rw [Straight.shrU64 _ _ (by decide)]
  simp only [lift,bind_ok,bind_tc_ok]
  exact run

/-- A file of an executable. -/
structure Program (cx : bald_reloc_scan_loop.FileCx) : Prop where
  shared : cx.shared = false
  wide : cx.obj.elf32 = false
  known : ∀ g ∈ cx.globals.val, g.val < cx.global_flags.val.length
  named : ∀ g ∈ cx.globals.val, g.val < cx.common.resolution.globals.val.length

/-- No other module takes over the symbol with this place, so its global does not have the flag 1. -/
def Home (cx : bald_reloc_scan_loop.FileCx) (n : Nat) : Prop := ∀ (si : Std.Usize) g, si.val = n →
  bald_reloc_scan_loop.FileCx.global cx si = ok (some g) → ∀ f, cx.global_flags.val[g.val]? = some f → f.val % 2 = 0

/-- A file of a static link at fixed addresses. No other module takes over a
symbol or defines one, so no global has the flags 1 and 8 for that. -/
structure Closed (cx : bald_reloc_scan_loop.FileCx) : Prop extends Program cx where
  fixed : ∀ f ∈ cx.global_flags.val, f.val % 2 = 0
  own : ∀ f ∈ cx.global_flags.val, f &&& 8#u8 = 0#u8
  direct : cx.common.gnu_hidden_calls = false

theorem Closed.home {cx : bald_reloc_scan_loop.FileCx} (closed : Closed cx) (n : Nat) : Home cx n :=
  fun _ _ _ _ f is => closed.fixed f (List.mem_of_getElem? is)

/-- What the scan reads about the symbol of a relocation. -/
def Full.Of (s : Full) (cx : bald_reloc_scan_loop.FileCx) (r : bald_elf_abi.Rela) : Prop :=
  s.cx = cx ∧ s.rela = r ∧ s.rtype.val = (row r).code ∧ s.si.val = (row r).symbol ∧ s.flags.val % 2 = 0

theorem interposable (s : Full) (even : s.flags.val % 2 = 0) : Full.interposable s = ok none := by
  have bit : (s.flags &&& 1#u8) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    exact (Nat.and_two_pow_sub_one_eq_mod s.flags.val 1).trans even
  unfold Full.interposable core.option.Option.filter
  cases s.gidx with
  | none => rfl
  | some g =>
    simp only [Full.interposable.closure.Insts.CoreOpsFunctionFnOnceTupleShared4GlobalIdBool.call_once,GF_INTERPOSABLE,
      show (1#u8 <<< 0#i32 : Result Std.U8) = ok 1#u8 by rw [Straight.shl _ _ (by decide)]; rfl,lift,bind_ok,bind_tc_ok,bit,
      bne_self_eq_false,Bool.false_eq_true,ite_false]

theorem listed (cx : bald_reloc_scan_loop.FileCx) (si : Std.Usize) : ∃ g,
    bald_reloc_scan_loop.FileCx.global cx si = ok g ∧ ∀ x, g = some x → x ∈ cx.globals.val := by
  unfold bald_reloc_scan_loop.FileCx.global
  simp only [lift,bind_ok,bind_tc_ok]
  cases Usize.checked_sub si cx.obj.first_global with
  | none => exact ⟨none,by simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok],by simp⟩
  | some i =>
    have pick : (do
        let o1 ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_input_types.GlobalId) cx.globals i
        core.option.Option.copied bald_input_types.GlobalId.Insts.CoreMarkerCopy o1) = ok cx.globals.val[i.val]? := by
      have : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_input_types.GlobalId) cx.globals i =
        ok cx.globals.val[i.val]? := rfl
      rw [this]; simp only [bind_ok,bind_tc_ok,core.option.Option.copied]
    refine ⟨cx.globals.val[i.val]?,by simp only [core.option.Try.branch,bind_ok,bind_tc_ok]; exact pick,fun x is => ?_⟩
    exact List.mem_of_getElem? is

/-- The flags of the global that a relocation names. -/
theorem Home.even {cx : bald_reloc_scan_loop.FileCx} {n : Nat} (home : Home cx n) {u : Std.U32} (is : u.val = n) {g : Option bald_input_types.GlobalId}
    (at_ : bald_reloc_scan_loop.FileCx.global cx (UScalar.cast .Usize u) = ok g) :
    ∀ x, g = some x → ∀ f, cx.global_flags.val[x.val]? = some f → f.val % 2 = 0 := by
  intro x e
  refine home _ x ?_ (e ▸ at_)
  rw [UScalar.cast_val_eq,← is]
  exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)

/-- What holds of the flags of every global that is named, and of none, holds of the flags that the scan reads. -/
theorem flag_of (cx : bald_reloc_scan_loop.FileCx) (known : ∀ g ∈ cx.globals.val, g.val < cx.global_flags.val.length) (g : Option bald_input_types.GlobalId)
    (own : ∀ x, g = some x → x ∈ cx.globals.val) (P : Std.U8 → Prop) (zero : P 0#u8) (home : ∀ x, g = some x → ∀ f, cx.global_flags.val[x.val]? = some f → P f) :
    ∃ f : Std.U8, core.option.Option.map_or scan_tls_call.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8 g 0#u8 cx.global_flags = ok f ∧ P f := by
  cases g with
  | none => exact ⟨0#u8,rfl,zero⟩
  | some x =>
    have lt := known x (own x rfl)
    have same : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := x.hBounds; have : x.val < 2^32 := this; scalar_tac)
    refine ⟨cx.global_flags.val[x.val],?_,home x rfl _ (List.getElem?_eq_getElem lt)⟩
    simp only [core.option.Option.map_or,scan_tls_call.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8.call_once,
      bald_input_types.GlobalId.index,bind_ok,bind_tc_ok]
    obtain ⟨b,run,is⟩ := Straight.result (Slice.index_usize_spec cx.global_flags (UScalar.cast .Usize x) (by rw [same]; exact lt))
    rw [run,is]
    simp only [same]

theorem flags (cx : bald_reloc_scan_loop.FileCx) (known : ∀ g ∈ cx.globals.val, g.val < cx.global_flags.val.length) (g : Option bald_input_types.GlobalId)
    (own : ∀ x, g = some x → x ∈ cx.globals.val) (home : ∀ x, g = some x → ∀ f, cx.global_flags.val[x.val]? = some f → f.val % 2 = 0) : ∃ f : Std.U8,
    core.option.Option.map_or scan_tls_call.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8 g 0#u8 cx.global_flags = ok f ∧
      f.val % 2 = 0 := by
  exact flag_of cx known g own (fun f => f.val % 2 = 0) rfl home

/-- This symbol is the function that resolves thread-local accesses. -/
def Resolver (obj : bald_input_types.ObjectFile) (n : Nat) : Prop := ∃ s, obj.symbols.val[n]? = some s ∧
  ∃ b, bald_input_types.ObjectFile.sym_name obj s = ok b ∧ nats b = resolver

/-- The relocation types that name the callee of each code sequence. -/
def callees (large indirect : Bool) : List Nat := if large then [31] else if indirect then [9,41] else [2,4]

theorem resolved (obj : bald_input_types.ObjectFile) (r y : bald_elf_abi.Rela) (i : Std.U64) (large indirect : Bool)
    (code_ : (row y).code ∈ callees large indirect) (at_ : (row y).offset = (row r).offset + i.val)
    (addend : (row y).addend = if large then 0 else 2^64-4) (named : Resolver obj (row y).symbol) :
    scan_tls_call.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared7RelaBool.call_once (large,indirect,obj,r,i) y = ok true := by
  obtain ⟨t,rt,vt⟩ := code y
  obtain ⟨u,ru,vu⟩ := symbol y
  obtain ⟨sum,go,go',vs⟩ := Straight.plus64 r.r_offset i (by
    have : y.r_offset.val = r.r_offset.val + i.val := at_
    rw [← this]; have := y.r_offset.hBounds; scalar_tac)
  have kind : (if large then (do let i1 ← bald_elf_abi.Rela.rtype y; ok (decide (i1 = bald_elf_types.R_X86_64_PLTOFF64)))
      else if indirect then (do
        let i1 ← bald_elf_abi.Rela.rtype y
        match i1 with | 9#uscalar => ok true | 41#uscalar => ok true | _ => ok false)
      else (do
        let i1 ← bald_elf_abi.Rela.rtype y
        match i1 with | 2#uscalar => ok true | 4#uscalar => ok true | _ => ok false) : Result Bool) = ok true := by
    rw [← vt] at code_
    have of (n : Std.U32) (h : t.val = n.val) : t = n := UScalar.eq_of_val_eq h
    cases large with
    | true =>
      simp only [callees,ite_true,List.mem_singleton] at code_
      rw [of 31#u32 code_] at rt
      simp [rt,bald_elf_types.R_X86_64_PLTOFF64]
    | false => cases indirect with
      | true =>
        simp only [callees,Bool.false_eq_true,ite_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at code_
        rcases code_ with h | h
        · rw [of 9#u32 h] at rt; simp only [rt,bind_ok,bind_tc_ok]; rfl
        · rw [of 41#u32 h] at rt; simp only [rt,bind_ok,bind_tc_ok]; rfl
      | false =>
        simp only [callees,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at code_
        rcases code_ with h | h
        · rw [of 2#u32 h] at rt; simp only [rt,bind_ok,bind_tc_ok]; rfl
        · rw [of 4#u32 h] at rt; simp only [rt,bind_ok,bind_tc_ok]; rfl
  have place : y.r_offset = sum := UScalar.eq_of_val_eq (at_.trans vs.symm)
  have low : y.r_addend = if large then 0#i64 else (-4)#i64 := by
    have : y.r_addend.bv.toNat = if large then 0 else 2^64-4 := addend
    cases large <;> exact bits (BitVec.eq_of_toNat_eq this)
  obtain ⟨s,is,b,read,same⟩ := named
  have cast : (UScalar.cast .Usize u : Std.Usize).val = (row y).symbol := by
    rw [UScalar.cast_val_eq,← vu]
    exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)
  have found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Sym) obj.symbols
      (UScalar.cast .Usize u) = ok (some s) := by
    change ok (obj.symbols.val[(UScalar.cast .Usize u : Std.Usize).val]?) = _
    rw [cast,is]
  unfold scan_tls_call.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared7RelaBool.call_once
  refine (Straight.pass kind _).trans ?_
  have low' : (if large then ok 0#i64 else ok (-4)#i64 : Result Std.I64) = ok y.r_addend := by rw [low]; cases large <;> rfl
  simp only [bind_ok,bind_tc_ok,go,go',place,ite_true,low',ru,lift,found,core.option.Option.is_some_and,
    scan_tls_call.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleShared14SymBool.call_once,read,eq_exact,same]
  rfl

end Scan.Static
