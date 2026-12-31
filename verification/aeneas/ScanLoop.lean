import ScanTypes
import LoopRounds

/-! The loop over the relocations of one section, and what it does in a
static link at fixed addresses. -/
open Aeneas Aeneas.Std Result ControlFlow bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Scan.Loop
open bald_reloc_scan_loop
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The global with this number in the file. -/
def globalAt (cx : FileCx) (n : Nat) : Option bald_input_types.GlobalId :=
  if cx.obj.first_global.val ≤ n then cx.globals.val[n - cx.obj.first_global.val]? else none

theorem global_exact (cx : FileCx) (si : Std.Usize) : FileCx.global cx si = ok (globalAt cx si.val) := by
  unfold FileCx.global globalAt
  simp only [lift,bind_ok,bind_tc_ok]
  have h := Usize.checked_sub_bv_spec si cx.obj.first_global
  cases e : Usize.checked_sub si cx.obj.first_global with
  | none =>
    rw [e] at h
    have : ¬cx.obj.first_global.val ≤ si.val := by scalar_tac
    simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok,this,ite_false]
  | some v =>
    rw [e] at h
    have : cx.obj.first_global.val ≤ si.val ∧ v.val = si.val - cx.obj.first_global.val := by constructor <;> scalar_tac
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_input_types.GlobalId) cx.globals v = ok cx.globals.val[v.val]? := rfl
    simp only [core.option.Try.branch,get,bind_ok,bind_tc_ok,this.1,this.2,ite_true,core.option.Option.copied]

end Scan.Loop

namespace Scan.Static
open Scan.Forms bald_reloc_scan_loop bald_reloc_records
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The number of relocations in a table. -/
def count : Relocations → Nat
  | .Full rows => rows.val.length
  | .Compact rows => rows.val.length

theorem len_exact (rows : Relocations) : ∃ n, Relocations.len rows = ok n ∧ n.val = count rows := by
  cases rows <;> exact ⟨_,rfl,rfl⟩

/-- In a loaded section, a loop that keeps `keep` without an error visits rows until the last one is done. -/
theorem scan_keeps {A C : Type} (ifuncs : Bool) (target : RelocScan A C) (cx : FileCx) (shndx : Std.Usize) (rows : Relocations)
    (alloc_ : Bool) (head : bald_elf_abi.Shdr) (is : cx.obj.sections.val[shndx.val]? = some head)
    (loaded : head.sh_flags &&& 2#u64 ≠ 0#u64) (once : cx.common.all_errors = false)
    (keep : Nat → A → target.Section → demands.Demands → Prop)
    (step : ∀ t s out i, i.val < count rows → keep i.val t s out → ∃ n t' s' out',
      scan_relocation ifuncs target t s cx (shndx,rows,i) alloc_ out = ok (.Ok n,t',s',out') ∧
        1 ≤ n.val ∧ i.val + n.val ≤ count rows ∧ keep (i.val + n.val) t' s' out')
    (t : A) (s : target.Section) (out : demands.Demands) (start : keep 0 t s out) :
    ∃ t' s' out', scan_relocations ifuncs target t cx shndx rows alloc_ s out = ok (.Ok (),t',s',out') ∧ keep (count rows) t' s' out' := by
  obtain ⟨len,rl,vl⟩ := len_exact rows
  have fits : count rows ≤ Std.Usize.max := by rw [← vl]; scalar_tac
  have lt : shndx.val < cx.obj.sections.val.length := (List.getElem?_eq_some_iff.mp is).1
  obtain ⟨h,rh,vh⟩ := Straight.result (Slice.index_usize_spec cx.obj.sections shndx lt)
  have : h = head := by rw [vh]; exact Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans is)
  subst this
  have flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
    simp only [bald_elf_types.SHF_ALLOC]; rw [Straight.shl _ _ (by decide)]; rfl
  unfold scan_relocations
  suffices all : ∀ k, ∀ (i : Std.Usize) t s out, i.val + k = count rows → keep i.val t s out →
      ∃ t' s' out', scan_relocations_loop ifuncs target cx t cx.file cx.shared cx.has_ifuncs shndx rows alloc_ s out i =
        ok (t',s',out',none) ∧ keep (count rows) t' s' out' by
    obtain ⟨t',s',out',run,done_⟩ := all (count rows) 0#usize t s out (Nat.zero_add _) start
    refine ⟨t',s',out',?_,done_⟩
    simp only [rh,flag,loaded,once,run,uncurry,Bool.false_eq_true,ite_false,lift,bind_ok,bind_tc_ok]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i t s out at_ now
    unfold scan_relocations_loop
    by_cases done_ : i.val < count rows
    swap
    · have over : ¬i < len := by change ¬i.val < len.val; omega
      have : i.val = count rows := by omega
      refine ⟨t,s,out,LoopRounds.last ?_,this ▸ now⟩
      simp only [scan_relocations_loop.body,rl,over,ite_false,uncurry,bind_ok,bind_tc_ok]
    · obtain ⟨n,t',s',out',run,pos,room,next⟩ := step t s out i done_ now
      obtain ⟨j,add,add',vj⟩ := Straight.plusSize i n (by omega)
      have more : i < len := by change i.val < len.val; omega
      obtain ⟨t2,s2,out2,rest,last_⟩ := ih (count rows - j.val) (by omega) j t' s' out' (by omega) (by rw [vj]; exact next)
      refine ⟨t2,s2,out2,(LoopRounds.more ?_).trans (by unfold scan_relocations_loop at rest; exact rest),last_⟩
      simp only [scan_relocations_loop.body,rl,more,ite_true,run,add,add',uncurry,lift,bind_ok,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch]

/-! What the x86-64 target answers in a link without an IFUNC. -/

/-- The x86-64 target of the scan. -/
abbrev target : RelocScan X86 Std.U8 := X86.Insts.Bald_reloc_scan_loopRelocScanU8

/-- The x86-64 scan leaves out sections that are not loaded. -/
theorem quiet_debug : RelocScan.DEBUG.default X86 Std.U8 = false := by simp only [RelocScan.DEBUG.default]

/-- A global keeps a fixed offset in this image when it is base-relative
and neither preemptible, imported, indirect nor undefined weak. Locals
need the absolute and IFUNC checks on their own symbol table entry. -/
def imageTarget (cx : FileCx) (ifuncs : Bool) (n : Nat) : Bool :=
  match Scan.Loop.globalAt cx n with
  | none => cx.obj.symbols.val[n]?.any fun s =>
    s.st_shndx != 65521#u16 && (!ifuncs || (s.st_info &&& 15#u8) != 10#u8)
  | some g => cx.global_flags.val[g.val]?.any fun f => decide ((f &&& 61#u8) = 4#u8)

theorem image_target_exact (cx : FileCx) (ifuncs : Bool) (si : Std.Usize) :
    FileCx.bound_to_image ifuncs cx si = ok (imageTarget cx ifuncs si.val) := by
  unfold FileCx.bound_to_image imageTarget
  rw [Scan.Loop.global_exact]
  cases found : Scan.Loop.globalAt cx si.val with
  | none =>
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Sym)
        cx.obj.symbols si = ok cx.obj.symbols.val[si.val]? := rfl
    simp only [get,bind_ok,bind_tc_ok]
    cases cx.obj.symbols.val[si.val]? with
    | none => rfl
    | some s =>
      simp only [core.option.Option.is_some_and,Option.any,
        FileCx.bound_to_image.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SymBool.call_once,
        bald_elf_abi.Sym.is_abs,bald_elf_abi.Sym.sym_type,bald_elf_abi.SHN_ABS,bald_elf_types.STT_GNU_IFUNC,
        lift,bind_ok,bind_tc_ok]
      by_cases abs : s.st_shndx = 65521#u16 <;> cases ifuncs <;> simp [abs]
  | some g =>
    have cast : (UScalar.cast .Usize g : Std.Usize).val = g.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have : g.val < 2^32 := g.hBounds; scalar_tac)
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8)
        cx.global_flags (UScalar.cast .Usize g) = ok cx.global_flags.val[g.val]? := by
      change ok cx.global_flags.val[(UScalar.cast .Usize g : Std.Usize).val]? = _
      rw [cast]
    simp only [bald_input_types.GlobalId.index,get,bind_ok,bind_tc_ok]
    cases cx.global_flags.val[g.val]? with
    | none => rfl
    | some f =>
      have mask : GF_INTERPOSABLE = ok 1#u8 ∧ GF_DYNAMIC = ok 8#u8 ∧ GF_IFUNC = ok 16#u8 ∧
          GF_UNDEFINED_WEAK = ok 32#u8 ∧ GF_BASE_REL = ok 4#u8 := by
        simp only [GF_INTERPOSABLE,GF_DYNAMIC,GF_IFUNC,GF_UNDEFINED_WEAK,GF_BASE_REL]
        repeat' first | constructor | rw [Straight.shl _ _ (by decide)] | rfl
      obtain ⟨one,eight,sixteen,thirtyTwo,four⟩ := mask
      simp only [one,eight,sixteen,thirtyTwo,four,lift,bind_ok,bind_tc_ok,Option.any,
        show (4#u8 ||| (1#u8 ||| 8#u8 ||| 16#u8 ||| 32#u8) : Std.U8) = 61#u8 from by decide]

/-- Only a PC32 or PLT32 use of such a target can bypass the class scan. -/
def skipPC (ifuncs : Bool) (cx : FileCx) (r : bald_elf_abi.Rela) : Bool :=
  (ifuncs || cx.common.pic) && decide ((row r).code = 2 ∨ (row r).code = 4) &&
    !cx.common.gnu_hidden_calls &&
    imageTarget cx ifuncs (row r).symbol

theorem classify_exact (x : X86) (cx : FileCx) (r : bald_elf_abi.Rela) (a : Bool) {ifuncs : Bool}
    (c : Std.U8) (is : X86.class_of x cx.obj r = ok (.Ok c)) :
    X86.Insts.Bald_reloc_scan_loopRelocScanU8.classify ifuncs x cx r a =
      ok (.Ok (if skipPC ifuncs cx r then none else some c)) := by
  obtain ⟨t,rt,vt⟩ := code r
  obtain ⟨u,ru,vu⟩ := symbol r
  have cast : (UScalar.cast .Usize u : Std.Usize).val = (row r).symbol := by
    rw [UScalar.cast_val_eq,← vu]
    exact Nat.mod_eq_of_lt (by have : u.val < 2^32 := u.hBounds; scalar_tac)
  simp only [X86.Insts.Bald_reloc_scan_loopRelocScanU8.classify,skipPC,is,rt,← vt,ru,cast,
    image_target_exact,bind_ok,bind_tc_ok,lift,core.result.Result.Insts.CoreOpsTry.branch]
  cases ifuncs <;> by_cases pic : cx.common.pic = true <;>
    simp [pic] <;> split
  all_goals try
    rename_i a b
    have e : ¬t.val = 2 := fun h => a (UScalar.eq_of_val_eq h)
    have f : ¬t.val = 4 := fun h => b (UScalar.eq_of_val_eq h)
    simp [e,f,bind_ok,bind_tc_ok]
  all_goals
    have pc : (row r).code = 2 ∨ (row r).code = 4 := by rw [← vt]; decide
    cases h : cx.common.gnu_hidden_calls <;> simp [vt,pc,h,bind_ok,bind_tc_ok]
    split <;> rfl

theorem fixed_pc (cx : FileCx) (r : bald_elf_abi.Rela) (pic : cx.common.pic = false) : skipPC false cx r = false := by
  simp [skipPC,pic]

#print axioms image_target_exact
#print axioms classify_exact

theorem absolute_total (x : X86) (c : Std.U8) : ∃ b, X86.Insts.Bald_reloc_scan_loopRelocScanU8.absolute x c = ok b := by
  have abs64 : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_ABS64 = ok 2#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_ABS64]; rw [Straight.shl _ _ (by decide)]; rfl
  exact ⟨c &&& 2#u8 != 0#u8,by simp only [X86.Insts.Bald_reloc_scan_loopRelocScanU8.absolute,abs64,lift,bind_ok,bind_tc_ok]⟩

theorem resolves_total (x : X86) (cx : FileCx) (direct : cx.common.gnu_hidden_calls = false) (c : Std.U8) :
    ∃ b, X86.Insts.Bald_reloc_scan_loopRelocScanU8.resolves x cx c = ok b ∧ (c &&& 12#u8 ≠ 0#u8 → b = true) := by
  have full : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_FULL = ok 8#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_FULL]; rw [Straight.shl _ _ (by decide)]; rfl
  have pie : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_PIE_ABS = ok 4#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_PIE_ABS]; rw [Straight.shl _ _ (by decide)]; rfl
  have symbol : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_SYMBOL = ok 128#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_SYMBOL]; rw [Straight.shl _ _ (by decide)]; rfl
  simp only [X86.Insts.Bald_reloc_scan_loopRelocScanU8.resolves,full,pie,symbol,direct,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  split
  · exact ⟨_,rfl,fun _ => rfl⟩
  · rename_i none_
    refine ⟨_,rfl,fun some_ => absurd ?_ some_⟩
    have within : c &&& 12#u8 = c &&& (8#u8 ||| 4#u8 ||| 128#u8) &&& 12#u8 := by
      apply UScalar.eq_of_val_eq
      simp only [UScalar.val_and,Nat.and_assoc]
      rfl
    rw [within,show c &&& (8#u8 ||| 4#u8 ||| 128#u8) = 0#u8 from Classical.byContradiction fun no => none_ (bne_iff_ne.mpr no)]
    exact UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact Nat.zero_and _)

theorem scan_exact (x : X86) (c : Std.U8) (s : Site) (text : X86Section) (out : demands.Demands) :
    X86.Insts.Bald_reloc_scan_loopRelocScanU8.scan x c s text out = (do let (r,b) ← X86.site x c s text out; ok (r,x,text,b)) := rfl

theorem decoded (r : CompactRela) : ∃ x, CompactRela.decode r = ok x := by
  unfold CompactRela.decode
  simp only [KIND_BITS]
  first
  | rw [Straight.shrBy _ _ (by decide),Straight.shlBy _ _ (by decide)]
    simp only [lift,bind_ok,bind_tc_ok]
    rw [Straight.shl _ _ (by decide)]
    simp only [bind_ok,bind_tc_ok]
    rw [Straight.sub _ _ (by decide)]
    simp only [bind_ok,bind_tc_ok]
    exact ⟨_,rfl⟩
  | simp only [lift,bind_ok,bind_tc_ok]
    exact ⟨_,rfl⟩

theorem read (rows : Relocations) (i : Std.Usize) (lt : i.val < count rows) :
    ∃ r, Relocations.get rows i = ok (some r) ∧ ∀ s, ∃ s', Relocations.at_with_scratch rows i s = ok (r,s') := by
  cases rows with
  | Full rows =>
    have is : rows.val[i.val]? = some rows.val[i.val] := List.getElem?_eq_getElem lt
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) rows i = ok (some rows.val[i.val]) := by
      rw [← is]; rfl
    refine ⟨rows.val[i.val],?_,fun s => ⟨s,?_⟩⟩
    · simp only [Relocations.get,got,bind_ok,bind_tc_ok,core.option.Option.copied]
    · simp only [Relocations.at_with_scratch,got,bind_ok,bind_tc_ok,core.option.Option.expect,Result.ofOption]
  | Compact rows =>
    have is : rows.val[i.val]? = some rows.val[i.val] := List.getElem?_eq_getElem lt
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice CompactRela) rows i = ok (some rows.val[i.val]) := by
      rw [← is]; rfl
    obtain ⟨x,rx⟩ := decoded rows.val[i.val]
    refine ⟨x,?_,fun s => ⟨some x,?_⟩⟩
    · simp only [Relocations.get,got,bind_ok,bind_tc_ok,core.option.Option.map,
        Relocations.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CompactRelaRela.call_once,rx]
    · simp only [Relocations.at_with_scratch,got,bind_ok,bind_tc_ok,core.option.Option.expect,Result.ofOption,rx,core.mem.maybe_uninit.MaybeUninit.write,uncurry]

theorem past (rows : Relocations) (i : Std.Usize) (over : ¬i.val < count rows) : Relocations.get rows i = ok none := by
  cases rows with
  | Full rows =>
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) rows i = ok none := by
      rw [← (List.getElem?_eq_none (Nat.not_lt.mp over) : rows.val[i.val]? = none)]; rfl
    simp only [Relocations.get,got,bind_ok,bind_tc_ok,core.option.Option.copied]
  | Compact rows =>
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice CompactRela) rows i = ok none := by
      rw [← (List.getElem?_eq_none (Nat.not_lt.mp over) : rows.val[i.val]? = none)]; rfl
    simp only [Relocations.get,got,bind_ok,bind_tc_ok,core.option.Option.map]

/-- The rows that a sequence consumed. -/
theorem taken (rows : Relocations) (i n : Std.Usize) (fits : i.val + n.val ≤ count rows) : ∃ a b,
    Relocations.slice (core.slice.index.SliceIndexRangeFromUsizeSlice _) (core.slice.index.SliceIndexRangeFromUsizeSlice _) rows ⟨i⟩ = ok a ∧
      Relocations.slice (core.slice.index.SliceIndexRangeToUsizeSlice _) (core.slice.index.SliceIndexRangeToUsizeSlice _) a ⟨n⟩ = ok b ∧ count b = n.val := by
  have over {α : Type} (s : Slice α) (h : i.val + n.val ≤ s.val.length) : ∃ a b,
      core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice α) s ⟨i⟩ = ok (some a) ∧
        core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice α) a ⟨n⟩ = ok (some b) ∧ b.val.length = n.val := by
    have left : (s.drop i).val.length = s.val.length - i.val := by simp [Slice.drop]
    refine ⟨s.drop i,_,ite_eq_left (by change i.val ≤ s.val.length; omega),ite_eq_left ?_,?_⟩
    · change n.val ≤ (s.drop i).val.length
      omega
    · simp [List.slice]
      omega
  cases rows with
  | Full rows =>
    obtain ⟨a,b,ra,rb,size⟩ := over rows fits
    refine ⟨.Full a,.Full b,?_,?_,size⟩
    · simp only [Relocations.slice,Relocations.get_range,ra,bind_ok,bind_tc_ok,core.option.Option.map,core.option.Option.expect,Result.ofOption,
        P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceRelaRelocations.call_once,Relocations.Full.constructor]
    · simp only [Relocations.slice,Relocations.get_range,rb,bind_ok,bind_tc_ok,core.option.Option.map,core.option.Option.expect,Result.ofOption,
        P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceRelaRelocations.call_once,Relocations.Full.constructor]
  | Compact rows =>
    obtain ⟨a,b,ra,rb,size⟩ := over rows fits
    refine ⟨.Compact a,.Compact b,?_,?_,size⟩
    · simp only [Relocations.slice,Relocations.get_range,ra,bind_ok,bind_tc_ok,core.option.Option.map,core.option.Option.expect,Result.ofOption,
        P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceCompactRelaRelocations.call_once,Relocations.Compact.constructor]
    · simp only [Relocations.slice,Relocations.get_range,rb,bind_ok,bind_tc_ok,core.option.Option.map,core.option.Option.expect,Result.ofOption,
        P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceCompactRelaRelocations.call_once,Relocations.Compact.constructor]

/-- The number of noted references to a name that is still undefined. -/
def noted (out : demands.Demands) : Nat := (out.consumed_deferred.map fun v => v.val.length).getD 0

/-- Only a GNU ld position-independent executable notes calls to hidden names. -/
theorem local_call_same (out : demands.Demands) (s : Site) (direct : s.cx.common.gnu_hidden_calls = false) :
    demands.Demands.local_call out s = ok out := by
  simp only [demands.Demands.local_call,direct,Bool.false_eq_true,ite_false]

/-- A row behind a relaxed access asks for no slot and no site. -/
theorem note_reference_same (cx : FileCx) (closed : Closed cx) (shndx : Std.Usize) (r : bald_elf_abi.Rela) (out : demands.Demands)
    (room : noted out < Std.Usize.max) : ∃ b, note_reference cx shndx r out = ok b ∧ b.got = out.got ∧ b.absolute = out.absolute ∧
      noted b ≤ noted out + 1 := by
  have dynamic : bald_reloc_scan.GF_DYNAMIC = ok 8#u8 := by
    simp only [bald_reloc_scan.GF_DYNAMIC]; rw [Straight.shl _ _ (by decide)]; rfl
  obtain ⟨n,rn⟩ : ∃ n, bald_elf_abi.Rela.sym r = ok n := (symbol r).elim fun n h => ⟨n,h.1⟩
  obtain ⟨o,ro,mem⟩ : ∃ o, FileCx.global cx (UScalar.cast .Usize n) = ok o ∧ ∀ g, o = some g → g ∈ cx.globals.val := by
    unfold FileCx.global
    simp only [lift,bind_ok,bind_tc_ok]
    cases Usize.checked_sub (UScalar.cast .Usize n) cx.obj.first_global with
    | none => exact ⟨none,by simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok],by simp⟩
    | some v => exact ⟨cx.globals.val[v.val]?,by cases h : cx.globals.val[v.val]? <;> simp [core.option.Try.branch,core.slice.Slice.get,core.option.Option.copied,h],
        fun g h => List.mem_of_getElem? h⟩
  unfold note_reference
  simp only [rn,ro,lift,bind_ok,bind_tc_ok]
  cases o with
  | none => exact ⟨out,rfl,rfl,rfl,by omega⟩
  | some g =>
    have g_ := mem g rfl
    have at_ : (UScalar.cast .Usize g : Std.Usize).val = g.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := g.hBounds; have := System.Platform.numBits_eq; rcases this with h | h <;> simp only [UScalarTy.numBits,h] <;> scalar_tac)
    obtain ⟨f,rf,vf⟩ := Straight.result (Slice.index_usize_spec cx.global_flags (UScalar.cast .Usize g) (by rw [at_]; exact closed.known g g_))
    have low : f &&& 8#u8 = 0#u8 := closed.own f (by rw [vf]; exact List.getElem_mem _)
    obtain ⟨x,rx⟩ : ∃ x, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_resolve_types.Global) cx.common.resolution.globals
        (UScalar.cast .Usize g) = ok x := by
      obtain ⟨x,rx,_⟩ := Straight.result (alloc.vec.Vec.index_usize_spec cx.common.resolution.globals (UScalar.cast .Usize g) (by rw [at_]; exact closed.named g g_))
      exact ⟨x,by simpa using rx⟩
    simp only [bald_input_types.GlobalId.index,rf,dynamic,low,rx,bind_ok,bind_tc_ok,bne_self_eq_false,Bool.false_eq_true,ite_false]
    cases kind : x.def <;> simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true]
    case DeferredUndef =>
      cases kept : out.consumed_deferred with
      | none =>
        obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.new (Std.Usize × Std.U64)) (shndx,r.r_offset) (by simp; scalar_tac))
        refine ⟨{ out with consumed_deferred := some v },?_,rfl,rfl,?_⟩
        · simp only [core.option.Option.get_or_insert_with,P.Insts.CoreOpsFunctionFnOnceTupleBox.call_once,Box.Insts.CoreDefaultDefault.default,
            alloc.vec.Vec.Insts.CoreDefaultDefault.default,uncurry,push,bind_ok,bind_tc_ok]
        · simp [noted,is,kept]
      | some old =>
        have few : old.val.length < Std.Usize.max := by simpa [noted,kept] using room
        obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec old (shndx,r.r_offset) few)
        refine ⟨{ out with consumed_deferred := some v },?_,rfl,rfl,?_⟩
        · simp only [core.option.Option.get_or_insert_with,uncurry,push,bind_ok,bind_tc_ok]
        · simp [noted,is,kept]
    all_goals exact ⟨out,rfl,rfl,rfl,by omega⟩

/-- The rows that a relaxed access consumed ask for no slot and no site. -/
theorem note_consumed_same (cx : FileCx) (closed : Closed cx) (shndx : Std.Usize) (rows : Relocations) (out : demands.Demands)
    (room : noted out + count rows ≤ Std.Usize.max) : ∃ b, note_consumed cx shndx rows out = ok b ∧ b.got = out.got ∧
      b.absolute = out.absolute ∧ noted b ≤ noted out + count rows := by
  obtain ⟨len,rl,vl⟩ := len_exact rows
  unfold note_consumed
  suffices go : ∀ k, ∀ (i : Std.Usize) a, i.val + k = count rows → a.got = out.got → a.absolute = out.absolute → noted a ≤ noted out + i.val →
      ∃ b, note_consumed_loop cx cx.file cx.shared cx.has_ifuncs shndx a rows i = ok b ∧ b.got = out.got ∧
        b.absolute = out.absolute ∧ noted b ≤ noted out + count rows from
    go (count rows) 0#usize out (Nat.zero_add _) rfl rfl (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro i a at_ got words few
    have over : ¬i < len := by change ¬i.val < len.val; omega
    refine ⟨a,?_,got,words,by omega⟩
    unfold note_consumed_loop
    refine LoopRounds.last ?_
    simp only [note_consumed_loop.body,rl,over,ite_false,bind_ok,bind_tc_ok]
  | succ k ih =>
    intro i a at_ got words few
    have more : i < len := by change i.val < len.val; omega
    obtain ⟨r,here,_⟩ := read rows i (by omega)
    obtain ⟨c,rc,gc,wc,fc⟩ := note_reference_same cx closed shndx r a (by omega)
    obtain ⟨j,add,add',vj⟩ := Straight.plusSize i 1#usize (by change i.val + 1 ≤ _; omega)
    replace vj : j.val = i.val + 1 := vj
    obtain ⟨b,rest,done_⟩ := ih j c (by omega) (gc.trans got) (wc.trans words) (by omega)
    refine ⟨b,?_,done_⟩
    unfold note_consumed_loop at rest ⊢
    refine (LoopRounds.more ?_).trans rest
    simp only [note_consumed_loop.body,rl,more,ite_true,Relocations.at,here,core.option.Option.expect,Result.ofOption,uncurry,rc,add,add',lift,bind_ok,bind_tc_ok]

/-- What a row has to satisfy: its symbol, field and type. -/
structure Row (cx : FileCx) (text : X86Section) (rows : Relocations) (i : Std.Usize) (r : bald_elf_abi.Rela) : Prop where
  own : (row r).code ∈ alone → ∀ n : Std.Usize, n.val = (row r).symbol → Local cx.obj n
  inside : (row r).offset ≤ text.bytes.val.length
  accepted : ∀ next, (∀ j : Std.Usize, j.val = i.val + 1 → Relocations.get rows j = ok next) →
    Accepted (nats text.bytes) cx.obj (row r) next

/-- From row `i` on, the reference accepts each access. A call belongs to the row before it and is not looked at alone. -/
inductive Heard (cx : FileCx) (text : X86Section) (rows : Relocations) : Nat → Prop
  | done {i : Nat} : count rows ≤ i → Heard cx text rows i
  | step {i : Std.Usize} {r : bald_elf_abi.Rela} : Relocations.get rows i = ok (some r) → Row cx text rows i r →
      ((row r).code ∈ plain ∨ Single (nats text.bytes) (row r) → Heard cx text rows (i.val + 1)) →
      ((∃ j y, j.val = i.val + 1 ∧ Relocations.get rows j = ok (some y) ∧ Call (nats text.bytes) cx.obj (row r) (row y)) → Heard cx text rows (i.val + 2)) →
      Heard cx text rows i.val

theorem Heard.of_all {cx : FileCx} {text : X86Section} {rows : Relocations} (all : ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) → Row cx text rows i r)
    (k : Nat) : ∀ i, count rows ≤ i + k → Heard cx text rows i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i le
    by_cases lt : i < count rows
    · obtain ⟨n,vn⟩ : ∃ n : Std.Usize, n.val = i := by
        obtain ⟨len,_,vl⟩ := len_exact rows
        exact ⟨Std.Usize.ofNatCore i (by have := len.hBounds; scalar_tac),by simp⟩
      subst vn
      obtain ⟨r,here,_⟩ := read rows n lt
      exact .step here (all n r here) (fun _ => ih (k-1) (by omega) _ (by omega)) (fun _ => if h : k = 1 then .done (by omega) else ih (k-2) (by omega) _ (by omega))
    · exact .done (by omega)

/-- In a static link with fixed addresses, Bald scans a loaded section whose
relocations the reference accepts without an error, and asks for no GOT slot. -/
theorem section_slots (self : X86) (first_ : self.options.initial_exec = none) (symbols absolute : Bool)
    (table : bald_reloc_scan_x86_64_classes.build_rclass false false symbols false absolute = ok self.classes)
    (text : X86Section) (cx : FileCx) (closed : Closed cx)
    (pic : cx.common.pic = false) (shndx : Std.Usize) (rows : Relocations)
    (head : bald_elf_abi.Shdr) (is : cx.obj.sections.val[shndx.val]? = some head) (loaded : head.sh_flags &&& 2#u64 ≠ 0#u64)
    (small : shndx.val < 2^32 ∧ count rows < 2^32) (room : text.bytes.val.length + 32 ≤ Std.Usize.max)
    (accepted : Heard cx text rows 0)
    (out : demands.Demands) (space : out.absolute.val.length + count rows ≤ Std.Usize.max)
    (space' : noted out + count rows ≤ Std.Usize.max) (once : cx.common.all_errors = false) :
    ∃ out', scan_relocations false (target (σ := σ)) self cx shndx rows true text out = ok (.Ok (),self,text,out') ∧ out'.got = out.got ∧
      out'.absolute.val.length ≤ out.absolute.val.length + count rows ∧ noted out' ≤ noted out + count rows := by
  let keep (i : Nat) (x : X86) (s : X86Section) (b : demands.Demands) : Prop :=
    Heard cx text rows i ∧ x = self ∧ s = text ∧ b.got = out.got ∧ b.absolute.val.length ≤ out.absolute.val.length + i ∧ noted b ≤ noted out + i
  suffices steps : ∀ x s a (i : Std.Usize), i.val < count rows → keep i.val x s a → ∃ n x' s' a',
      scan_relocation false (target (σ := σ)) x s cx (shndx,rows,i) true a = ok (.Ok n,x',s',a') ∧
        1 ≤ n.val ∧ i.val + n.val ≤ count rows ∧ keep (i.val + n.val) x' s' a' by
    obtain ⟨x,s,b,run,_,same,still,rest⟩ := scan_keeps false target cx shndx rows true head is loaded once keep steps self text out ⟨accepted,rfl,rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
    exact ⟨b,by rw [run,same,still],rest⟩
  intro x s a i lt now
  obtain ⟨heard,same,still,got,few,held⟩ := now
  subst same
  replace still : s = text := still
  rw [still]
  obtain ⟨r,here,scratch⟩ := read rows i lt
  obtain ⟨s',at_⟩ := scratch none
  have total : ∃ next, ∀ j : Std.Usize, j.val = i.val + 1 → Relocations.get rows j = ok next ∧ (next.isSome → j.val < count rows) := by
    obtain ⟨j,_,_,vj⟩ := Straight.plusSize i 1#usize (by change i.val + 1 ≤ _; omega)
    replace vj : j.val = i.val + 1 := vj
    have same (k : Std.Usize) (h : k.val = i.val + 1) : k = j := UScalar.eq_of_val_eq (h.trans vj.symm)
    by_cases more : j.val < count rows
    · obtain ⟨y,ry,_⟩ := read rows j more
      exact ⟨some y,fun k h => by rw [same k h]; exact ⟨ry,fun _ => more⟩⟩
    · exact ⟨none,fun k h => by rw [same k h]; exact ⟨past rows j more,by simp⟩⟩
  obtain ⟨next,after⟩ := total
  obtain ⟨good,single,double⟩ : Row cx text rows i r ∧ ((row r).code ∈ plain ∨ Single (nats text.bytes) (row r) → Heard cx text rows (i.val + 1)) ∧
      ((∃ j y, j.val = i.val + 1 ∧ Relocations.get rows j = ok (some y) ∧ Call (nats text.bytes) cx.obj (row r) (row y)) → Heard cx text rows (i.val + 2)) := by
    generalize same_ : i.val = k at heard
    cases heard with
    | done over => omega
    | @step i' r' here' good one two =>
      obtain rfl : i' = i := UScalar.eq_of_val_eq same_.symm
      obtain rfl : r' = r := by simpa using here'.symm.trans here
      exact ⟨good,one,two⟩
  have low : i.val < 2^32 := by omega
  have up : i.val + 1 ≤ Std.Usize.max := by omega
  obtain ⟨j,add,add',vj⟩ := Straight.plusSize i 1#usize (by change i.val + 1 ≤ _; omega)
  replace vj : j.val = i.val + 1 := vj
  have id_ : ∃ id, bald_input_types.SectionRelocationId.from_usize_unchecked shndx i = ok id := site_id shndx i small.1 (by omega)
  obtain ⟨id,rid⟩ := id_
  -- The absolute words are noted first.
  obtain ⟨c,cls⟩ : ∃ c, X86.class_of x cx.obj r = ok (.Ok c) := by
    obtain ⟨c,_,_,cls,_⟩ := no_slot x first_ symbols absolute table ⟨cx,shndx,rows,i,r,true⟩ text a closed.toProgram (closed.home _) pic (fun _ => True) trivial
      ⟨a,local_call_same a _ closed.direct,trivial⟩ ⟨small.1,low⟩ up next
      (fun j h => (after j h).1) good.own good.inside room (good.accepted next fun j h => (after j h).1)
    exact ⟨c,cls⟩
  obtain ⟨word,isWord⟩ := absolute_total (σ := σ) x c
  obtain ⟨a1,push1,got1,few1,held1⟩ : ∃ a1, (if word then (do
        let sri ← bald_input_types.SectionRelocationId.from_usize_unchecked shndx i
        let v ← alloc.vec.Vec.push a.absolute sri
        ok { a with absolute := v }) else ok a) = ok a1 ∧ a1.got = out.got ∧ a1.absolute.val.length ≤ out.absolute.val.length + i.val + 1 ∧
        noted a1 ≤ noted out + i.val := by
    cases word
    · exact ⟨a,rfl,got,by omega,held⟩
    · obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.absolute id (by omega))
      refine ⟨{ a with absolute := v },?_,got,?_,held⟩
      · simp only [ite_true,rid,push,bind_ok,bind_tc_ok]
      · simp only [is,List.length_append,List.length_singleton]; omega
  obtain ⟨need,isNeed,always⟩ := resolves_total (σ := σ) x cx closed.direct c
  obtain ⟨c',n,b,cls',site,⟨gotb,fewb,heldb⟩,one⟩ := no_slot x first_ symbols absolute table ⟨cx,shndx,rows,i,r,true⟩ text a1 closed.toProgram (closed.home _) pic
    (fun b => b.got = out.got ∧ b.absolute.val.length ≤ out.absolute.val.length + i.val + 1 ∧ noted b ≤ noted out + i.val)
    ⟨got1,few1,held1⟩
    ⟨a1,local_call_same a1 _ closed.direct,got1,few1,held1⟩
    ⟨small.1,low⟩ up next (fun j h => (after j h).1) good.own good.inside (room) (good.accepted next fun j h => (after j h).1)
  have : c' = c := by
    have := cls'.symm.trans cls
    simpa using this
  subst this
  cases need
  · have next_ := one.elim (fun h => single h.2) fun h => absurd (always h.2.2) (by decide)
    refine ⟨1#usize,x,text,a1,?_,Nat.le_refl _,lt,next_,rfl,rfl,got1,by change _ ≤ _ + (i.val + 1); omega,by change _ ≤ _ + (i.val + 1); omega⟩
    unfold scan_relocation
    simp only [core.mem.maybe_uninit.MaybeUninit.uninit,at_,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,classify_exact _ _ _ _ _ cls,fixed_pc _ _ pic,quiet_debug,
      core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.map_err,isWord,push1,isNeed,add,add',lift]
  rcases one with ⟨zero,alone⟩ | ⟨one,⟨y,rfl,call⟩,_⟩
  · have : n = 0#usize := UScalar.eq_of_val_eq zero
    subst this
    have still_ : 1#usize + 0#usize = ok 1#usize ∧ Std.Usize.wrapping_add 1#usize 0#usize = 1#usize := by
      obtain ⟨z,a,b,v⟩ := Straight.plusSize 1#usize 0#usize (by change 1 ≤ _; scalar_tac)
      have : z = 1#usize := UScalar.eq_of_val_eq v
      subst this
      exact ⟨a,b⟩
    refine ⟨1#usize,x,text,b,?_,Nat.le_refl _,lt,single alone,rfl,rfl,gotb,by change _ ≤ _ + (i.val + 1); omega,by change _ ≤ _ + (i.val + 1); omega⟩
    unfold scan_relocation
    simp only [core.mem.maybe_uninit.MaybeUninit.uninit,at_,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,classify_exact _ _ _ _ _ cls,fixed_pc _ _ pic,quiet_debug,
      core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.map_err,isWord,push1,isNeed,add,add',lift,ite_true,scan_exact,site,bne_self_eq_false,still_.1,still_.2]
  · have : n = 1#usize := UScalar.eq_of_val_eq one
    subst this
    have fits : j.val < count rows := (after j vj).2 rfl
    obtain ⟨p,q,rp,rq,cq⟩ := taken rows j 1#usize (by change j.val + 1 ≤ _; omega)
    have one_ : count q = 1 := cq
    obtain ⟨b',rb,g,f,h⟩ := note_consumed_same cx closed shndx q b (by omega)
    have two : 1#usize + 1#usize = ok 2#usize ∧ Std.Usize.wrapping_add 1#usize 1#usize = 2#usize := by
      obtain ⟨z,a,b,v⟩ := Straight.plusSize 1#usize 1#usize (by change 2 ≤ _; scalar_tac)
      have : z = 2#usize := UScalar.eq_of_val_eq v
      subst this
      exact ⟨a,b⟩
    refine ⟨2#usize,x,text,b',?_,by decide,by change i.val + 2 ≤ _; omega,double ⟨j,y,vj,(after j vj).1,call⟩,rfl,rfl,g.trans gotb,by rw [f]; change _ ≤ _ + (i.val + 2); omega,
      by change _ ≤ _ + (i.val + 2); omega⟩
    unfold scan_relocation
    simp only [core.mem.maybe_uninit.MaybeUninit.uninit,at_,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,classify_exact _ _ _ _ _ cls,fixed_pc _ _ pic,quiet_debug,
      core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.map_err,isWord,push1,isNeed,add,add',lift,ite_true,scan_exact,site,
      show ((1#usize : Std.Usize) != 0#usize) = true by decide,rp,rq,rb,two.1,two.2]

#print axioms scan_keeps
#print axioms section_slots
end Scan.Static
