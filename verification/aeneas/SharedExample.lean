import WholeStops
import SharedProgram
import StaysExample

/-! `Steps.program_section` for the code of `SharedProgram`, whose accesses to a thread-local variable ask the loader. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace SharedExample
open SystemLink SystemLink.Meaning FieldsExample

/-- Foreign values without content. Errors have a text. No section lost bytes. The GOT has a pair of words for the library, one for the variable and one for its descriptor, and no offset from the thread pointer. -/
inductive Asked
local instance (priority := high) : Foreign Asked := by constructor <;> exact Unit
local instance (priority := high) : ForeignCalls Asked := by
  constructor
  foreign_fn bald_layout_placement.Deletions.is_empty => fun _ => ok true
  foreign_fn bald_layout_placement.Deletions.section => fun _ _ => ok none
  foreign_fn bald_folded_sections.FoldedSections.is_empty => fun _ => ok true
  foreign_fn bald_output_apply_routing.tls.DtpRelocations.new => fun _ => ok ()
  foreign_fn bald_output_apply_routing.discarded.tombstone => fun _ _ _ _ => ok none
  foreign_fn bald_reloc.symbolic_word_gidx => fun _ _ _ _ _ _ => ok none
  foreign_fn bald_got_types.GotTable.get => fun _ _ => ok none
  foreign_fn bald_got_types.GotTable.offset_of => fun _ e => match (e : bald_got_key.GotEntry) with | .TlsLdIndex => ok (.Ok 0#u64) | .TlsIndex _ => ok (.Ok 16#u64) | .TlsDesc _ => ok (.Ok 32#u64) | _ => fail .panic
  foreign_fn bald_output_apply_x86_64_errors.located_reloc_err => fun _ _ _ _ _ _ => ok ()
  foreign_fn bald_output_apply_errors.reloc_err => fun _ _ _ _ => ok ()
  all_goals intros; exact fail .panic

theorem speaks : Apply.Speaks Asked := ⟨fun _ _ _ _ _ _ => ⟨(),rfl⟩,fun _ _ _ _ => ⟨(),rfl⟩⟩

def before : List Std.U8 := SharedProgram.text.map Apply.byte
def section_ : Slice Std.U8 := .from before (by simp [before,SharedProgram.text]; scalar_tac)
theorem was : section_.val = before := Slice.from_val _ _
theorem long : before.length = 80 := by decide

noncomputable def object : bald_input_types.ObjectFile := {(by fill : bald_input_types.ObjectFile) with symbols := .from [by fill,by fill,by fill,by fill] (by simp; scalar_tac), sections := .from [by fill,{(by fill : bald_elf_abi.Shdr) with sh_flags := 6#u64},by fill] (by simp; scalar_tac), first_global := 4#usize, elf32 := false}
/-- What the layout knows for the loader. Every symbol of this file is a local one, so nothing asks for the rest. -/
noncomputable def loader : bald_output_apply_types.DynamicLayout (σ := Asked) := {(by fill : bald_output_apply_types.DynamicLayout (σ := Asked)) with shared := true}
noncomputable def layout : bald_output_apply_types.RelocationLayout (σ := Asked) := {(by fill : bald_output_apply_types.RelocationLayout (σ := Asked)) with
  arch := .X86_64, shared := true, pie := true, lld := false, unapplied := none, dynamic := some loader, branch_routes := none, got_addr := 0x1250#u64, tp_addr := 0x11e8#u64, tls_vaddr := 0x11e0#u64
  values := .from [.from [0#u64,0x190#u64,0x11e0#u64,0x11e0#u64] (by simp; scalar_tac)] (by simp; scalar_tac)
  symbol_flags := .from [.from [0#u8,0#u8,bald_input_types.symbol_flags.TLS,bald_input_types.symbol_flags.TLS] (by simp; scalar_tac)] (by simp; scalar_tac)}
/-- The symbol for the whole block is at its start in a library. -/
def values : List Std.U64 := [0#u64,0x190#u64,0x11e0#u64,0x11e0#u64]
def flags : List Std.U8 := [0#u8,0#u8,bald_input_types.symbol_flags.TLS,bald_input_types.symbol_flags.TLS]
noncomputable def bald : Section (σ := Asked) := {(by fill : Section (σ := Asked)) with
  job := {(by fill : bald_output_apply_types.Job) with addr := 0x190#u64, «section» := {(by fill : bald_input_types.InputSectionId) with «section» := 1#u32}}
  obj := object, layout := layout, src := section_, base := 0#usize, values := .from values (by simp [values]; scalar_tac), symbol_flags := .from flags (by simp [flags]; scalar_tac)
  shared_dyn := some loader, branch_routes := none, weak_calls := true, unallocated := false, tombstone := none, tls_offsets := false, debug := none, dtp := (), deletions := none, jump_flip := none, first_edit := core.num.U64.MAX, direct_words := false}
def lookups : Lookups Unit := {merges := fun _ _ => ok false, merged := fun _ _ _ => fail .panic, twin := fun _ _ _ => fail .panic}

def rows : List bald_elf_abi.Rela := [⟨8#u64,0x200000013#u64,(-4)#i64⟩,⟨16#u64,0x100000004#u64,(-4)#i64⟩,⟨23#u64,0x200000014#u64,(-4)#i64⟩,⟨28#u64,0x100000004#u64,(-4)#i64⟩,⟨35#u64,0x200000015#u64,0#i64⟩,
  ⟨42#u64,0x200000022#u64,(-4)#i64⟩,⟨46#u64,0x200000023#u64,0#i64⟩,⟨51#u64,0x300000022#u64,(-4)#i64⟩,⟨55#u64,0x300000023#u64,0#i64⟩,⟨60#u64,0x100000002#u64,(-4)#i64⟩]
def relas : bald_reloc_records.Relocations := .Full (.from rows (by simp [rows]; scalar_tac))

theorem table (i : Std.Usize) (r) (at_ : rows[i.val]? = some r) : bald_reloc_records.Relocations.at relas i = ok r := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) (.from rows (by simp [rows]; scalar_tac)) i = ok (some r) := by
    simp only [core.slice.Slice.get,core.slice.index.Usize.get]
    rw [Slice.getElem?_Usize_eq,Slice.from_val,at_]
  simp only [bald_reloc_records.Relocations.at,relas,bald_reloc_records.Relocations.get,get,core.option.Option.copied,core.option.Option.expect,bind_ok,bind_tc_ok]
  rfl


variable {n : Std.U32} {r : bald_elf_abi.Rela} {t : Std.U32} {k : Std.Usize} {v b : Std.I64}

/-- **This is what `Section::new` makes of the tables.** -/
theorem made : Section.new false false bald.job object bald.resolution layout section_ 0#usize = ok bald := by
  have read {α : Type} (x : Slice α) (i : Std.Usize) {v : α} (h : x.val[i.val]? = some v) : Slice.index_usize x i = ok v := by
    have : x[i]? = some v := h
    simp only [Slice.index_usize,this]
  have header : Slice.index_usize object.sections (UScalar.cast .Usize bald.job.section.section) = ok {(by fill : bald_elf_abi.Shdr) with sh_flags := 6#u64} := read _ _ (by simp [object,bald,Slice.from_val])
  have has_values : Slice.index_usize layout.values (UScalar.cast .Usize bald.job.section.file) = ok (.from values (by simp [values]; scalar_tac)) := read _ _ (by simp [layout,bald,Slice.from_val]; rfl)
  have has_flags : Slice.index_usize layout.symbol_flags (UScalar.cast .Usize bald.job.section.file) = ok (.from flags (by simp [flags]; scalar_tac)) := read _ _ (by simp [layout,bald,Slice.from_val]; rfl)
  have alloc : bald_elf_types.SHF_ALLOC = ok 2#u64 := by unfold bald_elf_types.SHF_ALLOC; rfl
  have exec : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by unfold bald_elf_types.SHF_EXECINSTR; rfl
  have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) (.from flags (by simp [flags]; scalar_tac)) {«end» := Slice.len (.from values (by simp [values]; scalar_tac))} =
      ok (.from flags (by simp [flags]; scalar_tac)) := by
    have within : Slice.len (.from values (by simp [values]; scalar_tac) : Slice Std.U64) ≤ (.from flags (by simp [flags]; scalar_tac) : Slice Std.U8).length := by simp [values,flags,Slice.from_val]
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index,within,ite_true]
    refine congrArg ok ?_
    congr 1
  have dynamic : find_dynamic layout = ok (some loader) := by
    simp [find_dynamic,show layout.dynamic = some loader from rfl,core.option.Option.as_ref,core.option.Try.branch,show loader.shared = true from rfl]
  have routes (x : Std.U64) : find_routes layout x = ok none := by
    simp only [find_routes,exec,lift,show layout.branch_routes = none from rfl,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok,ite_self]
  have kept : bald_layout_placement.Deletions.section layout.deletions bald.job.section = ok none := rfl
  have flip : std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bald_input_types.InputSectionId) bald_input_types.InputSectionId.Insts.CoreCmpEq layout.x86_jump_flips bald.job.section = ok none := by rfl
  have dtp : bald_output_apply_routing.tls.DtpRelocations.new layout.arch = ok () := rfl
  have some_ : core.option.Option.is_some layout.dynamic = true := rfl
  have none_ (α : Type) : core.option.Option.is_none (none : Option α) = true := rfl
  have whole : bald_layout_placement.Deletions.is_empty layout.deletions = ok true := rfl
  have folded : bald_folded_sections.FoldedSections.is_empty layout.icf_folded = ok true := rfl
  have loaded : ((6#u64 : Std.U64) &&& 2#u64) = 2#u64 := by decide +kernel
  have code : ((6#u64 : Std.U64) &&& 4#u64) = 4#u64 := by decide +kernel
  simp only [Section.new,bald_input_types.InputSectionId.impl.file,bald_input_types.InputSectionId.impl.section,bald_input_types.FileId.index,bald_input_types.SectionId.index,header,has_values,has_flags,alloc,exec,
    kept,flip,some_,cut,dynamic,routes,find_tombstone,loaded,code,find_debug,dtp,find_edit,untouched,none_,whole,folded,lift,bind_ok,bind_tc_ok,ite_true,ite_false,Bool.false_eq_true,Bool.false_and]
  have no : decide ((2#u64 : Std.U64) = 0#u64) = false := by decide
  have yes : ((4#u64 : Std.U64) != 0#u64) = true := by decide
  simp only [no,yes,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
  rfl

/-- The tables of the layout have what `new_whole` needs, and it gives the state of a library. -/
theorem state : Apply.Whole bald ∧ bald.shared_dyn = some loader := by
  obtain ⟨S,run,whole,kept⟩ := Apply.new_whole false bald.job object bald.resolution layout section_ 0#usize (values := .from values (by simp [values]; scalar_tac)) (flags := .from flags (by simp [flags]; scalar_tac)) {
    gnu := rfl
    routes := rfl
    whole := by rfl
    kept := by rfl
    flip := by rfl
    header := by simp [bald,object,Slice.from_val]
    has_values := by simp [layout,bald,Slice.from_val]; rfl
    has_flags := by simp [layout,bald,Slice.from_val]; rfl
    guard := by simp [values,flags,Slice.from_val]
    folded := ⟨_,rfl⟩
    dtp := ⟨_,rfl⟩
    tombstone := ⟨_,rfl⟩ }
  cases ParseRun.same (made.symm.trans run)
  exact ⟨whole,kept.preempted.trans (by simp [Apply.replaceable,layout,loader,Option.filter])⟩
theorem whole : Apply.Whole bald := state.1

/-- Nobody replaces a local symbol. -/
theorem mine (small : n.val < 4) : Steps.Own bald n := Steps.own_local small (by simp [bald,object,Slice.from_val]) (fun _ _ => rfl)

theorem numbers {n : Std.U32} {w : Std.U64} (h : bald.values.val[n.val]? = some w) : n.val = 0 ∧ w = 0#u64 ∨ n.val = 1 ∧ w = 0x190#u64 ∨ n.val = 2 ∧ w = 0x11e0#u64 ∨ n.val = 3 ∧ w = 0x11e0#u64 := by
  rw [show bald.values.val = values from Slice.from_val _ _] at h
  match e : n.val with
  | 0 => rw [e] at h; cases h; exact .inl ⟨rfl,rfl⟩
  | 1 => rw [e] at h; cases h; exact .inr (.inl ⟨rfl,rfl⟩)
  | 2 => rw [e] at h; cases h; exact .inr (.inr (.inl ⟨rfl,rfl⟩))
  | 3 => rw [e] at h; cases h; exact .inr (.inr (.inr ⟨rfl,rfl⟩))
  | k + 4 => rw [e] at h; simp [values] at h

theorem valued {n : Std.U32} {w : Std.U64} (which : n = 1#u32 ∧ w = 0x190#u64 ∨ n = 2#u32 ∧ w = 0x11e0#u64 ∨ n = 3#u32 ∧ w = 0x11e0#u64) : Steps.Valued lookups (fun _ => True) bald n w := by
  have old_values : bald.values.val = values := Slice.from_val _ _
  have old_flags : bald.symbol_flags.val = flags := Slice.from_val _ _
  rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    exact ⟨by rw [old_values]; rfl,⟨_,by rw [old_flags]; rfl,by decide +kernel,by decide +kernel⟩,fun _ _ => rfl,fun e => absurd e (by decide)⟩


theorem low (small : n.val < 4) : ((UScalar.cast .Usize n : Std.Usize) ≥ Slice.len object.symbols) = False ∧ ((UScalar.cast .Usize n : Std.Usize) ≥ object.first_global) = False := by
  simp only [eq_iff_iff,iff_false]
  have := Apply.number n
  constructor <;> simp [UScalar.le_equiv,this,object,Slice.from_val] <;> omega

theorem target (small : n.val < 4) : bald_reloc.got_target object bald.resolution ⟨bald.job.section.file,n⟩ = ok (.Ok (.Local bald.job.section.file n)) := by
  simp only [bald_reloc.got_target,bald_input_types.SymbolId.index,low small,bald_reloc_scan.target_of,bald_got_key.GotTarget.local,ite_false,bind_ok,bind_tc_ok]

/-- The GOT has no offset from the thread pointer. -/
theorem exec (small : n.val < 4) (sym : bald_elf_abi.Rela.sym r = ok n) : tls.shared_initial_exec (Apply.input bald r t n k v b) = ok false := by
  have target := target small
  simp only [tls.shared_initial_exec,show (Apply.input bald r t n k v b).layout.shared = true from rfl,show (Apply.input bald r t n k v b).layout.lld = false from rfl,show (Apply.input bald r t n k v b).obj = object from rfl,
    show (Apply.input bald r t n k v b).job = bald.job from rfl,show (Apply.input bald r t n k v b).resolution = bald.resolution from rfl,show (Apply.input bald r t n k v b).rela = r from rfl,sym,bald_input_types.InputSectionId.impl.file,
    bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,target,core.result.Result.is_ok_and,bind_ok,bind_tc_ok,ite_true,ite_false,Bool.false_eq_true]
  have found : ∀ x, bald_got_types.GotTable.get (Apply.input bald r t n k v b).layout.got x = ok none := fun _ => rfl
  simp only [tls.shared_initial_exec.closure.Insts.CoreOpsFunctionFnOnceTupleGotTargetBool.call_once,found,bind_ok]
  rfl

theorem index_is (small : n.val < 4) (sym : bald_elf_abi.Rela.sym r = ok n) : tls.tls_entry (Apply.input bald r t n k v b) .Index = ok (.Ok 0x1260#i64) := by
  have found : bald_got_types.GotTable.offset_of layout.got (.TlsIndex (.Local bald.job.section.file n)) = ok (.Ok 16#u64) := rfl
  have target := target small
  simp only [tls.tls_entry,show (Apply.input bald r t n k v b).layout = layout from rfl,show (Apply.input bald r t n k v b).obj = object from rfl,show (Apply.input bald r t n k v b).job = bald.job from rfl,
    show (Apply.input bald r t n k v b).resolution = bald.resolution from rfl,show (Apply.input bald r t n k v b).rela = r from rfl,sym,bald_input_types.InputSectionId.impl.file,bald_input_types.SymbolId.from_u32,
    bald_input_types.InputSymbolId.new,target,core.result.Result.Insts.CoreOpsTry.branch,tls.tls_bias,show layout.lld = false from rfl,lift,bind_ok,bind_tc_ok,ite_false,Bool.false_eq_true]
  simp only [uncurry,found,bind_ok,bind_tc_ok]
  exact congrArg (fun x => ok (core.result.Result.Ok x)) (by decide +kernel)

theorem descriptor_is (small : n.val < 4) (sym : bald_elf_abi.Rela.sym r = ok n) : tls.tls_entry (Apply.input bald r t n k v b) .Descriptor = ok (.Ok 0x1270#i64) := by
  have found : bald_got_types.GotTable.offset_of layout.got (.TlsDesc (.Local bald.job.section.file n)) = ok (.Ok 32#u64) := rfl
  have target := target small
  simp only [tls.tls_entry,show (Apply.input bald r t n k v b).layout = layout from rfl,show (Apply.input bald r t n k v b).obj = object from rfl,show (Apply.input bald r t n k v b).job = bald.job from rfl,
    show (Apply.input bald r t n k v b).resolution = bald.resolution from rfl,show (Apply.input bald r t n k v b).rela = r from rfl,sym,bald_input_types.InputSectionId.impl.file,bald_input_types.SymbolId.from_u32,
    bald_input_types.InputSymbolId.new,target,core.result.Result.Insts.CoreOpsTry.branch,tls.tls_bias,show layout.lld = false from rfl,lift,bind_ok,bind_tc_ok,ite_false,Bool.false_eq_true]
  simp only [uncurry,found,bind_ok,bind_tc_ok]
  exact congrArg (fun x => ok (core.result.Result.Ok x)) (by decide +kernel)

/-- It has none for `x`, either. -/
theorem no_offset (small : n.val < 4) (sym : bald_elf_abi.Rela.sym r = ok n) {x : tls.TlsSlot} (which : x = .TpOff ∨ x = .RelaxedTpOff) {w : Std.I64} : tls.tls_entry (Apply.input bald r t n k v b) x ≠ ok (.Ok w) := by
  have found : bald_got_types.GotTable.offset_of layout.got (.TpOff (.Local bald.job.section.file n)) = fail .panic := rfl
  have target := target small
  rcases which with rfl | rfl <;>
    simp only [tls.tls_entry,show (Apply.input bald r t n k v b).layout = layout from rfl,show (Apply.input bald r t n k v b).obj = object from rfl,show (Apply.input bald r t n k v b).job = bald.job from rfl,
      show (Apply.input bald r t n k v b).resolution = bald.resolution from rfl,show (Apply.input bald r t n k v b).rela = r from rfl,sym,bald_input_types.InputSectionId.impl.file,bald_input_types.SymbolId.from_u32,
      bald_input_types.InputSymbolId.new,target,core.result.Result.Insts.CoreOpsTry.branch,tls.tls_bias,show layout.lld = false from rfl,lift,bind_ok,bind_tc_ok,ite_false,Bool.false_eq_true] <;>
    simp [uncurry,found]

theorem symbol_is {r : bald_elf_abi.Rela} {n : Std.U32} (num : (Steps.row r).symbol = n.val) : bald_elf_abi.Rela.sym r = ok n := by
  have low : r.r_info.val % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
  have num : r.r_info.val/2^32 = n.val := num
  obtain ⟨t',is⟩ : ∃ t' : Std.U32, t'.val = r.r_info.val % 2^32 := ⟨Std.U32.ofNatCore _ low,by simp⟩
  exact (Steps.record_of (S := bald) rfl (r := {r with r_offset := 0#u64}) (t := t') (n := n) (k := 0#usize) (by rw [is]; change r.r_info.val = 2^32*n.val+_; omega) (by simp)).symbol

theorem at_only {e : Std.I64} {a z : Nat} (h : Apply.At e a) (is : e.bv = BitVec.ofNat 64 z) (small : a < 2^64) (small' : z < 2^64) : a = z := by
  have two : BitVec.ofInt 64 (a : Int) = BitVec.ofNat 64 z := (show e.bv = _ from h).symm.trans is
  have := congrArg BitVec.toNat two
  simp only [BitVec.toNat_ofInt,BitVec.toNat_ofNat] at this
  omega

theorem record {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} (info : r.r_info.val = 2^32*n.val+t.val) (off : r.r_offset.val = k.val) : Apply.Record bald r t n k := Steps.record_of rfl info off

/-- The words for the library come first. -/
theorem first_pair : bald_got_types.GotTable.offset_of layout.got .TlsLdIndex = ok (.Ok 0#u64) := rfl

/-! ## The records -/

theorem general : Steps.Asks lookups (fun _ => True) bald before ⟨8#u64,0x200000013#u64,(-4)#i64⟩ 19#u32 2#u32 8#usize 0x11e0#u64 .general 3 0x1260 true :=
  { info := by decide, offset := by decide, room := by decide, symbol := .own (valued (by decide)), wide := rfl, library := rfl, kind := by decide, uses := rfl, start := by decide, addend := rfl, small := by decide, word := fun _ => ⟨rfl,exec (by decide) (record (t := 19#u32) (k := 8#usize) (by decide) (by decide)).symbol,_,index_is (by decide) (record (t := 19#u32) (k := 8#usize) (by decide) (by decide)).symbol,Apply.Is.self 0x1260#i64⟩, fits := by decide +kernel }
theorem module : Steps.Asks lookups (fun _ => True) bald before ⟨23#u64,0x200000014#u64,(-4)#i64⟩ 20#u32 2#u32 23#usize 0x11e0#u64 .module 3 0x1250 true :=
  { info := by decide, offset := by decide, room := by decide, symbol := .own (valued (by decide)), wide := rfl, library := rfl, kind := by decide, uses := rfl, start := by decide, addend := rfl, small := by decide, word := fun _ => ⟨rfl,_,first_pair,by decide,by decide⟩, fits := by decide +kernel }
theorem descriptor : Steps.Asks lookups (fun _ => True) bald before ⟨42#u64,0x200000022#u64,(-4)#i64⟩ 34#u32 2#u32 42#usize 0x11e0#u64 .descriptor 3 0x1270 true :=
  { info := by decide, offset := by decide, room := by decide, symbol := .own (valued (by decide)), wide := rfl, library := rfl, kind := by decide, uses := rfl, start := by decide, addend := rfl, small := by decide, word := fun _ => ⟨rfl,exec (by decide) (record (t := 34#u32) (k := 42#usize) (by decide) (by decide)).symbol,_,descriptor_is (by decide) (record (t := 34#u32) (k := 42#usize) (by decide) (by decide)).symbol,Apply.Is.self 0x1270#i64⟩, fits := by decide +kernel }
theorem descriptor_base : Steps.Asks lookups (fun _ => True) bald before ⟨51#u64,0x300000022#u64,(-4)#i64⟩ 34#u32 3#u32 51#usize 0x11e0#u64 .descriptor 3 0x1270 true :=
  { info := by decide, offset := by decide, room := by decide, symbol := .own (valued (by decide)), wide := rfl, library := rfl, kind := by decide, uses := rfl, start := by decide, addend := rfl, small := by decide, word := fun _ => ⟨rfl,exec (by decide) (record (t := 34#u32) (k := 51#usize) (by decide) (by decide)).symbol,_,descriptor_is (by decide) (record (t := 34#u32) (k := 51#usize) (by decide) (by decide)).symbol,Apply.Is.self 0x1270#i64⟩, fits := by decide +kernel }

theorem call_one : Steps.Sent lookups (fun _ => True) bald before.length ⟨16#u64,0x100000004#u64,(-4)#i64⟩ 1#u32 16#usize 0x190#u64 0x190#u64 true :=
  ⟨by decide,by decide,by decide,rfl,.own (valued (by decide)),(mine (by decide)).target (.inl (by decide)),by decide +kernel⟩
theorem call_two : Steps.Sent lookups (fun _ => True) bald before.length ⟨28#u64,0x100000004#u64,(-4)#i64⟩ 1#u32 28#usize 0x190#u64 0x190#u64 true :=
  ⟨by decide,by decide,by decide,rfl,.own (valued (by decide)),(mine (by decide)).target (.inl (by decide)),by decide +kernel⟩

theorem far : Steps.Far lookups (fun _ => True) bald before.length ⟨60#u64,0x100000002#u64,(-4)#i64⟩ 2#u32 1#u32 60#usize 0x190#u64 (.whole .relative 4 .signed) true :=
  ⟨by decide,by decide,.inl rfl,rfl,by decide,rfl,valued (by decide),mine (by decide),by decide +kernel⟩

/-- Offsets count from the start of the block. -/
theorem start (small : n.val < 4) : tls.dtp_base (Apply.input bald r t n k v b) = ok (UScalar.hcast .I64 0x11e0#u64) := by
  simp only [tls.dtp_base,show (Apply.input bald r t n k v b).layout.shared = true from rfl,show (Apply.input bald r t n k v b).obj = object from rfl,show (Apply.input bald r t n k v b).sym_idx = UScalar.cast .Usize n from rfl,
    bald_input_types.InputSectionId.impl.file,bald_output_apply_routing.tls.weak_dtp_base,low small,bind_ok,bind_tc_ok,ite_true,ite_false]
  rfl

theorem within : Steps.Within lookups (fun _ => True) bald before ⟨35#u64,0x200000015#u64,0#i64⟩ 21#u32 2#u32 35#usize 0x11e0#u64 (.whole .templateOffset 4 .signed) true :=
  { info := by decide, offset := by decide, kind := .inr rfl, is := rfl, room := by decide, symbol := valued (by decide), some_ := by decide, base := ⟨_,start (by decide),Apply.Is.unsigned _⟩, fits := by decide +kernel }
theorem through : Steps.Asked lookups (fun _ => True) bald before ⟨46#u64,0x200000023#u64,0#i64⟩ 35#u32 2#u32 46#usize 0x11e0#u64 :=
  { info := by decide, offset := by decide, room := by decide, symbol := .own (valued (by decide)), wide := rfl, kind := rfl, library := rfl, exec := exec (by decide) (record (t := 35#u32) (k := 46#usize) (by decide) (by decide)).symbol, call := by decide }
theorem through_base : Steps.Asked lookups (fun _ => True) bald before ⟨55#u64,0x300000023#u64,0#i64⟩ 35#u32 3#u32 55#usize 0x11e0#u64 :=
  { info := by decide, offset := by decide, room := by decide, symbol := .own (valued (by decide)), wide := rfl, kind := rfl, library := rfl, exec := exec (by decide) (record (t := 35#u32) (k := 55#usize) (by decide) (by decide)).symbol, call := by decide }

noncomputable def effect : Nat → Steps.Effect
  | 0 => Steps.Asks.effect bald before 0 ⟨8#u64,0x200000013#u64,(-4)#i64⟩ 19#u32 2#u32 8#usize 0x11e0#u64 .general 3 0x1260
  | 1 => Steps.Sent.effect bald before 1 ⟨16#u64,0x100000004#u64,(-4)#i64⟩ 1#u32 16#usize 0x190#u64 0x190#u64
  | 2 => Steps.Asks.effect bald before 2 ⟨23#u64,0x200000014#u64,(-4)#i64⟩ 20#u32 2#u32 23#usize 0x11e0#u64 .module 3 0x1250
  | 3 => Steps.Sent.effect bald before 3 ⟨28#u64,0x100000004#u64,(-4)#i64⟩ 1#u32 28#usize 0x190#u64 0x190#u64
  | 4 => Steps.Plainfield.effect bald before 4 ⟨35#u64,0x200000015#u64,0#i64⟩ 21#u32 2#u32 35#usize 0x11e0#u64 (.whole .templateOffset 4 .signed)
  | 5 => Steps.Asks.effect bald before 5 ⟨42#u64,0x200000022#u64,(-4)#i64⟩ 34#u32 2#u32 42#usize 0x11e0#u64 .descriptor 3 0x1270
  | 6 => Steps.Asked.effect 6 before 46#usize
  | 7 => Steps.Asks.effect bald before 7 ⟨51#u64,0x300000022#u64,(-4)#i64⟩ 34#u32 3#u32 51#usize 0x11e0#u64 .descriptor 3 0x1270
  | 8 => Steps.Asked.effect 8 before 55#usize
  | _ => Steps.Plainfield.effect bald before 9 ⟨60#u64,0x100000002#u64,(-4)#i64⟩ 2#u32 1#u32 60#usize 0x190#u64 (.whole .relative 4 .signed)

theorem ranks : ∀ j < 10, Steps.rank rows j = j := by decide +kernel

/-- The assumptions of the theorems in `LibraryKinds` hold together. -/
theorem shared_general (M D I : Bool) : Steps.Handled M D I lookups bald relas before (fun _ => True) rows 0 ⟨8#u64,0x200000013#u64,(-4)#i64⟩ (effect 0) := by
  have := general.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 0) whole rfl rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks 0 (by decide)] at this; exact this
theorem shared_call (M D I : Bool) : Steps.Handled M D I lookups bald relas before (fun _ => True) rows 1 ⟨16#u64,0x100000004#u64,(-4)#i64⟩ (effect 1) := by
  have := call_one.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 1) whole rfl rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks 1 (by decide)] at this; exact this
theorem shared_through (M D I : Bool) : Steps.Handled M D I lookups bald relas before (fun _ => True) rows 6 ⟨46#u64,0x200000023#u64,0#i64⟩ (effect 6) := by
  have := through.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 6) whole rfl rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks 6 (by decide)] at this; exact this
theorem shared_distance (M D I : Bool) : Steps.Handled M D I lookups bald relas before (fun _ => True) rows 9 ⟨60#u64,0x100000002#u64,(-4)#i64⟩ (effect 9) := by
  have := far.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 9) whole rfl rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks 9 (by decide)] at this; exact this

theorem each (M D I : Bool) (j : Nat) (r) (at_ : rows[j]? = some r) : Steps.Handled M D I lookups bald relas before (fun _ => True) rows j r (effect j) := by
  match j with
  | 0 => cases at_; exact shared_general M D I
  | 1 => cases at_; exact shared_call M D I
  | 2 =>
    cases at_
    have := module.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 2) whole rfl rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks 2 (by decide)] at this; exact this
  | 3 =>
    cases at_
    have := call_two.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 3) whole rfl rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks 3 (by decide)] at this; exact this
  | 4 =>
    cases at_
    have := within.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 4) whole rfl rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks 4 (by decide)] at this; exact this
  | 5 =>
    cases at_
    have := descriptor.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 5) whole rfl rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks 5 (by decide)] at this; exact this
  | 6 => cases at_; exact shared_through M D I
  | 7 =>
    cases at_
    have := descriptor_base.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 7) whole rfl rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks 7 (by decide)] at this; exact this
  | 8 =>
    cases at_
    have := through_base.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 8) whole rfl rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks 8 (by decide)] at this; exact this
  | 9 => cases at_; exact shared_distance M D I
  | j + 10 => simp [rows] at at_

theorem parts (j : Nat) (lt : j < 10) : (effect j).part = [(5,7),(16,4),(20,7),(28,4),(35,4),(39,7),(46,2),(48,7),(55,2),(60,4)][j]! := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | j + 10 => omega

theorem alone (j : Nat) (lt : j < 10) : Steps.behind rows effect j = false := by
  have single : ∀ j < 10, (effect j).pair = false := by
    intro j lt
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
    | j + 10 => omega
  cases j with
  | zero => rfl
  | succ j => unfold Steps.behind; rw [single j (by omega)]; simp

theorem apart (j : Nat) (lt : j < 10) (j' : Nat) (lt' : j' < 10) (ne : j ≠ j') : (effect j).part.1+(effect j).part.2 ≤ (effect j').part.1 ∨ (effect j').part.1+(effect j').part.2 ≤ (effect j).part.1 := by
  have all : ∀ j < 10, ∀ j' < 10, j ≠ j' → (let a := [(5,7),(16,4),(20,7),(28,4),(35,4),(39,7),(46,2),(48,7),(55,2),(60,4)][j]!; let b := [(5,7),(16,4),(20,7),(28,4),(35,4),(39,7),(46,2),(48,7),(55,2),(60,4)][j']!; a.1+a.2 ≤ b.1 ∨ b.1+b.2 ≤ a.1) := by decide +kernel
  rw [parts j lt,parts j' lt']
  exact all j lt j' lt' ne

theorem list_symbols : ∀ r ∈ rows, (Steps.row r).symbol < 4 ∧ (Steps.row r).symbol ≠ 0 := by decide +kernel

/-- **The loop writes this section, and the claim accepts it** in the file of `SharedProgram`. -/
theorem shared_right (M D I : Bool) : ∃ (c : Case) (u : Slice Std.U8), File.open c.bytes none = .ok c.file ∧
    run M D I lookups bald () section_ relas 0#usize 10#usize = ok (.Ok false,(),u) ∧ u.val.map (·.val) = SharedProgram.loaded ∧ c.holds 0 0x190 = true := by
  obtain ⟨f,opened,own,facts⟩ := SharedProgram.opens
  have there_ := SharedProgram.there own facts
  obtain ⟨_,u,_,run,size,fields,rest,right⟩ := Steps.program_section (ready := trivial) (M := M) (D := D) (I := I) (look := lookups) (l := ()) (rs := rows) (first := 0#usize) (stop := 10#usize) rfl rfl table (fun j r at_ _ => .inr (each M D I j r at_))
    (fun j j' r r' a b _ _ _ _ ne q => by
      have := apart j (List.getElem?_eq_some_iff.mp a).1 j' (List.getElem?_eq_some_iff.mp b).1 ne
      unfold Steps.Outside; omega) section_ (by unfold Apply.Roomy; rw [was,long]; scalar_tac) was
  have e (j : Nat) (r) (at_ : rows[j]? = some r) (some_ : Steps.loud r = true) : (effect j).holds u.val := fields j r at_ some_ (alone j (List.getElem?_eq_some_iff.mp at_).1)
  have w0 : ((u.val.drop 8).take 4).map (·.val) = [196, 16, 0, 0] := (congrArg _ (e 0 _ rfl (by decide)).2.1).trans (by decide +kernel)
  have w1 : ((u.val.drop 16).take 4).map (·.val) = [236, 255, 255, 255] := (congrArg _ (e 1 _ rfl (by decide)).2.1).trans (by decide +kernel)
  have w2 : ((u.val.drop 23).take 4).map (·.val) = [165, 16, 0, 0] := (congrArg _ (e 2 _ rfl (by decide)).2.1).trans (by decide +kernel)
  have w3 : ((u.val.drop 28).take 4).map (·.val) = [224, 255, 255, 255] := (congrArg _ (e 3 _ rfl (by decide)).2.1).trans (by decide +kernel)
  have w4 : ((u.val.drop 35).take 4).map (·.val) = [0, 0, 0, 0] := (congrArg _ (e 4 _ rfl (by decide)).2.1).trans (by decide +kernel)
  have w5 : ((u.val.drop 42).take 4).map (·.val) = [178, 16, 0, 0] := (congrArg _ (e 5 _ rfl (by decide)).2.1).trans (by decide +kernel)
  have w7 : ((u.val.drop 51).take 4).map (·.val) = [169, 16, 0, 0] := (congrArg _ (e 7 _ rfl (by decide)).2.1).trans (by decide +kernel)
  have w9 : ((u.val.drop 60).take 4).map (·.val) = [192, 255, 255, 255] := (congrArg _ (e 9 _ rfl (by decide)).2.1).trans (by decide +kernel)
  have wide : u.val.length = 80 := size.trans long
  have copied : ∀ q < 80, ¬(8 ≤ q ∧ q < 12) ∧ ¬(16 ≤ q ∧ q < 20) ∧ ¬(23 ≤ q ∧ q < 27) ∧ ¬(28 ≤ q ∧ q < 32) ∧ ¬(35 ≤ q ∧ q < 39) ∧ ¬(42 ≤ q ∧ q < 46) ∧ ¬(51 ≤ q ∧ q < 55) ∧ ¬(60 ≤ q ∧ q < 64) → u.val[q]? = before[q]? := by
    intro q lt out
    by_cases b0 : 5 ≤ q ∧ q < 8
    · exact (e 0 _ rfl (by decide)).2.2 q b0.1 b0.2
    by_cases b2 : 20 ≤ q ∧ q < 23
    · exact (e 2 _ rfl (by decide)).2.2 q b2.1 b2.2
    by_cases b5 : 39 ≤ q ∧ q < 42
    · exact (e 5 _ rfl (by decide)).2.2 q b5.1 b5.2
    by_cases b7 : 48 ≤ q ∧ q < 51
    · exact (e 7 _ rfl (by decide)).2.2 q b7.1 b7.2
    by_cases d6 : 46 ≤ q ∧ q < 48
    · exact e 6 _ rfl (by decide) q d6.1 d6.2
    by_cases d8 : 55 ≤ q ∧ q < 57
    · exact e 8 _ rfl (by decide) q d8.1 d8.2
    refine rest q fun j r at_ _ _ => ?_
    have lj : j < 10 := (List.getElem?_eq_some_iff.mp at_).1
    rw [parts j lj]
    unfold Steps.Outside
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp only [List.getElem!_cons_zero,List.getElem!_cons_succ]; omega
    | j + 10 => omega
  have is : u.val.map (·.val) = SharedProgram.loaded := by
    apply List.ext_getElem?
    intro q
    rw [List.getElem?_map]
    by_cases lt : q < 80
    case neg => rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp [SharedProgram.loaded]; omega)]; rfl
    by_cases a0 : 8 ≤ q ∧ q < 12
    · rw [StaysExample.read w0 a0.1 a0.2]
      have all : ∀ q < 80, 8 ≤ q → q < 12 → ([196, 16, 0, 0] : List Nat)[q-8]? = SharedProgram.loaded[q]? := by decide +kernel
      exact all q lt a0.1 a0.2
    by_cases a1 : 16 ≤ q ∧ q < 20
    · rw [StaysExample.read w1 a1.1 a1.2]
      have all : ∀ q < 80, 16 ≤ q → q < 20 → ([236, 255, 255, 255] : List Nat)[q-16]? = SharedProgram.loaded[q]? := by decide +kernel
      exact all q lt a1.1 a1.2
    by_cases a2 : 23 ≤ q ∧ q < 27
    · rw [StaysExample.read w2 a2.1 a2.2]
      have all : ∀ q < 80, 23 ≤ q → q < 27 → ([165, 16, 0, 0] : List Nat)[q-23]? = SharedProgram.loaded[q]? := by decide +kernel
      exact all q lt a2.1 a2.2
    by_cases a3 : 28 ≤ q ∧ q < 32
    · rw [StaysExample.read w3 a3.1 a3.2]
      have all : ∀ q < 80, 28 ≤ q → q < 32 → ([224, 255, 255, 255] : List Nat)[q-28]? = SharedProgram.loaded[q]? := by decide +kernel
      exact all q lt a3.1 a3.2
    by_cases a4 : 35 ≤ q ∧ q < 39
    · rw [StaysExample.read w4 a4.1 a4.2]
      have all : ∀ q < 80, 35 ≤ q → q < 39 → ([0, 0, 0, 0] : List Nat)[q-35]? = SharedProgram.loaded[q]? := by decide +kernel
      exact all q lt a4.1 a4.2
    by_cases a5 : 42 ≤ q ∧ q < 46
    · rw [StaysExample.read w5 a5.1 a5.2]
      have all : ∀ q < 80, 42 ≤ q → q < 46 → ([178, 16, 0, 0] : List Nat)[q-42]? = SharedProgram.loaded[q]? := by decide +kernel
      exact all q lt a5.1 a5.2
    by_cases a7 : 51 ≤ q ∧ q < 55
    · rw [StaysExample.read w7 a7.1 a7.2]
      have all : ∀ q < 80, 51 ≤ q → q < 55 → ([169, 16, 0, 0] : List Nat)[q-51]? = SharedProgram.loaded[q]? := by decide +kernel
      exact all q lt a7.1 a7.2
    by_cases a9 : 60 ≤ q ∧ q < 64
    · rw [StaysExample.read w9 a9.1 a9.2]
      have all : ∀ q < 80, 60 ≤ q → q < 64 → ([192, 255, 255, 255] : List Nat)[q-60]? = SharedProgram.loaded[q]? := by decide +kernel
      exact all q lt a9.1 a9.2
    rw [copied q lt ⟨a0,a1,a2,a3,a4,a5,a7,a9⟩]
    have same : ∀ q < 80, ¬(8 ≤ q ∧ q < 12) ∧ ¬(16 ≤ q ∧ q < 20) ∧ ¬(23 ≤ q ∧ q < 27) ∧ ¬(28 ≤ q ∧ q < 32) ∧ ¬(35 ≤ q ∧ q < 39) ∧ ¬(42 ≤ q ∧ q < 46) ∧ ¬(51 ≤ q ∧ q < 55) ∧ ¬(60 ≤ q ∧ q < 64) → (before[q]?).map (·.val) = SharedProgram.loaded[q]? := by decide +kernel
    exact same q lt ⟨a0,a1,a2,a3,a4,a5,a7,a9⟩
  have is' := SharedProgram.data f
  have moving : ¬(SharedProgram.case f).view.kind = 2 := by rw [there_.kind]; decide
  obtain ⟨name_f,name_x,name_base⟩ := there_.named
  obtain ⟨here_f,here_x⟩ := SharedProgram.here f
  have block : (SharedProgram.case f).block = (0x11e0,0x11e8) := by unfold Case.block; rw [there_.template]; rfl
  have symbol : ∀ r ∈ rows, Case.threadCode (Steps.row r).code = true → (Steps.row r).symbol = 2 ∨ (Steps.row r).symbol = 3 := by decide +kernel
  have calls : ∀ r ∈ rows, (Steps.row r).code = 4 → (Steps.row r).symbol = 1 ∧ (Steps.row r).addend = -4 := by decide +kernel
  have known_ {n : Std.U32} {a : Std.U64} (h : Steps.Library lookups (fun _ => True) bald n a) {r : bald_elf_abi.Rela} (mem : r ∈ rows) (num : (Steps.row r).symbol = n.val) : False := by
    have := (list_symbols r mem).2
    rcases numbers h.value with ⟨e,_⟩ | ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩
    · omega
    all_goals exact absurd e (by decide)
  have sym {r : bald_elf_abi.Rela} {n : Std.U32} (mem : r ∈ rows) (num : (Steps.row r).symbol = n.val) : bald_elf_abi.Rela.sym r = ok n ∧ n.val < 4 := by
    exact ⟨symbol_is num,num ▸ (list_symbols r mem).1⟩
  refine ⟨SharedProgram.case f,u,by rw [show (SharedProgram.case f).bytes = f.bytes from rfl,own]; exact opened,run,is,right (SharedProgram.case f) (fun _ => true) 0 0x190
    { rows := by rw [is']; decide +kernel, size := by rw [is']; rfl, data := fun q h => ?_, placed := by rw [is']; exact there_.placed, same := size, bytes := fun q h => ?_, machine := there_.machine
      fixed := ⟨fun two => absurd two moving,fun no => absurd no.2 (by decide)⟩, shared := rfl, entries := fun x mem => .inr (.inl ?_), writes := fun x mem => .inr (.inl ?_)
      pointers := fun r mem one _ => absurd (⟨r,mem,one⟩ : ∃ r ∈ rows, (Steps.row r).code = 1) (by decide +kernel), constant := fun _ => there_.constant, here := fun n w valued used other => ?_
      moves := fun r mem which => ?_, calls := fun r mem four => ?_, thread := fun _ => ⟨by rw [there_.template]; rfl,by rw [block]; rfl,by rw [block]; rfl⟩, inside := fun n w _ _ ⟨r,mem,_,_,_,which,num⟩ _ => ⟨0,2,0,?_⟩
      block := fun n w valued named => ?_, within := fun _ => by rw [is']; exact ⟨rfl,2,by decide,rfl⟩
      words := fun n a _ ⟨r,mem,_,used⟩ => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, [9,41,42,43].contains (Steps.row r).code = true) (by decide +kernel)
      threads := fun n a word used => ?_
      entry := fun n a library _ ⟨r,mem,_,num⟩ => (known_ library mem num).elim, named := fun n a library ⟨r,mem,_,num⟩ => (known_ library mem num).elim
      fragments := fun _ _ _ _ _ frag => absurd (frag.found () trivial).choose_spec.2 (by simp [lookups])
      filled := fun r mem slot a word which => ?_, sent := fun _ r mem four a leads => ?_, together := fun r mem _ b keep => ?_, call := fun j r r' at_ two next => ?_ }⟩
  · have all : ∀ q < 80, some (Relr.Elf.bytes SharedProgram.code.data q) = (before[q]?).map (·.val) := by decide +kernel
    have := all q (h.trans_eq long)
    rw [List.getElem?_eq_getElem h] at this
    rw [is']; exact Option.some.inj this
  · rw [there_.bytes q ((h.trans_eq wide).trans_eq (by decide : 80 = SharedProgram.loaded.length))]
    simp only [← is,List.getElem_map]
  · rw [there_.writes] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide
  · rw [there_.entries] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide
  · obtain ⟨r,mem,_,_,num,_⟩ := used
    have some_ := (list_symbols r mem).2
    rcases numbers valued.value with ⟨e,_⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,_⟩
    · omega
    · rw [e]; exact here_f
    · rw [e]; exact here_x
    · rw [e] at other; exact absurd name_base other
  · have all : ∀ r ∈ rows, [2,13,15,24].contains (Steps.row r).code = true ∨ [9,41,42,43].contains (Steps.row r).code = true → (Steps.row r).symbol = 1 := by decide +kernel
    rw [all r mem (which.imp_right (·.1))]
    exact FieldPlaces.mobile_inside SharedProgram.place_f
  · obtain ⟨e,minus⟩ := calls r mem four
    rw [e]; exact ⟨.inl (FieldPlaces.mobile_inside SharedProgram.place_f),fun _ _ _ _ => minus⟩
  · have all : ∀ r ∈ rows, (Steps.row r).code = 17 ∨ (Steps.row r).code = 21 → (Steps.row r).symbol = 2 := by decide +kernel
    rw [← num,all r mem (which rfl)]; exact SharedProgram.place_x
  · rcases numbers valued.value with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,rfl⟩ <;> rw [e] at named ⊢
    · exact absurd named (show SharedProgram.program.link.name (SharedProgram.program.link.key 0 0) ≠ Case.moduleBase by decide +kernel)
    · exact absurd (name_f.symm.trans named) (by decide)
    · exact absurd (name_x.symm.trans named) (by decide)
    · exact ⟨rfl,by decide +kernel⟩
  · obtain ⟨r,mem,num,_⟩ := used
    obtain ⟨_,r',_,_,_,_,x,num',which,_,w,run,_⟩ := word
    have small : n.val < 4 := num ▸ (list_symbols r mem).1
    exact absurd run (no_offset small (symbol_is num') which)
  · obtain ⟨small,_,t,n,k,v,b,m,lead,num,code,uses,is,finds⟩ := word
    obtain ⟨sym_,low_⟩ := sym mem num
    have finds := finds bald.src
    simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at which
    have only_x : (Steps.row r).code = 19 → (Steps.row r).symbol = 2 := by
      have all : ∀ r ∈ rows, (Steps.row r).code = 19 → (Steps.row r).symbol = 2 := by decide +kernel
      exact all r mem
    have both : (Steps.row r).code = 34 ∨ (Steps.row r).code = 45 → (Steps.row r).symbol = 2 ∨ (Steps.row r).symbol = 3 := fun e => symbol r mem (by rcases e with e | e <;> rw [e] <;> rfl)
    rcases which with e | e | e | e <;> rw [e] at code <;> rw [← code] at finds uses <;> cases uses
    · obtain ⟨_,_,w,run,at'⟩ := finds
      cases ParseRun.same ((index_is low_ sym_).symm.trans run)
      obtain rfl : a = 0x1260 := is.symm.trans (at_only at' rfl (by rw [is]; exact small) (by decide))
      rw [only_x e]; exact ⟨there_.general,nofun⟩
    · obtain ⟨_,o,run,_,sum⟩ := finds
      cases ParseRun.same (first_pair.symm.trans run)
      obtain rfl : a = 0x1250 := is.symm.trans sum.symm
      exact ⟨there_.module _,nofun⟩
    all_goals
      obtain ⟨_,_,w,run,at'⟩ := finds
      cases ParseRun.same ((descriptor_is low_ sym_).symm.trans run)
      obtain rfl : a = 0x1270 := is.symm.trans (at_only at' rfl (by rw [is]; exact small) (by decide))
      refine ⟨?_,fun _ _ x listed => ?_⟩
      · rcases both (by simp [e]) with e | e <;> rw [e] <;> [exact there_.descriptor.1; exact there_.descriptor.2]
      · cases there_.site.symm.trans listed; exact ⟨rfl,rfl⟩
  · obtain ⟨t,n,k,w,b,num,_,operand,run⟩ := leads
    obtain ⟨e,minus⟩ := calls r mem four
    obtain rfl : w = 0x190#u64 := by
      cases operand with
      | own h => rcases numbers h.value with ⟨x,_⟩ | ⟨_,x⟩ | ⟨x,_⟩ | ⟨x,_⟩ <;> first | exact x | omega
      | library h => exact (known_ h mem num).elim
    have same := ParseRun.same (((mine (by omega)).target (.inl (by decide))).symm.trans run)
    obtain rfl : a = 0x190#u64 := by
      have bits : ((0x190#u64 : Std.U64).bv.setWidth 64) = a.bv.setWidth 64 := congrArg IScalar.bv same
      exact (UScalar.eq_equiv_bv_eq _ _).mpr (by simpa using bits.symm)
    rw [e,minus]; exact there_.reaches
  · obtain ⟨t,n,k,v,a,x,num,run,is⟩ := keep
    obtain ⟨sym_,low_⟩ := sym mem num
    cases ParseRun.same ((exec low_ sym_).symm.trans run)
    exact is.symm
  · have callee : ∀ j < 10, ∀ r ∈ rows[j]?, Steps.pairs (Steps.row r).code = true → ∀ r' ∈ rows[j+1]?, (Steps.row r').symbol = 1 := by decide +kernel
    rw [callee j (List.getElem?_eq_some_iff.mp at_).1 r at_ two r' next]; exact name_f

/-- The assumptions for fields whose value may not fit hold together, too. -/
theorem shared_general_decided (M D : Bool) : Steps.Decided M D lookups bald relas before (fun _ => True) rows 0 rows[0] (Steps.Asks.effect bald before (Steps.rank rows 0) ⟨8#u64,0x200000013#u64,(-4)#i64⟩ 19#u32 2#u32 8#usize 0x11e0#u64 .general 3 0x1260) :=
  general.decided speaks whole rfl rfl fun i is => table i _ (by rw [is]; rfl)
theorem shared_call_decided (M D : Bool) : Steps.Decided M D lookups bald relas before (fun _ => True) rows 1 rows[1] (Steps.Sent.effect bald before (Steps.rank rows 1) ⟨16#u64,0x100000004#u64,(-4)#i64⟩ 1#u32 16#usize 0x190#u64 0x190#u64) :=
  call_one.decided speaks whole rfl rfl fun i is => table i _ (by rw [is]; rfl)
theorem shared_distance_decided (M D : Bool) : Steps.Decided M D lookups bald relas before (fun _ => True) rows 9 rows[9] (Steps.Plainfield.effect bald before (Steps.rank rows 9) ⟨60#u64,0x100000002#u64,(-4)#i64⟩ 2#u32 1#u32 60#usize 0x190#u64 (.whole .relative 4 .signed)) :=
  far.decided speaks whole rfl (by decide) rfl fun i is => table i _ (by rw [is]; rfl)

#print axioms state
#print axioms shared_general
#print axioms shared_call
#print axioms shared_through
#print axioms shared_distance
#print axioms shared_right
#print axioms shared_general_decided
#print axioms shared_call_decided
#print axioms shared_distance_decided
end SharedExample
