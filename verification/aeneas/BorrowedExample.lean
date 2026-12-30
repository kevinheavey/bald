import WholeStops
import BorrowedProgram
import FieldsExample
import ForeignFields

/-! `Steps.program_section` for the code of `BorrowedProgram`, which uses a function and a thread-local variable of a library. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace BorrowedExample
open SystemLink SystemLink.Meaning FieldsExample LinkReference.TlsLower

/-- Foreign values without content. Errors have a text. No section lost bytes, no field waits for an import, the PLT has an entry for calls of the first name, and the GOT has the offset of the second one in its second word. -/
inductive Lent
local instance (priority := high) : Foreign Lent := by constructor <;> exact Unit
local instance (priority := high) : ForeignCalls Lent := by
  constructor
  foreign_fn bald_layout_placement.Deletions.is_empty => fun _ => ok true
  foreign_fn bald_output_apply_routing.forced_import_field => fun _ _ _ _ _ _ => ok false
  foreign_fn bald_output_apply_routing.weak_call_plt => fun _ _ _ _ n t => ok (if (n : Std.U32) = 1#u32 ∧ t = 4#u32 then some 0x168#i64 else none)
  foreign_fn bald_got_types.GotTable.offset_of => fun _ _ => ok (.Ok 8#u64)
  foreign_fn bald_output_apply_x86_64_errors.located_reloc_err => fun _ _ _ _ _ _ => ok ()
  foreign_fn bald_output_apply_errors.reloc_err => fun _ _ _ _ => ok ()
  all_goals intros; exact fail .panic

theorem speaks : Apply.Speaks Lent := ⟨fun _ _ _ _ _ _ => ⟨(),rfl⟩,fun _ _ _ _ => ⟨(),rfl⟩⟩

def before : List Std.U8 := BorrowedProgram.text.map Apply.byte
def section_ : Slice Std.U8 := .from before (by simp [before,BorrowedProgram.text]; scalar_tac)
theorem was : section_.val = before := Slice.from_val _ _
theorem long : before.length = 48 := by decide

/-- The names of the program, both of which a library has. -/
def numbers : List bald_input_types.GlobalId := [(0#u32 : Std.U32),(1#u32 : Std.U32),(2#u32 : Std.U32)]
theorem few : numbers.length ≤ Std.Usize.max := by simp [numbers]; scalar_tac
noncomputable def object : bald_input_types.ObjectFile := {(by fill : bald_input_types.ObjectFile) with symbols := .from [by fill,by fill,by fill,by fill] (by simp; scalar_tac), first_global := 1#usize, elf32 := false}
noncomputable def layout : bald_output_apply_types.RelocationLayout (σ := Lent) := {(by fill : bald_output_apply_types.RelocationLayout (σ := Lent)) with
  arch := .X86_64, shared := false, pie := true, lld := false, unapplied := none, dynamic := none, got_addr := 0x1210#u64, global_flags := .from [1#u8,1#u8,0#u8] (by simp; scalar_tac)}
def values : List Std.U64 := [0#u64,0#u64,0#u64,0#u64]
def flags : List Std.U8 := [0#u8,0#u8,0#u8,0#u8]
noncomputable def resolution : bald_resolve_types.Resolution (σ := Lent) :=
  {(by fill : bald_resolve_types.Resolution (σ := Lent)) with file_globals := .from [.from numbers few] (by simp; scalar_tac)}
noncomputable def bald : Section (σ := Lent) := {(by fill : Section (σ := Lent)) with
  job := {(by fill : bald_output_apply_types.Job) with addr := 0x170#u64, «section» := {(by fill : bald_input_types.InputSectionId) with file := (0#u32 : Std.U32)}}
  obj := object, resolution := resolution, layout := layout, src := section_, base := 0#usize, values := .from values (by simp [values]; scalar_tac), symbol_flags := .from flags (by simp [flags]; scalar_tac)
  shared_dyn := none, branch_routes := none, weak_calls := true, unallocated := false, tls_offsets := false, debug := none, deletions := none, jump_flip := none, direct_words := false}
def lookups : Lookups Unit := {merges := fun _ _ => ok false, merged := fun _ _ _ => fail .panic, twin := fun _ _ _ => fail .panic}

def rows : List bald_elf_abi.Rela := [⟨1#u64,0x100000004#u64,(-4)#i64⟩,⟨8#u64,0x200000016#u64,(-4)#i64⟩,⟨16#u64,0x200000013#u64,(-4)#i64⟩,⟨24#u64,0x300000004#u64,(-4)#i64⟩,⟨31#u64,0x200000022#u64,(-4)#i64⟩,⟨35#u64,0x200000023#u64,0#i64⟩]
def relas : bald_reloc_records.Relocations := .Full (.from rows (by simp [rows]; scalar_tac))

theorem table (i : Std.Usize) (r) (at_ : rows[i.val]? = some r) : bald_reloc_records.Relocations.at relas i = ok r := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) (.from rows (by simp [rows]; scalar_tac)) i = ok (some r) := by
    simp only [core.slice.Slice.get,core.slice.index.Usize.get]
    rw [Slice.getElem?_Usize_eq,Slice.from_val,at_]
  simp only [bald_reloc_records.Relocations.at,relas,bald_reloc_records.Relocations.get,get,core.option.Option.copied,core.option.Option.expect,bind_ok,bind_tc_ok]
  rfl

theorem steady : Apply.Steady bald where
  shared := rfl
  gnu := rfl
  whole := rfl
  preempted := rfl
  routes := rfl
  tls := rfl
  live := rfl
  kept := rfl
  flip := rfl
  guard := by simp [bald,Slice.from_val,values,flags]

theorem src : bald.src.val = before := was

/-- Only a call of `f` has an entry in the PLT. -/
theorem weak_is {n : Std.U32} (some_ : 1 ≤ n.val) (t : Std.U32) : (if bald.weak_calls then row.Section.weak_call bald t n else ok 0#i64) = ok (if n = 1#u32 ∧ t = 4#u32 then 0x168#i64 else 0#i64) := by
  have own : ((UScalar.cast .Usize n : Std.Usize) < bald.obj.first_global) = False := by
    simp only [eq_iff_iff,iff_false]
    rw [UScalar.lt_equiv,Apply.number]
    simp [bald,object]; omega
  rw [show bald.weak_calls = true from rfl,ite_eq_left rfl]
  simp only [row.Section.weak_call,bald_input_types.SymbolId.index,lift,own,ite_false,bind_ok,bind_tc_ok]
  change (do let o ← ok (if n = 1#u32 ∧ t = 4#u32 then some 0x168#i64 else none); ok (core.option.Option.unwrap_or o 0#i64)) = _
  split <;> simp only [bind_ok,bind_tc_ok] <;> rfl

/-- Libraries have both names. Only a call of `f` has an address. -/
theorem lent {n : Std.U32} {a : Std.U64} (which : n = 1#u32 ∧ a = 0x168#u64 ∨ n = 2#u32 ∧ a = 0#u64) : Steps.Library lookups (fun _ => True) bald n a where
  value := by rw [show bald.values.val = values from Slice.from_val _ _]; rcases which with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
  flag := ⟨0#u8,by rw [show bald.symbol_flags.val = flags from Slice.from_val _ _]; rcases which with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩
  own := fun _ _ => rfl
  forced := fun _ => rfl
  call := by
    intro t
    rw [weak_is (by rcases which with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide)]
    rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> by_cases e : t = 4#u32 <;> simp [e] <;> rfl

theorem zero : (UScalar.cast .Usize (0#u32 : Std.U32) : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by simp)
theorem one : (UScalar.cast .Usize (1#u32 : Std.U32) : Std.Usize) = 1#usize := UScalar.eq_of_val_eq (by simp)
theorem files : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice bald_input_types.GlobalId)) resolution.file_globals 0#usize = ok (Slice.from numbers few) := by
  simp [alloc.vec.Vec.index,core.slice.index.Usize.index,Slice.index_usize,resolution]
  rfl

/-- The number of a symbol among the names. -/
theorem global {n : Std.U32} (some_ : 1 ≤ n.val) : ∃ z, Usize.checked_sub (UScalar.cast .Usize n) object.first_global = some z ∧ z.val = n.val-1 := by
  have := Usize.checked_sub_bv_spec (UScalar.cast .Usize n) object.first_global
  cases e : Usize.checked_sub (UScalar.cast .Usize n) object.first_global with
  | none =>
    rw [e] at this
    have number := Apply.number n
    simp [object,number] at this; omega
  | some z =>
    rw [e] at this
    have number := Apply.number n
    have := this.2.1
    simp [object,number] at this
    exact ⟨z,rfl,by omega⟩

/-- So does the function for these accesses, as far as Bald's tables say. The program has no address for it. -/
theorem nobody : Steps.Valued lookups (fun _ => True) bald 3#u32 0#u64 where
  value := by rw [show bald.values.val = values from Slice.from_val _ _]; rfl
  flag := ⟨0#u8,by rw [show bald.symbol_flags.val = flags from Slice.from_val _ _]; rfl,by decide +kernel,by decide +kernel⟩
  own := fun _ _ => rfl
  empty := fun _ => {
    flag := ⟨0#u8,by rw [show bald.symbol_flags.val = flags from Slice.from_val _ _]; rfl,by decide +kernel⟩, forced := fun _ => rfl
    weak := fun t => (weak_is (by decide) t).trans (by simp)
    call := by
      obtain ⟨z,first,is⟩ := global (n := 3#u32) (by decide)
      have is : z = 2#usize := UScalar.eq_of_val_eq (by simpa using is)
      have got_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_input_types.GlobalId) (Slice.from numbers few) 2#usize = ok (some (2#u32 : Std.U32)) := by
        simp [core.slice.Slice.get,core.slice.index.Usize.get,Slice.from_val,numbers]
      simp only [bald_output_apply_routing.plt_address,bald,first,is,lift,core.option.Try.branch,bald_input_types.InputSectionId.impl.file,bald_input_types.FileId.index,zero,files,got_,
        show layout.dynamic = none from rfl,core.option.Option.as_ref,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok] }

variable {n : Std.U32} {r : bald_elf_abi.Rela} {t : Std.U32} {k : Std.Usize} {v b : Std.I64}

/-- The flags say that a library has `x`. -/
theorem imported (r : bald_elf_abi.Rela) (t : Std.U32) (k : Std.Usize) (v b : Std.I64) : tls.imported (Apply.input bald r t 2#u32 k v b) = ok true := by
  obtain ⟨z,first,is⟩ := global (n := 2#u32) (by decide)
  have is : z = 1#usize := UScalar.eq_of_val_eq (by simpa using is)
  have got_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_input_types.GlobalId) (Slice.from numbers few) 1#usize = ok (some (1#u32 : Std.U32)) := by
    simp [core.slice.Slice.get,core.slice.index.Usize.get,Slice.from_val,numbers]
  have flag : Slice.index_usize layout.global_flags 1#usize = ok 1#u8 := by simp [Slice.index_usize,layout,Slice.from_val]
  have bit : bald_reloc_scan.GF_INTERPOSABLE = ok 1#u8 := by
    unfold bald_reloc_scan.GF_INTERPOSABLE
    rw [Straight.shl 1#u8 0#i32 (by decide)]; rfl
  simp only [tls.imported,ApplyInput.global_flags,ApplyInput.global,Apply.input,bald,first,is,bald_input_types.InputSectionId.impl.file,bald_input_types.FileId.index,bald_input_types.GlobalId.index,zero,one,files,got_,flag,
    core.option.Try.branch,core.option.Option.copied,core.option.Option.is_some_and,lift,bind_ok,bind_tc_ok]
  change (do let i ← bald_reloc_scan.GF_INTERPOSABLE; let i1 ← lift (1#u8 &&& i); ok (i1 != 0#u8)) = _
  rw [bit]
  simp only [lift,bind_ok,bind_tc_ok]
  exact congrArg ok (by decide +kernel)

/-- The word with the offset of `x`. -/
theorem entry_is (sym : bald_elf_abi.Rela.sym r = ok 2#u32) (x : tls.TlsSlot) (which : x = .TpOff ∨ x = .RelaxedTpOff) : tls.tls_entry (Apply.input bald r t n k v b) x = ok (.Ok 0x1218#i64) := by
  obtain ⟨q,minus,minus_w,is_q⟩ := Straight.minusSize (UScalar.cast .Usize (2#u32 : Std.U32)) 1#usize (by rw [Apply.number]; decide)
  obtain rfl : q = 1#usize := UScalar.eq_of_val_eq (by rw [is_q,Apply.number]; rfl)
  have there : ¬(UScalar.cast .Usize (2#u32 : Std.U32) : Std.Usize) ≥ Slice.len object.symbols := by simp [UScalar.le_equiv,object,Slice.from_val]
  have named : (UScalar.cast .Usize (2#u32 : Std.U32) : Std.Usize) ≥ 1#usize := by simp [UScalar.le_equiv]
  have read : Slice.index_usize (Slice.from numbers few) 1#usize = ok (1#u32 : Std.U32) := by simp [Slice.index_usize,Slice.from_val,numbers]
  have target : bald_reloc.got_target object resolution ⟨(0#u32 : Std.U32),(2#u32 : Std.U32)⟩ = ok (.Ok (.Global (1#u32 : Std.U32))) := by
    simp only [bald_reloc.got_target,bald_input_types.SymbolId.index,there,show object.first_global = 1#usize from rfl,named,bald_input_types.FileId.index,zero,files,minus,minus_w,read,lift,bald_reloc_scan.target_of,
      bald_got_key.GotTarget.global,ite_true,ite_false,bind_ok,bind_tc_ok]
  have found : ∀ e, bald_got_types.GotTable.offset_of layout.got e = ok (.Ok 8#u64) := fun _ => rfl
  rcases which with rfl | rfl <;>
    simp only [tls.tls_entry,Apply.input,bald,sym,bald_input_types.InputSectionId.impl.file,bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,target,core.result.Result.Insts.CoreOpsTry.branch,
      tls.tls_bias,show layout.lld = false from rfl,found,lift,bind_ok,bind_tc_ok,ite_false,Bool.false_eq_true] <;> rfl

theorem holds_x (sym : bald_elf_abi.Rela.sym r = ok 2#u32) (x : tls.TlsSlot) (which : x = .TpOff ∨ x = .RelaxedTpOff) : Apply.Holds (Apply.input bald r t n k v b) x (0x1218 : Nat) :=
  ⟨_,entry_is sym x which,Apply.Is.self 0x1218#i64⟩

/-! ## The records -/

theorem record {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} (info : r.r_info.val = 2^32*n.val+t.val) (off : r.r_offset.val = k.val) : Apply.Record bald r t n k := Steps.record_of rfl info off

theorem place (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (v a : Std.I64) (low : k.val < 48) : (Apply.input bald r t n k v a).place.val = 0x170+k.val := by
  have := Steps.place_of (S := bald) rfl r t n k v a
  have := congrArg BitVec.toInt (this : _ = BitVec.ofInt 64 _)
  change (Apply.input bald r t n k v a).place.bv.toInt = _
  rw [this,BitVec.toInt_ofInt]
  change Int.bmod ((0x170+k.val : Nat) : Int) (2^64) = _
  rw [Int.bmod_def]; push_cast; split <;> omega

theorem offset_x (r : bald_elf_abi.Rela) (t : Std.U32) (k : Std.Usize) (x : tls.TlsSlot) (which : x = .TpOff ∨ x = .RelaxedTpOff) (info : r.r_info.val = 2^32*2+t.val) (off : r.r_offset.val = k.val) :
    Steps.Slotwise bald r t 2#u32 k 0#u64 x 0x1218 := ⟨.inl (imported r t k _ _),holds_x (record (n := 2#u32) info off).symbol x which,by decide⟩

theorem operand {t : Std.U32} (other : t ≠ 4#u32) : Steps.Operand lookups (fun _ => True) bald 2#u32 t 0#u64 := by
  have := Steps.Operand.library (t := t) (lent (.inr ⟨rfl,rfl⟩))
  rwa [ite_eq_right other] at this

def pair_ : Form := ⟨4,loadTP++addOffset,some 12⟩
def number : Form := ⟨3,[0x48,0xc7,0xc0,0,0,0,0],some 3⟩

theorem call : Steps.Called lookups (fun _ => True) bald before.length ⟨1#u64,0x100000004#u64,(-4)#i64⟩ 1#u32 1#usize 0x168#u64 true :=
  ⟨by decide,by decide,by decide,lent (.inl ⟨rfl,rfl⟩),by decide,by decide +kernel⟩
theorem load : Steps.Loaded lookups (fun _ => True) bald before ⟨8#u64,0x200000016#u64,(-4)#i64⟩ 22#u32 2#u32 8#usize 0#u64 0x1218 true :=
  have slot := offset_x _ _ _ .TpOff (.inl rfl) (by decide) (by decide)
  { slot with info := by decide, offset := by decide, room := by decide, symbol := operand (by decide), wide := rfl, addend := rfl, lead := .inl ⟨rfl,by decide⟩, fits := by decide +kernel }
theorem general : Steps.GeneralLoaded lookups (fun _ => True) bald before rows 2 ⟨16#u64,0x200000013#u64,(-4)#i64⟩ 19#u32 2#u32 16#usize 0#u64 pair_ ⟨8,[2,4],2^64-4⟩ 0x1218 true :=
  have slot := offset_x _ _ _ .RelaxedTpOff (.inr rfl) (by decide) (by decide)
  { slot with info := by decide, offset := by decide, room := by decide, symbol := operand (by decide), wide := rfl, kind := rfl, through := .inl ⟨rfl,rfl,imported ..⟩, form := by decide +kernel, start := by decide, inside := by decide, more := by decide, call := ⟨_,rfl,by decide,by decide⟩, fits := by rw [place _ _ _ _ _ _ (by decide)]; decide }
theorem descriptor : Steps.DescriptorLoaded lookups (fun _ => True) bald before ⟨31#u64,0x200000022#u64,(-4)#i64⟩ 34#u32 2#u32 31#usize 0#u64 number 0x1218 true :=
  have slot := offset_x _ _ _ .RelaxedTpOff (.inr rfl) (by decide) (by decide)
  { slot with info := by decide, offset := by decide, room := by decide, symbol := operand (by decide), wide := rfl, kind := .inl rfl, named := .inl ⟨_,lent (.inr ⟨rfl,rfl⟩)⟩, through := .inl ⟨rfl,rfl,imported ..⟩, addend := rfl, form := by decide +kernel, start := by decide, more := by decide, fits := by rw [place _ _ _ _ _ _ (by decide)]; decide }
theorem through : Steps.Through lookups (fun _ => True) bald before ⟨35#u64,0x200000023#u64,0#i64⟩ 35#u32 2#u32 35#usize 0#u64 :=
  { info := by decide, offset := by decide, room := by decide, symbol := operand (by decide), wide := rfl, kind := rfl, gone := .inl rfl, call := by decide }

/-- The effects of the records. The call behind the second access has none. -/
noncomputable def effect (I : Bool) : Nat → Steps.Effect
  | 0 => Steps.Plainfield.effect bald before 0 ⟨1#u64,0x100000004#u64,(-4)#i64⟩ 4#u32 1#u32 1#usize 0x168#u64 (.whole .branch 4 .signed)
  | 1 => Steps.Loaded.effect bald before 1 ⟨8#u64,0x200000016#u64,(-4)#i64⟩ 22#u32 2#u32 8#usize 0#u64 0x1218
  | 2 => Steps.General.effect I bald before 2 ⟨16#u64,0x200000013#u64,(-4)#i64⟩ 19#u32 2#u32 16#usize 0#u64 pair_
  | 4 => Steps.Descriptor.effect I bald before 4 ⟨31#u64,0x200000022#u64,(-4)#i64⟩ 34#u32 2#u32 31#usize 0#u64 number
  | 5 => Steps.Through.effect I bald before 5 ⟨35#u64,0x200000023#u64,0#i64⟩ 35#u32 2#u32 35#usize 0#u64
  | _ => ⟨0,false,(0,0),fun _ => True⟩

theorem ranks : ∀ j < 6, Steps.rank rows j = j := by decide +kernel

variable (M D I : Bool)

/-- The assumptions of `Steps.Called.handled` hold together, and those of the theorems below. -/
theorem borrowed_call : Steps.Handled M D I lookups bald relas before (fun _ => True) rows 0 ⟨1#u64,0x100000004#u64,(-4)#i64⟩ (effect I 0) := by
  have := call.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 0) steady rfl rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks 0 (by decide)] at this; exact this
theorem borrowed_load : Steps.Handled M D I lookups bald relas before (fun _ => True) rows 1 ⟨8#u64,0x200000016#u64,(-4)#i64⟩ (effect I 1) := by
  have := load.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 1) steady.toWhole rfl rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks 1 (by decide)] at this; exact this
theorem borrowed_general : Steps.Handled M D I lookups bald relas before (fun _ => True) rows 2 ⟨16#u64,0x200000013#u64,(-4)#i64⟩ (effect I 2) := by
  have := general.handled (M := M) (D := D) (I := I) (relas := relas) steady.toWhole rfl src rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks 2 (by decide)] at this; exact this
theorem borrowed_descriptor : Steps.Handled M D I lookups bald relas before (fun _ => True) rows 4 ⟨31#u64,0x200000022#u64,(-4)#i64⟩ (effect I 4) := by
  have := descriptor.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 4) steady.toWhole rfl src rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks 4 (by decide)] at this; exact this

theorem each (j : Nat) (r) (at_ : rows[j]? = some r) (alone : Steps.behind rows (effect I) j = false) : Apply.Quiet bald r before.length ∧ Steps.loud r = false ∨ Steps.Handled M D I lookups bald relas before (fun _ => True) rows j r (effect I j) := by
  match j with
  | 0 => cases at_; exact .inr (borrowed_call M D I)
  | 1 => cases at_; exact .inr (borrowed_load M D I)
  | 2 => cases at_; exact .inr (borrowed_general M D I)
  | 3 => exact (Bool.false_ne_true (alone.symm.trans rfl)).elim
  | 4 => cases at_; exact .inr (borrowed_descriptor M D I)
  | 5 =>
    cases at_
    have := through.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 5) steady.toWhole rfl src rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks 5 (by decide)] at this; exact .inr this
  | j + 6 => simp [rows] at at_

theorem parts (j : Nat) (lt : j < 6) : (effect I j).part = [(1,4),(5,7),(12,16),(0,0),(28,7),(35,2)][j]! := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | j + 6 => omega

theorem apart (j : Nat) (lt : j < 6) (j' : Nat) (lt' : j' < 6) (ne : j ≠ j') : (effect I j).part.1+(effect I j).part.2 ≤ (effect I j').part.1 ∨ (effect I j').part.1+(effect I j').part.2 ≤ (effect I j).part.1 := by
  have all : ∀ j < 6, ∀ j' < 6, j ≠ j' → (let a := [(1,4),(5,7),(12,16),(0,0),(28,7),(35,2)][j]!; let b := [(1,4),(5,7),(12,16),(0,0),(28,7),(35,2)][j']!; a.1+a.2 ≤ b.1 ∨ b.1+b.2 ≤ a.1) := by decide +kernel
  rw [parts I j lt,parts I j' lt']
  exact all j lt j' lt' ne

/-- Bytes in a part of a section, by their numbers. -/
theorem read {l : List Std.U8} {w : List Nat} {a n : Nat} (is : ((l.drop a).take n).map (·.val) = w) {q : Nat} (low : a ≤ q) (high : q < a+n) : (l[q]?).map (·.val) = w[q-a]? := by
  rw [← is,List.getElem?_map,List.getElem?_take_of_lt (by omega),List.getElem?_drop]
  congr 2; omega

noncomputable abbrev paired : ApplyInput (σ := Lent) := Steps.given bald ⟨16#u64,0x200000013#u64,(-4)#i64⟩ 19#u32 2#u32 16#usize 0#u64
noncomputable abbrev described : ApplyInput (σ := Lent) := Steps.given bald ⟨31#u64,0x200000022#u64,(-4)#i64⟩ 34#u32 2#u32 31#usize 0#u64

/-- The access by a call becomes a load. -/
theorem general_bytes {u : List Std.U8} (holds : (effect I 2).holds u) : ((u.drop 12).take 16).map (·.val) = [0x64,0x48,0x8b,0x04,0x25,0,0,0,0,0x48,0x03,0x05,0x8c,0x10,0,0] := by
  obtain ⟨t,_,_,same,s,_,size,_,run⟩ := holds
  have wide : s.val.length = 48 := size.trans long
  obtain ⟨t',run',is⟩ := Apply.general_dynamic_slot I s paired general.through general.word rfl (f := pair_) (c := ⟨8,[2,4],2^64-4⟩) (by rw [show paired.src.val = before from was]; decide +kernel)
    (by rw [show paired.src.val = before from was]; decide) (by rw [wide]; decide) (by decide) (general.fits.mp rfl)
  cases ParseRun.same (run.symm.trans run')
  rw [← Steps.window same (lo := 12) (k := 16) (by decide) (by decide),is,show paired.place.val = _ from place _ _ _ _ _ _ (by decide)]
  exact (ThreadWritten.taken (f := ThreadRelax.loading pair_) (off := 16) (k := 12) (by decide) (by rw [wide]; decide) ⟨by decide,by intro k e; cases e; decide,by decide⟩ rfl).trans (by decide +kernel)

/-- So does the access by a descriptor. -/
theorem descriptor_bytes {u : List Std.U8} (holds : (effect I 4).holds u) : ((u.drop 28).take 7).map (·.val) = [0x48,0x8b,0x05,0x85,0x10,0,0] := by
  obtain ⟨t,_,_,same,s,_,size,fresh,run⟩ := holds
  have wide : s.val.length = 48 := size.trans long
  have scan : bald_reloc_scan.tlsdesc_relaxable described.src described.rela.r_offset (described.rtype = bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC) described.obj.elf32 = ok true := by
    have which : (described.rtype = bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC) ↔ (34 = 45) := by
      change ((34#u32 : Std.U32) = _) ↔ _
      rw [UScalar.eq_equiv]; simp [bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC]
    have := Apply.descriptor_scan (n := 34) (src := described.src) (at_ := described.rela.r_offset) (.inl rfl) (f := number) (by rw [show described.src.val = before from was]; decide +kernel)
      (by rw [show described.src.val = before from was]; decide)
    exact (by simpa only [which] using this : bald_reloc_scan.tlsdesc_relaxable described.src described.rela.r_offset (described.rtype = bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC) false = ok true)
  obtain ⟨t',run',is⟩ := Apply.descriptor_slot I s described descriptor.through descriptor.word scan (by decide) (by rw [wide]; decide) (descriptor.fits.mp rfl)
  cases ParseRun.same (run.symm.trans run')
  rw [show described.place.val = _ from place _ _ _ _ _ _ (by decide)] at is
  change t.val = (s.val.setSlice! 29 (Apply.codes [0x8b])).setSlice! 31 _ at is
  apply List.ext_getElem?
  intro q
  rw [List.getElem?_map,List.getElem?_take]
  split
  case isFalse => rw [List.getElem?_eq_none (by simp; omega)]; rfl
  next lt =>
  rw [List.getElem?_drop,← same (28+q) (by change 28 ≤ _; omega) (by change _ < 28+7; omega),is,Apply.edited,Apply.edited,Apply.edited_length,Apply.little_length,wide]
  by_cases number : 3 ≤ q
  · rw [ite_eq_left (by omega)]; revert q; decide +kernel
  rw [ite_eq_right (by omega)]
  by_cases one : q = 1
  · rw [ite_eq_left (by simp [Apply.codes]; omega)]; subst one; decide +kernel
  · rw [ite_eq_right (by simp [Apply.codes]; omega),fresh (28+q) (by change 28 ≤ _; omega) (by change _ < 28+7; omega)]
    have all : ∀ q < 3, q ≠ 1 → (before[28+q]?).map (·.val) = ([0x48,0x8b,0x05,0x85,0x10,0,0] : List Nat)[q]? := by decide +kernel
    exact all q (by omega) one

/-- The call through it goes. -/
theorem through_bytes {u : List Std.U8} (holds : (effect I 5).holds u) : ((u.drop 35).take 2).map (·.val) = [0x66,0x90] := by
  obtain ⟨t,_,_,same,s,_,size,_,run⟩ := holds
  have wide : s.val.length = 48 := size.trans long
  obtain ⟨t',run',is⟩ := Apply.descriptor_call I s (Steps.given bald ⟨35#u64,0x200000023#u64,0#i64⟩ 35#u32 2#u32 35#usize 0#u64) (.inl rfl) rfl (by rw [wide]; decide)
  cases ParseRun.same (run.symm.trans run')
  rw [← Steps.window same (lo := 35) (k := 2) (by decide) (by decide),is]
  exact (congrArg _ (GotWritten.put_there (l := s.val) (k := 35) (x := Apply.codes [0x66,0x90]) (by rw [wide]; decide))).trans (by decide +kernel)

/-- Different addresses are different operands. -/
theorem cast_only {a w : Std.U64} (h : (UScalar.hcast .I64 a : Std.I64) = UScalar.hcast .I64 w) : a = w := by
  have bits : a.bv.setWidth 64 = w.bv.setWidth 64 := congrArg IScalar.bv h
  exact (UScalar.eq_equiv_bv_eq _ _).mpr (by simpa using bits)

/-- The GOT has no other word for `x`. -/
theorem word_only {n : Std.U32} {a : Nat} (two : n.val = 2) (h : Steps.ThreadWord bald n a) : a = 0x1218 := by
  obtain ⟨small,r,t,k,v,b,x,num,which,_,w,run,is⟩ := h
  obtain rfl : n = 2#u32 := UScalar.eq_of_val_eq two
  have info : r.r_info.val / 2^32 = 2 := num
  have sym : bald_elf_abi.Rela.sym r = ok 2#u32 := by
    have low : r.r_info.val % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
    obtain ⟨t',is⟩ : ∃ t' : Std.U32, t'.val = r.r_info.val % 2^32 := ⟨Std.U32.ofNatCore _ low,by simp⟩
    exact (Steps.record_of (S := bald) rfl (r := {r with r_offset := 0#u64}) (t := t') (n := 2#u32) (k := 0#usize) (by rw [is]; change r.r_info.val = 2^32*2+_; omega) (by simp)).symbol
  cases ParseRun.same ((entry_is sym x which).symm.trans run)
  have bits := congrArg BitVec.toNat (is : _ = BitVec.ofInt 64 (a : Int))
  simp only [BitVec.toNat_ofInt] at bits
  have : (0x1218#i64 : Std.I64).bv.toNat = 0x1218 := by decide
  rw [this] at bits
  omega

theorem symbols : ∀ r ∈ rows, (Steps.row r).symbol = 1 ∧ (Steps.row r).code = 4 ∨ (Steps.row r).symbol = 2 ∧ (Steps.row r).code ≠ 4 ∨ (Steps.row r).symbol = 3 ∧ (Steps.row r).code = 4 ∧ (Steps.row r).addend = -4 := by decide +kernel

/-- **The loop writes this section, and the claim accepts it** in the file of `BorrowedProgram`. -/
theorem borrowed_right : ∃ (c : Case) (u : Slice Std.U8), File.open c.bytes none = .ok c.file ∧
    run M D I lookups bald () section_ relas 0#usize 6#usize = ok (.Ok false,(),u) ∧ u.val.map (·.val) = BorrowedProgram.loaded ∧ c.holds 0 0x170 = true := by
  obtain ⟨f,opened,own,facts⟩ := BorrowedProgram.opens
  have there_ := BorrowedProgram.there own facts
  obtain ⟨_,u,_,run,size,fields,rest,right⟩ := Steps.program_section (ready := trivial) (M := M) (D := D) (I := I) (look := lookups) (S := bald) (l := ()) (rs := rows) (effect := effect I) (first := 0#usize) (stop := 6#usize) rfl rfl table
    (each M D I) (fun j j' r r' a b _ _ _ _ ne q => by
      have := apart I j (List.getElem?_eq_some_iff.mp a).1 j' (List.getElem?_eq_some_iff.mp b).1 ne
      unfold Steps.Outside; omega) section_ (by unfold Apply.Roomy; rw [was,long]; scalar_tac) was
  have e1 := fields 1 _ rfl (by decide) rfl
  have w0 : ((u.val.drop 1).take 4).map (·.val) = [0xf3,0xff,0xff,0xff] := (congrArg _ (fields 0 _ rfl (by decide) rfl).2.1).trans (by decide +kernel)
  have w1 : ((u.val.drop 8).take 4).map (·.val) = [0x9c,0x10,0,0] := (congrArg _ e1.2.1).trans (by decide +kernel)
  have w2 := general_bytes I (fields 2 _ rfl (by decide) rfl)
  have w4 := descriptor_bytes I (fields 4 _ rfl (by decide) rfl)
  have w5 := through_bytes I (fields 5 _ rfl (by decide) rfl)
  have wide : u.val.length = 48 := size.trans long
  have is : u.val.map (·.val) = BorrowedProgram.loaded := by
    apply List.ext_getElem?
    intro q
    rw [List.getElem?_map]
    by_cases lt : q < 48
    case neg => rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp [BorrowedProgram.loaded]; omega)]; rfl
    have same : ∀ q < 48, q < 1 ∨ 5 ≤ q ∧ q < 8 ∨ 37 ≤ q → (before[q]?).map (·.val) = BorrowedProgram.loaded[q]? := by decide +kernel
    by_cases a : 1 ≤ q ∧ q < 5
    · rw [read w0 a.1 a.2]; revert q; decide +kernel
    by_cases b : 5 ≤ q ∧ q < 8
    · rw [e1.2.2 q (by change 8-3 ≤ q; omega) b.2]; exact same q lt (by omega)
    by_cases c : 8 ≤ q ∧ q < 12
    · rw [read w1 c.1 c.2]; clear a b; revert q; decide +kernel
    by_cases d : 12 ≤ q ∧ q < 28
    · rw [read w2 d.1 d.2]; clear a b c; revert q; decide +kernel
    by_cases e : 28 ≤ q ∧ q < 35
    · rw [read w4 e.1 e.2]; clear a b c d; revert q; decide +kernel
    by_cases g : 35 ≤ q ∧ q < 37
    · rw [read w5 g.1 g.2]; clear a b c d e; revert q; decide +kernel
    rw [rest q fun j r at_ _ _ => by
      have lj : j < 6 := (List.getElem?_eq_some_iff.mp at_).1
      rw [parts I j lj]
      unfold Steps.Outside
      match j with
      | 0 | 1 | 2 | 4 | 5 => simp only [List.getElem!_cons_zero,List.getElem!_cons_succ]; omega
      | 3 => exact .inr (Nat.zero_le _)
      | j + 6 => omega]
    exact same q lt (by omega)
  have is' := BorrowedProgram.data f
  obtain ⟨key_f,key_x⟩ := BorrowedProgram.keys
  obtain ⟨place_f,place_x,place_g⟩ := BorrowedProgram.places_
  have name_f : (BorrowedProgram.case f).label 0 ≠ Case.moduleBase := show "f" ≠ _ by decide
  have name_x : (BorrowedProgram.case f).label 1 ≠ Case.moduleBase := show "x" ≠ _ by decide
  have name_g : BorrowedProgram.program.link.name (BorrowedProgram.program.link.key 0 3) = "__tls_get_addr" := by decide +kernel
  have moving : ¬(BorrowedProgram.case f).view.kind = 2 := by rw [there_.kind]; decide
  have mobile {k : Key} {l i : Nat} (at_ : (BorrowedProgram.case f).place k = .shared l i) : (BorrowedProgram.case f).immobile k = false := by unfold Case.immobile; simp [at_]
  -- Bald has no address for any symbol, but an entry of the PLT for `f`.
  have few_ {n : Std.U32} {w : Std.U64} (h : Steps.Valued lookups (fun _ => True) bald n w) : w = 0#u64 := by
    have value := h.value
    rw [show bald.values.val = values from Slice.from_val _ _] at value
    have all : ∀ k < 4, values[k]? = some 0#u64 := by decide
    exact (Option.some.inj ((all _ (List.getElem?_eq_some_iff.mp value).1).symm.trans value)).symm
  have not_f {n : Std.U32} {w : Std.U64} (h : Steps.Valued lookups (fun _ => True) bald n w) (num : n.val = 1) : False := by
    obtain rfl : n = 1#u32 := UScalar.eq_of_val_eq num
    have := (h.empty (few_ h)).weak 4#u32
    rw [weak_is (by decide)] at this
    exact absurd (ParseRun.same this) (by decide)
  have link (n : Nat) : (BorrowedProgram.case f).link.key (BorrowedProgram.case f).program.atoms[0]!.file n = BorrowedProgram.program.link.key 0 n := rfl
  refine ⟨BorrowedProgram.case f,u,by rw [show (BorrowedProgram.case f).bytes = f.bytes from rfl,own]; exact opened,run,is,right (BorrowedProgram.case f) (fun _ => false) 0 0x170
    { rows := by rw [is']; decide +kernel, size := by rw [is']; rfl, data := fun q h => ?_, placed := by rw [is']; exact there_.placed, same := size, bytes := fun q h => ?_, machine := there_.machine
      fixed := ⟨fun two => absurd two moving,fun no => absurd no (by decide)⟩, shared := rfl, entries := fun e mem => .inr (.inl ?_), writes := fun w mem => .inr (.inl ?_)
      pointers := fun r mem one _ => absurd (⟨r,mem,one⟩ : ∃ r ∈ rows, (Steps.row r).code = 1) (by decide +kernel), constant := fun _ => there_.constant, here := fun n w valued used _ => ?_
      moves := fun r mem which => ?_, calls := fun r mem four => ?_, thread := fun ⟨_,_,valued,some_,_⟩ => absurd (few_ valued) some_, inside := fun n w valued some_ _ _ => absurd (few_ valued) some_
      block := fun n w valued named => ?_, within := fun used => absurd used (by decide +kernel)
      words := fun n a _ ⟨r,mem,_,used⟩ => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, [9,41,42,43].contains (Steps.row r).code = true) (by decide +kernel), threads := fun n a word used => ?_
      fragments := fun _ _ _ _ _ frag => absurd (frag.found () trivial).choose_spec.2 (by simp [lookups])
      filled := fun _ _ _ _ ⟨_,no,_⟩ => absurd no (by decide), sent := fun no => absurd no (by decide)
      entry := fun n a library some_ used => ?_, named := fun n a library used => ?_, together := fun _ _ _ b ⟨_,_,_,_,_,_,_,_,is⟩ => is.symm
      call := fun j r r' at_ two next => ?_ }⟩
  · have all : ∀ q < 48, some (Relr.Elf.bytes BorrowedProgram.code.data q) = (before[q]?).map (·.val) := by decide +kernel
    have := all q (h.trans_eq long)
    rw [List.getElem?_eq_getElem h] at this
    rw [is']; exact Option.some.inj this
  · rw [there_.bytes q ((h.trans_eq wide).trans_eq (by decide : 48 = BorrowedProgram.loaded.length))]
    simp only [← is,List.getElem_map]
  · rw [there_.writes] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> decide
  · rw [there_.entries] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> decide
  · obtain ⟨r,mem,_,_,num,why⟩ := used
    obtain rfl := few_ valued
    have four : (Steps.row r).code = 4 := by
      have all : ∀ r ∈ rows, Steps.needs (Steps.row r).code = true ∨ [9,41,42,43].contains (Steps.row r).code = true → (Steps.row r).code = 4 := by decide +kernel
      exact all r mem (why.elim (fun h => .inr h.1) fun h => .inl (Or.resolve_left (show 0#u64 ≠ 0#u64 ∨ _ from h) fun no => no rfl))
    rcases symbols r mem with ⟨e,_⟩ | ⟨_,no⟩ | ⟨e,_⟩
    · exact (not_f valued (num.symm.trans e)).elim
    · exact absurd four no
    · rw [← num,e,link]; exact .missing (by unfold Case.dynamic; rw [show (BorrowedProgram.case f).plan.dynamic _ = false from BorrowedProgram.loaded_.2.2]; rfl) place_g
  · have all : ∀ r ∈ rows, ¬([2,13,15,24].contains (Steps.row r).code = true ∨ [9,41,42,43].contains (Steps.row r).code = true) := by decide +kernel
    exact absurd (which.imp_right (·.1)) (all r mem)
  · rcases symbols r mem with ⟨e,_⟩ | ⟨_,no⟩ | ⟨e,_,minus⟩
    · rw [e,link,key_f]
      have function_ : (BorrowedProgram.case f).plan.function 0 = true := show BorrowedProgram.program.plan.function 0 = true by decide +kernel
      exact ⟨.inl (mobile place_f),fun _ _ _ var => absurd (function_.symm.trans var) (by decide)⟩
    · exact absurd four no
    · exact ⟨.inr (by rw [e,link]; exact place_g),fun _ _ _ _ => minus⟩
  · have low : n.val < 4 := by
      have value := valued.value
      rw [show bald.values.val = values from Slice.from_val _ _] at value
      exact (List.getElem?_eq_some_iff.mp value).1
    have all : ∀ n < 4, BorrowedProgram.program.link.name (BorrowedProgram.program.link.key 0 n) ≠ Case.moduleBase := by decide +kernel
    exact absurd named (all _ low)
  · obtain ⟨r,mem,num,used⟩ := used
    have two : n.val = 2 := by
      rcases symbols r mem with ⟨_,e⟩ | ⟨e,_⟩ | ⟨_,e,_⟩
      · rw [e] at used; cases used
      · exact num.symm.trans e
      · rw [e] at used; cases used
    rw [word_only two word,two,link,key_x]
    exact there_.offset
  · obtain ⟨r,mem,four,num⟩ := used
    have call := library.call 4#u32
    rw [ite_eq_left rfl] at call
    rcases symbols r mem with ⟨e,_⟩ | ⟨_,no⟩ | ⟨e,_⟩
    · obtain rfl : n = 1#u32 := UScalar.eq_of_val_eq (num.symm.trans e)
      rw [weak_is (by decide)] at call
      obtain rfl : a = 0x168#u64 := cast_only (ParseRun.same call).symm
      rw [show (1#u32 : Std.U32).val = 1 from rfl,link,key_f]
      exact there_.calls
    · exact absurd four no
    · obtain rfl : n = 3#u32 := UScalar.eq_of_val_eq (num.symm.trans e)
      rw [weak_is (by decide)] at call
      exact absurd (cast_only (w := 0#u64) (ParseRun.same call).symm) some_
  · obtain ⟨r,mem,thread,num⟩ := used
    have two : n.val = 2 := by
      rcases symbols r mem with ⟨_,e⟩ | ⟨e,_⟩ | ⟨_,e,_⟩
      · rw [e] at thread; cases thread
      · exact num.symm.trans e
      · rw [e] at thread; cases thread
    rw [two,link,key_x]; exact name_x
  · have callee : ∀ j < 6, ∀ r ∈ rows[j]?, Steps.pairs (Steps.row r).code = true → ∀ r' ∈ rows[j+1]?, (Steps.row r').symbol = 3 := by decide +kernel
    rw [callee j (List.getElem?_eq_some_iff.mp at_).1 r at_ two r' next]; exact name_g

/-- The assumptions for fields whose value may not fit hold together, too. -/
theorem borrowed_call_decided (M D : Bool) : Steps.Decided M D lookups bald relas before (fun _ => True) rows 0 rows[0] (Steps.Plainfield.effect bald before (Steps.rank rows 0) ⟨1#u64,0x100000004#u64,(-4)#i64⟩ 4#u32 1#u32 1#usize 0x168#u64 (.whole .branch 4 .signed)) :=
  call.decided speaks steady rfl rfl fun i is => table i _ (by rw [is]; rfl)
theorem borrowed_load_decided (M D : Bool) : Steps.Decided M D lookups bald relas before (fun _ => True) rows 1 rows[1] (Steps.Loaded.effect bald before (Steps.rank rows 1) ⟨8#u64,0x200000016#u64,(-4)#i64⟩ 22#u32 2#u32 8#usize 0#u64 0x1218) :=
  load.decided speaks steady.toWhole rfl rfl fun i is => table i _ (by rw [is]; rfl)
theorem borrowed_general_decided (M D : Bool) : Steps.Decided M D lookups bald relas before (fun _ => True) rows 2 rows[2] (Steps.General.effect false bald before (Steps.rank rows 2) ⟨16#u64,0x200000013#u64,(-4)#i64⟩ 19#u32 2#u32 16#usize 0#u64 pair_) :=
  general.decided speaks steady.toWhole rfl src rfl fun i is => table i _ (by rw [is]; rfl)
theorem borrowed_descriptor_decided (M D : Bool) : Steps.Decided M D lookups bald relas before (fun _ => True) rows 4 rows[4] (Steps.Descriptor.effect false bald before (Steps.rank rows 4) ⟨31#u64,0x200000022#u64,(-4)#i64⟩ 34#u32 2#u32 31#usize 0#u64 number) :=
  descriptor.decided speaks steady.toWhole rfl src rfl fun i is => table i _ (by rw [is]; rfl)

#print axioms borrowed_call
#print axioms borrowed_load
#print axioms borrowed_general
#print axioms borrowed_descriptor
#print axioms borrowed_right
#print axioms borrowed_call_decided
#print axioms borrowed_load_decided
#print axioms borrowed_general_decided
#print axioms borrowed_descriptor_decided
end BorrowedExample
