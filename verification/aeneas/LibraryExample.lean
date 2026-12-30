import AccessExample

/-! The code of `AccessProgram`, at 0x1000 in a shared library whose GOT is at 0x2000. The entry of `x` has offset 8. In GNU mode, the general accesses keep their entry, unless the GOT has one
with the distance from the thread pointer anyway (`slot`): then they use that one. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace LibraryExample
open SystemLink SystemLink.Meaning FieldsExample LinkReference.TlsLower
open AccessExample (before section_ was long)

/-- Foreign values are one bit. For the table of the GOT, it says whether `x` has an entry with its distance. -/
inductive Bits
-- Lean takes the first instance that it finds, for any model.
local instance (priority := high) : Foreign Bits := by constructor <;> exact Bool
local instance (priority := high) : ForeignCalls Bits := by
  constructor
  foreign_fn bald_got_types.GotTable.get => fun slot _ => ok (if slot then some 8#u64 else none)
  foreign_fn bald_got_types.GotTable.offset_of => fun _ _ => ok (.Ok 8#u64)
  all_goals intros; exact fail .panic

variable {slot : Bool} {s : Slice Std.U8}

noncomputable def symbols : List bald_elf_abi.Sym := [by fill,by fill,by fill]
noncomputable def object : bald_input_types.ObjectFile := {(by fill : bald_input_types.ObjectFile) with symbols := .from symbols (by simp [symbols]; scalar_tac), first_global := 3#usize, elf32 := false}
noncomputable def layout (slot : Bool) : bald_output_apply_types.RelocationLayout (σ := Bits) := {(by fill : bald_output_apply_types.RelocationLayout (σ := Bits)) with
  arch := .X86_64, shared := true, pie := false, lld := false, got_addr := 0x2000#u64, got := slot}

/-- What `apply` gets for the record of type `t` at offset `k`, with the symbol `x`. -/
noncomputable def access (slot : Bool) (r : bald_elf_abi.Rela) (t : Std.U32) (k : Std.Usize) (p : Std.I64) (a : Std.I64) : ApplyInput (σ := Bits) := {(by fill : ApplyInput (σ := Bits)) with
  obj := object, layout := layout slot, src := section_, rela := r, off := k, rtype := t, sym_idx := 2#usize, symbol := 0x3000#i64, addend := a, place := p}

noncomputable def pair (slot : Bool) := access slot ⟨8#u64,0x200000013#u64,(-4)#i64⟩ 19#u32 8#usize 0x1008#i64 (-4)#i64
noncomputable def offset (slot : Bool) := access slot ⟨8#u64,0x200000016#u64,(-4)#i64⟩ 22#u32 8#usize 0x1008#i64 (-4)#i64
noncomputable def address (slot : Bool) := access slot ⟨42#u64,0x200000022#u64,(-4)#i64⟩ 34#u32 42#usize 0x102a#i64 (-4)#i64
noncomputable def called (slot : Bool) := access slot ⟨46#u64,0x200000023#u64,0#i64⟩ 35#u32 46#usize 0x102e#i64 0#i64

/-- The entry of a symbol of the object. -/
theorem target {i : ApplyInput (σ := Bits)} (obj : i.obj = object) (info : i.rela.r_info.val/2^32 = 2) : ∃ (n : Std.U32) (t : bald_got_key.GotTarget), bald_elf_abi.Rela.sym i.rela = ok n ∧
    bald_reloc.got_target i.obj i.resolution ⟨i.job.section.file,n⟩ = ok (.Ok t) := by
  have shift : i.rela.r_info >>> 32#i32 = ok ⟨i.rela.r_info.bv >>> 32⟩ := Straight.shr i.rela.r_info 32#i32 (by decide)
  have high : (⟨i.rela.r_info.bv >>> 32⟩ : Std.U64).val = 2 := by
    change (i.rela.r_info.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; exact info
  obtain ⟨y,run,fits,-⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec ⟨i.rela.r_info.bv >>> 32⟩)
  obtain ⟨n,rfl,is⟩ := fits (by rw [high]; scalar_tac)
  have two : n.val = 2 := is.trans high
  have index : (UScalar.cast .Usize n : Std.Usize).val = 2 := (Apply.number n).trans two
  have some_ : ¬(UScalar.cast .Usize n : Std.Usize) ≥ Slice.len object.symbols := by
    have : object.symbols.val.length = 3 := by simp [object,symbols,Slice.from_val]
    simp [UScalar.le_equiv,index,this]
  have own : ¬(UScalar.cast .Usize n : Std.Usize) ≥ object.first_global := by simp [UScalar.le_equiv,index,object]
  obtain ⟨t,entry⟩ : ∃ t, bald_got_key.GotTarget.local i.job.section.file n = ok t := ⟨_,rfl⟩
  refine ⟨n,t,?_,?_⟩
  · simp only [bald_elf_abi.Rela.sym,shift,Straight.shrU64 _ 32#i32 (by decide),show (32#i32).toNat = 32 from rfl,run,core.result.Result.expect,lift,bind_ok,bind_tc_ok]
  · rw [obj]
    simp only [bald_reloc.got_target,bald_input_types.SymbolId.index,some_,own,bald_reloc_scan.target_of,entry,ite_false,bind_ok,bind_tc_ok]

variable {r : bald_elf_abi.Rela} {t : Std.U32} {k : Std.Usize} {p a : Std.I64}

theorem exec (info : r.r_info.val/2^32 = 2) : tls.shared_initial_exec (access slot r t k p a) = ok slot := by
  obtain ⟨n,e,sym,entry⟩ := target (i := access slot r t k p a) rfl info
  simp only [tls.shared_initial_exec,show (access slot r t k p a).layout.shared = true from rfl,show (access slot r t k p a).layout.lld = false from rfl,sym,entry,bald_input_types.InputSectionId.impl.file,
    bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,core.result.Result.is_ok_and,bind_ok,bind_tc_ok,ite_true,ite_false,Bool.false_eq_true]
  have found : ∀ x, bald_got_types.GotTable.get (access slot r t k p a).layout.got x = ok (if slot then some 8#u64 else none) := fun _ => rfl
  simp only [tls.shared_initial_exec.closure.Insts.CoreOpsFunctionFnOnceTupleGotTargetBool.call_once,found,bind_ok]
  cases slot <;> rfl

/-- Each entry of `x` is at 0x2008. -/
theorem holds (info : r.r_info.val/2^32 = 2) (kind : tls.TlsSlot) : Apply.Holds (access slot r t k p a) kind 0x2008 := by
  obtain ⟨n,e,sym,entry⟩ := target (i := access slot r t k p a) rfl info
  refine ⟨0x2008#i64,?_,by simp [Apply.Is]⟩
  have found : ∀ x, bald_got_types.GotTable.offset_of (access slot r t k p a).layout.got x = ok (.Ok 8#u64) := fun _ => rfl
  have sum : (UScalar.hcast .I64 (core.num.U64.wrapping_add (access slot r t k p a).layout.got_addr (U64.wrapping_add_signed 8#u64 0#i64)) : Std.I64) = 0x2008#i64 := by
    change (UScalar.hcast .I64 (core.num.U64.wrapping_add 0x2000#u64 (U64.wrapping_add_signed 8#u64 0#i64)) : Std.I64) = 0x2008#i64
    decide +kernel
  cases kind <;> simp only [tls.tls_entry,tls.tls_bias,show (access slot r t k p a).layout.lld = false from rfl,sym,entry,found,sum,bald_input_types.InputSectionId.impl.file,bald_input_types.SymbolId.from_u32,
    bald_input_types.InputSymbolId.new,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_ok,bind_tc_ok,ite_false,Bool.false_eq_true]
  all_goals exact congrArg (fun x => ok (core.result.Result.Ok x)) sum

theorem own (r : bald_elf_abi.Rela) (t : Std.U32) (k : Std.Usize) (p a : Std.I64) : tls.imported (access slot r t k p a) = ok false := by
  have none_ : Usize.checked_sub (access slot r t k p a).sym_idx (access slot r t k p a).obj.first_global = none := by
    have := Usize.checked_sub_bv_spec (access slot r t k p a).sym_idx (access slot r t k p a).obj.first_global
    cases e : Usize.checked_sub (access slot r t k p a).sym_idx (access slot r t k p a).obj.first_global with
    | none => rfl
    | some z => rw [e] at this; exact absurd this.1 (by simp [access,object])
  unfold tls.imported
  simp only [ApplyInput.global_flags,ApplyInput.global,none_,core.option.Try.branch,core.option.FromResidual.from_residual,lift,bind_ok,bind_tc_ok]
  rfl

theorem site {n : Nat} (size : s.val.length = 64) (code : AccessProgram.code.relocs[n]!.code = t.val) (addend : AccessProgram.code.relocs[n]!.addend = a.val)
    (offset : AccessProgram.code.relocs[n]!.offset = k.val) (flat : r.r_offset.val = k.val) (place : Apply.Is p (0x1000+AccessProgram.code.relocs[n]!.offset : Nat)) (room : k.val+4 ≤ 64) :
    ThreadWritten.Site s (access slot r t k p a) 0x1000 AccessProgram.code AccessProgram.code.relocs[n]! := by
  have src : (access slot r t k p a).src.val = before := was
  have all : ∀ k < 64, some (Relr.Elf.bytes AccessProgram.code.data k) = (before.map (·.val))[k]? := by decide +kernel
  refine { code := code, addend := addend, offset := offset, same := flat, size := by rw [src]; decide, data := fun k h => ?_, place := place, room := by rw [size]; exact room }
  have lt : k < 64 := by have := h; rw [src] at this; exact this.trans_eq long
  have := all k lt
  rw [← src,List.getElem?_map,List.getElem?_eq_getElem h] at this
  exact Option.some.inj this

/-- **With an entry for the distance**, the accesses load it from there, and the call of the descriptor is gone. -/
theorem uses_distance (I : Bool) (size : s.val.length = 64) (same : Steps.Same (39,7) s.val before) :
    (∃ t, tls.apply I s (pair true) .GeneralDynamic = ok (.Ok true,t) ∧ t.val = Apply.replaced s.val (ThreadRelax.loading AccessExample.smaller) 8 0xff4) ∧
    (∃ t, tls.apply I s (address true) .Descriptor = ok (.Ok false,t)) ∧
    ∃ t, tls.apply I s (called true) .DescriptorCall = ok (.Ok false,t) ∧ t.val = s.val.setSlice! 46 (Apply.codes [0x66,0x90]) := by
  have through : ∀ (r : bald_elf_abi.Rela) (t : Std.U32) (k : Std.Usize) (p a : Std.I64), r.r_info.val/2^32 = 2 → Apply.Slotwise (access true r t k p a) := fun r t k p a info => .inr ⟨exec info,false,own ..⟩
  refine ⟨?_,?_,?_⟩
  · obtain ⟨t,run,is,_⟩ := ThreadWritten.general_slot_right (I := I) (s := s) (i := pair true) (site (n := 0) size rfl rfl rfl rfl (by simp [Apply.Is]; decide) (by decide)) (through _ _ _ _ _ (by decide))
      (holds (by decide) _) rfl rfl (f := AccessExample.smaller) (k := ⟨8,[2,4],2^64-4⟩) (by rw [show (pair true).src.val = before from was]; decide +kernel) (by rw [show (pair true).src.val = before from was]; decide)
      (by rw [size]; decide) (by decide) (by decide +kernel) (by decide) (by decide)
    exact ⟨t,run,is⟩
  · obtain ⟨t,run,_⟩ := ThreadWritten.descriptor_slot_right (I := I) (s := s) (i := address true) (site (n := 5) size rfl rfl rfl rfl (by simp [Apply.Is]; decide) (by decide)) (through _ _ _ _ _ (by decide))
      (holds (by decide) _) rfl (.inl rfl) (f := AccessExample.number) (by rw [show (address true).src.val = before from was]; decide +kernel)
      (fun k le _ => by
        have le : k ≤ 3 := le
        rw [show (address true).src.val = before from was]; exact same _ (by change 39 ≤ 42-k; omega) (by change 42-k < 39+7; omega)) rfl (by rw [show (address true).src.val = before from was]; decide)
      (by decide +kernel) (by decide) (by decide)
    exact ⟨t,run⟩
  · obtain ⟨t,run,is⟩ := Apply.descriptor_call I s (called true) (.inr ⟨rfl,exec (by decide)⟩) rfl (by rw [size]; decide)
    exact ⟨t,run,is⟩

/-- **Without one**, each access keeps its own entry, and so does a load of the distance in any case. -/
theorem keeps_entry (I : Bool) (size : s.val.length = 64) :
    Apply.Wrote (tls.apply I s (offset slot) .GotTpOffset) s 8 false (Apply.little 4 0xffc) ∧ Apply.Wrote (tls.apply I s (pair false) .GeneralDynamic) s 8 false (Apply.little 4 0xffc) ∧
    Apply.Wrote (tls.apply I s (address false) .Descriptor) s 42 false (Apply.little 4 0xfda) ∧ tls.apply I s (called false) .DescriptorCall = ok (.Ok false,s) := by
  have fits : ∀ x : Int, x = 0x1008 ∨ x = 0x102a → Apply.Small 32 (reduce .signed (0x2008+(-4)-x)) := by rintro x (rfl | rfl) <;> decide +kernel
  have one := Apply.keeps_offset I s (offset slot) (g := 0x2008) (holds (by decide) _) (.inl rfl) rfl
  have two := Apply.keeps_index I s (pair false) (g := 0x2008) (holds (by decide) _) rfl (exec (by decide))
  have three := Apply.keeps_descriptor I s (address false) (g := 0x2008) (holds (by decide) _) rfl (exec (by decide))
  rw [show (offset slot).addend.val = -4 from rfl,show (offset slot).place.val = 0x1008 from rfl,show (offset slot).off.val = 8 from rfl,size] at one
  rw [show (pair false).addend.val = -4 from rfl,show (pair false).place.val = 0x1008 from rfl,show (pair false).off.val = 8 from rfl,size] at two
  rw [show (address false).addend.val = -4 from rfl,show (address false).place.val = 0x102a from rfl,show (address false).off.val = 42 from rfl,size] at three
  exact ⟨one (fits _ (.inl rfl)) (by decide),two (fits _ (.inl rfl)) (by decide),three (fits _ (.inr rfl)) (by decide),Apply.descriptor_call_kept I s (called false) rfl (exec (by decide))⟩

/-- The same for the code of the input. -/
theorem distance_used (I : Bool) : ∃ t, tls.apply I section_ (pair true) .GeneralDynamic = ok (.Ok true,t) ∧ t.val = Apply.replaced before (ThreadRelax.loading AccessExample.smaller) 8 0xff4 := by
  obtain ⟨t,run,is⟩ := (uses_distance I (s := section_) (by rw [was]; exact long) (fun q _ _ => by rw [was])).1
  exact ⟨t,run,by rw [is,was]⟩

#print axioms uses_distance
#print axioms distance_used
#print axioms keeps_entry
end LibraryExample
