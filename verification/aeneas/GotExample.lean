import GotRight
import GotProgram
import FieldsExample

/-! The assumptions of `GotWritten.relaxed_field` hold together: Bald changes the load of `GotProgram` as the file there has it, and the claim accepts the result. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace GotExample
open SystemLink SystemLink.Meaning GotWritten FieldsExample

/-- The section before the change. -/
def before : List Std.U8 := [0xc3#u8,0x90#u8,0x90#u8,0x90#u8,0x48#u8,0x8b#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8,0xc3#u8,0x90#u8,0x90#u8,0x90#u8,0x90#u8]
def section_ : Slice Std.U8 := .from before (by simp [before]; scalar_tac)

noncomputable def symbols : List bald_elf_abi.Sym := [by fill,{(by fill : bald_elf_abi.Sym) with st_info := 2#u8, st_shndx := 1#u16}]
noncomputable def sections : List bald_elf_abi.Shdr := [by fill,{(by fill : bald_elf_abi.Shdr) with sh_flags := 6#u64}]
noncomputable def object : bald_input_types.ObjectFile := {(by fill : bald_input_types.ObjectFile) with
  symbols := .from symbols (by simp [symbols]; scalar_tac), sections := .from sections (by simp [sections]; scalar_tac), first_global := 2#usize}

/-- The load has its field at offset 7. -/
noncomputable def input : ApplyInput (σ := Unit) := {(by fill : ApplyInput (σ := Unit)) with
  layout := {layout with arch := .X86_64, shared := false, pie := false, lld := false, x86_relax := true, x86_call_nop := {byte := 103#u8, suffix := false}, iplt := {layout.iplt with keys := .new _}}
  obj := object, src := section_, rela := {(by fill : bald_elf_abi.Rela) with r_offset := 7#u64}
  job := {(by fill : bald_output_apply_types.Job) with «section» := {(by fill : bald_input_types.InputSectionId) with «section» := 1#u32}}
  off := 7#usize, rtype := 42#u32, sym_idx := 1#usize, symbol := 0x400078#i64, addend := (-4)#i64, place := 0x40007f#i64}

theorem flags : input.global_flags = ok none := by
  have none_ : Usize.checked_sub input.sym_idx input.obj.first_global = none := by
    have := Usize.checked_sub_bv_spec input.sym_idx input.obj.first_global
    cases e : Usize.checked_sub input.sym_idx input.obj.first_global with
    | none => rfl
    | some z => rw [e] at this; exact absurd this.1 (by simp [input,object])
  simp only [ApplyInput.global_flags,ApplyInput.global,none_,core.option.Try.branch,core.option.FromResidual.from_residual,lift,bind_ok,bind_tc_ok]

theorem pic : Apply.pic input = false := rfl

/-- A symbol that a relocatable file defines itself, used by code. -/
theorem found {σ : Type} [Foreign σ] [ForeignCalls σ] {i : ApplyInput (σ := σ)} {y : bald_elf_abi.Sym} {z : bald_elf_abi.Shdr} {n : Std.Usize} {kind : bald_x86_got_relax.GotUse}
    (one : Slice.index_usize i.obj.symbols i.sym_idx = ok y) (shndx : y.st_shndx = 1#u16) (info : y.st_info = 2#u8)
    (number : (UScalar.cast .Usize i.job.section.section : Std.Usize) = n) (two : Slice.index_usize i.obj.sections n = ok z) (flags_ : z.sh_flags = 6#u64)
    (on_ : i.layout.x86_relax = true) (pic : Apply.pic i = false) (empty : alloc.vec.Vec.is_empty i.layout.iplt.keys = ok true)
    (form : ∀ x, Got.Forms.form i.rtype.val (Got.Forms.back i.src.val i.rela.r_offset.val 3) (Got.Forms.back i.src.val i.rela.r_offset.val 4) ((Got.Forms.back i.src.val i.rela.r_offset.val 2).getD 0)
      ((Got.Forms.back i.src.val i.rela.r_offset.val 1).getD 0) x i.layout.lld = kind) (room : 2 ≤ i.rela.r_offset.val ∧ i.rela.r_offset.val+4 ≤ i.src.val.length ∧ i.addend.val = -4) :
    got.got_use i none (Apply.pic i) = ok kind := by
  have relaxable : ∀ b, bald_reloc_scan.gotpcrel_relaxable none y (Apply.pic i) b = ok true := by
    intro b
    have other : ¬(2#u8 &&& 15#u8 : Std.U8) = bald_elf_types.STT_GNU_IFUNC := by simp [bald_elf_types.STT_GNU_IFUNC] <;> decide
    have there : ¬(1#u16 : Std.U16) = bald_elf_abi.SHN_UNDEF := by simp [bald_elf_abi.SHN_UNDEF]
    simp only [bald_reloc_scan.gotpcrel_relaxable,bald_elf_abi.Sym.is_undef,shndx,pic,there,bind_ok,bind_tc_ok,decide_false,Bool.false_eq_true,ite_false,bald_elf_abi.Sym.sym_type,info,other]
    cases b <;> simp [other]
  obtain ⟨e,executable⟩ : ∃ e, bald_elf_types.SHF_EXECINSTR = ok e := by
    unfold bald_elf_types.SHF_EXECINSTR
    first | exact ⟨_,rfl⟩ | exact ⟨_,Straight.shl 1#u64 2#i32 (by decide)⟩
  unfold got.got_use
  rw [one,bind_ok]
  simp only [on_,ite_true,empty,bind_ok,bind_tc_ok]
  simp only [relaxable,bind_ok,bind_tc_ok,ite_true,bald_input_types.InputSectionId.impl.section,bald_input_types.SectionId.index,number,two,executable,flags_,lift]
  rw [Got.Forms.classify_exact,ite_eq_left ⟨room.2.2,room.1,room.2.1⟩,form]

theorem use : got.got_use input none (Apply.pic input) = ok .RelaxMovToLea := by
  refine found (y := symbols[1]) (z := sections[1]) (n := 1#usize) ?_ rfl rfl (by apply UScalar.eq_of_val_eq; simp [input]) ?_ rfl rfl pic (by simp [alloc.vec.Vec.is_empty,input]) ?_ ?_
  · simp [Slice.index_usize,input,object,Slice.from_val,symbols]
  · simp [Slice.index_usize,input,object,Slice.from_val,sections]
  · rw [show input.src.val = before from Slice.from_val _ _]
    decide +kernel
  · rw [show input.src.val = before from Slice.from_val _ _]
    decide +kernel

theorem was : section_.val = before := Slice.from_val _ _

/-- **Bald makes a load of an address in the lowest 2 GiB a move of that number**, whatever else the section holds. -/
theorem moved {σ : Type} [Foreign σ] [ForeignCalls σ] {s : Slice Std.U8} {i : ApplyInput (σ := σ)} (global : i.global_flags = ok none) (chosen : got.got_use i none (Apply.pic i) = ok .RelaxMovToLea)
    (on_ : i.layout.x86_relax = true) (pic : Apply.pic i = false) (gnu : i.layout.lld = false) (type_ : i.rtype = 42#u32) (start : 3 ≤ i.off.val) (room : i.off.val+4 ≤ s.val.length)
    (code : s.val[i.off.val-3]? = some 0x48#u8 ∧ s.val[i.off.val-2]? = some 0x8b#u8 ∧ s.val[i.off.val-1]? = some 0x05#u8)
    (settle : Got.Range.settle 0 .RelaxMovToLea 42 false true i.symbol.val (Got.Range.distance i.symbol.val i.addend.val i.place.val) = .Immediate .Rex) :
    ∃ t, Apply.Relaxed s i true t ∧ (t.val.drop (i.off.val-3)).take 7 = [0x48#u8,0xc7#u8,0xc0#u8]++Apply.little 4 (IScalar.hcast .U32 i.symbol : Std.U32).val := by
  have prefers : got.immediate i none (Apply.pic i) .RelaxMovToLea = ok true := by simp only [got.immediate,pic,gnu,Bool.false_eq_true,ite_false]
  have away : got.needs_mov_fallback (core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place) i.rtype true = ok true := by
    rw [fallback]
    have : (Got.Range.promise i.rtype.val).isSome = true := by rw [type_]; decide
    rw [this]; simp
  have choice : bald_x86_got_relax.GotWrite.decide .RelaxMovToLea i.rtype (Apply.pic i) true (i.symbol,i.addend,i.place) = ok (.Immediate ⟨.RelaxMovToLea,.Rex,IScalar.hcast .U32 i.symbol⟩) := by
    rw [decided .RelaxMovToLea _ _ _ _ _ _ (by decide),pic,type_,show (42#u32 : Std.U32).val = 42 from rfl,settle]
  obtain ⟨lea,is,more⟩ := Apply.relax_load_immediate s i.off i.rtype (Apply.pic i) i.layout.x86_call_nop.byte i.layout.x86_call_nop.suffix i.symbol i.addend i.place (.inl rfl) true away choice (by omega) room
  obtain ⟨a,-,-,ia⟩ := Straight.minusSize i.off 3#usize start
  obtain ⟨b,-,-,ib⟩ := Straight.minusSize i.off 2#usize (by change 2 ≤ _; omega)
  obtain ⟨c,-,-,ic⟩ := Straight.minusSize i.off 1#usize (by change 1 ≤ _; omega)
  have ia : a.val = i.off.val-3 := ia
  have ib : b.val = i.off.val-2 := ib
  have ic : c.val = i.off.val-1 := ic
  have long : lea.val.length = s.val.length := by rw [is,Apply.edited_length]
  have at_ : ∀ j, j+2 ≠ i.off.val → lea.val[j]? = s.val[j]? := fun j other => by rw [is,Apply.edited,ite_eq_right (by simp [Apply.codes]; omega)]
  have wrote := Got.Rewrite.edits lea i.off a b c .RelaxMovToLea .Rex 0x48#u8 0x8b#u8 0x05#u8 ⟨.mov,True,0⟩ (by omega) (by omega) (fun _ => start) (fun _ => ia) ib ic
    (fun _ => by rw [ia,at_ _ (by omega)]; exact code.1) (fun h => absurd rfl h) (by rw [ic,at_ _ (by omega)]; exact code.2.2)
    ⟨show 72/16 = 4 by decide,by decide,by decide,by decide,by simp [Got.Rewrite.W],by decide⟩ ⟨rfl,trivial⟩
  obtain ⟨t,run,is⟩ := more _ wrote (by simp [long])
  refine ⟨t,⟨none,_,_,by rw [on_,ite_eq_left rfl]; exact global,chosen,prefers,run⟩,?_⟩
  rw [laid (p := Got.Rewrite.swapped .Rex 0x48#u8) (op := Got.Rewrite.opcode 0x8b#u8) (m := Got.Rewrite.modrm (Got.Rewrite.number 0x8b#u8) 0x05#u8) start (Apply.little_length ..)
    (by rw [long]; exact room) ia ib ic (by simpa using is)]
  exact congrArg (·++_) (by decide +kernel)

/-- **Bald makes the load a move of the address itself**, as the file has it. -/
theorem changed : ∃ t, Apply.Relaxed section_ input true t ∧ t.val.map (·.val) = GotProgram.loaded := by
  have prefers : got.immediate input none (Apply.pic input) .RelaxMovToLea = ok true := by
    simp only [got.immediate,pic,show input.layout.lld = false from rfl,Bool.false_eq_true,ite_false]
  have away : got.needs_mov_fallback (core.num.I64.wrapping_sub (core.num.I64.wrapping_add input.symbol input.addend) input.place) input.rtype true = ok true := by
    rw [fallback]
    have : (Got.Range.promise input.rtype.val).isSome = true := by decide
    rw [this]; simp
  have choice : bald_x86_got_relax.GotWrite.decide .RelaxMovToLea input.rtype (Apply.pic input) true (input.symbol,input.addend,input.place) =
      ok (.Immediate ⟨.RelaxMovToLea,.Rex,IScalar.hcast .U32 input.symbol⟩) := by
    rw [decided .RelaxMovToLea _ _ _ _ _ _ (by decide)]
    have : Got.Range.settle 0 .RelaxMovToLea input.rtype.val (Apply.pic input) true input.symbol.val (Got.Range.distance input.symbol.val input.addend.val input.place.val) =
        .Immediate .Rex := by decide +kernel
    rw [this]
  obtain ⟨lea,is,more⟩ := Apply.relax_load_immediate section_ input.off input.rtype (Apply.pic input) 103#u8 false input.symbol input.addend input.place (.inl rfl) true away choice
    (by decide) (by rw [was]; decide)
  have bytes : lea.val = [0xc3#u8,0x90#u8,0x90#u8,0x90#u8,0x48#u8,0x8d#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8,0xc3#u8,0x90#u8,0x90#u8,0x90#u8,0x90#u8] := by
    rw [is,was]; decide +kernel
  have wrote := Got.Rewrite.edits lea input.off 4#usize 5#usize 6#usize .RelaxMovToLea .Rex 0x48#u8 0x8b#u8 0x05#u8 ⟨.mov,True,0⟩ (by rw [bytes]; decide) (by decide) (fun _ => by decide)
    (fun _ => by decide) (by decide) (by decide) (fun _ => by rw [bytes]; rfl) (fun h => absurd rfl h) (by rw [bytes]; rfl)
    ⟨show 72/16 = 4 by decide,by decide,by decide,by decide,by simp [Got.Rewrite.W],by decide⟩ ⟨rfl,trivial⟩
  obtain ⟨t,run,is⟩ := more _ wrote (by simp [bytes,was,before])
  refine ⟨t,⟨none,_,_,?_,use,prefers,run⟩,?_⟩
  · rw [show input.layout.x86_relax = true from rfl,ite_eq_left rfl]; exact flags
  · rw [is]
    simp only [Slice.set_val_eq,reduceCtorEq,ite_false,bytes]
    decide +kernel

/-- **The assumptions of `relaxed_field` hold together**, so the claim accepts the changed load in the file of `GotProgram`. -/
theorem accepted : ∃ (c : Case) (t : Slice Std.U8), File.open c.bytes (some (0,0)) = .ok c.file ∧ apply false section_ input = ok (.Ok false,t) ∧ c.bytes = GotProgram.bytes ∧
    ∃ change, c.field 0x400078 0 GotProgram.code GotProgram.relocation (RelaxMeans.rule .signed) = some change := by
  obtain ⟨f,opened,own,all⟩ := GotProgram.opens
  obtain ⟨t,done,bytes⟩ := changed
  obtain ⟨there,kind⟩ := GotProgram.there own all
  have named : ∃ target, Apply.Named input target := by
    refine ⟨_,_,UScalar.cast .U32 1#usize,rfl,?_,rfl⟩
    have small : 1 ≤ U32.rMax := by decide
    simp [bald_input_types.SymbolId.from_usize_unchecked,lift,input,massert,small]
  have old_ : ∀ k ≤ 6, GotWritten.old input k = Got.Forms.back before 7 k := by intro k _; unfold GotWritten.old; rw [show input.src.val = before from was]; rfl
  obtain ⟨run,right⟩ := relaxed_field (t := t) false (.inr (.inr (.inl rfl))) (by simp only [Apply.Roomy,was,before,List.length_cons,List.length_nil]; scalar_tac) named done
    (fun k _ _ => rfl) (by rw [was]; decide)
  have key : (GotProgram.case f).link.key 0 1 = GotProgram.program.link.key 0 1 := rfl
  obtain ⟨back,which,field,-⟩ := right (GotProgram.case f) 0x400078 0 0x400078 GotProgram.code GotProgram.relocation .signed
    { code := rfl, addend := rfl, offset := rfl, same := rfl, small := by decide, room := by rw [was]; decide
      place := by simp [Apply.Is,input,GotProgram.relocation]
      symbol := by simp [Apply.Is,input]
      data := by
        intro k le _ v is
        rw [old_ k le] at is
        have all : ∀ k ≤ 6, Got.Forms.back before 7 k = some (Relr.Elf.bytes GotProgram.code.data (GotProgram.relocation.offset-k)) := by decide +kernel
        exact Option.some.inj ((all k le).symm.trans is) }
    { still := fun _ => kind, moves := nofun, loads := fun _ => GotProgram.stands f
      calls := by rw [old_ 2 (by decide)]; intro ff; exact absurd ff (by decide)
      nop := ⟨rfl,rfl⟩, map := nofun, legacy := nofun, low := fun _ => by decide }
    (by
      have code := GotProgram.shorter (there.drop 4) 7
      show Stages.Code _ (0x400078+7-3) (((t.val.drop (7-3)).take 7).map (·.val))
      rwa [List.map_take,List.map_drop,bytes])
  exact ⟨GotProgram.case f,t,by rw [show (GotProgram.case f).bytes = f.bytes from rfl,own]; exact opened,run,own,_,field⟩

#print axioms accepted
end GotExample
