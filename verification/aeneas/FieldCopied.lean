import FieldSection
import FieldPlace
import FastFields

/-! **A section in the file.** `fill_section` copies the section to its place and then writes its fields, so what `section_filled` says of the fields is about the
section's own bytes. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
open ParseRun (tested)
open WriteRun (bound ok_inj)
open FieldPlace (Of)
namespace FieldCopied
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The relocations of a section, as Bald goes through them. -/
abbrev rows : core.iter.traits.iterator.Iterator (core.iter.adapters.map.Map (core.slice.iter.Iter (Array Std.U8 10#usize)) bald_coff_types.RelocationTable.iter.closure)
    bald_coff_types.Reloc :=
  core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter (Array Std.U8 10#usize))
    bald_coff_types.RelocationTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayU810Reloc

theorem copied {file source out : Slice Std.U8} (h : bald_output_bytes.copy_bytes file source = ok out) : out = source ∧ file.val.length = source.val.length := by
  unfold bald_output_bytes.copy_bytes core.slice.Slice.copy_from_slice at h
  split at h
  · rename_i len
    exact ⟨(ok_inj h).symm,by have := congrArg UScalar.val len; simpa using this⟩
  · simp at h

/-- The fields of a section, from the state that `relocate` makes for them. `source` is what is in the file before. -/
structure Written {T : Type} (it : core.iter.traits.iterator.Iterator T bald_coff_types.Reloc) (inputs : relocations.RelocationInputs) (job : relocations.SectionJob)
    (stage : Bool) (places : Std.Usize × Std.Usize) (t : bald_coff.CoffObject × Std.U16 × Bool) (relocs : T) (source file : Slice Std.U8) (before after : relocations.Applied)
    (f : relocations.Fields) : Prop where
  /-- Where Bald looks for the targets: the tables of the link, with the places and addresses of this object. -/
  decide : ∃ placements rvas c, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_pe_placements.Placements) inputs.prepared.placements places.1 = ok placements ∧
    bald_pe_local_rvas.LocalRvas.object inputs.symbols.local_rvas places.1 t.1 placements = ok (some rvas) ∧
    bald_pe_image_layout.symbols.Symbols.name_context inputs.symbols inputs.prepared inputs.imports = ok c ∧
    f.decide = {
      inputs, object := t.1, «section» := places.2, machine := t.2.1, dwarf := t.2.2, stage_debug := stage, placements
      discarded_local := if inputs.opts.mingw = true ∨ t.2.2 = true then .Ignore else .Forbid
      context := {c with objects := inputs.objects, local_rvas := rvas, placements}}
  inputs : f.inputs = inputs
  object : f.object = t.1
  machine : f.machine = t.2.1
  whole : f.job = job
  /-- No plan is left from another section, and the worker's list goes on. Debug information isn't loaded, so its list is thrown away. -/
  run : ∃ s s' moves', FieldSteps.Good f.decide f.generation s ∧
    relocations.section_fields it f s source relocs job.rva (if t.2.2 then alloc.vec.Vec.new _ else before.base_relocations) = ok (.Ok (),s',file,moves') ∧
    after.base_relocations = if t.2.2 then before.base_relocations else moves'

set_option hygiene false in
/-- What is left of `apply_section` once the bytes are there and no shortcut was taken. `discards` says which targets may be missing. -/
macro "loop_over " run:ident : tactic => `(tactic| (
  obtain ⟨o,address,run4⟩ := bound $run
  obtain ⟨r,named,run5⟩ := bound run4
  obtain ⟨cf,tried,run6⟩ := bound run5
  clear run4 run5
  cases r with
  | Err e =>
    cases ok_inj tried
    obtain ⟨_,made,run7⟩ := bound run6
    obtain ⟨_,rfl⟩ := WriteRun.handed made
    cases ok_inj run7
  | Ok rvas =>
  cases ok_inj tried
  obtain ⟨c,tables,run7⟩ := bound run6
  obtain ⟨_,_,run8⟩ := bound run7
  obtain ⟨_,_,run9⟩ := bound run8
  obtain ⟨⟨generation,slots⟩,start,run10⟩ := bound run9
  obtain ⟨b,empty,run11⟩ := bound run10
  obtain ⟨memo,cleared,run12⟩ := bound run11
  obtain ⟨_,_,run13⟩ := bound run12
  obtain ⟨⟨r1,s1,file1,moves1⟩,fields,run14⟩ := bound run13
  obtain ⟨cf,tried,run15⟩ := bound run14
  clear run6 run7 run8 run9 run10 run11 run12 run13 run14
  have none_ : memo.entries = [] := by
    obtain ⟨rfl,cleared⟩ | ⟨_,cleared⟩ := tested cleared
    · cases ok_inj cleared
      simpa [std.collections.hash.map.HashMap.is_empty] using ok_inj empty
    · cases ok_inj cleared; rfl
  have good := fun d s' (is : relocations.State.slots s' = slots) (m : relocations.State.memo s' = memo) => FieldSteps.start_good d fresh start is (m ▸ none_)
  cases r1 with
  | Err e =>
    cases ok_inj tried
    obtain ⟨_,made,run16⟩ := bound run15
    obtain ⟨_,rfl⟩ := WriteRun.handed made
    cases ok_inj run16
  | Ok u =>
  cases ok_inj tried
  have list_ : after.applied.base_relocations = (back moves1).1.base_relocations := by
    obtain ⟨_,run16⟩ | ⟨_,run16⟩ := tested run15
    · obtain ⟨_,_,run17⟩ := bound run16
      cases ok_inj run17
      rfl
    · cases ok_inj run16
      rfl
  generalize whole : relocations.Fields.mk _ _ _ _ _ _ _ _ = f at fields
  generalize start_ : relocations.State.mk _ _ _ _ _ = s0 at fields
  have good : FieldSteps.Good f.decide f.generation s0 := by rw [← whole,← start_]; exact good _ _ rfl rfl
  have address : bald_pe_local_rvas.LocalRvas.object inputs.symbols.local_rvas oi object placements = ok (some rvas) := by
    cases o with
    | none => cases ok_inj named
    | some x => cases ok_inj named; exact address
  refine ⟨file1,f,⟨placements,rvas,c,places_,address,tables,by rw [← whole,ignores]⟩,by rw [← whole],by rw [← whole],by rw [← whole],by rw [← whole],s0,s1,moves1,good,?_⟩
  show relocations.section_fields rows f s0 source relocs job.rva (if dwarf then _ else _) = _ ∧ _ = if dwarf then _ else _
  obtain ⟨rfl,lists⟩ | ⟨no,lists⟩ := tested lists
  · cases ok_inj lists; exact ⟨fields,list_⟩
  · cases ok_inj lists
    rw [ite_eq_right no,ite_eq_right no]
    exact ⟨fields,list_⟩))

set_option hygiene false in
/-- The copy of the bytes, and the shortcuts. -/
macro "copy_over " run:ident : tactic => `(tactic| (
  obtain ⟨row',again,run9⟩ := bound $run
  cases ok_inj (h7.symm.trans again)
  obtain ⟨source,h9,run10⟩ := bound run9
  obtain ⟨range,h10,run11⟩ := bound run10
  obtain ⟨room,h11,run12⟩ := bound run11
  obtain ⟨file1,copy,run13⟩ := bound run12
  obtain ⟨_,_,run14⟩ := bound run13
  obtain ⟨relocs,h12,run15⟩ := bound run14
  obtain ⟨n,h13,run16⟩ := bound run15
  obtain ⟨same_,fits⟩ := copied copy
  obtain rfl : source = file1 := same_.symm
  clear run9 run10 run11 run12 run13 run14 run15 again
  suffices is : ∃ file, _ from
    let ⟨file,is⟩ := is
    ⟨file,rows_,row,machine,source,range,room,relocs,n,h6,h7,h8,h9,h10,h11,fits,h12,h13,is⟩
  obtain ⟨zero,run17⟩ | ⟨_,run17⟩ := tested run16
  · cases ok_inj run17
    exact ⟨_,.inl ⟨zero,rfl,rfl⟩⟩
  clear run16))

/-- Which targets may be missing. -/
theorem ignored {mingw dwarf : Bool} {d} (h : (if mingw then ok bald_pe_resolve_target.DiscardedLocal.Ignore else if dwarf then ok .Ignore else ok .Forbid) = ok d) :
    d = if mingw = true ∨ dwarf = true then .Ignore else .Forbid := by
  revert h
  cases mingw <;> cases dwarf <;> intro h <;> cases ok_inj h <;> rfl

/-- **The one field of a small import section**: an RVA with room for 32 bits, whose symbol is in a section of the same object and has its own address `rva`. -/
structure Short (inputs : relocations.RelocationInputs) (object : bald_coff.CoffObject) (oi si : Std.Usize) (machine : Std.U16) (rel : bald_coff_types.Reloc) (rva : Std.U64) :
    Prop where
  sole : ∃ relocs rest, bald_coff.CoffObject.relocs object si = ok relocs ∧
    core.iter.adapters.map.Map.Insts.CoreIterTraitsExact_sizeExactSizeIterator.len
      (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT (Array Std.U8 10#usize))
      bald_coff_types.RelocationTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayU810Reloc relocs = ok 1#usize ∧
    core.iter.adapters.map.Map.next (core.iter.traits.iterator.IteratorSliceIter (Array Std.U8 10#usize))
      bald_coff_types.RelocationTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayU810Reloc relocs = ok (some rel,rest)
  /-- `IMAGE_REL_AMD64_ADDR32NB` or `IMAGE_REL_I386_DIR32NB`. -/
  type : (machine.val = 0x8664 ∧ rel.rtype.val = 3) ∨ (machine.val = 0x14c ∧ rel.rtype.val = 7)
  /-- The symbol isn't external, so no other object's definition can take its place. -/
  own : ∃ i row, bald_coff_types.SymbolId.index rel.symbol = ok i ∧ bald_coff_index.symbols.Symbols.get object.symbols i = ok (some row) ∧
    0 < row.section_number.val ∧ row.storage_class.val ≠ 2 ∧ row.storage_class.val ≠ 105 ∧
    ∃ places rvas, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_pe_placements.Placements) inputs.prepared.placements oi = ok places ∧
      bald_pe_local_rvas.LocalRvas.object inputs.symbols.local_rvas oi object places = ok (some rvas) ∧ bald_pe_local_rvas.Locals.get rvas i = ok (some rva)
  placed : rva ≠ bald_pe_write_plan.NO_RVA

theorem short {inputs : relocations.RelocationInputs} {object : bald_coff.CoffObject} {oi si : Std.Usize} {machine : Std.U16} {places rvas} {field : Std.Usize} {rva : Std.U64}
    (h1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_pe_placements.Placements) inputs.prepared.placements oi = ok places)
    (h2 : bald_pe_local_rvas.LocalRvas.object inputs.symbols.local_rvas oi object places = ok (some rvas))
    (run : bald_pe_resolve_target.import_rva.local object si machine rvas = ok (some (field,rva))) :
    ∃ rel, Short inputs object oi si machine rel rva ∧ field.val = rel.virtual_address.val := by
  unfold bald_pe_resolve_target.import_rva.local at run
  obtain ⟨_,_,run1⟩ := bound run
  obtain ⟨_,_,run2⟩ := bound run1
  obtain ⟨_,_,run3⟩ := bound run2
  obtain ⟨_,run4⟩ | ⟨_,run4⟩ := tested run3
  swap
  · cases ok_inj run4
  obtain ⟨relocs,rows,run5⟩ := bound run4
  obtain ⟨n,count,run6⟩ := bound run5
  obtain ⟨_,run7⟩ | ⟨one,run7⟩ := tested run6
  · cases ok_inj run7
  have one : n = 1#usize := by simpa [UScalar.eq_equiv] using one
  subst one
  obtain ⟨⟨o,rest⟩,first,run8⟩ := bound run7
  cases o with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at run8
  | some rel =>
  obtain ⟨cf,tried,run9⟩ := bound run8
  cases ok_inj tried
  obtain ⟨b1,kinds,run10⟩ := bound run9
  obtain ⟨rfl,run11⟩ | ⟨_,run11⟩ := tested run10
  swap
  · cases ok_inj run11
  have type : (machine.val = 0x8664 ∧ rel.rtype.val = 3) ∨ (machine.val = 0x14c ∧ rel.rtype.val = 7) := by
    split at kinds
    · split at kinds
      · rename_i is; exact .inl ⟨rfl,by rw [is]; rfl⟩
      · cases ok_inj kinds
    · split at kinds
      · rename_i is; exact .inr ⟨rfl,by rw [is]; rfl⟩
      · cases ok_inj kinds
    · cases ok_inj kinds
  obtain ⟨i,index,run12⟩ := bound run11
  obtain ⟨o,found,run13⟩ := bound run12
  cases o with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at run13
  | some row =>
  obtain ⟨cf,tried,run14⟩ := bound run13
  cases ok_inj tried
  obtain ⟨_,run15⟩ | ⟨pos,run15⟩ := tested run14
  · cases ok_inj run15
  obtain ⟨b2,class_,run16⟩ := bound run15
  obtain ⟨_,run17⟩ | ⟨own,run17⟩ := tested run16
  · cases ok_inj run17
  have class_ : row.storage_class.val ≠ 2 ∧ row.storage_class.val ≠ 105 := by
    split at class_
    · cases ok_inj class_; exact absurd rfl own
    · cases ok_inj class_; exact absurd rfl own
    · rename_i a b
      exact ⟨fun h => a (UScalar.eq_of_val_eq h),fun h => b (UScalar.eq_of_val_eq h)⟩
  obtain ⟨o,address,run18⟩ := bound run17
  cases o with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at run18
  | some t =>
  obtain ⟨cf,tried,run19⟩ := bound run18
  cases ok_inj tried
  obtain ⟨_,run20⟩ | ⟨placed,run20⟩ := tested run19
  · cases ok_inj run20
  obtain ⟨at_,wide,run21⟩ := bound run20
  cases ok_inj wide
  cases ok_inj run21
  refine ⟨rel,⟨⟨relocs,rest,rows,count,first⟩,type,⟨i,row,index,found,?_,class_.1,class_.2,places,rvas,h1,h2,address⟩,placed⟩,by simp⟩
  simpa using pos

open PeBytes (raw) in
open PeStore (store) in
open PeLink.Tables (leBytes) in
open PeLink.Reloc FastStore in
/-- **The shortcut** gives the one field the RVA of its symbol plus the number in it. If it isn't taken, nothing changes. -/
theorem import_wrote {inputs : relocations.RelocationInputs} {object : bald_coff.CoffObject} {oi si : Std.Usize} {machine : Std.U16} {file : Slice Std.U8} {b : Bool} {places o c}
    (h1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_pe_placements.Placements) inputs.prepared.placements oi = ok places)
    (h2 : bald_pe_local_rvas.LocalRvas.object inputs.symbols.local_rvas oi object places = ok o)
    (run : someAndState relocations.apply_section.closure.Insts.CoreOpsFunctionFnOnceTupleLocalsBool.call_once o (object,si,machine,file) = ok (b,c)) :
    (b = false → c.2.2.2 = file) ∧ (b = true → ∃ rel rva, Short inputs object oi si machine rel rva ∧ rel.virtual_address.val+4 ≤ file.val.length ∧
      ∀ p, ∃ v, Rule.apply ⟨.rva,.bytes 4 .either⟩ p {rva := rva.val} 0 (word file.val rel.virtual_address.val 4) = .ok v ∧
        raw c.2.2.2.val = store (raw file.val) rel.virtual_address.val (leBytes 4 v)) := by
  cases o with
  | none => cases ok_inj run; exact ⟨fun _ => rfl,nofun⟩
  | some rvas =>
  obtain ⟨o1,h3,run2⟩ := bound run
  obtain ⟨⟨b1,out⟩,run3,run4⟩ := bound run2
  cases ok_inj run4
  cases o1 with
  | none => cases ok_inj run3; exact ⟨fun _ => rfl,nofun⟩
  | some p =>
  obtain ⟨field,rva⟩ := p
  obtain ⟨⟨b2,out2⟩,run3,run5⟩ := bound run3
  cases ok_inj run5
  obtain ⟨rel,is,at_⟩ := short h1 h2 h3
  have links := fun p => FastFields.local_links file field rva p
  simp only [← FieldWrite.same_rva] at links
  refine ⟨fun no => ?_,fun yes => ⟨rel,rva,is,?_⟩⟩
  · obtain ⟨_,_,go,same,_⟩ := links default
    cases ok_inj (go.symm.trans run3)
    exact same no
  · rw [← at_]
    refine ⟨?_,fun p => ?_⟩
    · obtain ⟨_,_,go,_,wrote⟩ := links default
      cases ok_inj (go.symm.trans run3)
      exact (wrote yes).1
    · obtain ⟨_,_,go,_,wrote⟩ := links p
      cases ok_inj (go.symm.trans run3)
      exact (wrote yes).2

open PeBytes (raw) in
open PeStore (store) in
open PeLink.Tables (leBytes) in
open PeLink.Reloc FastStore in
/-- The shortcut was taken: `out` is `file` with the one field filled in. -/
def Quick (inputs : relocations.RelocationInputs) (object : bald_coff.CoffObject) (oi si : Std.Usize) (machine : Std.U16) (file out : Slice Std.U8) : Prop :=
  ∃ rel rva, Short inputs object oi si machine rel rva ∧ rel.virtual_address.val+4 ≤ file.val.length ∧
    ∀ p, ∃ v, Rule.apply ⟨.rva,.bytes 4 .either⟩ p {rva := rva.val} 0 (word file.val rel.virtual_address.val 4) = .ok v ∧
      raw out.val = store (raw file.val) rel.virtual_address.val (leBytes 4 v)

/-- The bytes of the section go to its range in the output, and `file` is what is there at the end. -/
def Leaves (output : bald_parallel_write.SharedMut Std.U8) (inputs : relocations.RelocationInputs) (job : relocations.SectionJob) (stage : Bool) (oi si : Std.Usize)
    (object : bald_coff.CoffObject) (dwarf : Bool) (before after : relocations.Work) (file : Slice Std.U8) : Prop :=
  ∃ rows_ row machine source range room relocs n,
    bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref object.sections = ok rows_ ∧ Slice.index_usize rows_ si = ok row ∧
    bald_coff_types.relocation_machine inputs.opts.machine object.header.machine row = ok machine ∧ bald_coff.CoffObject.section_data object row = ok source ∧
    core.ops.range.CloneRange.clone core.clone.CloneUsize job.file = ok range ∧ bald_parallel_write.SharedMut.range {output with borrow := ()} range = ok room ∧
    room.val.length = source.val.length ∧ bald_coff.CoffObject.relocs object si = ok relocs ∧
    core.iter.adapters.map.Map.Insts.CoreIterTraitsExact_sizeExactSizeIterator.len
      (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT (Array Std.U8 10#usize))
      bald_coff_types.RelocationTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayU810Reloc relocs = ok n ∧
    ((n = 0#usize ∧ file = source ∧ after.applied = before.applied) ∨
      (Quick inputs object oi si machine source file ∧ after.applied = before.applied) ∨
      ∃ f, Written rows inputs job stage (oi,si) (object,machine,dwarf) relocs source file before.applied after.applied f)

/-- **What `apply_section` leaves in the place of a section**, whose bytes are `source`: these bytes, the one address of a small section, or its fields. `file` is what is in the
slice at the end. Debug information adds nothing to the list of base relocations, and waits for later if `stage` is set. -/
theorem section_wrote {output : bald_parallel_write.SharedMut Std.U8} {inputs : relocations.RelocationInputs} {job : relocations.SectionJob} {before after : relocations.Work}
    {stage : Bool} (fresh : Fresh before.state.slots) (run : relocations.apply_section output inputs job before stage = ok (.Ok (),after)) :
    ∃ oi si object kept dwarf, Of job.input oi si ∧ Slice.index_usize inputs.objects oi = ok object ∧ bald_coff.CoffObject.is_kept_dwarf object si = ok kept ∧
      (kept = false → dwarf = false) ∧ (dwarf = true → after.applied.base_relocations = before.applied.base_relocations) ∧
      ((stage = true ∧ dwarf = true) ∨ ∃ file, Leaves output inputs job stage oi si object dwarf before after file) := by
  unfold relocations.apply_section at run
  obtain ⟨o,h1,run1⟩ := bound run
  obtain ⟨oi,h2,run2⟩ := bound run1
  obtain ⟨s,h3,run3⟩ := bound run2
  obtain ⟨si,h4,run4⟩ := bound run3
  obtain ⟨object,h5,run5⟩ := bound run4
  obtain ⟨rows_,h6,run6⟩ := bound run5
  obtain ⟨row,h7,run7⟩ := bound run6
  obtain ⟨machine,h8,run8⟩ := bound run7
  clear run run1 run2 run3 run4 run5 run6 run7
  obtain ⟨kept,h14,run9⟩ := bound run8
  obtain ⟨dwarf,known,run10⟩ := bound run9
  clear run8 run9
  have loads : kept = false → dwarf = false := by
    rintro rfl
    exact (ok_inj known).symm
  clear known
  suffices is : (stage = true ∧ dwarf = true ∧ after.applied.base_relocations = before.applied.base_relocations) ∨ ∃ file, Leaves output inputs job stage oi si object dwarf before after file by
    refine ⟨oi,si,object,kept,dwarf,⟨o,s,h1,h2,h3,h4⟩,h5,h14,loads,fun debug => ?_,is.imp_left fun h => ⟨h.1,h.2.1⟩⟩
    obtain ⟨_,_,same⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,same⟩ | ⟨_,same⟩ | ⟨f,is⟩⟩ := is
    · exact same
    · rw [same]
    · rw [same]
    · obtain ⟨_,_,_,_,_,list_⟩ := is.run
      exact list_.trans (ite_eq_left debug)
  · obtain ⟨rfl,run11⟩ | ⟨off,run11⟩ := tested run10
    · obtain ⟨rfl,run12⟩ | ⟨no,run12⟩ := tested run11
      · obtain ⟨_,_,run13⟩ := bound run12
        cases ok_inj run13
        exact .inl ⟨rfl,rfl,rfl⟩
      right
      copy_over run12
      obtain ⟨_,run18⟩ | ⟨no,_⟩ := tested run17
      swap
      · exact absurd rfl no
      obtain ⟨_,ignores,run19⟩ := bound run18
      have ignores := ignored ignores
      obtain ⟨⟨list,back⟩,lists,run20⟩ := bound run19
      obtain ⟨placements,places_,run21⟩ := bound run20
      suffices is : ∃ file f, Written _ _ _ _ _ _ _ _ _ _ _ f from let ⟨file,f,is⟩ := is; ⟨file,.inr (.inr ⟨f,is⟩)⟩
      loop_over run21
    · right
      have off : stage = false := by simpa using off
      subst off
      copy_over run11
      obtain ⟨no,_⟩ | ⟨_,run18⟩ := tested run17
      · cases no
      obtain ⟨_,run19⟩ | ⟨_,run19⟩ := tested run18
      · obtain ⟨placements,places_,run20⟩ := bound run19
        obtain ⟨o1,address1,run21⟩ := bound run20
        obtain ⟨⟨b,c1,c2,c3,file2⟩,quick,run22⟩ := bound run21
        have quick := import_wrote places_ address1 quick
        obtain ⟨rfl,run23⟩ | ⟨no,run23⟩ := tested run22
        · cases ok_inj run23
          exact ⟨file2,.inr (.inl ⟨quick.2 rfl,rfl⟩)⟩
        · obtain rfl : source = file2 := (quick.1 (by simpa using no)).symm
          obtain ⟨⟨file3,missing⟩,pair,run24⟩ := bound run23
          have both : file3 = source ∧ missing = if inputs.opts.mingw = true ∨ dwarf = true then bald_pe_resolve_target.DiscardedLocal.Ignore else .Forbid := by
            revert pair
            cases inputs.opts.mingw <;> cases dwarf <;> intro h <;> cases ok_inj h <;> exact ⟨rfl,rfl⟩
          obtain ⟨same3,ignores⟩ := both
          obtain rfl : source = file3 := same3.symm
          obtain ⟨⟨list,back⟩,lists,run25⟩ := bound run24
          suffices is : ∃ file f, Written _ _ _ _ _ _ _ _ _ _ _ f from let ⟨file,f,is⟩ := is; ⟨file,.inr (.inr ⟨f,is⟩)⟩
          loop_over run25
      · obtain ⟨_,ignores,run20⟩ := bound run19
        have ignores := ignored ignores
        obtain ⟨⟨list,back⟩,lists,run21⟩ := bound run20
        obtain ⟨placements,places_,run22⟩ := bound run21
        suffices is : ∃ file f, Written _ _ _ _ _ _ _ _ _ _ _ f from let ⟨file,f,is⟩ := is; ⟨file,.inr (.inr ⟨f,is⟩)⟩
        loop_over run22

#print axioms section_wrote
#print axioms import_wrote
end FieldCopied
