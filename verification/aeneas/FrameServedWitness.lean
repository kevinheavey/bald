import FrameWrittenWitness
import FrameCollectedWitness

/-! The hypotheses of `FrameServed.found` and `FrameThreads.records_exact` can hold together for a real object file: `write_records` writes
the unwind section of a link of it. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
open LinkObjects LinkReference LinkReference.Frames Relr.Elf Relr.Elf.Objects
open FrameObject
open FrameCollectedWitness (section_id)
open FrameWrittenWitness (Modeled row rows data object files at_ cie fde layout context input)
namespace FrameServedWitness

theorem holds : EhFrame.Holds file text input.bytes := ⟨by decide +kernel,by decide +kernel⟩

theorem whole : FrameServed.Whole (σ := Modeled) layout object 0#u32 1#u32 :=
  by
  have sym : Slice.index_usize object.symbols (UScalar.cast .Usize 1#u32) = ok ⟨0#u32,3#u8,0#u8,1#u16,0#u64,0#u64⟩ := by simp [object,Slice.index_usize]
  refine ⟨by decide,⟨_,sym⟩,⟨1#u32,.from [⟨0#u32,0#u64⟩,⟨0xffffffff#u32,0#u64⟩,⟨1#u32,0#u64⟩] (by scalar_tac),⟨0xffffffff#u32,0#u64⟩,2#u32,?_,by simp [FrameWrittenWitness.layout,Slice.index_usize],
    by simp [Slice.index_usize],rfl,rfl⟩,⟨_,rfl⟩,fun _ _ _ => rfl⟩
  unfold bald_input_types.ObjectFile.sym_real_section
  rw [sym]
  simp [bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_LORESERVE,bald_input_types.SectionId.from_u32,lift]
  rfl

theorem serves {p : LinkObjects.Part} (id : p.block.id = 2) : FrameServed.Serves (σ := Modeled) context [object_] kept places p input := by
  have file_ : p.block.id/LinkIndex.stride = 0 := by rw [id]; decide
  have sect : p.block.id%LinkIndex.stride = 2 := by rw [id]; decide
  refine ⟨FrameWrittenWitness.opens.1,rfl,fun b f t here is at_ => ?_,fun b f here is n sym a named kind value keeps low => ?_⟩
  all_goals
    rw [file_] at here
    obtain rfl : object_ = b := by simpa using here
    obtain rfl := Except.ok.inj (reads.symm.trans is)
  · rw [sect] at at_
    obtain rfl := Option.some.inj (section_.symm.trans at_)
    refine ⟨by decide,⟨file,same,holds⟩,?_⟩
    rw [offsets]
    have w := words
    simp only [Prod.mk.injEq] at w
    obtain ⟨a,b,c,d,_⟩ := w
    exact .cons ⟨by rw [a]; rfl,by rw [c]; decide,by rw [b]; decide,fun _ => by rw [d]; rfl⟩ .nil
  · obtain ⟨one,_,home⟩ := symbol named kind
    obtain rfl : n = 1#u32 := UScalar.eq_of_val_eq one
    exact ⟨0x1000#u64,0#u8,0#u32,rfl,rfl,by simp [bald_input_types.SymbolValue.get,bald_input_types.symbol_flags.DEFERRED,lift],rfl,whole,by rw [home,file_]; rfl⟩

/-- What the collector returns for the link. -/
def collected : List _root_.bald_eh_frame_collect.bald_layout_script_types.Frag :=
  [⟨⟨0#u32,2#u32⟩,0#u32,24#u32,0#u64,.Cie 0#u32⟩,⟨⟨0#u32,2#u32⟩,24#u32,24#u32,24#u64,.Fde 0#u32 0x1b#u8⟩]

theorem shown {p : LinkObjects.Part} (id : p.block.id = 2) :
    List.Forall₂ (FrameRecords.Shown [object_] [p] kept section_id places) collected (FrameImage.spots 0 (FrameRecords.pieces places [record])) := by
  have file_ : p.block.id/LinkIndex.stride = 0 := by rw [id]; decide
  have sect : p.block.id%LinkIndex.stride = 2 := by rw [id]; decide
  have w := words
  simp only [Prod.mk.injEq] at w
  obtain ⟨a,b,c,d,e⟩ := w
  have found : FrameReads.Valid [object_] p := ⟨object_,info,text,by rw [file_]; rfl,reads,by rw [sect]; exact section_,by rw [offsets]; exact valid⟩
  obtain ⟨y,named,fields⟩ : ∃ y, info.symbols[1]? = some y ∧ (y.info,y.value,y.sect) = (3,0,1) := by
    have : (info.symbols.map fun s => (s.info,s.value,s.sect))[1]? = some (3,0,1) := by rw [symbols]; rfl
    rw [Array.getElem?_map] at this
    exact Option.map_eq_some_iff.mp this
  simp only [Prod.mk.injEq] at fields
  refine .cons (.cie (p := p) rfl (by decide) rfl rfl rfl (by simp) found) (.cons ?_ .nil)
  refine .fde (p := p) (i := ⟨24#usize,48#usize,true⟩) (r := record) (by decide) rfl rfl rfl rfl (by simp) ?_ rfl
  exact ⟨object_,info,text,by simp [file_],reads,by simp only [sect]; exact section_,rfl,Nat.le_refl 48,e,code,by rw [offsets]; exact valid,ends.symm,by decide,128,by rw [offsets]; simp,
    ⟨a,b,⟨y,by rw [c]; exact named,fields.1,fields.2.1,by simp only [file_,fields.2.2]; rfl⟩,d.symm,by decide⟩⟩

theorem header {p : LinkObjects.Part} {f : _root_.bald_eh_frame_collect.bald_layout_script_types.Frag} {s : Nat × FrameImage.Piece}
    (shown : FrameRecords.Shown [object_] [p] kept section_id places f s) (is : s = (0,.cie Cfi.cie)) :
    f = ⟨⟨0#u32,2#u32⟩,0#u32,24#u32,0#u64,.Cie 0#u32⟩ := by
  obtain ⟨_,_,_,_,_⟩ := f
  cases shown with
  | fde => cases is
  | cie at_ len kind_ home from_ _ _ =>
    simp only [Prod.mk.injEq,and_true] at is
    subst is
    simp only at at_ len kind_ home from_
    rw [kind_,home,UScalar.eq_of_val_eq (j := 0#u32) from_,UScalar.eq_of_val_eq (j := 24#u32) len,UScalar.eq_of_val_eq (j := 0#u64) at_]
    rfl

theorem entry {p : LinkObjects.Part} (id : p.block.id = 2) {f : _root_.bald_eh_frame_collect.bald_layout_script_types.Frag} {s : Nat × FrameImage.Piece}
    (shown : FrameRecords.Shown [object_] [p] kept section_id places f s) (is : s = (24,.fde Cfi.cie 0 (Audit.placed places record))) :
    f = ⟨⟨0#u32,2#u32⟩,24#u32,24#u32,24#u64,.Fde 0#u32 0x1b#u8⟩ := by
  have file_ : p.block.id/LinkIndex.stride = 0 := by rw [id]; decide
  have sect : p.block.id%LinkIndex.stride = 2 := by rw [id]; decide
  obtain ⟨_,_,_,_,_⟩ := f
  cases shown with
  | cie => cases is
  | fde at_ len kind_ home from_ mem shows _ =>
    obtain ⟨b,g,t,here,read_,there_,_,_,_,_,_,_,_,q,qin,points⟩ := shows
    obtain rfl := List.mem_singleton.mp mem
    simp only [file_] at here
    obtain rfl : object_ = b := by simpa using here
    obtain rfl := Except.ok.inj (reads.symm.trans read_)
    simp only [sect] at there_
    obtain rfl := Option.some.inj (section_.symm.trans there_)
    rw [offsets] at qin
    obtain rfl := List.mem_singleton.mp qin
    have w := words
    simp only [Prod.mk.injEq] at w
    have start := points.place
    rw [w.1] at start
    simp only [Prod.mk.injEq,FrameImage.Piece.fde.injEq,true_and] at is
    obtain ⟨rfl,same_⟩ := is
    have eight : _ = 8 := congrArg (fun x => x.instructions.length) same_
    simp only [Audit.placed] at eight at_ len kind_ home from_ start
    rw [kind_,home,UScalar.eq_of_val_eq (j := 24#u32) (from_.trans (by scalar_tac)),UScalar.eq_of_val_eq (j := 24#u32) (len.trans (by scalar_tac)),UScalar.eq_of_val_eq (j := 24#u64) at_]
    rfl

/-- These are the only fragments that show the records. -/
theorem only_ {p : LinkObjects.Part} (id : p.block.id = 2) {fs : List _root_.bald_eh_frame_collect.bald_layout_script_types.Frag}
    (shown : List.Forall₂ (FrameRecords.Shown [object_] [p] kept section_id places) fs (FrameImage.spots 0 (FrameRecords.pieces places [record]))) : fs = collected := by
  change List.Forall₂ _ fs [(0,FrameImage.Piece.cie Cfi.cie),(24,FrameImage.Piece.fde Cfi.cie 0 (Audit.placed places record))] at shown
  match fs, shown with
  | [_,_], .cons a (.cons b .nil) => rw [header a rfl,entry id b rfl]; rfl

/-- The writer finds the bytes and the code address of both records. -/
theorem sourced : context.layout.eh.frags.val.map (fun f => (f.out_off.val,f.len.val)) = (FrameImage.spots 0 (FrameRecords.pieces places [record])).map (fun s => (s.1,s.2.size)) ∧
    ∀ (i off : Nat) f p, context.layout.eh.frags.val[i]? = some f → (FrameImage.spots 0 (FrameRecords.pieces places [record]))[i]? = some (off,p) → FrameWriteRun.Source context f p := by
  obtain ⟨_,_,_,p,_,_,_,id,_⟩ := taken
  exact FrameServed.found (σ := Modeled) (ps := [p]) (id := section_id) (rs := [record]) (fun q m => by
    obtain rfl := List.mem_singleton.mp m
    exact ⟨input,rfl,serves id⟩) (shown id) rfl (by decide) (by decide) (fun r m => by obtain rfl := List.mem_singleton.mp m; decide)

/-- **All hypotheses of `found` and `threads_exact` hold for this link**, so `write_records` writes its section, with the function's row in the table. -/
theorem served (par : bald_par.Par) (preserve : Bool) (out : Slice Std.U8) (size : out.val.length = 52) :
    ∃ rows slots out', runs.write_records (σ := Modeled) par context true preserve out = ok (.Ok (rows,slots),out') ∧
      FrameImage.Placed 0x2000 0 (FrameRecords.pieces places [record]) (out'.val.take 48) ∧ rows.val.map (fun t => (t.1.val,t.2.val)) = [(0x1000,0x2018)] := by
  obtain ⟨spots,sources⟩ := sourced
  obtain ⟨r,out',run,_,far,good⟩ := FrameThreadPlaces.threads_exact FrameWrittenWitness.linked.toLinked FrameWrittenWitness.shared par FrameWrittenWitness.static
    (fun _ h => by cases h) rfl _ spots sources true preserve out (by rw [size]; decide) (by rw [size]; rfl)
  cases r with
  | Err e =>
    obtain ⟨s,mem,no⟩ := far e rfl
    exact absurd (by
      have all : ∀ s ∈ FrameImage.spots 0 (FrameRecords.pieces places [record]), FrameWriteRun.Reaches 0x2000 s.1 s.2 := by
        intro s m
        rcases List.mem_cons.mp m with rfl | m
        · trivial
        · obtain rfl := List.mem_singleton.mp m
          exact ⟨_,rfl⟩
      exact all s mem) no
  | Ok x =>
    obtain ⟨placed,table,_⟩ := good x.1 x.2 rfl
    exact ⟨x.1,x.2,out',run,placed,table rfl rfl⟩

/-- **The collector and the writer on one link that the reference takes**: what the collector returns are the fragments that the writer finds in its
layout, and the section has the function's record, for the address that the link gives it. -/
theorem collected_written (par : bald_par.Par) (preserve : Bool) (out : Slice Std.U8) (size : out.val.length = 52) :
    ∃ i ps a p eh, ∃ fs : List _root_.bald_eh_frame_collect.bald_layout_script_types.Frag, ∃ rows slots out', decodeWith [object_] [] {} .runtime = .ok (i,ps,a) ∧ p ∈ ps ∧ FrameReads.Gave [object_] p [record] ∧
      bald_eh_frame.collect_with_policy (σ := FrameWitness.Modeled) par () FrameWitness.files FrameWitness.names FrameWitness.placements FrameWitness.gnu = ok (.Ok eh) ∧
      eh.frags.val = fs.map FrameWholeLink.frag ∧ context.layout.eh.frags.val = fs.map FrameServed.frag ∧ eh.size.val = out.val.length ∧
      runs.write_records (σ := Modeled) par context true preserve out = ok (.Ok (rows,slots),out') ∧
      FrameImage.Placed 0x2000 0 (FrameRecords.pieces places [record]) (out'.val.take 48) ∧ rows.val.map (fun t => (t.1.val,t.2.val)) = [(0x1000,0x2018)] := by
  obtain ⟨i,ps,a,p,run,mem,_,id,gave⟩ := taken
  obtain ⟨eh,fs,ran,frags,_,shows_,room,_⟩ := FrameCollectedWitness.collected par id gave
  obtain rfl := only_ id shows_
  obtain ⟨rows,slots,out',wrote,placed,table⟩ := served par preserve out size
  exact ⟨i,ps,a,p,eh,_,rows,slots,out',run,mem,gave,ran,frags,rfl,room.trans size.symm,wrote,placed,table⟩

#print axioms collected_written
end FrameServedWitness
