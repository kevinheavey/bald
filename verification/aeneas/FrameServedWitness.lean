import FrameWrittenWitness

/-! The hypotheses of `FrameServed.found` and `FrameThreads.records_exact` can hold together for a real object file: `write_records` writes
the unwind section of a link of it. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
open LinkObjects LinkReference LinkReference.Frames Relr.Elf Relr.Elf.Objects
open FrameWrittenWitness (Modeled row rows data object files at_ cie fde layout context input)
namespace FrameServedWitness

/-- A 64-bit x86-64 object: 16 bytes of code in section 1, `.eh_frame` with a header and a frame description for them in section 2,
and its relocation. `readelf` shows both records. -/
def object_ : ByteArray := ⟨#[127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,1,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,240,0,0,0,0,0,0,
  0,0,0,0,0,64,0,0,0,0,0,64,0,7,0,6,0,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,195,20,0,0,0,0,
  0,0,0,1,122,82,0,1,120,16,1,27,12,7,8,144,1,0,0,20,0,0,0,28,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,32,0,
  0,0,0,0,0,0,2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  3,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,46,116,101,120,116,0,46,114,101,108,97,46,101,104,95,102,114,97,
  109,101,0,46,115,121,109,116,97,98,0,46,115,116,114,116,97,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,
  0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,12,0,0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,4,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,
  0,0,0,0,0,0,24,0,0,0,0,0,0,0,4,0,0,0,2,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,22,0,0,0,2,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,152,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,5,0,0,0,2,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,
  0,0,0,0,30,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,200,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,201,0,0,0,0,0,
  0,0,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩

/-- The same bytes for the translated code. -/
def file : List Std.U8 := object_.data.toList.map fun b => ⟨b.toBitVec⟩

theorem same : LinkBytes.bytes file = object_ := by
  have raw_ : (LinkBytes.raw ∘ fun b : UInt8 => (⟨b.toBitVec⟩ : Std.U8)) = id := by funext b; rfl
  unfold LinkBytes.bytes file
  rw [List.map_map,raw_,List.map_id]
  refine ByteArray.ext ?_
  rw [List.data_toByteArray]

def info : FileInfo := match readInfoAs 8 1 object_ with
  | .ok f => f
  | .error _ => ⟨#[],0,#[]⟩

def text : Section := ⟨2,1,2,80,48,0,0,0⟩

/-- The reference's record of the function. -/
def record : Frames.Record := ⟨1,0,16,[0,0,0,0,0,0,0,0]⟩

/-- The link keeps the function, and puts it at 0x1000. -/
def kept (code : Nat) : Bool := code == 1
def places : LinkPlan.Layout := [⟨1,0x1000,0⟩]

set_option maxRecDepth 100000 in
theorem reads : readInfoAs 8 1 object_ = .ok info := by
  have yes : (match readInfoAs 8 1 object_ with | .ok _ => true | .error _ => false) = true := by decide +kernel
  unfold info
  cases h : readInfoAs 8 1 object_ with
  | error e => rw [h] at yes; cases yes
  | ok f => rfl

/-- The reference takes the file, and its unwind section. -/
theorem taken : ∃ i ps a p, decodeWith [object_] [] {} .runtime = .ok (i,ps,a) ∧ p ∈ ps ∧ p.block.unwind = true ∧ p.block.id = 2 := by
  have yes : (match decodeWith [object_] [] {} .runtime with | .ok (_,ps,_) => ps.any (fun p => p.block.unwind && p.block.id == 2) | .error _ => false) = true := by decide +kernel
  cases h : decodeWith [object_] [] {} .runtime with
  | error e => rw [h] at yes; cases yes
  | ok x =>
    obtain ⟨i,ps,a⟩ := x
    rw [h] at yes
    obtain ⟨p,mem,is⟩ := List.any_eq_true.mp yes
    simp only [Bool.and_eq_true,beq_iff_eq] at is
    exact ⟨i,ps,a,p,rfl,mem,is⟩

theorem section_ : info.sections[2]? = some text := by
  have is : (info.sections[2]?.map fun s => [s.index,s.kind,s.flags,s.start,s.size,s.link,s.info,s.stride]) = some [2,1,2,80,48,0,0,0] := by decide +kernel
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,here,fields⟩ := Option.map_eq_some_iff.mp is
  cases fields
  exact here
theorem offsets : rowOffsets info text = [128] := by decide +kernel
theorem valid : Cfi.valid object_ info text [128] = true := by decide +kernel
theorem symbols : (info.symbols.map fun s => (s.info,s.value,s.sect)) = #[(0,0,0),(3,0,1)] := by decide +kernel
theorem words : (number object_ 128 8,number object_ 136 4,number object_ 140 4,number object_ 144 8,number object_ 116 4) = (32,2,1,0,16) := by decide +kernel
theorem ends : Cfi.stop object_ text 24 = 48 := by decide +kernel
theorem code : Relr.Store.read (bytes object_) 120 8 = [0,0,0,0,0,0,0,0] := by decide +kernel

theorem holds : EhFrame.Holds file text input.bytes := ⟨by decide +kernel,by decide +kernel⟩

theorem symbol {n : Nat} {y : Objects.Symbol} (at_ : info.symbols[n]? = some y) (is : y.info = 3) : n = 1 ∧ y.value = 0 ∧ y.sect = 1 := by
  have row : (info.symbols.map fun s => (s.info,s.value,s.sect))[n]? = some (y.info,y.value,y.sect) := by rw [Array.getElem?_map,at_]; rfl
  rw [symbols,is] at row
  match n with
  | 0 => simp at row
  | 1 => simp only [List.getElem?_toArray,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at row; exact ⟨rfl,row.2.1.symm,row.2.2.symm⟩
  | n+2 => simp at row

theorem whole : FrameServed.Whole (σ := Modeled) layout object 0#u32 1#u32 :=
  by
  have sym : Slice.index_usize object.symbols (UScalar.cast .Usize 1#u32) = ok ⟨0#u32,3#u8,0#u8,1#u16,0#u64,0#u64⟩ := by simp [object,Slice.index_usize]
  refine ⟨by decide,⟨_,sym⟩,⟨1#u32,.from [⟨0#u32,0#u64⟩,⟨0#u32,0#u64⟩,⟨0#u32,0#u64⟩] (by scalar_tac),⟨0#u32,0#u64⟩,0#u32,?_,by simp [FrameWrittenWitness.layout,Slice.index_usize],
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

def section_id : LinkObjects.Part → _root_.bald_eh_frame_collect.bald_input_types.InputSectionId := fun _ => ⟨0#u32,2#u32⟩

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

/-- **All hypotheses of `found` and `threads_exact` hold for this link**, so `write_records` writes its section, with the function's row in the table. -/
theorem served (par : bald_par.Par) (preserve : Bool) (out : Slice Std.U8) (size : out.val.length = 52) :
    ∃ rows slots out', runs.write_records (σ := Modeled) par context true preserve out = ok (.Ok (rows,slots),out') ∧
      FrameImage.Placed 0x2000 0 (FrameRecords.pieces places [record]) (out'.val.take 48) ∧ rows.val.map (fun t => (t.1.val,t.2.val)) = [(0x1000,0x2018)] := by
  obtain ⟨_,_,_,p,_,_,_,id⟩ := taken
  obtain ⟨spots,sources⟩ := FrameServed.found (σ := Modeled) (ps := [p]) (id := section_id) (rs := [record]) (fun q m => by
    obtain rfl := List.mem_singleton.mp m
    exact ⟨input,rfl,serves id⟩) (shown id) rfl (by decide) (by decide) (fun r m => by obtain rfl := List.mem_singleton.mp m; decide)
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

#print axioms taken
#print axioms served
end FrameServedWitness
