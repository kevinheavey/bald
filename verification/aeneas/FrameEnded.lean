import FrameWholeLink

/-! A section that is only an end mark, as in `crtend.o`: four zeros without relocations. The collector takes nothing from it. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_collect
namespace FrameEnded
open FrameParsed (Shipped)
variable {I O C K : Type} {inst : walk.Input I K} {watch : walk.Observer O C} {ctx : C} {input : I} {data : Slice Std.U8}

theorem step_mark {r : _root_.bald_eh_frame_read.Records} (live : r.failed = false) (start : r.offset.val = 0) (mark : r.bytes.val = [0#u8,0#u8,0#u8,0#u8]) :
    ∃ r', walk.step (σ := Shipped) r = ok (.Ok none,r') := by
  obtain ⟨item,r',next,answers⟩ := EhFrame.step r live (by rw [start,mark]; decide)
  have is : EhFrame.frame r.big (r.bytes.val.drop r.offset.val) = .terminator := by
    rw [start,mark]; unfold EhFrame.frame; cases r.big <;> simp [EhFrame.number,Stub.unsigned]
  rw [is] at answers
  rw [answers.1] at next
  refine ⟨r',?_⟩
  simp only [walk.step,bald_eh_frame_collect.bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next,ForeignCalls.function7,next,bind_ok,
    uncurry_apply_pair,Option.map,FrameParsed.entry,core.result.Result.Insts.CoreOpsTry.branch]

/-- **The walk over an end mark finds no record** and shows the observer nothing. -/
theorem walk_mark (bytes : inst.data input = ok data) (mark : data.val = [0#u8,0#u8,0#u8,0#u8])
    (rows : FrameRelocs.Lists (FrameParsed.offsets inst.bald_eh_frame_runsrelocsOffsetsInst) input []) (o : O) (fmt : walk.Format)
    (p : bald_eh_frame_policy.Policy) (found : Found) :
    ∃ w found', walk.records (σ := Shipped) inst watch input ctx o fmt p found = ok (.Ok (some w),o,found') ∧ FrameParse.Same found found' ∧
      w.rows.val = 0 ∧ w.records.val = [] ∧ w.keys.val = [] := by
  obtain ⟨r,made,live,start,same⟩ : ∃ r, _root_.bald_eh_frame_read.records data (if fmt.big_endian then .Big else .Little) = ok r ∧
      r.failed = false ∧ r.offset.val = 0 ∧ r.bytes = data := ⟨_,EhFrame.start _ _,rfl,rfl,rfl⟩
  obtain ⟨r',step⟩ := step_mark live start (same ▸ mark)
  have order : bald_eh_frame_collect.bald_eh_frame_runs.relocs.ordered_after inst.bald_eh_frame_runsrelocsOffsetsInst input 0#usize 0#usize = ok true := by
    rw [FrameParsed.ordered_same,FrameRelocs.ordered_exact rows]
    exact congrArg ok (decide_eq_true (by simp [FrameRelocs.Ordered]))
  have gate : ∃ g, (if p.lld = true then ok false else do let i := Slice.len data; ok (decide (i > 8#usize))) = ok g := by
    cases p.lld <;> exact ⟨_,rfl⟩
  obtain ⟨g,gate⟩ := gate
  have endian : (if fmt.big_endian = true then ok bald_binary_read.endian.Endian.Big else ok bald_binary_read.endian.Endian.Little) =
      ok (if fmt.big_endian then .Big else .Little) := by cases fmt.big_endian <;> rfl
  have second : ∃ a b : Std.Usize, (Slice.len data / 32#usize : Result Std.Usize) = ok a ∧ (a+1#usize : Result Std.Usize) = ok b ∧
      core.num.Usize.wrapping_add a 1#usize = b := by
    obtain ⟨a,div,third⟩ := UScalar.div_spec (Slice.len data) (y := 32#usize) (by simp)
    obtain ⟨b,add,wrap,_⟩ := Straight.plusSize a 1#usize (by simp at third; scalar_tac)
    exact ⟨a,b,div,add,wrap⟩
  obtain ⟨a,b,div,sum⟩ := second
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro sum @pure_
  have table_ : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default Std.U32 RecordIndex
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok ⟨[]⟩ := rfl
  have live_ : bald_eh_frame_collect.bald_eh_frame_runs.live.Last.Insts.CoreDefaultDefault.default = ok none := by
    simp [bald_eh_frame_collect.bald_eh_frame_runs.live.Last.Insts.CoreDefaultDefault.default,core.option.Option.Insts.CoreDefaultDefault.default]
  have reader : bald_eh_frame_collect.bald_eh_frame_read.records (σ := Shipped) data (if fmt.big_endian then .Big else .Little) = ok r := by
    rw [← made]; cases fmt.big_endian <;> rfl
  have last : ∃ f, walk.records (σ := Shipped) inst watch input ctx o fmt p found = ok (.Ok (some ⟨.with_capacity Rec b,.new K,0#usize⟩),o,f) ∧ FrameParse.Same found f := by
    simp only [walk.records,bytes,bind_ok,gate,div,both,endian,reader,table_,live_]
    unfold walk.records_loop
    have empty_ : ∃ e, alloc.vec.Vec.is_empty (alloc.vec.Vec.with_capacity Rec b) = ok e := ⟨_,rfl⟩
    obtain ⟨e,empty_⟩ := empty_
    have once : ∃ f, walk.records_loop.body inst watch input ctx fmt.elf32 fmt.big_endian fmt.first_global p.lld p.pic p.header p.implied data o
        { found with cfi := found.cfi || g } 0#usize (.with_capacity Rec b) (.new K) ⟨[]⟩ ⟨none,none⟩ 0#usize none false r =
        ok (.done (.Ok (some ⟨.with_capacity Rec b,.new K,0#usize⟩),o,f)) ∧ FrameParse.Same found f := by
      simp only [walk.records_loop.body,step,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,order,ite_true,empty_,Bool.false_eq_true,ite_false]
      exact ⟨_,rfl,rfl,rfl,rfl⟩
    obtain ⟨f,once,same⟩ := once
    exact ⟨f,LoopRounds.last once,same⟩
  obtain ⟨f,run,same⟩ := last
  exact ⟨_,f,run,same,rfl,by simp [alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.new]⟩

open bald_eh_frame in
/-- **`parse_section` finds nothing in an end mark.** -/
theorem finds_mark {σ : Type} [bald_eh_frame.Foreign σ] [bald_eh_frame.Calls σ] (linked : FrameSection.Linked σ) {files : Slice bald_eh_frame.bald_input_types.ObjectFile} {resolution : bald_eh_frame.bald_resolve_types.Resolution}
    {placements : Slice (Slice bald_eh_frame.bald_layout_placement.Placement)} {at_ : bald_eh_frame.bald_input_types.InputSectionId} {obj : bald_eh_frame.bald_input_types.ObjectFile}
    {placed : Slice bald_eh_frame.bald_layout_placement.Placement} {data : Slice Std.U8} {relas : bald_eh_frame.bald_reloc_records.Relocations}
    (reads : FrameSection.Reads (σ := σ) files placements at_ obj placed data relas) {home : Nat → Nat}
    (sound : FrameSource.Sound ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩ [] home)
    (mark : data.val = [0#u8,0#u8,0#u8,0#u8]) (track : Bool) (p : bald_eh_frame.bald_eh_frame_policy.Policy)
    {Held : Nat → bald_eh_frame.bald_eh_frame_plan.Tracker → Prop} (tracks : track = true → FrameSection.Tracks Held files resolution placements at_ data p relas []) (key : bald_eh_frame.CieKey) :
    FrameWholeLink.Finds (σ := σ) Held track files resolution placements p at_ ⟨FrameWholeLink.ident at_,⟨0#u32,27#u8,false⟩,24#usize,key,[]⟩ := by
  have table := sound.table
  obtain ⟨w,after,proof,n,run,clear,⟨zero,recs,keys⟩,same⟩ := FrameSection.parsed linked reads table track p ⟨false,false,false,false,false⟩ tracks
    (P := fun w n => n = 0 ∧ w.records.val = [] ∧ w.keys.val = [])
    fun watch c Good _ o good => by
      obtain ⟨w,after,run,clear,count,recs,keys⟩ := walk_mark (watch := FrameSection.observer watch) (ctx := c)
        (inst := FrameSource.input (bald_eh_frame.Source.Insts.Bald_eh_frame_collectWalkInputCieKey (σ := σ))) (input := ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩)
        (data := data) rfl mark (FrameSource.offsets (s := ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩) (rs := []) table) o ⟨obj.elf32,obj.big_endian,obj.first_global⟩ (FrameSection.policy p) (FrameSection.given ⟨false,false,false,false,false⟩)
      exact ⟨w,o,after,0,run,clear,count,good,rfl,recs,keys⟩
  subst zero
  refine ⟨obj,w.records,w.keys,after,proof,reads.file,?_,clear,⟨rfl,rfl,?_⟩,fun t is => ?_⟩
  · have miss (some_ : obj.local_frames.isSome = true) :
        bald_input_types.ObjectFile.frame_run (σ := σ) obj (UScalar.cast .Usize at_.section) data relas = ok none := by
      obtain ⟨opt,hit,raw⟩ := sound.cached some_ (UScalar.cast .Usize at_.section)
      cases opt with
      | none => exact hit
      | some r => exact ((raw r rfl).2.1 rfl).elim
    unfold bald_eh_frame.parse_section
    simp only [bald_eh_frame.bald_input_types.InputSectionId.impl.section,bald_eh_frame.bald_input_types.SectionId.index,bind_ok]
    simp only [reads.table,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,linked.nothing,core.option.Option.is_some,
      bald_eh_frame.parse_section.closure.Insts.CoreOpsFunctionFnPairShared4RelocationsMut16FoundResultOptionTupleVecRecVecCieKeyOptionBoxTrackerError.call,run,uncurry_apply_pair]
    split
    · split
      · split
        · rfl
        · split
          · rename_i some_
            simp only [reads.bytes,bind_ok,miss some_]
          · rfl
      · rfl
    · rfl
  · exact ⟨recs,keys⟩
  · cases track with
    | false => cases same.symm.trans is
    | true => obtain ⟨_,here,held⟩ := same; cases here.symm.trans is; exact held

#print axioms walk_mark
#print axioms finds_mark
end FrameEnded
