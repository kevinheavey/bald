import FrameJoined
import FrameRecordsExample
import FrameSorts
import UnwindPltExample

/-! Theorems about unwind data for two small links: the function of [FrameWholeWitness](FrameWholeWitness.lean), and the one of [UnwindPltExample](UnwindPltExample.lean) with a PLT.
Each shows that the hypotheses of other theorems hold together. -/
open Aeneas Aeneas.Std Result
open SystemLink SystemLink.Meaning
open SystemLink.Stages (Listing spans Disjoint)
open FrameSections (bytes place)
open FrameShippedWitness (osec hdr layout settled)
open FrameRightsWitness (link context source id function out frames parts sect from_ made linked)
open FrameWholeWitness (old before zs gathered inputs writes_)
namespace FrameExamples

abbrev origin (f : File) := FrameComes.origin (link f) fun _ => 1

/-- `comes` for the header and the description of the input. -/
theorem comes_example : ∃ f, File.open FrameRightsWitness.bytes (some (0,0)) = .ok f ∧
    (∃ x, (x,0) ∈ out ∧ FrameGather.isFde x.record = false ∧ FrameRights.Comes (link f) context (FrameSaid.Says (link f) (FrameSaid.Named fun _ => source)) x (origin f x)) ∧
    ∃ x, (x,0) ∈ out ∧ FrameGather.isFde x.record = true ∧ FrameRights.Comes (link f) context (FrameSaid.Says (link f) (FrameSaid.Named fun _ => source)) x (origin f x) := by
  obtain ⟨f,opened,_⟩ := FrameRightsWitness.opens
  have a : (_,0) ∈ out := List.mem_cons_self
  have b : (_,0) ∈ out := List.mem_cons_of_mem _ List.mem_cons_self
  exact ⟨f,opened,⟨_,a,rfl,FrameComes.comes (sect f) (from_ _ a)⟩,_,b,rfl,FrameComes.comes (sect f) (from_ _ b)⟩

/-- The symbol of the function's section, as the collector and the claim name it. -/
theorem named : FrameSaid.Named (fun _ => source) 1 1 (.Local 0#u32 1#u32) := by
  refine ⟨1#u32,rfl,?_⟩
  have own : ¬(UScalar.cast .Usize 1#u32 : Std.Usize) ≥ FrameWitness.object.first_global := by simp [FrameWitness.object]
  have some_ : ¬(UScalar.cast .Usize 1#u32 : Std.Usize) ≥ Slice.len FrameWitness.object.symbols := by simp [FrameWitness.object]
  change bald_eh_frame.resolve_target 0#u32 FrameWitness.object FrameWitness.names 1#u32 = _
  unfold bald_eh_frame.resolve_target
  simp only [lift,bind_ok,own,some_,ite_false,bald_eh_frame.bald_input_types.SymbolId.from_u32,bald_eh_frame.bald_got_key.GotTarget.local]

theorem one_example : ∃ f, File.open FrameRightsWitness.bytes (some (0,0)) = .ok f ∧ (link f).link.key (link f).program.atoms[1]!.file 1 = (link f).link.key (link f).program.atoms[1]!.file 1 := by
  obtain ⟨f,opened,_⟩ := FrameRightsWitness.opens
  exact ⟨f,opened,FrameRightsWitness.one f 1 1 1 1 _ named named⟩

section
-- `FramePltWitness` has a model, too.
attribute [local instance 10000] FrameShippedWitness.instForeignModeled FrameShippedWitness.instCallsModeled
/-- **The claim about the file, from what is known of each fragment** (`taken_lists`), and the parts of that: what a header and a description are for the claim
(`Header.record`, `Entry.record`), and that the row of the function is among those of the section (`Found.has`). -/
theorem taken_example (par : bald_par.Par) (preserve : Bool) (files : Slice bald_output_apply_eh.bald_input_types.ObjectFile) :
    ∃ (f : File) (after : FrameSections.Image) (l : Listing), File.open FrameRightsWitness.bytes (some (0,0)) = .ok f ∧
      bald_output_apply_eh.write_eh_frame (σ := FrameShippedWitness.Modeled) par () preserve old files layout = ok (.Ok (),after) ∧ l.length = 1 ∧ l.Lists (link f) [function] := by
  obtain ⟨f,opened,facts_,quiet,own⟩ := FrameRightsWitness.opens
  obtain ⟨after,ran,done_⟩ := writes_ par preserve files
  have file := UnwindKeep127.Example.imageFile own done_
  have long_ : (bytes old).length = 340 := by rw [FrameWholeWitness.old_bytes]; exact FrameWholeWitness.sizes.2
  have settled := settled par files old (by omega)
  have given : FrameBody.Given par () old files layout osec hdr context := by
    refine ⟨settled.room.space,settled.alone,settled.same,settled.sorts,settled.linked,settled.shared,⟨rfl,rfl⟩,settled.whole,.inl (by decide),?_⟩
    rw [FrameWholeWitness.old_bytes]
    exact (by decide +kernel : ∀ i < 52, before[0x100+i]? = some 0#u8)
  have placed := FrameRightsWitness.placed_ facts_ quiet
  have a : (_,0) ∈ out := List.mem_cons_self
  have b : (_,0) ∈ out := List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨info,right,tells⟩ := FrameRights.rights made linked placed (FrameSaid.twins (FrameRightsWitness.one f)) (origin := origin f) (fun e m => FrameComes.comes (sect f) (from_ e m)) (by simp [out])
  have carried : context.layout.eh.frags.val = [FrameWrittenWitness.cie,FrameWrittenWitness.fde] := by simp [context,FrameWrittenWitness.context,FrameWrittenWitness.layout,FrameWrittenWitness.frames]
  have are : frames.frags.val.map FrameServed.frag = [FrameWrittenWitness.cie,FrameWrittenWitness.fde] := placed.carried.symm.trans carried
  rw [are] at right
  have t0 : (info FrameWrittenWitness.cie).entry = none ∧ _ := tells 0 _ _ ⟨id,0#u32,24#u32,0#u64,.Cie 0#u32⟩ rfl (by simp [frames])
  have t1 : ∃ y, FrameRights.Tells _ (info FrameWrittenWitness.fde) _ y := tells 1 _ _ ⟨id,24#u32,24#u32,24#u64,.Fde 0#u32 0x1b#u8⟩ rfl (by simp [frames])
  obtain ⟨y,t1⟩ := t1
  have there := FrameRightsWitness.kept f
  have start : y.start.val = 0x1000 := by
    obtain ⟨symbol,is,stands⟩ := t1.code
    have one := there.code symbol stands
    unfold Listing.codeOf at one
    rw [FrameWholeWitness.base_ f] at one
    have whole : ∀ a : Int, 0x1000 = (a % 2^64).toNat → a % 2^64 = 0x1000 := fun a h => by omega
    have := is.trans (whole _ (Option.some.inj one))
    omega
  have size : y.size = 16 := by
    have one := there.size
    have two := t1.size
    rw [there.input,there.record] at two
    exact (Except.ok.inj (one.symm.trans two)).symm
  have m0 : FrameWrittenWitness.cie ∈ [FrameWrittenWitness.cie,FrameWrittenWitness.fde] := List.mem_cons_self
  have m1 : FrameWrittenWitness.fde ∈ [FrameWrittenWitness.cie,FrameWrittenWitness.fde] := List.mem_cons_of_mem _ List.mem_cons_self
  have h0 := right _ m0
  have h1 := right _ m1
  unfold FrameTaken.Known.Right at h0 h1
  rw [t0.1] at h0
  rw [t1.entry] at h1
  obtain ⟨g,mg,noneG,w,entry⟩ := h1
  have spot := entry.toTaken.spot
  rw [size] at entry
  let S : FrameBody.Frag → List Std.U8 → Prop := fun f => (info f).shape f
  let new : FrameBody.Frag → FrameBody.Rows := fun f => (info f).rows
  have s0 : S FrameWrittenWitness.cie = FrameTaken.isHeader FrameWrittenWitness.cie (info FrameWrittenWitness.cie).data := by simp only [S,FrameTaken.Known.shape,t0.1]
  have n0 : new FrameWrittenWitness.cie = [] := by simp only [new,FrameTaken.Known.rows,t0.1]
  have sg : S g = FrameTaken.isHeader g (info g).data := by simp only [S,FrameTaken.Known.shape,noneG]
  have s1 : S FrameWrittenWitness.fde = FrameTaken.isEntry FrameWrittenWitness.fde (info FrameWrittenWitness.fde).data y.back := by simp only [S,FrameTaken.Known.shape,t1.entry]
  have n1 : new FrameWrittenWitness.fde = [(y.start,(info FrameWrittenWitness.fde).data.place)] := by simp [new,FrameTaken.Known.rows,t1.entry,FrameWriter.row,size]
  have n1' : new FrameWrittenWitness.fde = FrameWriter.row (FrameWriteRun.collects context) 16 y.start (info FrameWrittenWitness.fde).data.place := by rw [n1]; rfl
  -- What both records are for the claim.
  have r0 := FrameTaken.Header.record (p := 256) (S := S) (new := new) h0 m0 s0 n0
  have r1 := FrameTaken.Entry.record (p := 256) (S := S) (new := new) entry m1 mg s1 sg rfl n1'
  let xs : List SystemLink.Frames.Piece := [⟨(info FrameWrittenWitness.cie).record.size,none⟩,⟨(info FrameWrittenWitness.fde).record.size,some ⟨y.start.val,16,0x2000+24⟩⟩]
  have records : List.Forall₂ (FrameFilled.Record (link f) 0x2000 256 S new [FrameWrittenWitness.cie,FrameWrittenWitness.fde]) [FrameWrittenWitness.cie,FrameWrittenWitness.fde] xs := .cons r0 (.cons r1 .nil)
  have found := FrameRights.found (info := info) (frags := context.layout.eh.frags.val) (base := 0x2000) there (FrameComes.comes (sect f) (from_ _ b)) rfl (by rw [carried]; exact m1) t1 (a := 0x2018) rfl
  have row := found.has
  have single : spans xs = [⟨y.start.val,16,0x2000+24⟩] := rfl
  refine ⟨f,after,[0x2018],opened,ran,rfl,?_⟩
  exact FrameTaken.taken_lists (FrameBody.left given (by decide) ran (FrameBody.has file _ _ _ _)) FrameWrittenWitness.linked FrameWrittenWitness.static rfl (info := info) (by rw [carried]; exact right) (S := S) (new := new) (fun _ _ => ⟨rfl,rfl⟩) (own := [])
    (FrameBody.own_none rfl osec _ S new) .nil (by rw [carried]; simp [n0,n1]; rfl) (by decide)
    ⟨by decide,by rw [carried]; simp only [List.append_nil,List.flatMap_cons,List.flatMap_nil,n0,n1,List.nil_append,List.mem_singleton,forall_eq]; rw [start,spot]; decide⟩
    (FrameRightsWitness.mapped own facts_ quiet) (by rw [carried]; exact ⟨rfl,rfl,trivial⟩) (by rw [carried]; rfl) (xs := xs)
    (by rw [carried]; simp only [xs,List.map_cons,List.map_nil,FrameTaken.Known.piece,t0.1,t1.entry,size,List.append_nil,Option.map_none,Option.map_some]; rfl)
    (by rw [single]; exact ⟨by simp,List.pairwise_singleton _ _⟩) rfl
    (by simp only [List.zip_cons_cons,List.zip_nil_right,List.mem_singleton,forall_eq]; exact ⟨_,_,found⟩)
    (fun _ x mem named => by
      have addr := UnwindKeep127.Example.present f x mem named
      obtain ⟨segment,near⟩ := FrameRightsWitness.starts facts_
      rw [addr]
      refine ⟨[],xs,84,rfl,rfl,segment,?_,?_,?_,?_⟩
      · change f.view.offset f.bytes _ _ = _
        rw [own]; exact near
      · have a : 24 = (info FrameWrittenWitness.cie).record.size := h0.toTaken.len
        have b : 24 = (info FrameWrittenWitness.fde).record.size := entry.toTaken.len
        simp only [xs,SystemLink.Frames.total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,← a,← b]
        decide
      · change _ ≤ f.bytes.size
        rw [own]; decide +kernel
      · simp only [List.zip_cons_cons,List.zip_nil_right,List.mem_singleton,forall_eq]
        intro _; decide)
end

open _root_.bald_plt_unwind in
/-- The hints of a plan with a short distance and a small section. -/
theorem hints_run (p : bald_plt_unwind_types.Plan) (frames code : Std.U64) (x64 : p.x64 = true) (narrow : p.wide = false) (plain : p.bias = none) (start : p.fde = 0#u8)
    (small : p.span.val < 2^31) (reach : ∀ to_ from_ : Std.U64, to_ = core.num.U64.wrapping_add code p.code_offset →
      from_ = core.num.U64.wrapping_add (core.num.U64.wrapping_add frames p.offset) 8#u64 → -2^31 ≤ (UScalar.hcast .I64 (core.num.U64.wrapping_sub to_ from_)).val ∧
        (UScalar.hcast .I64 (core.num.U64.wrapping_sub to_ from_)).val < 2^31) : ∃ h, bald_plt_unwind_types.Plan.hints p frames code = ok h ∧ h.wide = false := by
  obtain ⟨a,add,wadd,av⟩ := Straight.plusSize (core.convert.num.FromUsizeU8.from 0#u8) 8#usize (by simp; scalar_tac)
  have both := And.intro add wadd
  have eight : UScalar.cast .U64 a = 8#u64 := UScalar.eq_of_val_eq (by
    rw [UScalar.cast_val_eq,av]; simp)
  have near := reach _ _ rfl rfl
  have most : (IScalar.hcast .U64 core.num.I32.MAX : Std.U64).val = 2^31-1 := by decide
  unfold bald_plt_unwind_types.Plan.hints bald_plt_unwind_types.Plan.pc_offset core.convert.num.TryFromI32I64.try_from
  simp only [lift,bind_ok,start,both,eight,narrow,x64,plain,Bool.false_eq_true,ite_false,ite_true]
  rw [dite_eq_left near]
  simp only [core.result.Result.is_err,bind_ok,Bool.false_eq_true,ite_false,core.option.Option.is_some,Option.isSome_none]
  exact ⟨_,rfl,decide_eq_false (by scalar_tac)⟩

section
attribute [local instance 10000] UnwindPltExample.foreign_ UnwindPltExample.calls_
open UnwindPltExample (Both both index_ plt)
/-- `sited` for the record of `.plt`: the hints of the last round ask for no other layout, so the plan has a place from which it reaches its section. -/
theorem sited_example : ∃ (p q : FramePlans.Plan) (h : _root_.bald_plt_unwind.bald_plt_unwind_types.Hints), Both p q ∧
    _root_.bald_plt_unwind.bald_plt_unwind_types.Plan.hints (FramePlt.shipped p) 0x2000#u64 plt.addr = ok h ∧ h.wide = false ∧
    FramePlt.Site (UnwindPltExample.layout (some q)).eh UnwindPltExample.osec (UnwindPltExample.layout (some q)).outsecs p (core.num.U64.wrapping_add plt.addr p.code_offset) := by
  obtain ⟨p,q,made⟩ := both
  obtain ⟨len,back,ready⟩ := made.first.ready
  obtain ⟨h,run,narrow⟩ : ∃ h, _root_.bald_plt_unwind.bald_plt_unwind_types.Plan.hints (FramePlt.shipped p) 0x2000#u64 plt.addr = ok h ∧ h.wide = false := by
    refine hints_run (FramePlt.shipped p) _ _ (by cases p; exact ready.x64) (by cases p; exact ready.narrow) (by have := ready.plain; cases p; subst this; rfl)
      (by have := made.first.sizes.1; cases p; exact UScalar.eq_of_val_eq this) (by have := made.first.span_; cases p; subst this; change 48 < 2^31; decide) fun to_ from_ a b => ?_
    have c : to_ = 0x1010#u64 := by have := made.first.zero; cases p; subst this; exact a
    have d : from_ = 0x2038#u64 := by have := made.first.offset_; cases p; subst this; exact b
    subst c d
    decide
  exact ⟨p,q,h,made,run,narrow,FramePlt.sited ready (by rw [made.first.part]; exact index_ (by simp [UnwindPltExample.layout])) (frames := 0x2000#u64) rfl run narrow
    (by rw [made.first.span_]; decide) (by rw [made.first.zero]; decide) (by rw [made.first.offset_,made.first.sizes.1]; change 0x2000+0+48+0+8 < 2^63; decide)
    (by rw [made.first.offset_]; have top := Std.Usize.max_def; change 336+0+48 ≤ _; scalar_tac)⟩
end

/-- The Lean linker reads the record of a program's `_start` from one of its parts (`sources`). -/
theorem sources_example : ∃ (x : LinkReference.Frames.Audit.Input) (link : List ByteArray) (parts : List LinkObjects.Part) (rss : List (List LinkReference.Frames.Record)),
    LinkReference.Frames.Audit.prepare FrameRecordsExample.request = .ok x ∧ x.records = [FrameRecordsExample.record] ∧ parts.mapM (LinkReference.Frames.read link) = .ok rss ∧ x.raw = rss.flatten := by
  obtain ⟨x,ran,is⟩ := FrameRecordsExample.ready
  obtain ⟨link,parts,rss,read,all⟩ := FrameJoined.sources ran
  exact ⟨x,link,parts,rss,ran,is,read,all⟩

/-- `bald-bucket-sort` on a machine with four threads. -/
inductive Threads
local instance : _root_.bald_bucket_sort.Foreign Threads := ⟨ok 4#usize⟩
/-- `bald-output-apply-eh` calls the shipped sort. What this theorem is not about fails. -/
inductive Sorting
section
local instance (priority := high) sorting : bald_output_apply_eh.Foreign Sorting := by constructor <;> exact Unit
local instance (priority := high) sorts : bald_output_apply_eh.Calls Sorting := by
  constructor
  all_goals first
    | exact fun ord copy fn par rows f => _root_.bald_bucket_sort.sort_by_position (σ := Threads) ord copy fn par rows f
    | intros; exact fail .panic

/-- That sort does what the theorems about the search table ask of it. -/
theorem sorts_example (wide : System.Platform.numBits = 64) (par : bald_par.Par) : FrameStored.Sorts (σ := Sorting) par :=
  FrameSorts.sorts (β := Threads) ⟨fun _ => rfl,wide,4#usize,rfl,by decide,by simp; scalar_tac⟩
end

/-- The 52 bytes of the section. -/
def body : List Std.U8 := (List.range 52).map fun i => ⟨BitVec.ofNat 8 (Relr.Elf.bytes FrameRightsWitness.bytes (256+i))⟩
/-- What the claim reads there: a header, and the description of 16 bytes of code at 0x1000. -/
def pieces : List SystemLink.Frames.Piece := [⟨24,none⟩,⟨24,some ⟨0x1000,16,0x2018⟩⟩]

/-- The finished file has these records and an end mark, if each fragment is one of them (`filled`). -/
theorem filled_example : ∃ f, File.open FrameRightsWitness.bytes (some (0,0)) = .ok f ∧ SystemLink.Frames.Laid f.bytes 256 0x2000 256 pieces ∧ SystemLink.Stages.Backs f.bytes 256 256 pieces := by
  obtain ⟨f,opened,facts_,quiet,own⟩ := FrameRightsWitness.opens
  have mapped := FrameRightsWitness.mapped own facts_ quiet
  obtain ⟨b,c⟩ := (FrameRightsWitness.constants facts_ quiet).2
  have here_ : (link f).bytes = FrameRightsWitness.bytes := own
  let S : FrameBody.Frag → List Std.U8 → Prop := fun g o => o = (body.drop g.out_off.val).take g.len.val
  let new : FrameBody.Frag → FrameBody.Rows := fun g => if g.out_off = 0#u64 then [] else [(0x1000#u64,0x2018#u64)]
  have r0 : FrameFilled.Record (link f) 0x2000 256 S new [FrameWrittenWitness.cie,FrameWrittenWitness.fde] FrameWrittenWitness.cie ⟨24,none⟩ :=
    ⟨rfl,fun _ => by rw [here_]; exact ⟨⟨by decide,by decide +kernel,(by decide +kernel : Relr.Elf.number FrameRightsWitness.bytes 260 4 = 0)⟩,fun no => by cases no⟩,rfl,b⟩
  have r1 : FrameFilled.Record (link f) 0x2000 256 S new [FrameWrittenWitness.cie,FrameWrittenWitness.fde] FrameWrittenWitness.fde ⟨24,some ⟨0x1000,16,0x2018⟩⟩ :=
    ⟨rfl,fun _ => by
      rw [here_]
      exact ⟨⟨by decide,by decide +kernel,(by decide +kernel : Relr.Elf.number FrameRightsWitness.bytes 284 4 ≠ 0),rfl,0x1b,by decide +kernel,by decide +kernel,by decide +kernel⟩,fun _ => by decide +kernel⟩,rfl,c⟩
  obtain ⟨laid,backs,_⟩ := FrameFilled.filled (body := body) (S := S) (new := new) (xs := pieces)
    ⟨fun k m le => mapped.near k m le,fun k m le => mapped.still k m le,fun k lt => by rw [here_]; exact (by decide +kernel : ∀ k (h : k < body.length), Relr.Elf.bytes FrameRightsWitness.bytes (256+k) = body[k].val) k lt,mapped.fixed⟩
    (.cons r0 (.cons r1 .nil)) ⟨rfl,rfl,trivial⟩ rfl (fun _ _ => rfl) (by decide +kernel)
  exact ⟨f,opened,laid,backs⟩

#print axioms filled_example
#print axioms comes_example
#print axioms one_example
#print axioms taken_example
#print axioms sited_example
#print axioms sources_example
#print axioms sorts_example
end FrameExamples
