import FrameHeadless
import UnwindBaldExample

/-! `UnwindBald.claim` for a link without a search table: the function of [FrameRightsWitness](FrameRightsWitness.lean) without `--eh-frame-hdr`, such as `ld -static a.o`. The file still has the bytes of the
table, but the claim doesn't look at them, and Bald writes only the records. -/
open Aeneas Aeneas.Std Result
open SystemLink.Meaning (File Selection)
open SystemLink.Stages (Blank Spots described)
open FrameSections (bytes)
open FrameRightsWitness (source function id program places)
open FrameServedWitness (sourced)
open bald_output_apply_eh (write_eh_frame)
namespace UnwindPlainExample
attribute [local instance 20000] FrameShippedWitness.instForeignModeled FrameShippedWitness.instCallsModeled
abbrev plain := FrameShippedWitness.Modeled
open FrameWrittenWitness (context)

/-! ### What the claim knows of the inputs doesn't depend on that option -/
section
variable {τ : Type} [bald_output_eh_record.Foreign τ] [bald_output_eh_record.Calls τ] {σ : Type} [bald_eh_frame.Foreign σ] [bald_eh_frame.Calls σ]
variable {p : Selection} {b : Bool} {w : SystemLink.Meaning.Places} {f : File} {c : bald_output_eh_record.FragContext (σ := τ)}

abbrev asking (p : Selection) (b : Bool) : Selection := { p with options := { p.options with frameHeader := b } }

theorem kind_same (k) : (⟨asking p b,w,f⟩ : SystemLink.Meaning.Case).plan.kind k = (⟨p,w,f⟩ : SystemLink.Meaning.Case).plan.kind k := rfl
theorem function_same (k) : (⟨asking p b,w,f⟩ : SystemLink.Meaning.Case).plan.function k = (⟨p,w,f⟩ : SystemLink.Meaning.Case).plan.function k := rfl
theorem dynamic_same (k) : (⟨asking p b,w,f⟩ : SystemLink.Meaning.Case).dynamic k = (⟨p,w,f⟩ : SystemLink.Meaning.Case).dynamic k := rfl
theorem indirect_same (k) : (⟨asking p b,w,f⟩ : SystemLink.Meaning.Case).indirect k = (⟨p,w,f⟩ : SystemLink.Meaning.Case).indirect k := rfl
theorem equal_same (s d o a) : (⟨asking p b,w,f⟩ : SystemLink.Meaning.Case).equal s d o a = (⟨p,w,f⟩ : SystemLink.Meaning.Case).equal s d o a := rfl
theorem publishes_same (k a) : (⟨asking p b,w,f⟩ : SystemLink.Meaning.Case).publishes k a = (⟨p,w,f⟩ : SystemLink.Meaning.Case).publishes k a := rfl
theorem calls_same (a k s) : (⟨asking p b,w,f⟩ : SystemLink.Meaning.Case).calls a k s = (⟨p,w,f⟩ : SystemLink.Meaning.Case).calls a k s := rfl
theorem copied_same (l i a) : (⟨asking p b,w,f⟩ : SystemLink.Meaning.Case).copied l i a = (⟨p,w,f⟩ : SystemLink.Meaning.Case).copied l i a := rfl
theorem stands_same (k a d s) : (⟨asking p b,w,f⟩ : SystemLink.Meaning.Case).stands k a d s = (⟨p,w,f⟩ : SystemLink.Meaning.Case).stands k a d s := by
  unfold SystemLink.Meaning.Case.stands
  simp only [kind_same,function_same,dynamic_same,indirect_same,equal_same,publishes_same,calls_same,copied_same]
  rfl

theorem reaches_same {i s r} (h : FrameOwn.Reaches ⟨p,w,f⟩ c i s r) : FrameOwn.Reaches ⟨asking p b,w,f⟩ c i s r := fun x m =>
  ⟨(h x m).1,fun n y hx hy => by
    obtain ⟨kind,value,addend,symbol,leads,relative,known⟩ := (h x m).2 n y hx hy
    exact ⟨kind,value,addend,symbol,⟨leads.means,leads.value,leads.small,leads.fits,by have := leads.stands; cases kind <;> exact (stands_same _ _ _ _).trans this⟩,relative,known⟩⟩

theorem section_same {src : Nat → bald_eh_frame.Source (σ := σ)} {i id ps} (h : FrameComes.Section ⟨p,w,f⟩ c src i id ps) : FrameComes.Section ⟨asking p b,w,f⟩ c src i id ps := by
  obtain ⟨⟨s,all,pic,keeps,⟨a,b',d,e,g,h,j⟩,ids,records,tells,headers,kept⟩,bytes⟩ := h
  refine ⟨⟨s,all,pic,keeps,⟨a,b',d,e,g,h,j⟩,ids,records,tells,fun h m none_ => ⟨reaches_same (headers h m none_).1,(headers h m none_).2⟩,fun r mr h mh none_ own x subject known => ?_⟩,bytes⟩
  obtain ⟨one,⟨u1,u2,u3,u4,u5,u6⟩⟩ := kept r mr h mh none_ own x subject known
  exact ⟨reaches_same one,⟨u1,u2,u3,u4,u5,u6⟩⟩

theorem walk_same {keep i ps} {src : bald_eh_frame.Source (σ := σ)} (h : UnwindKeep127.Walk ⟨p,w,f⟩ keep i src ps) : UnwindKeep127.Walk ⟨asking p b,w,f⟩ keep i src ps := ⟨h.1,h.2⟩

theorem bounds_same {ds} (h : UnwindKeep127.Bounds ⟨p,w,f⟩ ds) : UnwindKeep127.Bounds ⟨asking p b,w,f⟩ ds := ⟨h.1,h.2,h.3⟩

theorem describedIn_same {keep i} : ∀ rs headers, SystemLink.Stages.describedIn (asking p b) keep i headers rs = SystemLink.Stages.describedIn p keep i headers rs
  | [], _ => rfl
  | r :: rest, headers => by
    unfold SystemLink.Stages.describedIn
    simp only [describedIn_same rest]

theorem described_same {keep} : described (asking p b) keep = described p keep := by
  unfold described
  simp only [describedIn_same]

theorem present_same : (⟨asking p b,w,f⟩ : SystemLink.Meaning.Case).present = (⟨p,w,f⟩ : SystemLink.Meaning.Case).present := rfl
theorem data_same (i : Nat) : (⟨asking p b,w,f⟩ : SystemLink.Meaning.Case).data i = (⟨p,w,f⟩ : SystemLink.Meaning.Case).data i := rfl
end

abbrev asked : Selection := asking program false
def layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := plain) := { FrameShippedWitness.layout with sections := some ⟨0#u32,none⟩ }
/-- The file has its records still to come. -/
def old : List Std.U8 := FrameWholeWitness.full.take 0x100 ++ List.replicate 52 0#u8 ++ FrameWholeWitness.full.drop 0x134

theorem lengths : old.length = 340 ∧ FrameWholeWitness.full.length = 340 := by decide +kernel

theorem settled (par : bald_par.Par) (files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := plain))) (out : FrameSections.Image) (room : 308 ≤ (bytes out).length) :
    FrameHeadless.Settled (σ := plain) par () out files layout FrameShippedWitness.osec context := by
  obtain ⟨⟨_,a,some_,b,_,d,_⟩,e,same,_,f,g,h,i,_,j,_,_⟩ := FrameShippedWitness.settled par files FrameWholeWitness.old (by rw [FrameWholeWitness.old_bytes]; exact FrameWholeWitness.sizes.2.ge)
  exact ⟨⟨⟨0#u32,rfl,by simp [layout,FrameShippedWitness.layout,bald_output_apply_eh.SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index,
    bald_output_apply_eh.bald_layout_merge_types.OutputSectionId.index,Slice.index_usize]⟩,a.1,some_,b,by change 0x100+52 ≤ _; omega,by simp only [FrameShippedWitness.osec]; scalar_tac,rfl⟩,e,
    ⟨same.records,same.header,same.size,same.base,same.addr⟩,f,g,h,i,j⟩

theorem writes (par : bald_par.Par) (files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := plain))) (few : old.length ≤ Std.Usize.max) :
    ∃ after, write_eh_frame par () true { bytes := { ptr := .from old few, len := 0#usize, borrow := () } } files layout = ok (.Ok (),after) ∧ bytes after = FrameWholeWitness.full := by
  have are : bytes { bytes := { ptr := .from old few, len := 0#usize, borrow := () } } = old := Slice.from_val _ _
  obtain ⟨room,alone,same,linked,shared,fixed,whole,first⟩ := settled par files { bytes := { ptr := .from old few, len := 0#usize, borrow := () } } (by rw [are,lengths.1]; decide)
  obtain ⟨before,back,len,had,put,_,goes,_⟩ := FrameHeadless.steps (par := par) (preserve := true) (files := files) room alone
  have len : before.val.length = 52 := len
  have sum : (UnwindPltExample.ps.map FrameImage.Piece.size).sum = 48 := by decide +kernel
  obtain ⟨r,body,run,size,far,good⟩ := FrameThreadPlaces.threads_exact linked shared par fixed whole rfl UnwindPltExample.ps sourced.1 sourced.2 false true before (by rw [sum]; omega) len.symm
  cases r with
  | Err e =>
    obtain ⟨⟨off,piece⟩,m,no⟩ := far e rfl
    refine absurd ?_ no
    cases piece with
    | cie _ => trivial
    | fde c origin r => exact (FrameWholeWitness.reaches off c origin r m).2
  | Ok w =>
    obtain ⟨placed,_,_,others⟩ := good w.1 w.2 rfl
    obtain ⟨slots,run⟩ := same.records.mpr ⟨w.2,run⟩
    refine ⟨_,goes _ _ run,?_⟩
    rw [sum] at placed others
    have body_ : body.val = UnwindPltExample.records ++ List.replicate 4 0#u8 := by
      rw [← UnwindPltExample.settled placed (by rw [List.length_take]; omega)]
      refine List.ext_getElem? fun i => ?_
      by_cases lt : i < 48
      · rw [List.getElem?_append_left (by rw [List.length_take]; omega),List.getElem?_take_of_lt lt]
      · rw [List.getElem?_append_right (by rw [List.length_take]; omega),List.getElem?_replicate,List.length_take]
        by_cases top : i < 52
        · rw [ite_eq_left (by omega)]
          rcases others i (by omega) (by omega) with h | h
          · rw [h,had i top,are]
            exact (by decide +kernel : ∀ i < 52, old[0x100+0+i]? = some 0#u8) i top
          · exact h
        · rw [List.getElem?_eq_none (by omega),ite_eq_right (by omega)]
    rw [put,are,body_]
    change old.setSlice! 0x100 _ = _
    decide +kernel

def bald (par : bald_par.Par) (files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := plain))) (eh : UnwindKeep127.Example.Frames) (out : List (FrameGather.Item bald_eh_frame.CieKey × Nat)) :
    UnwindBald.Layout FrameParsed.Shipped plain := ⟨par,(),true,files,layout,FrameShippedWitness.osec,none,eh,out,fun _ => 1⟩

theorem ready (par : bald_par.Par) (files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := plain))) {ps} {by_ : UnwindKeep127.Example.Frames} {out}
    (same : by_.frags.val = FrameServedWitness.collected) (seen : UnwindKeep127.Example.Observed ps) (own : FrameMixed.Owned [] ps) (result : FrameAll.Result [(id,ps)] by_ out) :
    UnwindBald.Ready asked (fun _ => true) (bald par files by_ out) places context (fun _ => source) [(id,ps)] [] UnwindPltExample.ps := by
  obtain ⟨ne,size,count⟩ := UnwindKeep127.Example.sizes result.made same
  have facts := fun f => UnwindKeep127.Example.sectionFacts f seen
  exact {
    kind := { settled := fun out room => settled par files out (by exact room.1), sum := by change 52 = _; decide +kernel, asked := rfl }
    stored := FrameWrittenWitness.linked
    fixed := FrameWrittenWitness.static
    collect := rfl
    inputs := fun f => ⟨fun z m => by obtain rfl := List.mem_singleton.mp m; exact ⟨section_same (facts f).1,own⟩,FrameRightsWitness.one f⟩
    result := result
    some_ := ne
    linked := fun h => absurd rfl h
    chain := .done
    stack := trivial
    attached := by simp
    reuse := by simp
    sizes := ⟨size.symm,count.symm⟩
    passed := by change context.layout.eh.frags.val = by_.frags.val.map FrameServed.frag; rw [same]; rfl
    addr := rfl
    small := by change 52 < _; decide
    short := by change 1 < _; decide
    low := by change 0x2000+0+52 < _; decide
    sections := fun f i lt named => by
      change i < 2 at lt
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact absurd named (by change ¬ SystemLink.Frames.named FrameRightsWitness.code = true; decide)
      · exact ⟨_,List.mem_singleton_self _,rfl,walk_same (facts f).2⟩
    apart := fun f ds all => by
      obtain rfl := Except.ok.inj ((described_same.trans FrameWholeWitness.described).symm.trans all)
      refine ⟨bounds_same (UnwindKeep127.Example.bounds f),?_,⟨by simp,.nil⟩⟩
      rw [result.has.length_eq,FrameGather.fdes,List.filter_map,List.length_map]
      exact result.made.fdes.ge.trans count.le
    cut := sourced.1
    sources := sourced.2
    reaches := fun s m => by
      have := FrameWholeWitness.reaches
      obtain ⟨at_,piece⟩ := s
      cases piece with
      | cie _ => trivial
      | fde c origin r => exact (this at_ c origin r m).2 }

/-- The loader has the section where the layout wants it, also for a startup file that would look for it. -/
theorem rests {par files eh out} {f : File} (facts : FrameRightsWitness.facts f.view = true) (quiet : f.view.writes f.bytes = []) (is : f.bytes = FrameRightsWitness.bytes) :
    FrameFilled.Mapped ⟨asked,places,f⟩ (bald par files eh out).base (bald par files eh out).start (bald par files eh out).layout.eh.size.val (bald par files eh out).address (bald par files eh out).table
        (bald par files eh out).layout.eh.fde_count.val ∧
      ((⟨asked,places,f⟩ : SystemLink.Meaning.Case).options.static = true → ∀ x ∈ (⟨asked,places,f⟩ : SystemLink.Meaning.Case).present, SystemLink.Frames.named ((⟨asked,places,f⟩ : SystemLink.Meaning.Case).data x.1) = true →
        x.2 = (bald par files eh out).base ∧ ∃ n, (f.view.segments.findSome? fun s =>
          if s.kind == 1 && s.vaddr ≤ x.2 && x.2 < s.vaddr+s.filesz then some (s.vaddr+s.filesz-x.2) else none) = some n ∧
          (⟨asked,places,f⟩ : SystemLink.Meaning.Case).near x.2 n = some (bald par files eh out).start ∧ (bald par files eh out).layout.eh.size.val ≤ n) := by
  have mapped := UnwindKeep127.Example.loaded facts quiet is
  refine ⟨⟨mapped.near,mapped.still,mapped.fixed,mapped.machine,fun yes => by cases yes⟩,fun _ x mem named => ?_⟩
  have mem : x ∈ (⟨program,places,f⟩ : SystemLink.Meaning.Case).present := (present_same (b := false)).symm ▸ mem
  have named : SystemLink.Frames.named ((⟨program,places,f⟩ : SystemLink.Meaning.Case).data x.1) = true := (data_same (b := false) x.1).symm ▸ named
  rw [UnwindKeep127.Example.present f x mem named]
  have near : (⟨program,places,f⟩ : SystemLink.Meaning.Case).near 0x2000 84 = some 0x100 := by
    change f.view.offset f.bytes _ _ = _
    rw [is]; exact (FrameRightsWitness.starts facts).2
  have begins : (bald par files eh out).start = 0x100 := by change 0x100+0 = 0x100; rfl
  exact ⟨rfl,84,(FrameRightsWitness.starts facts).1,by rw [begins]; exact near,by change 52 ≤ 84; decide⟩

/-- **The claim for a file without a search table**: the writer returns, the file can be read, and the claim's list has the function's record. -/
theorem plain_example (wide : System.Platform.numBits = 64) (par : bald_par.Par) (files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := plain))) (s : Spots) :
    ∃ (g : UnwindBald.Layout FrameParsed.Shipped plain) (new : ByteArray) (f : File), g.hdr = none ∧ UnwindBald.write asked (fun _ => true) g places s (LinkBytes.bytes old) = some new ∧
      File.open new places.startup = .ok f ∧ (UnwindBald.listing asked (fun _ => true) g places).length = 1 ∧ (UnwindBald.listing asked (fun _ => true) g places).Lists ⟨asked,places,f⟩ [function] := by
  obtain ⟨eh,ps,by_,out,_,_,_,same,_,seen,own,result⟩ := UnwindKeep127.Example.collected par
  have ready := ready par files same seen own result
  obtain ⟨f,opened,facts,quiet,is⟩ := FrameRightsWitness.opens
  have size : (LinkBytes.bytes old).size = 340 := by simp [lengths.1]
  have fits : (LinkBytes.bytes old).size ≤ Std.Usize.max := by rw [size]; scalar_tac
  have few : old.length ≤ Std.Usize.max := by rw [lengths.1]; scalar_tac
  obtain ⟨after,ran,done_⟩ := writes par files few
  have all : FrameRightsWitness.bytes = LinkBytes.bytes FrameWholeWitness.full := by decide +kernel
  have asks : described asked (fun _ => true) = .ok [function] := described_same.trans FrameWholeWitness.described
  have wrote : UnwindBald.write asked (fun _ => true) (bald par files by_ out) places s (LinkBytes.bytes old) = some FrameRightsWitness.bytes := by
    have room : (bald par files by_ out).Room (LinkBytes.bytes old).size := by rw [size]; exact ⟨by change 0x100+0+52 ≤ 340; decide,Nat.zero_le _⟩
    unfold UnwindBald.write
    rw [dite_eq_left ⟨fits,room⟩,UnwindBaldExample.image_same old fits few]
    change (match Option.ofResult (write_eh_frame (σ := plain) par () true { bytes := { ptr := .from old few, len := 0#usize, borrow := () } } files layout) with
      | some (.Ok (),after) => some (LinkBytes.bytes (bytes after)) | _ => none) = _
    rw [ran,all,← done_]
    simp [Option.ofResult]
  have zeros : ∀ i, (0x100+0 ≤ i ∧ i < 0x100+0+52) ∨ (0 ≤ i ∧ i < 0+0) → (LinkBytes.bytes old).data[i]? = some 0 := fun i in_ => by
    have all : ∀ i < 308, 256 ≤ i → (LinkBytes.bytes old).data[i]? = some 0 := by decide +kernel
    exact all i (by omega) (by omega)
  have blank : Blank (bald par files by_ out).zone (LinkBytes.bytes old) := fun i in_ => zeros i in_
  refine ⟨bald par files by_ out,_,f,rfl,wrote,opened,?_,?_⟩
  · unfold UnwindBald.listing
    rw [asks]; rfl
  refine (UnwindBald.claim (κ := FrameParsed.Shipped) (ρ := plain) (σ := FrameWitness.Modeled) (τ := FrameWrittenWitness.Modeled) wide).lists asked (fun _ => true) (bald par files by_ out) _ places s _ _ f [function] rfl
    ⟨context,fun _ => source,[(id,ps)],[],UnwindPltExample.ps,ready⟩ blank wrote ⟨by rw [is],fun i _ => by rw [is]⟩ ?_ (by rw [is]; exact opened) asks (by decide +kernel)
  intro f' opened'
  rw [is] at opened'
  obtain rfl := Except.ok.inj (opened.symm.trans opened')
  exact rests facts quiet is

#print axioms plain_example
end UnwindPlainExample
