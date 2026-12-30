import UnwindBald
import UnwindPltExample

/-! `UnwindBald.claim` for the link of [UnwindPltExample](UnwindPltExample.lean), a static program with one function and with records for `.plt` and `.plt.sec`: everything that `Ready` and `Rest` ask for holds. -/
open Aeneas Aeneas.Std Result
open SystemLink.Meaning (File)
open SystemLink.Stages (Blank Spots described)
open FrameSections (bytes)
open UnwindPltExample (Both both layout osec hdr full before context)
open FrameRightsWitness (link source function id program places)
open FrameServedWitness (sourced)
open bald_output_apply_eh (write_eh_frame)
namespace UnwindBaldExample
attribute [local instance 10000] UnwindPltExample.foreign_ UnwindPltExample.calls_

abbrev model := FrameWitness.Modeled
abbrev writer := UnwindPltExample.Modeled
abbrev pieces := UnwindPltExample.ps

def bald (par : bald_par.Par) (files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := writer))) (q : FramePlans.Plan) (eh : UnwindKeep127.Example.Frames) (out : List (FrameGather.Item bald_eh_frame.CieKey × Nat)) :
    UnwindBald.Layout FrameParsed.Shipped writer := ⟨par,(),true,files,layout (some q),osec,some hdr,eh,out,fun _ => 1⟩

theorem places_same {eh osec sections p r s} (a : FramePlans.Places (σ := writer) eh osec sections p r) (b : FramePlans.Places (σ := writer) eh osec sections p s) : r = s := by
  obtain ⟨c,o,x,y,z⟩ := a
  obtain ⟨c',o',x',y',z'⟩ := b
  obtain rfl := Result.ok_injective (x.symm.trans x')
  obtain rfl := Result.ok_injective (y.symm.trans y')
  exact core.result.Result.Ok.inj (Result.ok_injective (z.symm.trans z'))

/-- All distances are short. -/
theorem close {x y : Nat} (m : (x,y) ∈ ([(0x2000,0x2074),(0x1000,0x2070),(0x2018,0x2070),(0x1040,0x2070),(0x2054,0x2070),(0x1010,0x2070),(0x2030,0x2070)] : List (Nat × Nat))) :
    ∃ v, LinkReference.Frames.relative x y = .ok v := by
  have all : (([(0x2000,0x2074),(0x1000,0x2070),(0x2018,0x2070),(0x1040,0x2070),(0x2054,0x2070),(0x1010,0x2070),(0x2030,0x2070)] : List (Nat × Nat)).all fun r =>
      match LinkReference.Frames.relative r.1 r.2 with | .ok _ => true | .error _ => false) = true := by decide +kernel
  have := List.all_eq_true.mp all _ m
  revert this
  cases e : LinkReference.Frames.relative x y with
  | ok v => exact fun _ => ⟨v,rfl⟩
  | error _ => intro this; simp at this

theorem ready {p q : FramePlans.Plan} (h : Both p q) (par : bald_par.Par) (files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := writer))) {ps} {by_ : UnwindKeep127.Example.Frames} {out}
    (same : by_.frags.val = FrameServedWitness.collected) (seen : UnwindKeep127.Example.Observed ps) (own : FrameMixed.Owned [] ps) (result : FrameAll.Result [(id,ps)] by_ out) :
    UnwindBald.Ready program (fun _ => true) (bald par files q by_ out) places context (fun _ => source) [(id,ps)] [q,p] pieces := by
  obtain ⟨ne,size,count⟩ := UnwindKeep127.Example.sizes result.made same
  obtain ⟨la,lb⟩ := h.lens
  have facts := fun f => UnwindKeep127.Example.sectionFacts f seen
  have records := fun f => h.records f result.made same size
  obtain ⟨f0,_⟩ := UnwindPltExample.opens
  have index : UnwindBald.Indexed (bald par files q by_ out) hdr context [q,p] pieces := {
    fits := fun old room => by
      obtain ⟨⟨a,b,c,d,_,e,f,g,h⟩,a2,a3,a4,a5,a6,a7,a8,a9⟩ := (UnwindPltExample.given par files (some q)).fits
      exact ⟨⟨a,b,c,d,room,e,f,g,h⟩,a2,a3,a4,a5,a6,a7,a8,a9⟩
    sum := by change _ ≤ 108; decide +kernel
    low := by change 0x2070+4 < _; decide
    near := by
      refine ⟨close (x := 0x2000) (y := 0x2074) (by decide),fun rs placed => ?_⟩
      obtain ⟨a,b,⟨pa,pb⟩,_,_,_,ra,rb⟩ := h.placed
      match rs, placed with
      | [b',a'], .cons one (.cons two .nil) =>
        obtain rfl := places_same one pb
        obtain rfl := places_same two pa
        have rows : FrameFinishes.rows 0x2000 pieces [b',a'] = [(0x1000,0x2018),(0x1040,0x2054),(0x1010,0x2030)] := by
          have own : ((FrameImage.pieceRows 0x2000 (FrameImage.spots 0 pieces)).map fun r => (r.span.start,r.fde)) = [(0x1000,0x2018)] := by decide +kernel
          unfold FrameFinishes.rows
          rw [own]
          simp only [List.map_cons,List.map_nil,ra,rb]
          rfl
        change ((FrameFinishes.rows 0x2000 pieces [b',a']).map _).Nodup ∧ (FrameFinishes.rows 0x2000 pieces [b',a']).length = 3 ∧ ∀ r ∈ FrameFinishes.rows 0x2000 pieces [b',a'], _
        rw [rows]
        refine ⟨by decide,rfl,fun r m => ?_⟩
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl | rfl | rfl
        · exact ⟨close (x := 0x1000) (y := 0x2070) (by decide),close (x := 0x2018) (y := 0x2070) (by decide)⟩
        · exact ⟨close (x := 0x1040) (y := 0x2070) (by decide),close (x := 0x2054) (y := 0x2070) (by decide)⟩
        · exact ⟨close (x := 0x1010) (y := 0x2070) (by decide),close (x := 0x2030) (y := 0x2070) (by decide)⟩ }
  exact {
    kind := index
    stored := FrameWrittenWitness.linked
    fixed := ⟨rfl,rfl,rfl⟩
    collect := rfl
    inputs := fun f => ⟨fun z m => by obtain rfl := List.mem_singleton.mp m; exact ⟨FrameResized.section_resized (facts f).1,own⟩,FrameRightsWitness.one f⟩
    result := result
    some_ := ne
    linked := fun _ => UnwindPltExample.linked
    chain := h.chain
    stack := (records f0).stack
    attached := (records f0).attached
    reuse := fun f => (records f).reuse
    sizes := ⟨by change 108 = by_.size.val+(q.len.val+(p.len.val+0)); omega,by change 3 = by_.fde_count.val+2; omega⟩
    passed := by change context.layout.eh.frags.val = by_.frags.val.map FrameServed.frag; rw [same]; rfl
    addr := rfl
    small := by change 108 < _; decide
    short := by change 3 < _; decide
    low := by change 0x2000+0+108 < _; decide
    sections := fun f i lt named => by
      change i < 2 at lt
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact absurd named (by change ¬ SystemLink.Frames.named FrameRightsWitness.code = true; decide)
      · exact ⟨_,List.mem_singleton_self _,rfl,(facts f).2⟩
    apart := fun f ds all => by
      obtain rfl := Except.ok.inj (FrameWholeWitness.described.symm.trans all)
      refine ⟨UnwindKeep127.Example.bounds f,?_,h.beside f⟩
      rw [result.has.length_eq,FrameGather.fdes,List.filter_map,List.length_map]
      exact result.made.fdes.ge.trans count.le
    cut := sourced.1
    sources := fun i off f p x y => FrameResized.source (sourced.2 i off f p x y)
    reaches := fun s m => by
      have := FrameWholeWitness.reaches
      obtain ⟨at_,piece⟩ := s
      cases piece with
      | cie _ => trivial
      | fde c origin r => exact (this at_ c origin r m).2 }

def old : ByteArray := LinkBytes.bytes before

/-- Bald has this file in memory. -/
theorem image_same (l : List Std.U8) (fits : (LinkBytes.bytes l).size ≤ Std.Usize.max) (fits' : l.length ≤ Std.Usize.max) :
    UnwindBald.image (LinkBytes.bytes l) fits = { bytes := { ptr := .from l fits', len := 0#usize, borrow := () } } := by
  unfold UnwindBald.image
  refine congrArg (fun p : Slice Std.U8 => ({ bytes := { ptr := p, len := 0#usize, borrow := () } } : FrameSections.Image)) ((Slice.eq_iff _ _).mpr ?_)
  rw [Slice.from_val,Slice.from_val]
  simp [LinkBytes.bytes,LinkBytes.raw,Function.comp_def]

theorem blank_ (i : Nat) (in_ : (336+0 ≤ i ∧ i < 336+0+108) ∨ (448 ≤ i ∧ i < 448+(12+8*3))) : old.data[i]? = some 0 := by
  have all : ∀ i < 484, 336 ≤ i → old.data[i]? = some 0 := by decide +kernel
  exact all i (by omega) (by omega)

/-- **The claim says something of a real file**: the writer returns, the file can be read, and the claim's list has the function's record. -/
theorem claim_example (wide : System.Platform.numBits = 64) (par : bald_par.Par) (files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := writer))) (s : Spots) :
    ∃ (g : UnwindBald.Layout FrameParsed.Shipped writer) (new : ByteArray) (f : File), UnwindBald.write program (fun _ => true) g places s old = some new ∧ File.open new places.startup = .ok f ∧
      (UnwindBald.listing program (fun _ => true) g places).length = 1 ∧ (UnwindBald.listing program (fun _ => true) g places).Lists (link f) [function] := by
  obtain ⟨eh,ps,by_,out,_,_,_,same,_,seen,own,result⟩ := UnwindKeep127.Example.collected par
  obtain ⟨p,q,h⟩ := both
  have ready := ready h par files same seen own result
  obtain ⟨after,ran,done_⟩ := h.writes par true files
  obtain ⟨f,opened,facts,quiet,is⟩ := UnwindPltExample.opens
  have size : old.size = 484 := by simp [old,UnwindPltExample.lengths.2]
  have fits : old.size ≤ Std.Usize.max := by rw [size]; scalar_tac
  have image : UnwindBald.image old fits = UnwindPltExample.old := image_same before fits _
  have all : UnwindPltExample.program = LinkBytes.bytes full := by decide +kernel
  have wrote : UnwindBald.write program (fun _ => true) (bald par files q by_ out) places s old = some UnwindPltExample.program := by
    have room : (bald par files q by_ out).Room old.size := by rw [size]; exact ⟨by change 336+0+108 ≤ 484; decide,by change 448+(12+8*3) ≤ 484; decide⟩
    unfold UnwindBald.write
    rw [dite_eq_left ⟨fits,room⟩,image]
    change (match Option.ofResult (write_eh_frame (σ := writer) par () true UnwindPltExample.old files (layout (some q))) with | some (.Ok (),after) => some (LinkBytes.bytes (bytes after)) | _ => none) = _
    rw [ran,all,← done_]
    simp [Option.ofResult]
  have blank : Blank (bald par files q by_ out).zone old := fun i in_ => blank_ i in_
  refine ⟨bald par files q by_ out,_,f,wrote,opened,?_,?_⟩
  · unfold UnwindBald.listing
    rw [FrameWholeWitness.described]; rfl
  refine (UnwindBald.claim (κ := FrameParsed.Shipped) (ρ := writer) (σ := model) (τ := FrameWrittenWitness.Modeled) wide).lists program (fun _ => true) (bald par files q by_ out) _ places s old _ f [function] rfl ⟨context,fun _ => source,[(id,ps)],[q,p],pieces,ready⟩ blank wrote
    ⟨by rw [is],fun i _ => by rw [is]⟩ ?_ (by rw [is]; exact opened) FrameWholeWitness.described (by decide +kernel)
  intro f' opened'
  rw [is] at opened'
  obtain rfl := Except.ok.inj (opened.symm.trans opened')
  refine ⟨UnwindPltExample.mapped is facts quiet,fun _ x mem named => ?_⟩
  rw [UnwindKeep127.Example.present f x mem named]
  exact ⟨rfl,148,(UnwindPltExample.starts is facts).1,(UnwindPltExample.starts is facts).2,by change 108 ≤ 148; decide⟩

#print axioms claim_example
end UnwindBaldExample
