import FramePreparedRuns
import FrameReused
import FrameRightsWitness
import FrameCopied
import LoopRounds

/-! `FrameReused.plt_prepared` for the link of [FrameRightsWitness](FrameRightsWitness.lean), one object with one function, as if it had a `.plt` and a `.plt.sec`, too. -/
open Aeneas Aeneas.Std Result
open SystemLink.Meaning (File)
open FrameRightsWitness (link frames out)
open FramePltWitness (Model inputs dynamic)
namespace FramePreparedExample

/-- The layout after `prepare`, with `.eh_frame` at 0x402000. -/
def final (last : FrameAdded.Frames (σ := Model)) : _root_.bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := Model) := { FramePltWitness.layout none with eh := last }

/-- What Bald's model reads for the input is what the claim has. -/
theorem sees (f : File) (frag : FrameAdded.Frag (σ := Model)) : FrameReused.Sees (link f) 1 FramePltWitness.files frag := by
  refine ⟨fun _ _ _ _ _ same => ?_,fun _ _ _ _ _ same it => ?_⟩
  · obtain rfl := core.result.Result.Ok.inj (Result.ok_injective same)
    rw [FrameRightsWitness.data_]
    refine ⟨by simp [FrameWitness.reads,LinkBytes.bytes,ByteArray.size],fun q h => ?_⟩
    exact FrameCopied.byte_at _ _ h
  · obtain rfl := core.result.Result.Ok.inj (Result.ok_injective same)
    obtain rfl := Result.ok_injective it
    have listed : FramePltWitness.rows.val = [⟨32#u64,0x100000002#u64,0#i64⟩] := by simp [FramePltWitness.rows]
    refine ⟨FramePltWitness.rows.val,?_,?_⟩
    · rw [listed]
      refine .cons (j := .Full ⟨FramePltWitness.rows,1⟩) ?_ (.nil (j := .Full ⟨FramePltWitness.rows,1⟩) ?_)
      · show (core.slice.iter.IteratorSliceIter.next ⟨FramePltWitness.rows,0⟩ >>= _) = _
        rw [(LoopRounds.item FramePltWitness.rows 0 _ [] listed).1]; exact Aeneas.Std.bind_ok _ _
      · show (core.slice.iter.IteratorSliceIter.next ⟨FramePltWitness.rows,1⟩ >>= _) = _
        rw [LoopRounds.noItem FramePltWitness.rows 1 (by rw [listed]; rfl)]; exact Aeneas.Std.bind_ok _ _
    · rw [FrameRightsWitness.data_,listed]
      exact .cons rfl .nil

/-- Both sections stay in reach, so the hints ask for nothing. -/
theorem reached {p : FramePlans.Plan} {last : FrameAdded.Frames (σ := Model)} (base : last.base = 0#u64) (x64 : p.x64 = true) (narrow : p.wide = false) (zero : p.code_offset = 0#u64)
    (near : p.offset.val < 1000) (span : p.span.val < 1000) {s : FramePltWitness.Section_} (at_ : (FramePltWitness.layout none).outsecs.val[p.section.val]? = some s)
    (addr : s.addr = 0x401000#u64 ∨ s.addr = 0x401040#u64) : FrameReused.Settled (final last) FramePltWitness.frames p := by
  have start : p.fde.val < 256 := p.fde.bv.isLt
  have frames_ : FramePltWitness.frames.addr.val+(final last).eh.base.val = 0x402000 := by
    show FramePltWitness.frames.addr.val+last.base.val = _
    rw [base]; rfl
  have code : (core.num.U64.wrapping_add s.addr p.code_offset).val = s.addr.val := by rw [zero]; rcases addr with h | h <;> rw [h] <;> decide
  have low : 0x401000 ≤ s.addr.val ∧ s.addr.val ≤ 0x401040 := by rcases addr with h | h <;> rw [h] <;> decide
  have top := Std.Usize.max_def
  have so : (FramePlt.shipped p).offset = p.offset := by cases p; rfl
  have sf : (FramePlt.shipped p).fde = p.fde := by cases p; rfl
  have sc : (FramePlt.shipped p).code_offset = p.code_offset := by cases p; rfl
  have ss : (FramePlt.shipped p).span = p.span := by cases p; rfl
  have there : (0x402000#u64 : Std.U64).val = 0x402000 := rfl
  obtain ⟨h,run,same⟩ := PltRecord.hinted (FramePlt.shipped p) 0x402000#u64 s.addr (by cases p; exact x64) (by cases p; exact narrow) (by rw [ss]; omega) (by rw [so,sf]; omega)
    (by rw [so,sf,sc,code]; omega)
  refine ⟨⟨s,0x402000#u64,h,FramePltWitness.index_ at_,frames_.symm,run,same,by rw [code]; omega⟩,by omega,?_⟩
  have place_ : FrameSections.place FramePltWitness.frames = 0x2000 := rfl
  have base_ : (final last).eh.base.val = 0 := by show last.base.val = 0; rw [base]; rfl
  rw [place_,base_]; scalar_tac

theorem from_run (f : File) {last : FrameAdded.Frames (σ := Model)}
    (run : _root_.bald_output_apply_eh.bald_plt_unwind.prepare inputs (some dynamic) FramePltWitness.files (FramePltWitness.layout none).outsecs (.X86_64,⟨false,false⟩) false = ok (.Ok (),last)) :
    ∃ ps, FrameRights.Plt (link f) (final last) FramePltWitness.frames frames out (FrameComes.origin (link f) (fun _ => 1)) ps ∧ last.size.val = 52+FramePlt.total_ ps ∧ last.fde_count.val = 1+ps.length := by
  have comes : ∀ e ∈ out, FrameRights.Comes (link f) FrameRightsWitness.context (FrameSaid.Says (link f) (FrameSaid.Named fun _ => FrameRightsWitness.source)) e.1
      (FrameComes.origin (link f) (fun _ => 1) e.1) := fun e m => FrameComes.comes (FrameRightsWitness.sect f) (FrameRightsWitness.from_ e m)
  obtain ⟨p,q,chain,sp,cp,op,sq,cq,oq,zp,zq,each⟩ := FramePltWitness.prepared_witness run
  obtain ⟨_,book,_⟩ := FramePrepared.prepared FramePltWitness.linked_describe (v := inputs.frags) rfl rfl rfl (by decide) (by simp [inputs]) rfl rfl rfl (by decide) run
  have base : last.base = 0#u64 := book.same.2.1
  have short : p.len.val < 256 := p.len.bv.isLt
  have usual : ∀ a, _root_.bald_output_apply_eh.bald_plt_unwind.x86.standard (σ := Model) true false = ok a → a.val = PltRecord.header false := fun a h => by
    obtain ⟨b,run,is⟩ := PltRecord.standard_exact false
    have h : _root_.bald_plt_unwind.x86.standard true false = ok a := h
    rw [← Result.ok_injective (run.symm.trans h)]; exact is
  have carries : List.Forall₂ FrameReused.Carries inputs.frags.val frames.frags.val := by
    rw [show inputs.frags.val = _ from alloc.vec.Vec.from_val _ _,show frames.frags.val = _ from alloc.vec.Vec.from_val _ _]
    exact .cons ⟨rfl,rfl,rfl,fun _ => ⟨_,rfl⟩⟩ (.cons ⟨rfl,rfl,rfl,fun h => by cases h⟩ .nil)
  have settled : ∀ ps, FramePlans.Chain last.generated ps → ∀ x ∈ ps, FrameReused.Settled (final last) FramePltWitness.frames x := fun ps chain' x m => by
    obtain rfl := FrameReused.unique chain chain'
    obtain ⟨x64,narrow⟩ := each x m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact reached base x64 narrow zq (by omega) (by rw [cq]; decide) (s := { FramePltWitness.empty with addr := 0x401040#u64, size := 48#u64 }) (by rw [sq]; simp [FramePltWitness.layout]) (.inr rfl)
    · exact reached base x64 narrow zp (by rw [op]; decide) (by rw [cp]; decide) (s := { FramePltWitness.empty with addr := 0x401000#u64, size := 64#u64 }) (by rw [sp]; simp [FramePltWitness.layout]) (.inl rfl)
  obtain ⟨ps,plt,_,size,count⟩ := FrameReused.plt_prepared FrameRightsWitness.made comes (layout := final last) (osec := FramePltWitness.frames) FramePltWitness.linked FramePltWitness.linked_describe
    usual (first := inputs) (v := inputs.frags) rfl carries rfl rfl rfl (by simp [out]) (by simp [inputs]) (fun p h => by cases h)
    (fun n g y m _ hy => by
      have same : (FrameComes.origin (link f) (fun _ => 1) y).input = 1 := rfl
      rw [same]; exact sees f g)
    (di := dynamic) rfl rfl rfl rfl (by decide) run rfl settled
  exact ⟨ps,plt,size,count⟩

/-- **The hypotheses of `FramePrepared.prepared` and `FrameReused.plt_prepared` hold together** for this link: `prepare` returns a layout with two records, which are as the claim needs them. -/
theorem settles : ∃ (f : File) (last : FrameAdded.Frames (σ := Model)) (ps : List FramePlans.Plan), File.open FrameRightsWitness.bytes (some (0,0)) = .ok f ∧
    _root_.bald_output_apply_eh.bald_plt_unwind.prepare inputs (some dynamic) FramePltWitness.files (FramePltWitness.layout none).outsecs (.X86_64,⟨false,false⟩) false = ok (.Ok (),last) ∧
    FrameRights.Plt (link f) (final last) FramePltWitness.frames frames out (FrameComes.origin (link f) (fun _ => 1)) ps ∧ last.size.val = 52+FramePlt.total_ ps ∧ last.fde_count.val = 1+ps.length := by
  obtain ⟨f,opened,_⟩ := FrameRightsWitness.opens
  obtain ⟨last,run⟩ := FramePreparedRuns.returns_
  obtain ⟨ps,plt,size,count⟩ := from_run f run
  exact ⟨f,last,ps,opened,run,plt,size,count⟩

/-- Without a PLT, `prepare` leaves the layout alone. -/
theorem without_plt : ∃ last, _root_.bald_output_apply_eh.bald_plt_unwind.prepare inputs none FramePltWitness.files (FramePltWitness.layout none).outsecs (.X86_64,⟨false,false⟩) false = ok (.Ok (),last) ∧
    last = inputs := by
  have run : _root_.bald_output_apply_eh.bald_plt_unwind.prepare inputs none FramePltWitness.files (FramePltWitness.layout none).outsecs (.X86_64,⟨false,false⟩) false = ok (.Ok (),inputs) := by
    unfold _root_.bald_output_apply_eh.bald_plt_unwind.prepare
    simp only [uncurry_apply_pair]
    exact (Straight.pass (x := none) rfl _).trans rfl
  exact ⟨_,run,FramePrepared.unprepared (by simp) run⟩

#print axioms settles
#print axioms without_plt
end FramePreparedExample
