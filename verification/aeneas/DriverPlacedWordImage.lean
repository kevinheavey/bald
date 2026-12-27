import DriverPlacedWordJob

/-! The executable text host and its corresponding file-backed LOAD.
The reader need only contain that segment. Its other headers, program
order and unrelated bytes are not identified with a reference image. -/
open Aeneas Aeneas.Std Result DriverAppliedWord DriverProductionApplyTables
open SystemLink.Meaning
namespace DriverPlacedWord

structure Text (a : BaldStage.Addresses) (t : Host) : Prop where
  found : a.outputs[0]? = some t
  size : t.size.val = 9
  positive : 0 < t.addr.val
  low : t.addr.val + t.size.val < 2^47
  file : t.offset.val + t.size.val ≤ a.finish
  small : a.finish ≤ 593920
  load : ∃ h ∈ a.loads, BaldStage.Carries t h
  kind : t.sh_type = 1#u32

variable {a : BaldStage.Addresses} {t : Host} {β : Type} [bald_output_content_validate.Foreign β]

def key : Copy.Id := ⟨0#u32,1#u32⟩

structure Located (a : BaldStage.Addresses) (t : Host) (site : CopySite β) : Prop where
  text : Text a t
  call : bald_output_content_validate.placed_job key site.off site.size site.output site.out =
    ok (.Ok site.job)
  input : site.job.section = key
  offset : site.off = 0#u64
  length : site.size = 8#u64
  base : site.output.addr = t.addr
  start : site.output.offset = t.offset
  size : site.output.size = t.size
  extent : site.out.len.val = a.finish
  jobAddr : site.job.addr = t.addr
  jobFile : site.job.output.start.val = t.offset.val
  jobSize : site.job.output.len.val = 8

theorem Text.locate (h : Text a t) (seed : Copy.Output (σ := β)) :
    ∃ site : CopySite β, Located a t site := by
  have small := h.small
  let limit : Std.Usize := ⟨BitVec.ofNat _ a.finish⟩
  have eq : limit.val = a.finish := by
    change (BitVec.ofNat UScalarTy.Usize.numBits a.finish).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by scalar_tac)]
  have size := h.size
  have file := h.file
  obtain ⟨j,run,k,p,n,b⟩ := copy (exportHost seed t) limit key
    (by change 8 ≤ t.size.val; omega)
    (by change t.offset.val + 8 ≤ limit.val; omega)
  exact ⟨⟨j,exportHost seed t,⟨limit⟩,0#u64,8#u64⟩,h,run,k,rfl,rfl,rfl,rfl,rfl,eq,b,p,n⟩

theorem Text.window (h : Text a t) :
    Window t.addr.val (t.addr.val + t.size.val) (-4) := by
  have := h.size
  exact ⟨h.positive,lt_trans h.low (by decide),by omega,by omega⟩

/-- The loader sees the segment that the linker assigned. This is an
inclusion of headers, with no assumed field translation or file read. -/
def Visible (a : BaldStage.Addresses) (c : Case) : Prop :=
  ∀ h ∈ a.loads, h.segment ∈ c.view.segments

theorem Text.near (h : Text a t) {c : Case} (visible : Visible a c) :
    c.near t.addr.val 8 = some t.offset.val := by
  obtain ⟨g,mg,carried⟩ := h.load
  obtain ⟨fits,off⟩ := carried.stored (by rw [h.kind]; decide)
  have kind : g.segment.kind = 1 := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mg
    rfl
  have size := h.size
  exact (Relr.Mapping.certified_iff c.file.read.layout).mpr
    ⟨g.segment,visible g mg,kind,carried.start,by omega,by omega,off.symm⟩

/-- Moving the inferred file offset by one byte cannot describe this
reader, including when the surrounding bytes happen to agree. -/
theorem Text.shifted (h : Text a t) {c : Case} (visible : Visible a c) :
    c.near t.addr.val 8 ≠ some (t.offset.val+1) := by
  rw [h.near visible]
  simp

#print axioms Text.locate
#print axioms Text.window
#print axioms Text.near
#print axioms Text.shifted
end DriverPlacedWord
