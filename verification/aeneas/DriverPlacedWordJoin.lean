import DriverPlacedWordRead

/-! Transport the two placement rows into the production theorem. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open BaldStage (Plan Addresses Target Sections)
open DriverProductionApplyTables DriverProductionApplyValue DriverAppliedWord
namespace DriverPlacedWord

def spot (off : Std.U64) : SharedTypes.bald_layout_placement.Placement :=
  ⟨0xffffffff#u32,off⟩

theorem zero (off : Std.U64) : (spot off).out_sec.output_section = ok (some 0#u32) := by
  unfold _root_.bald_output_apply_types.bald_layout_placement.PlacementTarget.output_section
    _root_.bald_output_apply_types.bald_layout_placement.PlacementTarget.MERGE
  simp only [spot,show 0xffffffff#u32 > 2#u32 by decide,ite_true,lift,bind_ok,
    _root_.bald_output_apply_types.bald_layout_merge_types.OutputSectionId.from_u32]
  rfl

structure Pair (s : Sections) : Prop where
  left : s.placements 0 1 = some (spot 0#u64)
  right : s.placements 1 1 = some (spot 8#u64)

variable {σ ρ α β : Type} [Foreign σ] [bald_layout_assign_symbols.Foreign ρ]
    [SharedTypes.Foreign α]
    [bald_output_content_validate.Foreign β] {a : Addresses} {text : Host}
    {site : CopySite β} {s : Sections} {us : List (BaldStage.Parsed α)} {f : File σ}

structure Input (us : List (BaldStage.Parsed α)) (f : File σ) : Prop where
  header : ∃ h, f.obj.sections.val[1]? = some h ∧ h.sh_flags = 6#u64 ∧ h.sh_size = 8#u64 ∧
    bytes.val = (f.obj.data.val.drop h.sh_offset.val).take 8 ∧
    h.sh_offset.val + 8 ≤ f.obj.data.val.length
  parsed : ∃ u, us[0]? = some u ∧ u.file.first_global = f.obj.first_global ∧
    (u.rows 1)[0]? = some ⟨3#u64,0x200000002#u64,(-4)#i64⟩

theorem Located.source (loc : Located a text site) (pair : Pair s) (input : Input us f) :
    Source site s a text.addr.val (text.addr.val + text.size.val) us f bytes row 2#u32 := by
  refine ⟨by rw [loc.input]; exact loc.call,?_,?_,?_,?_,?_,rfl,rfl,0#u8,rfl⟩
  · rw [loc.input]
    exact ⟨spot 0#u64,0#u32,text,pair.left,zero _,loc.offset.symm,loc.text.found,
      loc.base.symm,loc.start.symm,loc.size.symm⟩
  · rw [loc.base,loc.size]; exact ⟨le_rfl,le_rfl⟩
  · rw [loc.extent]
    exact loc.text.small.trans (by scalar_tac)
  · obtain ⟨h,here,flags,size,eq,len⟩ := input.header
    rw [loc.input,loc.length]
    exact ⟨h,here,by rw [flags]; decide +kernel,size,by rw [size]; exact eq,by rw [size]; exact len⟩
  · obtain ⟨u,first,fg,raw⟩ := input.parsed
    rw [loc.input]
    exact ⟨u,0,_,first,fg,raw,rfl⟩

theorem Text.provider {x : Site ρ} (h : Text a text) (pair : Pair s)
    (second : x.id.file.val = 1) (sec : x.sec.val = 1) (value : x.sym.st_value.val = 0)
    (placed : s.placements x.id.file.val x.sec.val = some (SymbolStage.row x.p)) :
    Hosted x s a text.addr.val (text.addr.val + text.size.val) ∧
      x.p.out_sec.output_section = ok (some 0#u32) ∧ x.p.offset.val = 8 := by
  rw [second,sec,pair.right] at placed
  have eq := Option.some.inj placed
  have out := zero 8#u64
  rw [eq,SymbolStage.row_output] at out
  have off : x.p.offset.val = 8 := congrArg (fun z => z.offset.val) eq.symm
  refine ⟨?_,out,off⟩
  intro i atI _ _
  rw [out] at atI
  simp only [ok.injEq,Option.some.injEq] at atI
  subst i
  exact ⟨text,h.found,le_rfl,le_rfl,by rw [off,value,h.size]; decide⟩

#print axioms Located.source
#print axioms Text.provider
end DriverPlacedWord
