import DriverVisibilityFit

/-! The same definitions with and without an export filter. The weak
references constrain the strong definitions, even across object files. -/
namespace DriverVisibilityFit.Controls
open SystemLink SystemLink.Meaning SystemLink.Stages

private def refs : ObjectFile :=
  {(default : ObjectFile) with
    machine := .x86, path := "refs.o", sections := #[default],
    symbols := #[default,⟨"_start",2,2,3,.undefined,0,0,0⟩,
      ⟨"hidden",2,2,2,.undefined,0,0,0⟩,⟨"internal",2,2,1,.undefined,0,0,0⟩]}

private def defs : ObjectFile :=
  {(default : ObjectFile) with
    machine := .x86, path := "defs.o",
    sections := #[default,⟨1,".text",1,6,1,1,0,0,⟨#[0xc3]⟩,#[]⟩],
    symbols := #[default,⟨"internal",1,2,2,.inside 1,0,1,0⟩,
      ⟨"_start",1,2,0,.inside 1,0,1,0⟩,⟨"hidden",1,2,3,.inside 1,0,1,0⟩]}

private def notes := Resolved.notes
  {files := #[refs,defs], order := #[.object 0,.object 1], dropped := #[{},{}]} ["_start"]

private def good : Chosen := {visibility := collect notes}
private def wrong : Chosen := {good with visibility := good.visibility.insert "_start" 0}

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 15000000
attribute [local cbv_eval] Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity
  Std.HashSet.isEmpty_insert Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity Std.HashSet.ofArray_eq_ofList

theorem merged : good.visibility["_start"]? = some 3 ∧
    good.visibility["hidden"]? = some 2 ∧ good.visibility["internal"]? = some 1 := by cbv

theorem discriminates : Agreement good notes ∧ ¬ Agreement wrong notes := by
  refine ⟨fun _ _ h => h,fun h => ?_⟩
  have bad := h "_start" 0 (by simp [wrong])
  change good.visibility["_start"]? = some 0 at bad
  rw [merged.1] at bad
  cases bad

private def run := Chosen.choose {fixed := true} [.object refs,.object defs] [0,1]

/-- Hold the linkage fixed and expose its definitions to the visibility check. -/
private def expose (p : Selection) : Selection :=
  {p with options := {p.options with kind := .shared}}

private def inspect (p : Selection) : Bool :=
  let q := expose p
  p.options.static && p.link.source.libraries.isEmpty &&
    (good.shown p).isEmpty && (wrong.shown p).isEmpty &&
    (good.shown q).isEmpty && ((wrong.shown q).map q.link.name == ["_start"]) &&
    (["_start","hidden","internal"].all fun name =>
      (p.link.source.index[name]?).any fun k =>
        p.link.name k == name && some (p.plan.visibility k) == good.visibility[name]?)

private theorem checked : (match run with
    | .error _ => false
    | .ok p => inspect p) = true := by cbv

theorem visibilityOnly : ∃ p, run = .ok p ∧ p.options.static = true ∧
    Row good p ∧ Row wrong p ∧ Row good (expose p) ∧ ¬ Row wrong (expose p) := by
  have h := checked
  cases result : run with
  | error e => rw [result] at h; cases h
  | ok p =>
    rw [result] at h
    simp only [inspect,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨st,_⟩,a⟩,b⟩,d⟩,bad⟩,_⟩ := h
    refine ⟨p,rfl,st,row_iff.mpr a,row_iff.mpr b,row_iff.mpr d,fun pass => ?_⟩
    rw [row_iff.mp pass] at bad
    cases bad

end DriverVisibilityFit.Controls
