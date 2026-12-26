import DriverNoClones

/-! Duplicate paths and equal section numbers. The first section supplies
the entry point. The second is needed without a reference to its name. -/
namespace LinkReference.Equivalence.DriverNoClones.Examples
open SystemLink SystemLink.Meaning SystemLink.Stages DriverNoGrowth

private def obj (name : String) (entry : Bool) : ObjectFile :=
  { (default : ObjectFile) with
    machine := .x86, path := "part.o"
    sections := #[default,⟨1,name,1,6,1,1,0,0,⟨#[0xc3]⟩,#[]⟩]
    symbols := if entry then #[default,⟨"_start",1,2,0,.inside 1,0,1,0⟩] else #[default] }

private def opts : Options := {fixed := true}
private def run (x y : String) :=
  Chosen.choose opts [.object (obj x true),.object (obj y false)] [0,1]

private def report (p : Selection) : Chosen :=
  { files := (Chosen.units p).toList
    homes := {("_start",.inside ("part.o",0) 1 0)}
    kept := .ofList (rows p) }

private theorem observed (p : Selection) : Report p (report p) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  simp [report,Std.HashSet.mem_ofList]

private def inspect (p : Selection) : Bool :=
  p.options.static && p.link.source.libraries.isEmpty &&
    (p.link.source.files.toList.all fun f => !Chosen.added f && f.comdats.isEmpty) &&
    (Live.places p.link.source).all (fun (f,n) =>
      let d := Live.at' p.link.source f n
      d.index == n && !Frames.named d && d.name != ".tm_clone_table") &&
    p.atoms.size == 2 && ((report p).moved p).isEmpty

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 15000000
attribute [local cbv_eval] Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity
  Std.HashSet.isEmpty_insert Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity Std.HashSet.ofArray_eq_ofList

private theorem checked : (match run ".text" ".init" with
    | .error _ => false
    | .ok p => inspect p) = true := by cbv

theorem positive : ∃ p, run ".text" ".init" = .ok p ∧ p.atoms.size = 2 ∧
    Regular p ∧ Selected p ∧ (report p).clones p = [] ∧ (report p).lost p = [] ∧
    (report p).Fits p := by
  have ok := checked
  cases result : run ".text" ".init" with
  | error e => rw [result] at ok; cases ok
  | ok p =>
    rw [result] at ok
    simp only [inspect,Bool.and_eq_true,Array.isEmpty_iff,List.all_eq_true,
      List.isEmpty_iff,Bool.not_eq_true',beq_iff_eq,bne_iff_ne] at ok
    obtain ⟨⟨⟨⟨⟨static,libs⟩,objs⟩,headers⟩,size⟩,defs⟩ := ok
    have nums : Numbered p.link.source := fun f n cand =>
      (headers (f,n) ((Live.mem_places _).mpr (Live.candidate_place cand))).1.1
    have plain : Frameless p.link.source := fun f n cand =>
      (headers (f,n) ((Live.mem_places _).mpr (Live.candidate_place cand))).1.2
    have no : NoTables p := fun f n ord => (headers (f,n) ((Live.mem_places _).mpr ord.1)).2
    have reg : Regular p := ⟨static,libs,fun f hf => objs f (Array.mem_toList_iff.mpr hf),plain⟩
    have h := selected (o := opts) result rfl nums
    obtain ⟨clones,kept⟩ := empty h reg (observed p) no
    refine ⟨p,rfl,size,reg,h,clones,kept,(fits_iff h reg (observed p)).mpr ?_⟩
    intro k hk
    simpa [Chosen.home] using List.filter_eq_nil_iff.mp defs k hk

private def dropSecond (p : Selection) : Chosen :=
  { report p with kept := {(("part.o",0),1)} }

#guard match run ".text" ".init" with
  | .error _ => false
  | .ok p =>
    let bad := dropSecond p
    let unbound : Chosen := { report p with homes := {} }
    rows p == [(("part.o",0),1),(("part.o",1),1)] &&
      bad.lost p == [(1,1)] && !decide (bad.Fits p) &&
      (unbound.lost p).isEmpty && !decide (unbound.Fits p)

#guard match run ".tm_clone_table" ".tm_clone_table" with
  | .error _ => false
  | .ok p =>
    let good := report p
    let bad := dropSecond p
    good.clones p == [(0,1),(1,1)] && (good.lost p).isEmpty && decide (good.Fits p) &&
      bad.lost p == [(1,1)] && !decide (bad.Fits p)

#print axioms retained
#print axioms clones_iff
#print axioms lost
#print axioms empty
#print axioms fits_iff
#print axioms sound
#print axioms positive

end LinkReference.Equivalence.DriverNoClones.Examples
