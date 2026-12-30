import DriverRetainRoots

/-! Three unrelated pieces in one RX load. The entry loops, the second
piece has only SHF_GNU_RETAIN and the third has only a -u name. -/
namespace DriverRetainRootsExamples
open Std SystemLink SystemLink.Meaning SystemLink.Stages
open LinkReference.Equivalence.DriverRetainRoots

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 12000000

private def start : Contribution :=
  {index := 1,name := ".text",kind := 1,flags := 6,align := 1,size := 2,stride := 0,link := 0,
   data := ⟨#[0xeb,0xfe]⟩,relocs := #[]}
private def retained : Contribution :=
  {start with index := 2,name := ".text.saved",flags := 0x200006,data := ⟨#[0x90,0xc3]⟩}
private def forced : Contribution :=
  {start with index := 3,name := ".text.forced",size := 4,data := ⟨#[0x90,0x90,0x90,0xc3]⟩}

private def obj : ObjectFile :=
  {(default : ObjectFile) with
    path := "roots.o",machine := .x86,sections := #[default,start,retained,forced],
    symbols := #[default,
      {name := "_start",binding := 1,kind := 2,visibility := 0,location := .inside 1,value := 0,size := 2},
      {name := "force",binding := 1,kind := 2,visibility := 0,location := .inside 3,value := 1,size := 3}]}

private def program : Selection :=
  {options := {fixed := true,gc := true,undefined := ["force"]},
   atoms := #[⟨0,start⟩,⟨0,retained⟩,⟨0,forced⟩],named := {0},
   link := {bases := #[2],source := {
     files := #[obj],dropped := #[{}],names := #[#[none,some 0,some 1]],
     globals := #[{name := "_start",owner := .regular 0 1,regular := true,strong := true},
       {name := "force",owner := .regular 0 2,regular := true,strong := true}],
     index := {("_start",0),("force",1)}}}}

private def chosen : Chosen :=
  {files := [("roots.o",0)],
   homes := {("_start",.inside ("roots.o",0) 1 0),("force",.inside ("roots.o",0) 3 1)},
   kept := {(("roots.o",0),1),(("roots.o",0),2),(("roots.o",0),3)}}

private def input : LayoutInput := .of program (chosen.keeps program) false [] []
private def result : LayoutResult :=
  {rooms := #[{name := ".text",size := 8,align := 1,code := true}],
   pieces := [⟨.of program 0,0,0⟩,⟨.of program 1,0,2⟩,⟨.of program 2,0,4⟩],seats := [],names := [],
   image := {
     places := #[⟨0x400078,120,8⟩],headers := [(⟨1,0,0x400000,128,128⟩,5,4096)],
     finish := 128,pointer := 0}}

private def places : Places :=
  {base := bases program (result.rows program (chosen.keeps program) ++ []),
   edge := .ofList result.names,startup := some (0,0)}

private theorem stable : MergeStable program := by
  intro a mem
  simp [program] at mem
  rcases mem with rfl | rfl | rfl <;> intros <;> rfl

private theorem fits : chosen.Fits program := by
  apply List.all_eq_true.mp
  have noExports : chosen.misexported program = [] := by
    have empty : exported program.options program.link = [] := by cbv
    have none_ : exportable program.options program.link = [] := by cbv
    simp only [Chosen.misexported,empty,none_,List.map_nil,Std.HashSet.ofList_nil,
      Std.HashSet.toList_empty,show chosen.exports = ∅ from rfl,List.filter_nil,List.append_nil]
  unfold Chosen.conditions
  rw [noExports]
  cbv

private theorem laid (f : File) : Laid ⟨program,places,f⟩ (chosen.keeps program) input result [] := by
  refine ⟨?_,rfl,rfl,by simp,rfl,?_⟩
  · unfold LayoutResult.Serves
    decide_cbv
  · dsimp only
    decide +kernel

private def elf : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0, 0,0,0,0,0,0,0,0,
  2,0,62,0,1,0,0,0, 120,0,64,0,0,0,0,0,
  64,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,
  0,0,0,0,64,0,56,0, 1,0,64,0,0,0,0,0,
  1,0,0,0,5,0,0,0, 0,0,0,0,0,0,0,0,
  0,0,64,0,0,0,0,0, 0,0,64,0,0,0,0,0,
  128,0,0,0,0,0,0,0, 128,0,0,0,0,0,0,0,
  0,16,0,0,0,0,0,0, 0xeb,0xfe,0x90,0xc3,0x90,0x90,0x90,0xc3]⟩

private def collected (p : Selection) : Option (Array Nat) :=
  (Live.select p.link p.options.gc false (Chosen.roots p) (fun _ _ => false)).toOption.map
    (fun xs => xs.map fun a => a.data.index)

/-- Run GC with no script pins or relocation edges. -/
theorem live : collected program = some #[1,2,3] := by cbv

theorem noUndefined :
    collected {program with options := {program.options with undefined := []}} = some #[1,2] := by cbv

private def unmarked : Selection :=
  let file := {obj with sections := #[default,start,{retained with flags := 6},forced]}
  {program with link := {program.link with source := {program.link.source with files := #[file]}}}

theorem noRetain : collected unmarked = some #[1,3] := by cbv

private def view : View :=
  let load : Relr.Mapping.Segment := ⟨1,0,0x400000,128,128⟩
  {machine := .x86,kind := 2,start := 0x400078,segments := [load],access := [(load,5,4096)],
   physical := [(load,0x400000)],tags := [],interp := none,entries := [],sites := {},
   versions := [],optional := [],own := []}

private theorem reads : View.read elf .x86 places.startup = .ok view := by cbv

private def opened : File := ⟨elf,view,(View.read_sound reads).1,view.spans elf,rfl⟩

private theorem opens : File.open elf places.startup = .ok opened := by
  unfold File.open
  split
  · rename_i v h
    cases reads.symm.trans h
    rfl
  · rename_i e h
    cases reads.symm.trans h

theorem positive : program.options.static = true ∧
    places.base[((0,2) : Section)]? = some 0x40007a ∧
    places.base[((0,3) : Section)]? = some 0x40007c ∧
    ∃ f, File.open elf places.startup = .ok f ∧ LinkReference.Equivalence.DriverOwesJoin.Layout (Case.mk program places f) := by
  refine ⟨rfl,by cbv,by cbv,opened,opens,layout fits stable (laid opened) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · cbv
  · simp [Case.ranges,places,result]
  all_goals cbv

private def missing (n : Nat) : Places := {places with base := places.base.erase (0,n)}

theorem missingRetain (f : File) : (Case.mk program (missing 2) f).required = false := by
  unfold Case.required
  cbv

theorem missingUndefined (f : File) : (Case.mk program (missing 3) f).required = false := by
  unfold Case.required
  cbv

#print axioms live
#print axioms noUndefined
#print axioms noRetain
#print axioms positive
#print axioms missingRetain
#print axioms missingUndefined
end DriverRetainRootsExamples
