import DriverLayoutBundle

/-! Two adjacent legacy words in the read-only LOAD and an entry one byte
into the code LOAD. Reverse only the two section bases on the same file. -/
namespace LinkReference.Equivalence.DriverLayoutBundle.Controls
open SystemLink SystemLink.Meaning SystemLink.Stages LinkRoutes
open Relr.Elf Relr.Dynamic.Place DriverEntrySymbol
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 14000000

private def ctor (i v : Nat) : SystemLink.Contribution :=
  ⟨i,".ctors",1,2,8,8,0,0,⟨(digits 8 v).toArray⟩,#[]⟩

private def text : SystemLink.Contribution :=
  {index := 1,name := ".text",kind := 1,flags := 6,align := 1,size := 4,stride := 0,link := 0,
   data := ⟨#[0x90,0x90,0xeb,0xfe]⟩,relocs := #[]}

private def obj : ObjectFile :=
  {(default : ObjectFile) with
    path := "start.o",machine := .x86,sections := #[default,text,ctor 2 0x401131,ctor 3 0],
    symbols := #[default,{
      name := "_start",binding := 1,kind := 2,visibility := 0,
      location := .inside 1,value := 1,size := 3}]}

private def program : Selection :=
  {options := {fixed := true},atoms := #[⟨0,text⟩,⟨0,ctor 2 0x401131⟩,⟨0,ctor 3 0⟩],named := {0},
   link := {bases := #[1],source := {
     files := #[obj],names := #[#[none,some 0]],
     globals := #[{name := "_start",owner := .regular 0 1,regular := true,strong := true}],
     index := {("_start",0)}}}}

private def chosen : Chosen :=
  {files := [("start.o",0)],homes := {("_start",.inside ("start.o",0) 1 1)},
   kept := {(("start.o",0),1),(("start.o",0),2),(("start.o",0),3)}}

private def input : LayoutInput := .of program (chosen.keeps program) false [] []

private def words : List Relr.Dynamic.Place.Input := [⟨16,8,2,false,false,false⟩]
private def code : Group := ⟨.after false 1,5,[⟨4,1,6,false,false,false⟩]⟩
private def ro : Load := ⟨0x400000,0,0x400000,4,304,304,[⟨0x400120,288,0x400120⟩]⟩
private def rx : Load := ⟨0x401130,304,0x401130,5,4,4,[⟨0x401130,304,0x401130⟩]⟩

private def layout : LayoutResult :=
  {rooms := #[{name := ".text",size := 4,align := 1,code := true},
              {name := ".init_array",size := 16,align := 8}],
   pieces := [⟨.of program 0,0,0⟩,⟨.of program 1,1,0⟩,⟨.of program 2,1,8⟩],
   seats := [],names := [],
   image := {
     places := #[⟨0x401130,304,4⟩,⟨0x400120,288,16⟩],
     headers := (DriverHeaderLoads.table 0x400000 false [ro,rx]).map DriverHeaderLoads.access,
     finish := 308,pointer := 0}}

private def places : Meaning.Places :=
  {base := bases program (layout.rows program (chosen.keeps program) ++ []),
   edge := .ofList layout.names,startup := some (0,0)}

private theorem strong : Strong program 0 1 := by
  unfold Strong
  decide +kernel

private theorem symbol : DriverEntrySymbol.Input program 0 1 1 0 := by
  refine ⟨rfl,rfl,strong,?_,by decide +kernel,rfl,by decide,rfl,rfl,rfl,rfl,by decide +kernel⟩
  intro f s h
  have hf : f < 1 := h.1
  obtain rfl : f = 0 := by omega
  have hs : s < 2 := h.2.1
  have name := h.2.2.1
  have : s ≠ 0 := by
    rintro rfl
    exact (by decide +kernel : program.link.source.files[0]!.symbols[0]!.name ≠ "_start") name
  exact ⟨rfl,by omega⟩

private theorem bound : Bound program 0 :=
  ⟨by cbv,rfl,rfl,0,1,rfl,strong⟩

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

private theorem laid (f : File) : Laid ⟨program,places,f⟩ (chosen.keeps program) input layout [] := by
  refine ⟨?_,rfl,rfl,by simp,rfl,?_⟩
  · unfold LayoutResult.Serves
    -- Reduce each check separately so the kernel handles the closed numeric checks.
    simp only [LayoutResult.conditions,LayoutRooms.parts,LayoutImage.parts,List.cons_append,
      List.nil_append,List.forall_mem_cons,List.not_mem_nil]
    repeat' apply And.intro
    all_goals first | decide +kernel | cbv
    exact fun _ h => h.elim
  · dsimp only
    decide +kernel


private theorem stable : DriverRetainRoots.MergeStable program := by
  intro a mem
  simp [program] at mem
  rcases mem with rfl | rfl | rfl <;> intros <;> rfl

private theorem ranges (f : File) : Ranges ⟨program,places,f⟩ (chosen.keeps program) layout [] := by
  refine ⟨by simp [layout],?_,by simp [layout],?_⟩
  · intro i j hi hj _
    change i < 3 at hi
    change j < 3 at hj
    have a : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have b : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    dsimp only
    rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> decide +kernel
  · intro name _
    left
    intro i hi _
    have all : placed program (chosen.keeps program) = List.range program.atoms.size := by cbv
    change i ∈ placed program (chosen.keeps program)
    rw [all]
    exact List.mem_range.mpr hi

private def cells : List Cell :=
  elfHeader 0 0 4 0 0 ++
    programCells 64 (.linear ⟨6,64,0x400040,224,224⟩ 4 8) ++
    programCells 120 (.linear ⟨1,0,0x400000,304,304⟩ 4 4096) ++
    programCells 176 (.linear ⟨1,304,0x401130,4,4⟩ 5 4096) ++
    programCells 232 (.linear ⟨0x6474e551,0,0,0,0⟩ 6 16) ++
    [⟨288,8,0x401131⟩,⟨296,8,0⟩,⟨304,4,0xfeeb9090⟩]

private def old : ByteArray := ⟨(cells.flatMap fun c => digits c.width c.val).toArray⟩
private def stores : Stores :=
  [(24,0x31),(25,0x11),(26,0x40),(27,0),(28,0),(29,0),(30,0),(31,0)]

private theorem header : WritesEntry stores 0x401131 := by
  intro i h
  have lt : i < 8 := h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [stores,Relr.octets]


private def output : ByteArray := write old stores

private theorem image : DriverHeaderLoads.Image output 0x400000 false [ro,rx] := by
  refine ⟨?_,?_,?_,?_,?_,.inl ?_,?_,?_,by decide,?_,?_⟩ <;> decide +kernel

private def reversed : Meaning.Places :=
  {places with base := (places.base.insert (0,2) 0x400128).insert (0,3) 0x400120}

private theorem bad (f : File) :
    (Case.mk program reversed f).apart = true ∧ (Case.mk program reversed f).walked = false := by
  simp only [Case.apart,Case.present,Case.walked,Case.fills,Case.data]
  decide_cbv

theorem control : ∃ f, File.open output places.startup = .ok f ∧
    f.view.access = layout.image.headers ∧ DriverOwesJoin.Layout ⟨program,places,f⟩ ∧
    Delivers .layout ⟨program,places,f⟩ ∧
    File.open output reversed.startup = .ok f ∧ (Case.mk program reversed f).apart = true ∧
    (Case.mk program reversed f).walked = false ∧ ¬ DriverOwesJoin.Layout ⟨program,reversed,f⟩ := by
  have run : Relr.Dynamic.Place.loads 4096 ⟨0x400000,0⟩ (DriverHeaderLoads.groups 4 words [code]) =
      some [ro,rx] := by decide +kernel
  obtain ⟨f,ok,_,_⟩ := (image.reader run).opened 0
  have found : resolve program chosen places 0 = some 0x401131 := by cbv
  obtain ⟨rows,h⟩ := DriverLayoutBundle.ofOpen (c := ⟨program,places,f⟩)
    (old := old) (ws := stores) (a := 0) fits stable (laid f) (ranges f) symbol bound
    (fun addr e => by rw [found] at e; cases e; exact header) rfl image rfl run
    (by simp [DriverLoadPages.Ordinary,code]) (by decide +kernel) ok
  obtain ⟨apart,failed⟩ := bad f
  exact ⟨f,ok,rows,h,h.delivers,ok,apart,failed,fun no => Bool.false_ne_true (failed.symm.trans no.walked)⟩

#print axioms control
end LinkReference.Equivalence.DriverLayoutBundle.Controls
