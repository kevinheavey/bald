import DriverEntrySymbol

/-! A single RX load, with four bytes before the piece and one before
_start in the piece. Changing the low byte to point at the section start
still opens, but fails the entry condition. -/
namespace DriverEntrySymbol.Examples
open SystemLink SystemLink.Meaning SystemLink.Stages LinkRoutes
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 10000000

private def text : Contribution :=
  {index := 1,name := ".text",kind := 1,flags := 6,align := 1,size := 4,stride := 0,link := 0,
   data := ⟨#[0x90,0x90,0xeb,0xfe]⟩,relocs := #[]}

private def obj : ObjectFile :=
  {(default : ObjectFile) with
    path := "start.o",machine := .x86,sections := #[default,text],
    symbols := #[default,{
      name := "_start",binding := 1,kind := 2,visibility := 0,
      location := .inside 1,value := 1,size := 3}]}

private def program : Selection :=
  {options := {fixed := true},atoms := #[⟨0,text⟩],named := {0},
   link := {bases := #[1],source := {
     files := #[obj],names := #[#[none,some 0]],
     globals := #[{name := "_start",owner := .regular 0 1,regular := true,strong := true}],
     index := {("_start",0)}}}}

private def chosen : Chosen :=
  {files := [("start.o",0)],homes := {("_start",.inside ("start.o",0) 1 1)},
   kept := {(("start.o",0),1)}}

private def input : LayoutInput := .of program (chosen.keeps program) false [] []
private def layout : LayoutResult :=
  {rooms := #[{name := ".text",size := 8,align := 1,code := true}],
   pieces := [⟨.of program 0,0,4⟩],seats := [],names := [],
   image := {
     places := #[⟨0x400078,120,8⟩],headers := [(⟨1,0,0x400000,128,128⟩,5,4096)],
     finish := 128,pointer := 0}}

private def places : Places :=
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
  ⟨by simp [program,Std.HashMap.singleton_eq_insert],rfl,rfl,0,1,rfl,strong⟩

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
    apply List.all_eq_true.mp
    cbv
  · dsimp only
    decide +kernel

-- ELF64 header with a deliberately stale e_entry, then one PT_LOAD.
private def old : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0, 0,0,0,0,0,0,0,0,
  2,0,62,0,1,0,0,0, 255,255,255,255,255,255,255,255,
  64,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,
  0,0,0,0,64,0,56,0, 1,0,64,0,0,0,0,0,
  1,0,0,0,5,0,0,0, 0,0,0,0,0,0,0,0,
  0,0,64,0,0,0,0,0, 0,0,64,0,0,0,0,0,
  128,0,0,0,0,0,0,0, 128,0,0,0,0,0,0,0,
  0,16,0,0,0,0,0,0, 0,0,0,0,0x90,0x90,0xeb,0xfe]⟩

private def stores (low : UInt8) : Stores :=
  [(31,0),(24,low),(25,0),(26,64),(18,62),(27,0),(28,0),(29,0),(30,0)]

private theorem header : WritesEntry (stores 125) 0x40007d := by
  intro i h
  have lt : i < 8 := h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [stores] <;> rfl

private theorem opens {b : ByteArray}
    (read : (View.read b .x86 places.startup).toOption.isSome = true) :
    ∃ f, File.open b places.startup = .ok f := by
  unfold File.open
  split
  · exact ⟨_,rfl⟩
  · rename_i e h
    rw [h] at read
    contradiction

private theorem good : (View.read (write old (stores 125)) .x86 places.startup).toOption.isSome = true := by decide +kernel
private theorem bad : (View.read (write old (stores 124)) .x86 places.startup).toOption.isSome = true := by decide +kernel

private theorem textBase (f : File) : places.base[(0,1)]? = some 0x40007c := by
  have h := laid f
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp (binding symbol bound fits).2.2
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  rw [← h.length] at lt
  change i < 1 at lt
  obtain rfl : i = 0 := by omega
  exact h.found (h.rowed at_ (s := ⟨.of program 0,0,4⟩) rfl)

theorem positive : ∃ f, File.open (write old (stores 125)) places.startup = .ok f ∧
    f.view.start = 0x40007d ∧ (Case.mk program places f).enters = true := by
  obtain ⟨f,ok⟩ := opens good
  have found : resolve program chosen places 0 = some 0x40007d := by
    simp [resolve,symbol.static,guard,(binding symbol bound fits).2.1,textBase f]
    rfl
  obtain ⟨⟨addr,lookup,_,start⟩,yes⟩ := DriverEntrySymbol.entry_point (c := ⟨program,places,f⟩) symbol bound fits (laid f)
    (old := old) (ws := stores 125)
    (fun addr h => by rw [found] at h; cases h; exact header) ok
  exact ⟨f,ok,start.trans (Option.some.inj (lookup.symm.trans found)),yes⟩

theorem wrongOffset : ∃ f, File.open (write old (stores 124)) places.startup = .ok f ∧
    (Case.mk program places f).enters = false := by
  obtain ⟨f,ok⟩ := opens bad
  refine ⟨f,ok,?_⟩
  have start := (opened ok).2
  have num : Relr.Elf.number (write old (stores 124)) 24 8 = 0x40007c := by decide +kernel
  have loc := (binding symbol bound fits).1
  unfold Case.enters
  simp only [Case.link,Case.options,symbol.entry,bound.lookup,Option.map_some,Case.place,loc,
    Case.begins,Case.home,Case.view,start,num,textBase f]
  rfl

#print axioms positive
#print axioms wrongOffset
end DriverEntrySymbol.Examples
