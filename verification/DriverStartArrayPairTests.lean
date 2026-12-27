import DriverStartArrayPairLayout
import DriverStaticTableJoinTests
import LinkEvaluate

/-! Exercise Layout.make and ofLayout on the populated static reader fixture.
The two init pointers reverse input order. The finalizers tie by priority. -/
namespace SystemLink.Meaning.DriverStartArrayPair.Tests
open DriverStaticTableJoin.Tests DriverCtorOrder Stages.DriverBaseIndex

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
set_option cbv.maxSteps 20000000

private def program : Selection :=
  { DriverCtorOrder.Tests.program with
    link := ⟨{globals := #["__preinit_array_start","__preinit_array_end","__init_array_start",
      "__init_array_end","__fini_array_start","__fini_array_end","__rela_iplt_start",
      "__rela_iplt_end"].map fun n => {name := n,owner := .layout true}},#[]⟩ }

private def sections : Array OutputSection :=
  #[{name := ".init_array",kind := 14,flags := 3,region := .sealed,align := 8,stride := 8,
     addr := 0x400078,offset := 120,size := 16,pieces := #[(1,0),(0,8)]},
    {name := ".fini_array",kind := 15,flags := 3,region := .sealed,align := 8,stride := 8,
     addr := 0x400088,offset := 136,size := 16,pieces := #[(2,0),(3,8)]},
    {name := ".rela.plt",kind := 4,flags := 2,region := .constant,align := 8,stride := 24,
     addr := 0x400158,offset := 344,size := 24}]

attribute [local cbv_eval] Std.HashMap.getElem?_emptyWithCapacity Std.HashMap.getElem?_insert
  Std.HashMap.contains_insert Std.HashMap.contains_emptyWithCapacity

/-- The production collector gives exactly these two piece lists before
the fixture assigns the section addresses. -/
theorem collected :
    (SystemLink.collect program.plan).toOption.map (fun ss =>
      ss.toList.map fun s => (s.name,s.pieces,s.size)) =
      some [(".init_array",#[(1,0),(0,8)],16),(".fini_array",#[(2,0),(3,8)],16)] := by
  decide_cbv

private def indexedLayout : SystemLink.Layout :=
  SystemLink.Layout.make program.plan 0x400000 64 sections
    #[⟨1,5,0,0x400000,368,368,4096,0x400000⟩,⟨1,6,4096,0x401000,0,8,4096,0x401000⟩] 1

private def x : Image := { (default : Image) with plan := program.plan, layout := indexedLayout }
private def bytes := image 37 0
private def atFile (f : File) : Case := ⟨program,ofLayout x program f.view bytes,f⟩
private def c := atFile good.file

private theorem distinct : ((List.range c.program.atoms.size).map (key c.program)).Nodup := by
  decide +kernel

attribute [local cbv_opaque] good ofLayout bytes

private theorem initOrder : ordered c "init_array" = [1,0] := by decide_cbv

-- Evaluate Layout.make once for the three constructor blocks.
private theorem blocks :
    x.layout.atoms = #[0x400080,0x400078,0x400088,0x400090] ∧
    x.layout.addr ".init_array" = 0x400078 ∧
    x.layout.size ".init_array" = 8*(inputs c "init_array").length ∧
    x.layout.addr ".preinit_array" = 0 ∧
    x.layout.size ".preinit_array" = 8*(inputs c "preinit_array").length ∧
    x.layout.addr ".fini_array" = 0x400088 ∧
    x.layout.size ".fini_array" = 8*(inputs c "fini_array").length := by decide_cbv

private theorem offsets : x.layout.atoms = #[0x400080,0x400078,0x400088,0x400090] := blocks.1

private theorem initAddr : x.layout.addr ".init_array" = 0x400078 := blocks.2.1

private theorem initBlock : Block x c "init_array" := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,by decide +kernel,by decide +kernel,?_⟩
  · exact blocks.2.2.1
  · change x.layout.addr ".init_array" % 8 = 0
    rw [initAddr]
  · rw [initOrder,offsets]
    have addr : x.layout.addr ("." ++ "init_array") = 0x400078 := initAddr
    rw [addr]
    decide +kernel

private theorem initLayout : Layout c "init_array" 0x400078 := by
  have h := initBlock.layout (p := program) (v := good.view) (b := bytes) rfl rfl distinct
    (by kernel_rfl) (.inr (.inl rfl))
  rw [show x.layout.addr ("." ++ "init_array") = 0x400078 from initAddr] at h
  exact h

private theorem arraysPlaced : DriverCtorOrder.Arrays c := by
  obtain ⟨_,_,_,preAddr,preSize,finiAddr,finiSize⟩ := blocks
  have pre : Block x c "preinit_array" := by
    refine ⟨by decide +kernel,by decide +kernel,?_,?_,by decide +kernel,by decide +kernel,?_⟩
    · exact preSize
    · change x.layout.addr ".preinit_array" % 8 = 0
      rw [preAddr]
    · rw [show ordered c "preinit_array" = [] by decide_cbv]
      simp
  have fini : Block x c "fini_array" := by
    refine ⟨by decide +kernel,by decide +kernel,?_,?_,by decide +kernel,by decide +kernel,?_⟩
    · exact finiSize
    · change x.layout.addr ".fini_array" % 8 = 0
      rw [finiAddr]
    · have addr : x.layout.addr ("." ++ "fini_array") = 0x400088 := finiAddr
      rw [offsets,addr,show ordered c "fini_array" = [2,3] by decide_cbv]
      decide +kernel
  exact ⟨(pre.layout (p := program) (v := good.view) (b := bytes) rfl rfl distinct
    (by kernel_rfl) (.inl rfl)).covered,initLayout.covered,
    (fini.layout (p := program) (v := good.view) (b := bytes) rfl rfl distinct
      (by kernel_rfl) (.inr (.inr rfl))).covered⟩

private theorem second : 1 < (Short.loads bytes).length := by decide +kernel

private theorem rows : DriverStartupWords.Rows bytes 0x400158 0x400170 := by
  intro off mapped i lt
  have pos : Relr.Mapping.mapRange ((Short.headers bytes).map Short.Header.segment)
      bytes.size 0x400158 (0x400170-0x400158) = some 344 := by decide +kernel
  cases mapped.symm.trans pos
  change i < 1 at lt
  have : i = 0 := by omega
  subst i
  exact ⟨by decide +kernel,_,List.getElem_mem second,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

private theorem read : File.open bytes c.places.startup = .ok c.file := by
  change File.open bytes x.startup = _
  rw [show x.startup = some (0x400158,0x400170) by decide_cbv]
  exact DriverStaticTableJoin.Tests.witness.1

theorem populated : File.open bytes c.places.startup = .ok c.file ∧ Pair c ∧
    c.view.entries = [⟨0x401000,37,0,0x400150⟩] ∧
    c.parts (fun d => outputName d.name == ".init_array") = some [(1,0x400078),(0,0x400080)] := by
  refine ⟨read,?_,DriverStaticTableJoin.Tests.witness.2.1,?_⟩
  · refine fromImage (x := x) (p := program) (v := good.view) rfl rfl rfl (by kernel_rfl)
      read (by decide +kernel) (by decide +kernel) (.inr arraysPlaced) ?_
    intro _
    refine ⟨by decide +kernel,by decide +kernel,?_⟩
    rw [show x.layout.addr ".rela.plt" = 0x400158 by decide_cbv,
      show x.layout.stop ".rela.plt" = 0x400170 by decide_cbv]
    exact rows
  · have h := initLayout.placed.parts_eq
    rw [initOrder] at h
    have pos := initLayout.base
    rw [initOrder] at pos
    have a := pos 0 (by decide)
    have b := pos 1 (by decide)
    simp only [List.getElem_cons_zero,List.getElem_cons_succ] at a b
    simp only [List.map_cons,List.map_nil,part,a,b] at h
    exact h

private def target (i : Nat) := Short.num (c.data i).data 0 8

theorem contents :
    pointers c 0x400078 2 = (ordered c "init_array").map (fun i => some (target i)) ∧
    pointers c 0x400078 2 = [some 0x4000a1,some 0x4000a2] := by
  have pos := initLayout.base
  rw [initOrder] at pos
  have h : pointers c 0x400078 2 = (ordered c "init_array").map (fun i => some (target i)) := by
    rw [← show (inputs c "init_array").length = 2 by decide +kernel]
    apply initLayout.copied
    intro i mem addr hit
    have two : inputs c "init_array" = [0,1] := by decide +kernel
    rw [two,List.mem_cons,List.mem_singleton] at mem
    rw [show c.bytes = bytes from LinkReference.Equivalence.File.open_bytes read]
    rcases mem with rfl | rfl
    · cases hit.symm.trans (pos 1 (by decide))
      exact ⟨128,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · cases hit.symm.trans (pos 0 (by decide))
      exact ⟨120,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact ⟨h,by rw [h,initOrder]; decide +kernel⟩

private def inspect (b : ByteArray) (swap := false) : Option (List (Option Nat) × Bool × Bool) := do
  let layout := if swap then { indexedLayout with atoms := indexedLayout.atoms.swapIfInBounds 0 1 }
    else indexedLayout
  let x := { x with layout }
  let f ← (File.open b x.startup).toOption
  let t : Case := ⟨program,ofLayout x program f.view b,f⟩
  return (pointers t 0x400078 2,t.startsAndStops,t.applied)

-- Reverse the atom placements without touching either the bytes or the IPLT.
#guard inspect bytes true == some ([some 0x4000a1,some 0x4000a2],false,true)
-- Alter only the low byte of the first pointer. Layout checks still pass.
#guard inspect (bytes.set! 120 0xa2) == some ([some 0x4000a2,some 0x4000a2],true,true)
-- A RELATIVE record keeps both pointers and the constructor order intact.
#guard inspect (image 8 0) == some ([some 0x4000a1,some 0x4000a2],true,false)

#print axioms collected
#print axioms populated
#print axioms contents
end SystemLink.Meaning.DriverStartArrayPair.Tests
