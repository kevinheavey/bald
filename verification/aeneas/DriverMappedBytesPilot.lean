import DriverMappedBytes
import DriverMapSettledCases

/-! Nonvacuity of the measurement-to-map bridge at the PC file
coordinates, dropping the empty BSS host. No segment or ownership claim. -/
open Aeneas Aeneas.Std Result
namespace DriverMappedBytes.Pilot
open DriverProductionExtent LinkRoutes
open DriverMapSettled.Cases (ops contract)

private def text : SectionNames.Section :=
  ⟨.from [46#u8,116#u8,101#u8,120#u8,116#u8] (by scalar_tac),6#u64,1#u32,none,
    1#u64,9#u64,0#u64,0x401000#u64,0x401000#u64,4096#u64,0#u16,0#u16,0#u8,false,0#u8,0#u8⟩

private def data : SectionNames.Section :=
  ⟨.from [46#u8,100#u8,97#u8,116#u8,97#u8] (by scalar_tac),3#u64,1#u32,none,
    1#u64,2#u64,0#u64,0x402000#u64,0x402000#u64,8192#u64,0#u16,0#u16,0#u8,false,0#u8,0#u8⟩

private def stage (o : SectionNames.Section) :
    bald_output_apply_types.bald_layout_merge_types.OutputSection :=
  ⟨o.name,o.flags,o.sh_type,none,o.align,o.size,o.entsize,o.addr,o.lma,o.offset,
    o.rank,o.mbind_node,0#u8,false,0#u8,0#u8⟩

private def addr : BaldStage.Addresses :=
  ⟨[stage text, stage data],[],4096,none,none,0,8194,fun _ _ => 0,0x401000⟩

private def pc (strip : Bool) : Request :=
  {tail := {arch := .X86_64, lld := false, dynamic_tables := none, plt_relocations := none,
            outsecs := .from [text,data] (by scalar_tac), order := .from [0#u32,1#u32] (by scalar_tac),
            emit_relocs := Slice.new _, link_order_targets := Slice.new _,
            verneed_count := 0#usize, verdef_count := 0#usize},
   dataEnd := 8194#u64, strip, locals := 1, globals := 1, localGlobals := 0,
   localNames := [3], globalNames := [4]}

private theorem ready (strip : Bool) : (pc strip).Ready addr := by
  refine ⟨⟨rfl,by cases strip <;> decide,?_,by cases strip <;> decide,?_,?_,?_⟩,Nat.le_refl _,?_,?_⟩
  · change 0 + 0 ≤ _
    scalar_tac
  · cases strip <;> decide
  · have low : (pc strip).budget ≤ 9000 := by cases strip <;> decide
    exact low.trans (by scalar_tac)
  · cases strip <;> decide
  · intro i hi
    change i ∈ [0#u32,1#u32] at hi
    simp at hi
    rcases hi with rfl|rfl <;> cases strip <;> decide
  · intro i hi o found _
    change i ∈ [0#u32,1#u32] at hi
    change [text,data][SectionRows.number i]? = some o at found
    simp at hi
    rcases hi with rfl|rfl
    · change some text = some o at found
      cases found
      exact ⟨stage text,rfl,rfl,rfl,by cases strip <;> decide⟩
    · change some data = some o at found
      cases found
      exact ⟨stage data,rfl,rfl,rfl,by cases strip <;> decide⟩

theorem live (strip : Bool) :
    ∃ z names, run (pc strip) = ok z ∧ extent (pc strip) = some z.size.val ∧
      ∃ h : DriverMapSettled.Fits (source (pc strip) z names 11#u64),
        bytes (DriverMapSettled.run _ h (ops .live) ()) =
          DriverFreshZeros.mapped (zeros z.size.val).size z.size.val [] ∧
        (returned (zeros z.size.val) [] true).complete z.tables.symtab_off.val z.size.val
          [(4096,1)] [(8193,2)] = some (write (zeros z.size.val) [(4096,1),(8193,2)]) := by
  obtain ⟨z,names,call,_,len,_,_,fit,size,off⟩ :=
    DriverMappedBytes.measured (ready strip) rfl (.inr rfl) rfl
      (by unfold DriverMappedBytes.budget; cases strip <;> decide) 11#u64
  obtain ⟨_,_,_,_,view,_,done⟩ := whole size (contract .live) rfl
    (disk := zeros z.size.val) rfl (mem := zeros z.size.val) rfl rfl
  rw [off] at done
  exact ⟨z,names,call,len,fit,view,done [(4096,1)] [(8193,2)]⟩

#print axioms live
end DriverMappedBytes.Pilot
