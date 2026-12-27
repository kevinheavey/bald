import DriverProductionRetryScan
import ScanHeardWitness

/-! A nonempty PC32 table through the section and file calls. Supply
the input section directly, as visit does after the table lookup. -/
open Aeneas Aeneas.Std Result
namespace DriverProductionRetry.Witness
open ScanHeardWitness (file demands_ some_ Toy)
open bald_reloc_scan_loop

local instance : Foreign Unit := ⟨Unit⟩

private def nil {T : Type} : alloc.vec.Vec T := .from [] (by simp)

private def blank : demands.Demands (σ := Unit) :=
  ⟨none,nil,none,false,false,nil,none,nil,nil,false,false,false,false,nil,none,()⟩

private def pc : SharedTypes.bald_elf_abi.Rela := ⟨3#u64,8589934594#u64,(-4)#i64⟩

private def input : PC.Input :=
  ⟨1#usize,ScanHeardWitness.text 1,.Full (some_ [pc])⟩

private theorem loaded : PC.Loaded file input := by
  refine ⟨⟨ScanHeardWitness.header 1#u32 6#u64 16#u64,rfl,by decide⟩,?_⟩
  intro i r get
  have at_ := ScanHeardWitness.got (l := some_ [pc]) get
  rw [some_,Slice.from_val] at at_
  have h := List.mem_of_getElem? at_
  rw [List.mem_singleton] at h
  subst r
  rfl

theorem collected : ∃ s, demands.Demands.finish blank = ok s ∧ Collected [s] [false] := by
  obtain ⟨t,made,_⟩ := Scan.Classes.static_class false false
  let x : bald_reloc_scan_x86_64.X86 (σ := Toy) := ⟨0#u32,ScanHeardWitness.options,t⟩
  have raw : ∀ u ∈ [input], PC.Loaded file u := by simpa using loaded
  have run := PC.visited x false made file rfl rfl [input] raw demands_
  have chunk := Chunk.part x false made file rfl rfl [input] raw demands_ demands_ blank rfl run rfl
  obtain ⟨s,done_,valid,clear⟩ := finish chunk (by simp [ScanRepeats.Half,blank,nil])
  exact ⟨s,done_,by simp [clear],by simpa using valid⟩

#print axioms collected
end DriverProductionRetry.Witness
