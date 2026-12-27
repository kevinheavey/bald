import DriverBindTablesRows
import DriverReadJoinSnapshots

/-! Exercise a nonempty GNU batch and change the two inputs to the
fast-path decisions independently. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace LinkReference.Equivalence.DriverBindTables.Controls
open DriverProductionCarry (Kept)
open DriverReadJoin (sampleReader contracts ready)
open DriverUnifiedScope (snapshot)
open DriverPositiveExample.PC (first files)
open Relr.Elf.Objects (readInfoAs)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem startRow : ∃ f s, readInfoAs 8 1 first = .ok f ∧
    f.symbols[1]? = some s ∧ s.sect = 1 ∧ s.name = [95,115,116,97,114,116] := by
  have checked : (match readInfoAs 8 1 first with
      | .ok f => f.symbols[1]?.any fun s => s.sect == 1 && s.name == [95,115,116,97,114,116]
      | .error _ => false) = true := by decide +kernel
  split at checked
  · rename_i f h
    cases e : f.symbols[1]? with
    | none => simp [e] at checked
    | some s => exact ⟨f,s,h,e,by simpa [e] using checked⟩
  · contradiction

/-- The caller has a real _start definition. Show its exact visit,
the second object and both mask entries, before any winner has run. -/
theorem caller (wide : System.Platform.numBits = 64) (par : bald_par.Par)
    (origin : Nat → bald_output_apply_types.bald_input_origin.Origin →
      bald_output_apply_types.bald_input_origin.Origin)
    (settings : LinkReference.Command.State → BaldStage.Settings)
    (i : BaldStage.Inner) (tail : LinkRoutes.Calls ((inner i).types (Kept Sample.World))) :
    ∃ us u v x, Joined (sampleReader par origin) settings i tail files true ["a.o","b.o"] us ∧
      us.val = [u,v] ∧ (walk us).discarded.val = [none,none] ∧
      (walkFile u).symbols.val[1]? = some x ∧ x.st_shndx.val ≠ 0 ∧
      ∀ leaves, bald_resolve_walk.lost (walkFile u) (bald_resolve_walk.maskOf (walk us) 0)
        leaves 1 = false := by
  have := Sample.quiet
  have := Sample.quiet_tables
  have := Sample.quiet_classes
  obtain ⟨us,h⟩ := gnu (strip := true) (sampleReader par origin) settings i tail (contracts wide par origin)
    (DriverUnifiedScope.raw (DriverUnifiedScope.inhabited .caller)) (ready .caller)
  obtain ⟨f,s,read,row,home,_⟩ := startRow
  obtain ⟨u,x,file,_,slot,_,nz,_,live⟩ :=
    h.retained (n := 0) (by decide) (b := first) rfl read row (by omega)
  obtain ⟨raw,batch,val⟩ := h.batch
  have len : us.val.length = 2 := by
    rw [val,List.length_map]
    exact (DriverProductionRoot.expand_iff.mp batch.run).1
  have pair : ∃ v, us.val = [u,v] := by
    generalize us.val = l at len file ⊢
    match l with
    | [] | [_] | _::_::_::_ => simp at len
    | [a,b] => simp at file; exact ⟨b,by rw [file]⟩
  obtain ⟨v,eq⟩ := pair
  exact ⟨us,u,v,x,h,eq,by simp [walk,DriverPassKeep.fast,DriverProductionCarry.across,len],
    slot,nz,live⟩

variable {σ : Type} [Foreign σ]

/-- A non-COMDAT group also disables the no-group branch. -/
def grouped (u : Object σ) : Object σ :=
  let g : bald_output_apply_types.bald_input_types.ComdatGroup :=
    ⟨0#u64,Slice.from [1#u32] (by simp; scalar_tac),0#u32,0#u8,false⟩
  {u with file := {u.file with comdat_groups := Slice.from [g] (by simp; scalar_tac)}}

theorem slow (u : Object σ) : masks [grouped u] = none := by
  have fits : [grouped u].length ≤ Std.Usize.max := by simp; scalar_tac
  rw [masks,dite_eq_left fits]
  simp [ungrouped,grouped,groupFile,DriverProductionCarry.across]

/-- Change the flag of the physical header and run the same Rust closure
used in the positive exclusion theorem. -/
theorem excluded (v : WalkFile σ) (s : bald_resolve_walk.bald_elf_abi.Shdr) :
    let changed := {v with sections := Slice.from [{s with sh_flags := 0x80000006#u64}] (by simp; scalar_tac)}
    test changed.sections 0#u32 = ok true := by
  intro changed
  rw [test_eq (v := changed) (id := 0#u32)
    (s := {s with sh_flags := 0x80000006#u64}) (by simp [changed])]
  change ok ((0x80000006#u64 : Std.U64).val.testBit 31) = ok true
  rw [UScalar.ofNatCore_val_eq]
  rfl

#print axioms caller
#print axioms slow
#print axioms excluded
end LinkReference.Equivalence.DriverBindTables.Controls
