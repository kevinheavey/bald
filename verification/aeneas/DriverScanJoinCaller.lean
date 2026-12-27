import DriverScanJoinControls

/-! Check both selected branches and count a real parser row. The
global map uses symbol two minus first_global, exactly as globalAt. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanJoinCaller
open DriverScanJoinControls DriverPositiveExample DriverReadJoin DriverScanJoin DriverScanSeeds
open DriverProductionSlots DriverScanTargetsDispatch
open Scan.Static bald_layout_placement bald_reloc_records
open DriverProductionRoot.Bald (stamp)
open Relr.Elf.Objects (readInfoAs FileInfo)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem observed {f : FileInfo} (read : readInfoAs 8 1 PC.first = .ok f)
    {v : BaldStage.Parsed World} (got : BaldStage.Reads v PC.first f) :
    f.sections.size = 8 ∧ v.file.first_global.val = 1 ∧
    ∃ s d r, f.sections[1]? = some s ∧ f.sections[3]? = some d ∧
      s.flags = 6 ∧ s.kind = 1 ∧ d.flags = 3 ∧
      Edited.rowsFor PC.first f s = some [r] ∧ (r : LinkCrel.Record).code = 2 ∧
      r.symbol = 2 ∧ Edited.rowsFor PC.first f d = some [] := by
  have h := sample
  rw [read] at h
  simp only [Except.toOption,Option.bind_some,shape,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.some.injEq,Prod.mk.injEq,List.length_eq_zero_iff] at h
  obtain ⟨s,hs,d,hd,rs,atS,ds,atD,x,hx,y,hy,size,flags,kind,other,map,empty,ordered,local_,one⟩ := h
  have lo := (got.globals ordered 0 x hx).mp local_
  have hi : ¬ 1 < v.file.first_global.val := fun big => by
    have zero := (got.globals ordered 1 y hy).mpr big
    omega
  obtain ⟨r,rest,rfl,eq,nil⟩ := List.map_eq_cons_iff.mp map
  simp only [List.map_eq_nil_iff] at nil
  cases nil
  cases empty
  exact ⟨size,by omega,s,d,r,hs,hd,flags,kind,other,atS,(Prod.mk.inj eq).1,(Prod.mk.inj eq).2,atD⟩

theorem unallocated (v : BaldStage.Parsed World) : ¬ Picks (program v) (stage 0#u64) 0 1 := by
  rintro ⟨_,r,id,out,head,_,atRow,which,found,_,both⟩
  have same : r = ⟨first,7#u64⟩ := Option.some.inj atRow.symm
  subst r
  obtain ⟨_,_,_,decoded,_,_⟩ :=
    DriverScanTargets.decode (placed 0#u64 1 ⟨first,7#u64⟩ rfl) (by decide) (by decide)
  have zero : id = 0#u32 := by
    have eq : id = ~~~first := by simpa using which.symm.trans decoded
    rw [eq]; decide
  subst id
  have flags : out.flags = 0#u64 := by cases found; rfl
  apply both
  rw [flags]
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val_and]
  change 0 &&& _ &&& 2 = (0 : Nat)
  simp

theorem pick {v : BaldStage.Parsed World} {f : FileInfo} (got : BaldStage.Reads v PC.first f)
    {i : Nat} {sec : Relr.Elf.Objects.Section} (here : f.sections[i]? = some sec)
    (which : i = 1 ∧ sec.flags = 6 ∨ i = 3 ∧ sec.flags = 3) :
    Picks (program v) (stage 6#u64) 0 i := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp here
  have small : i < v.file.sections.val.length := by rw [got.sections.length_eq]; simpa using lt
  have same : BaldStage.SameSection v.file.sections.val[i] sec := by
    simpa [eq] using (List.forall₂_iff_get.mp got.sections).2 i small (by simpa using lt)
  have flags := same.flags
  rcases which with ⟨rfl,is⟩ | ⟨rfl,is⟩
  · have row : (stage 6#u64).placements 0 1 = some ⟨first,7#u64⟩ := rfl
    obtain ⟨_,_,_,decoded,_,_⟩ := DriverScanTargets.decode (placed _ _ _ row) (by decide) (by decide)
    refine ⟨v,_,_,DriverScanTargetsControls.output,_,rfl,row,decoded,rfl,List.getElem?_eq_getElem small,?_⟩
    rw [show v.file.sections.val[1].sh_flags = 6#u64 from UScalar.eq_of_val_eq (flags.trans is)]
    decide
  · have row : (stage 6#u64).placements 0 3 = some ⟨4294967294#u32,5#u64⟩ := rfl
    obtain ⟨_,_,_,decoded,_,_⟩ := DriverScanTargets.decode (placed _ _ _ row) (by decide) (by decide)
    refine ⟨v,_,_,{DriverScanTargetsControls.output with flags := 3#u64},_,rfl,row,decoded,rfl,
      List.getElem?_eq_getElem small,?_⟩
    rw [show v.file.sections.val[3].sh_flags = 3#u64 from UScalar.eq_of_val_eq (flags.trans is)]
    decide

#print axioms observed
#print axioms unallocated
#print axioms pick
end LinkReference.Equivalence.DriverScanJoinCaller
