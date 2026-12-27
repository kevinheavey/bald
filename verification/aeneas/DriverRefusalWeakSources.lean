import DriverRefusalWeakProvider

/-! Account for the entire final table. A definition without an
input occurrence has one of the three GNU image-bound spellings. -/
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
namespace LinkReference.Equivalence.DriverRefusalWeak
open DriverProductionRefusal DriverDiagClosed
open bald_resolve_walk (Inputs Contents places spelling nameAt)
open bald_resolve_assign (Tabled At Three)
open Relr.Elf.Objects (FileInfo)
open bald_undefined_diagnose DriverDiagLive
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {α δ ρ σ : Type} [SharedTypes.Foreign α] [bald_undefined_diagnose.Foreign δ]
  [bald_resolve_walk.Foreign ρ] [bald_resolve_assign.Foreign σ]
  {p : BaldStage.Program α} {j : Job δ}
open bald_input_types (GlobalId)
variable {b : Batch ρ p} {f i : Nat} {z : ElfRow}


open DriverGnuDomain.MissingPair

def Image (p : BaldStage.Program α) (id : GlobalId) :=
  ∃ u n, p.binding.globals[(show Std.U32 from id).val]? = some u ∧ Spells u n ∧ Three n ∧
    u.def = .LinkerDefined ∧ u.rank = 3#u8

open private occurrence from BindVisits in
theorem Tables.sources (t : Tables σ b j)
    (within : ∀ sh k h, b.shown sh k = some h → sh < 16) {id : GlobalId} {g}
    (hit : j.res.globals.val[(show Std.U32 from id).val]? = some g) :
    Image p id ∨ ∃ s, Nonempty (Occurs j.res j.args id s) := by
  let i := (show Std.U32 from id).val
  obtain ⟨u,slot,_,_,_,_⟩ := t.same.globals _ _ hit
  have inside : i < t.after.length := by
    rw [← t.carried.size]; exact (List.getElem?_eq_some_iff.mp slot).1
  have row := List.getElem?_eq_getElem inside
  let n := t.spell t.after[i].name
  have num := (t.done.tabled n i).mpr ⟨_,row,rfl⟩
  by_cases own : Three n
  · obtain ⟨_,found,tag,rank⟩ := t.done.own rfl _ own
    rw [At,num,Option.bind_some] at found
    cases Option.some.inj (found.symm.trans row)
    obtain ⟨d,r,_,text⟩ := t.carried.global _ _ _ row slot
    exact .inl ⟨u,n,slot,text,own,by rw [d,tag]; rfl,r.trans rank⟩
  obtain ⟨a,old⟩ := t.previous _ _ num own
  obtain ⟨k,get,atA⟩ := Option.bind_eq_some_iff.mp old
  have equal := Option.some.inj ((t.done.numbers _ _ get).symm.trans num)
  subst k
  obtain ⟨_,atB,nm⟩ := (t.tabled n i).mp get
  cases Option.some.inj (atB.symm.trans atA)
  obtain ⟨sh,k,h,eq,hg⟩ := t.joined.all _ a atA
  have lt := within _ _ _ hg
  obtain ⟨_,slot',_,_,sp,_⟩ := t.joined.placed _ _ _ hg
  rw [← eq] at slot'
  cases Option.some.inj (slot'.symm.trans atA)
  obtain ⟨q,place,_,bytes⟩ := (b.job _ lt).reached.called _ _ hg
  obtain ⟨f,mem,spot⟩ := List.mem_flatMap.mp place
  have ltF := List.mem_range.mp mem
  obtain ⟨_,z,src,glob,_,text⟩ := occurrence (b.occurs _ lt) ltF spot
  obtain ⟨id',s,o,_,_,_,_,num'⟩ := t.slot ⟨ltF,src,glob⟩
  rw [← text,← bytes,← sp,nm] at num'
  have same : id = id' := UScalar.eq_of_val_eq (Option.some.inj (get.symm.trans num'))
  exact .inr ⟨s,by rw [same]; exact ⟨o⟩⟩

theorem Pair.sources (x : Pair b) (t : Tables σ b j)
    (within : ∀ sh k h, b.shown sh k = some h → sh < 16)
    (id : GlobalId) g (hit : j.res.globals.val[(show Std.U32 from id).val]? = some g)
    (defined : g.rank ≠ 0#u8 ∨ g.def ≠ .WeakUndef) :
    Image p id ∨ ∃ s, Nonempty (Occurs j.res j.args id s) ∧ s.st_shndx ≠ 0#u16 := by
  rcases t.sources within hit with im | ⟨s,⟨o⟩⟩
  · exact .inl im
  · exact .inr ⟨s,⟨o⟩,x.provider t id g hit defined o⟩

#print axioms Tables.sources
#print axioms Pair.sources
end LinkReference.Equivalence.DriverRefusalWeak
