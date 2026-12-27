import DriverRefusalWeakTables

/-! Reconstruct the diagnostic occurrence and invert every alias of
its ID through the same global-suffix numbering. -/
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

def Ordered (b : Batch ρ p) := ∀ a < b.inputs.files.val.length, LinkObjects.orderedBindings (b.infos a) = true

namespace Tables
variable (t : Tables σ b j)

theorem slot (h : b.AtRow f i z) :
    ∃ id sym, ∃ (o : Occurs j.res j.args id sym),
      o.file = f ∧ o.index.val = i ∧ sym.st_info.val = z.info ∧
      (z.sect = 0 ↔ sym.st_shndx = 0#u16) ∧ t.look t.initial z.name = some (show Std.U32 from id).val := by
  have lt := b.small z.name
  have occ := b.occurs _ lt
  obtain ⟨q,place,fq,iq,sp⟩ := place_of occ h.1 h.2.1 h.2.2 rfl
  have job := (b.job _ lt).reached
  obtain ⟨_,all⟩ := job.steps
  rcases all (nameAt (b.on (b.route z.name)) q) with ⟨no,_⟩ | ⟨g,_,_,hg,_⟩
  · exact absurd rfl (no _ place)
  obtain ⟨a',ha,_,_,text,_⟩ := t.joined.placed _ _ _ hg
  obtain ⟨w,mem,num,read⟩ := job.called _ _ hg
  have named := (text.trans read).trans (((occ.numbers w mem q place).mp num).trans sp)
  have found := (t.tabled z.name _).mpr ⟨a',ha,named⟩
  have vf := List.getElem?_eq_getElem h.1
  obtain ⟨u,_,uf,reads,c,zero⟩ := b.rows lt h.1 vf
  obtain ⟨x,hx,readx⟩ := bald_resolve_walk.reading reads c h.2.1
  obtain ⟨external,ids,id,atIds,cell,val⟩ := t.carried.number _ lt q place u (by rw [fq]; exact uf)
  rw [fq] at atIds
  rw [iq] at external cell
  rw [← t.same.numbers,List.getElem?_map] at atIds
  obtain ⟨row,hr,rfl⟩ := Option.map_eq_some_iff.mp atIds
  have inside : f < j.args.files.val.length := by rw [t.same.files,b.sizes]; exact h.1
  have hf := List.getElem?_eq_getElem inside
  obtain ⟨u',hu,_,first,symbols,_⟩ := t.same.slot _ _ hf
  cases Option.some.inj (hu.symm.trans uf)
  rw [first] at external cell
  have lt32 : i < 2^32 := lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp h.2.1).1 (by
    have d := b.direct _ lt
    obtain ⟨_,_,_,_,_,_,small,_⟩ := d.together.file f f _ (by rw [d.slots,List.getElem?_range (b.sizes.symm ▸ h.1)]) vf
    exact small)
  let ix : Std.U32 := ⟨BitVec.ofNat 32 i⟩
  have ixEq : ix.val = i := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt lt32)
  have sx : j.args.files.val[f].symbols.val[ix.val]? = some (symbol (bald_resolve_walk.sym x)) := by
    rw [← symbols,c.symbols,List.getElem?_map,List.getElem?_map,ixEq,hx]; rfl
  refine ⟨id,symbol (bald_resolve_walk.sym x),⟨f,_,hf,ix,sx,by rw [ixEq]; exact external,row,hr,?_⟩,
    rfl,ixEq,readx.info,zero _ _ _ hx h.2.1,?_⟩
  · rw [ixEq]; exact cell
  · rw [val]; exact found

theorem origin (ordered : Ordered b) {id sym} (o : Occurs j.res j.args id sym) :
    ∃ z, b.AtRow o.file o.index.val z ∧ sym.st_info.val = z.info ∧
      (z.sect = 0 ↔ sym.st_shndx = 0#u16) ∧ t.look t.initial z.name = some (show Std.U32 from id).val := by
  have hf := (List.getElem?_eq_some_iff.mp o.atFile).1
  rw [t.same.files,b.sizes] at hf
  obtain ⟨u,_,uf,reads,_⟩ := b.rows (sh := 0) (by decide) hf (List.getElem?_eq_getElem hf)
  obtain ⟨_,hu,_,first,symbols,_⟩ := t.same.slot _ _ o.atFile
  cases Option.some.inj (hu.symm.trans uf)
  have hi := (List.getElem?_eq_some_iff.mp o.atSymbol).1
  rw [← symbols,List.length_map,reads.symbols.1] at hi
  have hz := Array.getElem?_eq_getElem hi
  have global := (reads.globals (ordered _ hf) _ _ hz).not.mpr
    (Nat.not_lt.mpr (by rw [first]; exact o.external))
  have row : b.AtRow _ _ _ := ⟨hf,hz,global⟩
  obtain ⟨id',s,⟨f,obj,hf',ix,hx,_,r,hr,cell⟩,file,index,info,zero,found⟩ := t.slot row
  simp only at file index
  subst f
  cases Option.some.inj (hf'.symm.trans o.atFile)
  cases Option.some.inj (hr.symm.trans o.atRow)
  rw [index] at hx cell
  cases Option.some.inj (hx.symm.trans o.atSymbol)
  cases Option.some.inj (cell.symm.trans o.maps)
  exact ⟨_,row,info,zero,found⟩

#print axioms slot
#print axioms origin
end Tables
end LinkReference.Equivalence.DriverRefusalWeak
