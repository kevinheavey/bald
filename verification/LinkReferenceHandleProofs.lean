import LinkReferenceBoundaryProofs
import LinkReferenceVisibility

/-! Recover a synthesized C++ handle, its visibility and the mapped
header address from the selected inputs and the completed file. -/
namespace LinkReference.Handle
open LinkObjects Relr.Elf Boundaries
set_option maxRecDepth 4096

theorem published {r : Request} {p : Plan} {b : ByteArray}
    (ok : resolve r none = .ok p) (file : Executable p.job b)
    (m : dsoHandle ∈ p.supplied) :
    let t := outputTables p.job
    Unresolved r p.job dsoHandle ∧
    ∃ i sym, Relr.Elf.Objects.readInfoAs 8 2 b = .ok t.decoded ∧ t.decoded.symbols[i]? = some sym ∧
      t.firstGlobal ≤ i ∧ sym.name = LinkReserved.ascii "__dso_handle" ∧ sym.sect = inputAbs ∧
      sym.value = value (loads b) .header ∧ sym.size = 0 ∧ number b (t.st.start+i*24+5) 1 = 2 := by
  obtain ⟨_,parsed,_⟩ := resolved ok
  obtain ⟨i,sym,read,slot,global,name,sect,addr,size⟩ := Boundaries.published ok file m
  refine ⟨(winner ok m).1,i,sym,read,slot,global,name,sect,addr,size,
    (visibility_byte parsed file slot global).1.mpr (.inr ((Bool.or_eq_true ..).mpr (.inr ?_)))⟩
  have yes : p.supplied.any (fun s => s.name.bytes == dsoHandle.name.bytes) :=
    List.any_eq_true.mpr ⟨dsoHandle,m,beq_iff_eq.mpr rfl⟩
  rw [options_eq parsed,name]
  simp [supply,yes]

end LinkReference.Handle
