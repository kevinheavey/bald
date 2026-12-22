import LinkReferenceBoundaryProofs
import LinkReferenceVisibility
import LinkReferenceWinners

/-! The static profile has no IFUNC winners. Its synthesized IPLT
relocation bounds are hidden, point to one address, and cover no rows. -/
namespace LinkReference.Iplt
open LinkObjects LinkResolve Relr.Elf Boundaries
set_option maxRecDepth 4096

variable {r : Request} {j : Job} {p : Plan} {loadMap : Job → List Program}

/-- Catalogue-only resolvers in unselected archive members do not
participate. A definition used by the static job cannot name an IFUNC. -/
theorem no_resolver (ok : prepare r = .ok j) {k : Nat} {d : Defn}
    (win : lookup j.source.input k = some d) : d.kind ≠ 10 := by
  rcases (winner_origin ok win).2 with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,_,sym,_,_,_,_,_,yes,bounds,_,rfl⟩ |
    ⟨_,_,rfl⟩
  · exact Nat.zero_ne_add_one _
  · have small := (bounds.2 yes).2.1
    unfold AllowedType at small
    simp only [fromSymbol]
    split <;> omega
  · exact (by decide : (1 : Nat) ≠ 10)

theorem hidden (ok : resolveWith r loadMap = .ok p) {stop : Bool}
    (m : ipltSymbol r.arrayAnchor stop ∈ p.supplied) :
    p.job.options.privateMarker (ipltSymbol r.arrayAnchor stop).name.bytes := by
  obtain ⟨ps,parsed,_⟩ := resolvedWith ok
  rw [options_eq parsed,LinkOptions.privateMarker,Bool.and_eq_true]
  refine ⟨List.any_eq_true.mpr ⟨⟨(ipltSymbol r.arrayAnchor stop).name,[]⟩,List.mem_append_left _
    (List.mem_filterMap.mpr ⟨_,m,by cases stop <;> rfl⟩),beq_iff_eq.mpr rfl⟩,?_⟩
  cases stop <;> rfl

def Row (j : Job) (b : ByteArray) (name : List Nat) (addr : Nat) :=
  let t := outputTables j
  ∃ i sym, Relr.Elf.Objects.readInfoAs 8 2 b = .ok t.decoded ∧ t.decoded.symbols[i]? = some sym ∧
    t.firstGlobal ≤ i ∧ sym.name = name ∧ sym.sect = inputAbs ∧ sym.value = addr ∧
    sym.size = 0 ∧ number b (t.st.start+i*24+5) 1 = 2

theorem published (ok : resolve r none = .ok p) {b : ByteArray} (file : Executable p.job b)
    {stop : Bool} (m : ipltSymbol r.arrayAnchor stop ∈ p.supplied) :
    Row p.job b (ipltSymbol r.arrayAnchor stop).name.bytes (value (loads b) (.iplt r.arrayAnchor)) := by
  obtain ⟨_,parsed,_⟩ := resolved ok
  obtain ⟨i,sym,read,slot,global,name,sect,addr,size⟩ := Boundaries.published ok file m
  refine ⟨i,sym,read,slot,global,name,sect,?_,size,(visibility_byte parsed file slot global).1.mpr
    (.inr ?_)⟩
  · cases stop <;> exact addr
  · rw [name]
    exact (Bool.or_eq_true ..).mpr (.inl (hidden ok m))

theorem empty_range (ok : resolve r none = .ok p) {b : ByteArray} (file : Executable p.job b)
    (first : ipltSymbol r.arrayAnchor false ∈ p.supplied)
    (last : ipltSymbol r.arrayAnchor true ∈ p.supplied) :
    ∃ a, Row p.job b (LinkReserved.ascii "__rela_iplt_start") a ∧
      Row p.job b (LinkReserved.ascii "__rela_iplt_end") a :=
  ⟨_,published ok file first,published ok file last⟩

end LinkReference.Iplt
