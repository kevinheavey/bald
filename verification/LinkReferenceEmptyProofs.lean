import LinkReferenceEmptyAudit
import LinkReferenceBoundaryProofs
import LinkReferenceVisibility

/-! Recover the selected input inventory and the common value of
both endpoints without relying on the candidate's symbol values. -/
namespace LinkReference.EmptyArrays
open LinkObjects LinkPlan LinkResolve Relr.Elf Boundaries
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

variable {r : Request} {p : Plan} {loadMap : Job → List Program} {z : Spec}

private theorem inventory {i : Input} {parts : List Part} {s : Boundaries.Symbol}
    (mem : s ∈ available r i parts) (eq : s.kind = .empty z) :
    s = emptySymbol z ∧ r.options.script = none ∧ z.anchor = r.arrayAnchor ∧
    z.offset = offset (SectionBounds.surviving i parts) z.family r.arrayAnchor ∧
    ∀ part ∈ SectionBounds.surviving i parts, LinkArrays.family part.name ≠ some z.family := by
  rcases List.mem_append.mp mem with regular | extra
  · have plain : names.all (fun x => !(marker? x).isSome) := by decide
    have no := List.all_eq_true.mp plain s (List.mem_filter.mp regular).1
    simp [marker?,eq] at no
  rcases List.mem_append.mp extra with iplt | arrays
  · have kind : s.kind = .iplt r.arrayAnchor := by
      unfold ipltSymbols at iplt
      split at iplt
      · simp at iplt
      rcases List.mem_cons.mp iplt with h | h
      · rw [h]; rfl
      · rw [List.mem_singleton.mp h]; rfl
    rw [kind] at eq
    cases eq
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp arrays
  cases show t = z from Boundaries.Kind.empty.inj eq
  unfold candidates at m
  split at m
  · simp at m
  rename_i none
  obtain ⟨k,selected,found⟩ := List.mem_flatMap.mp m
  obtain ⟨stop,_,rfl⟩ := List.mem_map.mp found
  refine ⟨rfl,by simpa using none,rfl,rfl,?_⟩
  simpa [absent] using (List.mem_filter.mp selected).2

/-- Synthesize only a demanded, unprovided boundary of an absent
family. The file slots agree with ordinary archive selection. -/
theorem supplied (ok : resolveWith r loadMap = .ok p) {s : Boundaries.Symbol} (m : s ∈ p.supplied)
    (eq : s.kind = .empty z) :
    s = emptySymbol z ∧ r.options.script = none ∧ z.anchor = r.arrayAnchor ∧
    ∃ ms i parts absolute, r.members = .ok ms ∧
      decodeWith r.regular ms r.options .reference = .ok (i,parts,absolute) ∧
      (select p.job.source.input).map Object.fileSlot = (select i).map Object.fileSlot ∧
      lookup i (key s.name.bytes) = none ∧
      (∃ ref ∈ (select i).flatMap Object.refs, ref.key = key s.name.bytes) ∧
      z.offset = offset (SectionBounds.surviving i parts) z.family r.arrayAnchor ∧
      ∀ part ∈ SectionBounds.surviving i parts, LinkArrays.family part.name ≠ some z.family := by
  obtain ⟨ms,i,ps,abs,read,input,same,member,missing,used⟩ := (winnerWith ok m).1
  obtain ⟨name,script,anchor,offset,empty⟩ := inventory member eq
  exact ⟨name,script,anchor,ms,i,ps,abs,read,input,same,missing,used,offset,empty⟩

theorem equal (ok : resolveWith r loadMap = .ok p) {t : Spec}
    (left : emptySymbol z ∈ p.supplied) (right : emptySymbol t ∈ p.supplied)
    (same : z.family = t.family) (ps : List Program) :
    value ps z = value ps t := by
  obtain ⟨_,_,za,_,_,_,_,mz,iz,_,_,_,offZ,_⟩ := supplied ok left (z := z) rfl
  obtain ⟨_,_,ta,_,_,_,_,mt,it,_,_,_,offT,_⟩ := supplied ok right (z := t) rfl
  rw [mz] at mt
  cases mt
  rw [iz] at it
  cases it
  simp only [value,za,ta,offZ,offT,same]

theorem hidden (ok : resolveWith r loadMap = .ok p) (m : emptySymbol z ∈ p.supplied) :
    p.job.options.privateMarker z.name.bytes := by
  obtain ⟨ps,parsed,_⟩ := resolvedWith ok
  rw [options_eq parsed,LinkOptions.privateMarker,Bool.and_eq_true]
  refine ⟨List.any_eq_true.mpr ⟨⟨z.name,[]⟩,List.mem_append_left _ (List.mem_filterMap.mpr
    ⟨emptySymbol z,m,rfl⟩),beq_iff_eq.mpr rfl⟩,?_⟩
  change (LinkArrays.boundary (z.family.marker z.stop) || LinkReserved.iplt (z.family.marker z.stop)) = true
  cases z.family <;> cases z.stop <;> decide

theorem published (ok : resolve r none = .ok p) {b : ByteArray} (file : Executable p.job b)
    (m : emptySymbol z ∈ p.supplied) :
    let t := outputTables p.job
    ∃ i sym, Relr.Elf.Objects.readInfoAs 8 2 b = .ok t.decoded ∧ t.decoded.symbols[i]? = some sym ∧
      t.firstGlobal ≤ i ∧ sym.name = z.family.marker z.stop ∧ sym.sect = inputAbs ∧
      sym.value = value (loads b) z ∧ sym.size = 0 ∧ number b (t.st.start+i*24+5) 1 = 2 := by
  obtain ⟨_,parsed,_⟩ := resolved ok
  obtain ⟨i,sym,read,slot,global,name,sect,addr,size⟩ := Boundaries.published ok file m
  refine ⟨i,sym,read,slot,global,name,sect,addr,size,(visibility_byte parsed file slot global).1.mpr
    (.inr ?_)⟩
  rw [name]
  exact (Bool.or_eq_true ..).mpr (.inl (hidden ok m))

theorem audited {b : ByteArray} {l : Layout} {stripped : Bool} (ok : audit r b stripped = .ok l) :
    Entities.audit r b stripped = .ok l ∨
    Entities.audit {r with arrayAnchor := .data} b stripped = .ok l ∨
    Entities.audit {r with arrayAnchor := .header} b stripped = .ok l ∨
    (Entities.audit {r with arrayAnchor := .afterInit} b stripped = .ok l ∧
      ∃ p, Boundaries.resolve {r with arrayAnchor := .afterInit} (some (loads b)) = .ok p ∧
        startsAtText p.job p.supplied b l) := by
  unfold audit at ok
  split at ok
  · cases ok
    exact .inl (by assumption)
  split at ok <;> try contradiction
  split at ok
  · cases ok
    exact .inr (.inl (by assumption))
  split at ok
  · cases ok
    exact .inr (.inr (.inl (by assumption)))
  split at ok <;> try contradiction
  rename_i applied
  cases ok
  obtain ⟨p,read,more⟩ := bind_read applied
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,check,more⟩ := bind_read more
  obtain ⟨_,placed,last⟩ := bind_read more
  cases last
  exact .inr (.inr (.inr ⟨check,p,read,checked placed⟩))

end LinkReference.EmptyArrays
