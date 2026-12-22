import LinkReferenceRows
import LinkReferenceWinners
import LinkReferenceRefinement

/-! The zero fallback for a weak declaration is a property of the actual
input record used by this relocation. It is never a synthetic definition. -/
namespace LinkReference
open LinkLayout LinkResolve LinkPlan LinkObjects Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {a : Site} {k : Nat}

theorem record_origin (ok : prepare r = .ok j) (live : a ∈ sites j.source (oracle j.source.input))
    (reloc : a.key ≠ none ∨ a.kind ≠ .literal) :
    ∃ ms p idx b f s pos, r.members = .ok ms ∧ p ∈ j.parts ∧
      Origin (r.regular ++ ms) p idx b f s ∧ Rela b f s pos ∧ RecordAt (LinkLegacy.destination b f s pos) idx b f p.block.id pos a := by
  obtain ⟨ms,archive,plan,_,origin⟩ := prepared ok
  obtain ⟨block,retained,member⟩ := List.mem_flatMap.mp live
  rw [← plan] at retained
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp retained
  rcases origin p mem with ⟨_,_,rfl⟩ | ⟨idx,b,f,s,src⟩
  · exact False.elim (List.not_mem_nil member)
  have init : p.zeroFill = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨_,_,_,_,_,_,ty,_,read⟩ := src
    simp only [h,ite_true] at ty
    simp only [sitesOf,readSites,ty,beq_self_eq_true,ite_true] at read
    obtain ⟨_,_,tail⟩ := bind_read read
    simp [pure,Except.pure] at tail
    simp [tail] at member
  obtain ⟨_,_,rs,all,rows⟩ := exact_rows src init
  rw [all] at member
  rcases List.mem_append.mp member with row | literal'
  · obtain ⟨pos,real,fields⟩ := rows.record row
    exact ⟨ms,p,idx,b,f,s,pos,archive,mem,src,real,fields⟩
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp literal'
  simp [literal] at reloc

theorem site_origin (ok : prepare r = .ok j) (live : a ∈ sites j.source (oracle j.source.input))
    (named : a.key = some k) :
    ∃ ms p idx b f s pos, r.members = .ok ms ∧ p ∈ j.parts ∧
      Origin (r.regular ++ ms) p idx b f s ∧ Rela b f s pos ∧ DenotesAt (LinkLegacy.destination b f s pos) idx b f p.block.id pos a := by
  obtain ⟨ms,p,idx,b,f,s,pos,archive,mem,src,real,fields⟩ :=
    record_origin ok live (.inl (by simp [named]))
  rcases fields with ⟨_,_,_,_,none,_⟩ | ⟨_,normal⟩
  · rw [none] at named
    contradiction
  exact ⟨ms,p,idx,b,f,s,pos,archive,mem,src,real,normal⟩

/-- Losing all candidates is permitted only for a weak, undefined
symbol at this very r_sym. Both PC-relative and absolute fields keep
their RELA addend and use the ABI zero input. -/
theorem missing_weak (ok : prepare r = .ok j) (file : Implements j l out)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (missing : lookup j.source.input k = none) :
    candidates j.source.input k = [] ∧
    ⟨k,false⟩ ∉ (select j.source.input).flatMap Object.refs ∧
    (∃ ms p idx b f s pos sym, r.members = .ok ms ∧ p ∈ j.parts ∧
      Origin (r.regular ++ ms) p idx b f s ∧ Tables b f ∧ Rela b f s pos ∧
      f.symbols[number b (pos+12) 4]? = some sym ∧ sym.binding = 2 ∧ sym.sect = 0 ∧
      sym.kind ≤ 2 ∧ LinkReserved.ordinary sym.name ∧
      k = key sym.name ∧ a.addend = signed64 (number b (pos+16) 8)) ∧
    memory out ((atId l a.owner).address + a.offset) a.kind.form.width =
      ((operand l 0 a).field 0).write.bytes.map some := by
  have absent := (lookup_missing _ _).mp missing
  rw [lookup_oracle] at missing
  have weak := (live_binding file.2 live named).2 missing
  refine ⟨absent,(file.2.missing live named missing).2,?_,?_⟩
  · obtain ⟨ms,p,idx,b,f,s,pos,archive,mem,src,real,sym,row,_,_,_,name,add,flags⟩ :=
      site_origin ok live named
    rw [flags] at weak
    simp only [weakZero,Bool.and_eq_true,beq_iff_eq] at weak
    obtain ⟨md,parsed,_⟩ := src.2.2.2.2.2.2.2.1
    have ordinary := ((declarations parsed).bounds _ sym row).1.resolve_left
      (by rw [weak.1.1]; decide)
    rw [name] at named
    exact ⟨ms,p,idx,b,f,s,pos,sym,archive,mem,src,tables src.2.1,real,row,
      weak.1.1,weak.1.2,ordinary.2.ordinary (by rw [weak.1.2]; decide),weak.2,by simpa [weak.1.1] using named.symm,add⟩
  · simpa [place,named,missing,operand,Operand.field,Field.width] using
      (loaded file (supported ok) live).2

end LinkReference
