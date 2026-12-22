import LinkReferenceWeak

/-! ELF symbol index zero supplies a numerical zero for both address
and size. This is independent of the winners for every named symbol. -/
namespace LinkReference
open LinkLayout LinkPlan LinkObjects Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {a : Site}

theorem zero_slot {idx b f o s pos} (decl : Declarations idx b f o) (use : Rela b f s pos) :
    f.symbols[0]? = some ⟨[],0,0,0,0,0⟩ ∧
      ∃ st, f.sections[f.table]? = some st ∧ number b st.start 4 = 0 := by
  rcases decl.zero with ⟨_,_,free⟩ | ⟨⟨name,sect,info,other,value,size⟩,slot,valid⟩
  · obtain ⟨_,t,mem,kind,_⟩ := use
    have clean := List.all_eq_true.mp free t mem
    simp [symbolIndependent,Section.relocations,kind] at clean
  simp only [nullEntry,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at valid
  obtain ⟨⟨⟨⟨⟨⟨st,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := valid
  refine ⟨slot,?_⟩
  cases h : f.sections[f.table]? <;> simp [h] at st ⊢
  exact st

theorem zero_origin (ok : prepare r = .ok j)
    (live : a ∈ sites j.source (oracle j.source.input))
    (reloc : a.kind ≠ .literal) (unnamed : a.key = none) :
    ∃ ms p idx b f s pos, r.members = .ok ms ∧ p ∈ j.parts ∧
      Origin (r.regular ++ ms) p idx b f s ∧ Tables b f ∧ Rela b f s pos ∧
      ZeroRow b p.block.id pos a ∧ f.symbols[0]? = some ⟨[],0,0,0,0,0⟩ ∧
      ∃ st, f.sections[f.table]? = some st ∧ number b st.start 4 = 0 := by
  obtain ⟨ms,p,idx,b,f,s,pos,archive,mem,src,real,fields⟩ := record_origin ok live (.inr reloc)
  rcases fields with row | ⟨_,_,_,_,_,_,named,_⟩
  · obtain ⟨_,parsed,_⟩ := src.2.2.2.2.2.2.2.1
    exact ⟨ms,p,idx,b,f,s,pos,archive,mem,src,tables src.2.1,real,row,zero_slot (declarations parsed) real⟩
  rw [unnamed] at named
  contradiction

theorem zero_bytes (ok : prepare r = .ok j) (file : Implements j l out)
    (live : a ∈ sites j.source (oracle j.source.input)) (unnamed : a.key = none) :
    let pos := (atId l a.owner).address + a.offset
    let base := match a.kind with
      | .pc8 | .pc16 | .pc32 | .pc64 | .plt32 => pos
      | _ => 0
    memory out pos a.kind.form.width =
      (Relr.octets a.kind.form.width (a.kind.form.bits (a.addend - base))).map some := by
  have stored := (loaded file (supported ok) live).2
  cases h : a.kind <;>
    simpa [place,unnamed,h,Field.write,Field.width,Field.expression,Field.base,
      Relr.FileHistory.word,Relr.order] using stored

theorem zero_store (ok : prepare r = .ok j) (file : Implements j l out)
    (live : a ∈ sites j.source (oracle j.source.input)) (unnamed : a.key = none) :
    ∃ p ∈ j.parts, p.block.id = a.owner ∧ a.offset + a.kind.form.width ≤ p.size ∧
      ∃ w, (operand l p.size a).encode 0 = some w ∧
      w.offset = (atId l a.owner).file + a.offset ∧ w.bytes.length = a.kind.form.width ∧
      memory out ((atId l a.owner).address + a.offset) w.bytes.length = w.bytes.map some := by
  obtain ⟨p,m,id,_,fit⟩ := (supported ok).2.2.2.2.2 a live
  let f := place l (oracle j.source.input) a
  have same : (operand l p.size a).field 0 = f := by
    simp [f,place,operand,Operand.field,unnamed]
  have valid : f.fits out.size := file.2.valid.1.1 _ (file.2.field live)
  have admits : a.kind.form.admit f.expression := ((Bool.and_eq_true _ _).mp valid).2
  refine ⟨p,m,id,fit,f.write,?_,rfl,Field.length _,?_⟩
  · simp only [Operand.encode,same]
    change (if a.kind.form.admit f.expression &&
      decide (a.offset + a.kind.form.width ≤ p.size) then some f.write else none) = _
    simp [admits,fit]
  · rw [Field.length]
    exact (loaded file (supported ok) live).2

end LinkReference
