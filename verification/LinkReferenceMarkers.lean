import LinkReferenceAttributes

/-! A named NONE relocation contributes a symbol dependency to the
collector. It has no field in the image. -/
namespace LinkReference
open LinkResolve LinkObjects LinkPlan Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096

variable {inputs : List ByteArray} {p : Part} {idx pos : Nat} {b : ByteArray} {f : FileInfo}
  {s : Section} {sym : Relr.Elf.Objects.Symbol} {m : Ref}

def markerRef (idx index : Nat) (sym : Relr.Elf.Objects.Symbol) : Ref :=
  ⟨if sym.binding = 0 then localKey idx index else key sym.name,weakZero sym⟩

/-- The offset, symbol index and input symbol are read directly from
the object. The addend does not participate in reachability. -/
def Marker (idx : Nat) (b : ByteArray) (f : FileInfo) (s : Section) (pos : Nat)
    (sym : Relr.Elf.Objects.Symbol) (m : Ref) :=
  let index := number b (pos+12) 4
  Rela b f s pos ∧ number b (pos+8) 4 = 0 ∧ number b pos 8 ≤ s.size ∧
    index ≠ 0 ∧ f.symbols[index]? = some sym ∧ m = markerRef idx index sym

private theorem marker_read (ok : readMarker idx b f pos = .ok m) :
    ∃ sym, f.symbols[number b (pos+12) 4]? = some sym ∧
      m = markerRef idx (number b (pos+12) 4) sym := by
  dsimp only [readMarker] at ok
  split at ok <;> try contradiction
  rename_i sym found
  obtain ⟨k,read,done⟩ := bind_read ok
  simp only [pure,Except.pure,Except.ok.injEq] at done
  exact ⟨sym,found,by rw [← done,row_key read]; rfl⟩

theorem marker_iff (src : Origin inputs p idx b f s) (init : p.zeroFill = false) :
    m ∈ p.block.markers ↔ ∃ pos sym, Marker idx b f s pos sym m := by
  obtain ⟨_,_,_,_,rows⟩ := exact_rows src init
  have read := (attributes src).markers
  constructor
  · intro h
    obtain ⟨pos,hp,ok⟩ := (read_map read m).mp h
    obtain ⟨sym,slot,same⟩ := marker_read ok
    simp only [markerPositions,markersIn,List.mem_filter,skipRow,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq,bne_iff_ne] at hp
    exact ⟨pos,sym,(rows.1 pos).mp hp.1,hp.2.1.1,hp.2.1.2,hp.2.2,slot,same⟩
  · rintro ⟨pos,sym,rel,code,limit,nz,slot,rfl⟩
    have hp : pos ∈ markerPositions b f s := by
      simp [markerPositions,markersIn, (rows.1 pos).mpr rel, skipRow, code, limit, nz]
    obtain ⟨m,mem,ok⟩ := read_all read pos hp
    obtain ⟨_,found,same⟩ := marker_read ok
    cases slot.symm.trans found
    exact same ▸ mem

/-- Any surviving section defining the target stays in the image
whenever the referring section does, even under section GC. -/
theorem marker_kept {r : Request} {j : Job} {d : Defn} {target : Block}
    (ok : prepare r = .ok j) (active : p ∈ j.parts)
    (src : Origin inputs p idx b f s) (init : p.zeroFill = false)
    (row : Marker idx b f s pos sym m)
    (win : lookup j.source.input m.key = some d)
    (survives : target ∈ selected j.source) (same : d.sectionId = target.id) :
    target ∈ j.parts.map Part.block := by
  obtain ⟨_,_,parts,_⟩ := prepared ok
  rw [← lookup_oracle] at parts
  rw [parts]
  exact kept_marker (parts ▸ List.mem_map.mpr ⟨p,active,rfl⟩)
    survives ((marker_iff src init).mpr ⟨pos,sym,row⟩) win same

end LinkReference
