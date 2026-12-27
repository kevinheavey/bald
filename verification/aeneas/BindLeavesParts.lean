import LiveSources
import LinkReferenceMoved
import LinkReferenceSpared

/-! For ordinary direct input sections, the reference reader makes a part exactly when
SHF_EXCLUDE is clear. The test is on the file-qualified section, independent of name lookup. -/
namespace BindLeaves
open LinkObjects LinkReference LinkResolve Relr.Elf.Objects
set_option maxRecDepth 8192

/-- Nonempty allocated data or code. Empty anchors and consumed notes have separate rules. -/
structure Ordinary (s : Section) : Prop where
  alloc : s.flags &&& 2 ≠ 0
  data : s.kind ≠ 7
  size : s.size ≠ 0

private theorem makes {idx b mode f md s r} (static : Targets.Static mode)
    (ok : readPart idx b mode f md s = .ok r) (ordinary : Ordinary s) (keep : excluded s = false) :
    ∃ p e, r = some (p,e) ∧ p.block.id = s.index + LinkIndex.stride * idx := by
  unfold readPart partFrom at ok
  rw [ite_eq_right (by simp [ordinary.alloc,ordinary.data,ordinary.size,keep])] at ok
  obtain ⟨name,_,next⟩ := bind_read ok
  have no : (mode == .certificate) = false := by rcases static with rfl | rfl <;> rfl
  rw [ite_eq_right (by simp [no])] at next
  obtain ⟨_,_,rest⟩ := bind_read next
  obtain ⟨_,_,rest⟩ := bind_read rest
  obtain ⟨_,_,done⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq] at done
  subst done
  exact ⟨_,_,rfl,rfl⟩

variable {reg : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : Input} {ps : List Part} {xs : List Absolute}
  {a : Nat} {b : ByteArray} {f : FileInfo} {s : Section}

private theorem present (static : Targets.Static mode) (decoded : decodeWith reg [] opt mode = .ok (i,ps,xs))
    (file : reg[a]? = some b) (read : readInfoAs 8 1 b = .ok f) (here : s ∈ f.sections.toList)
    (ordinary : Ordinary s) (keep : excluded s = false) : ∃ p ∈ ps, p.block.id = s.index + LinkIndex.stride * a := by
  obtain ⟨units,loaded,more⟩ := bind_read decoded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨rfl,rfl,rfl⟩ := assembled
  have mapped : reg.indexed.mapM (inputUnit (fun _ => true) mode) = .ok units := by
    simpa [loadUnits] using loaded
  obtain ⟨u,um,one⟩ := read_all mapped (a,b) (List.mk_mem_indexed_iff_getElem?.mpr file)
  change unitFile a b mode = .ok u at one
  obtain ⟨⟨unit,sizes⟩,readu,rest⟩ := bind_read one
  obtain ⟨_,_,h⟩ := bind_read rest
  change Except.ok (ε := String) unit = _ at h
  cases h
  obtain ⟨_,whole,rest⟩ := bind_read readu
  cases read.symm.trans whole
  obtain ⟨md,_,rest⟩ := bind_read rest
  obtain ⟨rows,parts,h⟩ := bind_read rest
  have same : (mode == .picRuntime) = false := by rcases static with rfl | rfl <;> rfl
  simp only [same,Bool.false_eq_true,ite_false,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨r,mr,made⟩ := read_all parts s here
  obtain ⟨p,e,rfl,id_⟩ := makes static made ordinary keep
  have mem : p ∈ (rows.filterMap id).map Prod.fst :=
    List.mem_map.mpr ⟨(p,e),List.mem_filterMap.mpr ⟨_,mr,rfl⟩,rfl⟩
  refine ⟨_,List.mem_append_left _ (List.mem_map_of_mem (a := p) (List.mem_flatMap.mpr ⟨_,um,mem⟩)),?_⟩
  exact id_

/-- Both directions include the assembly step, including synthetic COMMON storage. -/
theorem absent (static : Targets.Static mode) (decoded : decodeWith reg [] opt mode = .ok (i,ps,xs))
    (file : reg[a]? = some b) (read : readInfoAs 8 1 b = .ok f) (here : s ∈ f.sections.toList)
    (small : s.index < 2^32) (ordinary : Ordinary s) :
    excluded s = true ↔ ∀ p ∈ ps, p.block.id ≠ s.index + LinkIndex.stride * a := by
  constructor
  · intro gone p mem eq
    have fits : s.index < LinkIndex.stride := by unfold LinkIndex.stride; omega
    rcases BaldStage.Sources.part_source static decoded p mem with ⟨c,_,rfl⟩ | ⟨j,b',f',t,member,src⟩
    · simp only [commonPart,Common.defn] at eq
      have := (LinkIndex.unique (by unfold LinkIndex.stride LinkIndex.inputCommon; omega) fits).mp eq
      unfold LinkIndex.inputCommon at this
      omega
    · obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp src.here
      rw [Array.getElem?_toList] at at_
      have := Edited.read_sections src.read at_
      have := (Array.getElem?_eq_some_iff.mp at_).choose
      have := (tables src.read).2.1
      rw [src.id] at eq
      obtain ⟨rfl,same⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) fits).mp eq
      rw [List.append_nil,List.mk_mem_indexed_iff_getElem?] at member
      cases file.symm.trans member
      cases read.symm.trans src.read
      have equal := Edited.read_single read src.here here same
      simp [excluded,← equal,src.stays] at gone
  · intro missing
    cases h : excluded s with
    | true => rfl
    | false =>
      obtain ⟨p,mem,eq⟩ := present static decoded file read here ordinary h
      exact absurd eq (missing p mem)

#print axioms absent
end BindLeaves
