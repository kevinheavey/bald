import LinkDispatchSize

/-! An ordinary x86-64 SIZE site in a static link. -/
open Aeneas Aeneas.Std Result Direct
open Direct.bald_output_apply_types Direct.bald_input_types Direct.bald_resolve_types Direct.bald_layout_placement
namespace LinkReference.Dispatch.Sizes
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.concreteInstances false

variable {o : ObjectFile} {id : InputSymbolId} {z : Std.U64}
  {l : RelocationLayout} {sec : SectionId} {r : Resolution}

structure Site (l : RelocationLayout) (o : ObjectFile) (sec : SectionId) : Prop where
  arch : l.arch = .X86_64
  shared : l.shared = false
  lld : l.lld = false
  dynamic : l.dynamic = none
  empty : l.deletions.map.size = 0
  header : ∃ h, o.sections.val[(index sec).val]? = some h

private theorem allocated : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
  unfold bald_elf_types.SHF_ALLOC
  rfl

private theorem family : bald_elf_types.Arch.impl.is_x86_family .X86_64 = ok true := by
  simp [bald_elf_types.Arch.impl.is_x86_family,bald_elf_types.Arch.impl.is_x86_64]

theorem below {a b : Std.Usize} (lt : a < b) : Usize.checked_sub a b = none := by
  have h := Usize.checked_sub_bv_spec a b
  cases e : Usize.checked_sub a b with
  | none => rfl
  | some z =>
    rw [e] at h
    have le := h.1
    simp at lt
    omega

variable [op : Calls]

theorem noLoader {ds : Deletions} {fs : Slice ObjectFile} (alloc : Bool)
    (read : bald_reloc.symbol_size fs o r id (some ds) = ok z) :
    bald_reloc.size_in_place fs o r none ds alloc id = ok (some z) := by
  cases alloc <;>
    simp [bald_reloc.size_in_place,core.option.Option.is_some_and,core.bool.Bool.then,
      bald_reloc.size_in_place.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64.call_once,read]

theorem localSite (s : Site l o sec) (hit : Entry o id z) (lt : index id.sym < o.first_global) :
    RelocationLayout.impl.size_in_place l o r sec id = ok (some z) := by
  have read := localSize (fs := l.files) (r := r) hit s.empty lt
  have sub := below lt
  obtain ⟨row,found⟩ := s.header
  simp [index] at found sub
  simp [RelocationLayout.impl.size_in_place,SectionId.impl.index,Slice.index_usize,
    found,allocated,s.arch,family,SymbolId.impl.index,sub,s.dynamic,
    core.option.Option.as_ref,core.option.Option.map,lift,noLoader _ read]

omit op in
private theorem dynamicFlag : bald_reloc_scan.GF_DYNAMIC = ok 8#u8 := by
  unfold bald_reloc_scan.GF_DYNAMIC
  rfl

omit op in
private theorem baseFlag : bald_reloc_scan.GF_BASE_REL = ok 4#u8 := by
  unfold bald_reloc_scan.GF_BASE_REL
  rfl

omit op in
private theorem staticFlag : bald_reloc_scan.GF_STATIC_SIZE = ok 64#u8 := by
  unfold bald_reloc_scan.GF_STATIC_SIZE
  rfl

structure Ordinary (l : RelocationLayout) (gi : GlobalId) : Prop where
  flags : ∃ f, l.global_flags.val[(index gi).val]? = some f ∧
    f.val &&& 64 = 0

theorem globalSite {gi : GlobalId} {g : Global}
    (s : Site l o sec) (hit : Row o r id gi g) (winner : Winner l.files r gi g.def z)
    (aliases : r.defsym_aliases.val = []) (normal : Ordinary l gi) :
    RelocationLayout.impl.size_in_place l o r sec id = ok (some z) := by
  have read := globalSize hit winner s.empty aliases
  obtain ⟨i,sub,pos⟩ := offset hit
  have checked : Usize.checked_sub (index id.sym) o.first_global = some i := by
    unfold Usize.checked_sub core.num.checked_sub_UScalar
    rw [sub]
    rfl
  obtain ⟨row,ids,atId⟩ := hit.ids
  have get := hit.winner
  obtain ⟨header,found⟩ := s.header
  obtain ⟨f,flags,stat⟩ := normal.flags
  simp [index] at ids atId pos get checked found flags
  simp [RelocationLayout.impl.size_in_place,SectionId.impl.index,Slice.index_usize,found,
    allocated,s.arch,family,bald_elf_types.Arch.impl.is_x86_64,SymbolId.impl.index,checked,
    FileId.impl.index,alloc.vec.Vec.index_usize,ids,pos,core.slice.Slice.get,atId,
    GlobalId.impl.index,flags,s.lld,s.shared,dynamicFlag,baseFlag,staticFlag,stat,Global.impl.visibility,
    get,s.dynamic,core.option.Option.as_ref,core.option.Option.map,lift,noLoader _ read,read]

/-- The data used by SIZE relocations. The evidence is about table
entries and their IDs. It does not assume the result of either Rust
size function. -/
inductive Tables [ops : Calls] (l : RelocationLayout) (o : ObjectFile) (r : Resolution)
    (id : InputSymbolId) (z : Std.U64) : Prop
  | fromLocal : index id.sym < o.first_global → Entry o id z → Tables l o r id z
  | fromGlobal {gi g} : Row o r id gi g → @Winner ops l.files r gi g.def z →
      r.defsym_aliases.val = [] → Ordinary l gi → Tables l o r id z

theorem selected (s : Site l o sec) (tables : Tables l o r id z) :
    RelocationLayout.impl.size_in_place l o r sec id = ok (some z) := by
  cases tables with
  | fromLocal lt sym => exact localSite s sym lt
  | fromGlobal row win aliases normal => exact globalSite s row win aliases normal

end LinkReference.Dispatch.Sizes
