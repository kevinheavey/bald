import DriverRawGroupsSections

/-! Follow the scan and comdat_tables in the same successful object_file
call. GroupsOf retains only the groups, while table_source alone forgets
which scan produced the IDs. Here the empty scan also identifies the
order, sentinel array and cache signatures. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse.DriverRawGroups
open LinkReference.Equivalence.DriverGnuDomain
open bald_input_parse_groups
open bald_input_types (SectionId)
variable {σ : Type} [Foreign σ] [Calls σ]

theorem empty (o : Object (σ := σ)) (ids : Slice SectionId) (record : Bool)
    (none_ : ids.val = []) :
    ∃ ct, comdat_tables o ids record = ok (.Ok ct) ∧ ct.groups.val = [] ∧
      ct.order.val = [] ∧ ct.offsets.val = List.replicate 17 0#u32 ∧ ct.signatures.val = [] := by
  have eq : ids = (Std.Array.empty _).to_slice := Slice.ext _ _ (by simp [none_,Std.Array.empty])
  rw [eq]
  simp [comdat_tables,lift,Std.Array.empty,bald_input_types.COMDAT_OFFSETS_ZERO]

/-- Physical header fields and the three published fields of the real Rust
object. The cache and the optional precomputed globals are unrestricted. -/
structure ResultFields (a : bald_input_types.ObjectFile (σ := σ)) : Prop where
  sections : ∀ x ∈ a.sections.val, x.sh_type.val ≠ 17 ∧ x.sh_flags.val.testBit 31 = false
  groups : a.comdat_groups.val = []
  order : a.comdat_order.val = []
  offsets : a.comdat_offsets.val = List.replicate 17 0#u32

set_option maxHeartbeats 1500000 in
theorem parsed (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {a}
    (reg : regular (bytes d.val) = true) (gnu : options.lld = false)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) :
    ResultFields a := by
  unfold object_file at run
  peel run with b _b
  skip run with _b
  peel run with owner _owner
  peel run with hashing _hash
  peel run with keys _keys
  peel run with r parse
  pass run with hs e
  subst e
  have headers := headers_ok layouts (directory reg).1 parse
  have one : OneExtra hs.sections.val := by
    intro i j x y hx _ kind _
    exact ((physical reg headers hx).2.1 kind).elim
  peel run with probe _probe
  peel run with r scan_
  obtain ⟨r,hs'⟩ := r
  pass run with walk e
  subst e
  cases walk with
  | Lto => cases same run
  | Unaligned => cases same run
  | Object scan =>
    obtain ⟨⟨l,eq,repair⟩,seen,_⟩ := scan_ok one scan_
    subst eq
    obtain ⟨clear,nil⟩ := scanned reg headers repair seen
    replace run := (tested run).resolve_left fun ⟨yes,_⟩ => by rw [gnu] at yes; cases yes
    obtain ⟨_,run⟩ := run
    peel run with r _tables
    pass run with t e
    peel run with slim _slim
    peel run with r _r
    pass run with v e
    peel run with r _relocs
    pass run with p e
    peel run with sf _sf
    peel run with i _i
    peel run with r _r
    pass run with dec e
    iterate 9 peel run with x _x
    peel run with r listed
    pass run with ct e
    subst e
    have fields {o : Object (σ := σ)} {record ct}
        (call : comdat_tables o (alloc.vec.Vec.deref scan.groups) record = ok (.Ok ct)) :
        ct.groups.val = [] ∧ ct.order.val = [] ∧ ct.offsets.val = List.replicate 17 0#u32 := by
      obtain ⟨other,h,g,k,z,_⟩ := empty o (alloc.vec.Vec.deref scan.groups) record
        (by simpa [alloc.vec.Vec.deref] using nil)
      cases same (call.symm.trans h)
      exact ⟨g,k,z⟩
    obtain ⟨groups,order,offsets⟩ := fields listed
    peel run with r _r
    pass run with c e
    repeat peel run with x _x
    cases same run
    exact ⟨clear,groups,order,offsets⟩

#print axioms empty
#print axioms parsed
end bald_input_parse.DriverRawGroups
