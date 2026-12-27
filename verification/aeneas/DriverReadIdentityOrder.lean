import GroupTables
import GroupShards

/-! Follow the two arrays that GroupsOf does not retain, from the sorter
through the group reader and the final object constructor. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_input_parse.DriverReadIdentity
open bald_input_parse_groups
open bald_input_types (SectionId)
variable {σ : Type} [Foreign σ] [Calls σ]

set_option maxHeartbeats 1000000 in
/-- The same call supplies the group list, the permutation and its boundaries. -/
theorem table_source {par storage options} {nm : Str} {d : Slice Std.U8} {a}
    (gnu : options.lld = false)
    (h : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) :
    ∃ (o : Object (σ := σ)), ∃ ids record ct, o.storage = storage ∧ o.headers.sections = a.sections ∧
      comdat_tables o ids record = ok (.Ok ct) ∧ a.comdat_groups = ct.groups ∧
      a.comdat_order = ct.order ∧ a.comdat_offsets = ct.offsets := by
  unfold object_file at h
  peel h with b _b
  skip h with _b
  peel h with owner _owner
  peel h with hashing _hash
  peel h with keys _keys
  peel h with r _parse
  pass h with hs e
  peel h with probe _probe
  peel h with r _scan
  obtain ⟨r,hs'⟩ := r
  pass h with walk e
  cases walk with
  | Lto => cases same h
  | Unaligned => cases same h
  | Object scan =>
    replace h := (tested h).resolve_left fun ⟨yes,_⟩ => by rw [gnu] at yes; cases yes
    obtain ⟨_,h⟩ := h
    peel h with r _tables
    pass h with t e
    peel h with slim _slim
    peel h with r _r
    pass h with v e
    peel h with r _relocs
    pass h with p e
    peel h with sf _sf
    peel h with i _i
    peel h with r _r
    pass h with dec e
    iterate 9 peel h with x _x
    peel h with r listed
    pass h with ct e
    subst e
    peel h with r _r
    pass h with c e
    repeat peel h with x _x
    cases same h
    exact ⟨_,_,_,ct,rfl,rfl,listed,rfl,rfl,rfl⟩

/-- The shard bound comes from reading each row, even when the reference
does not ask for its signature. The empty path uses the static zero array. -/
theorem tables_order (ids_ : Ids σ) {o : Object (σ := σ)} {ids : Slice SectionId} {record ct}
    (validation : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) o.storage = ok false)
    (few : o.headers.sections.val.length < 2^32)
    (count : ct.groups.val.length < 2^32)
    (h : comdat_tables o ids record = ok (.Ok ct)) :
    ∀ sh < 16, ∃ start stop, ct.offsets.val[sh]? = some start ∧ ct.offsets.val[sh+1]? = some stop ∧
      start.val ≤ stop.val ∧ stop.val ≤ ct.order.val.length ∧
      ((ct.order.val.take stop.val).drop start.val).map (·.val) =
        (List.range ct.groups.val.length).filter fun k => (ct.groups.val[k]?).any fun g => g.shard.val == sh := by
  have small : ∀ g ∈ ct.groups.val, g.shard.val < 16 := by
    intro g mem
    rcases comdats_read validation h with ⟨_,empty⟩ | ⟨_,_,_,_,_,each⟩
    · simp [empty] at mem
    obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨len,paired⟩ := List.forall₂_iff_get.mp each
    obtain ⟨_,_,_,call⟩ := paired j (by omega) lt
    obtain ⟨_,_,_,_,_,_,saved⟩ := read_group_ok ids_ few call
    have := saved.shard
    simp only [List.get_eq_getElem] at this
    omega
  unfold comdat_tables at h
  peel h with b _empty
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  · peel h with s e
    peel h with s1 e1
    peel h with s2 e2
    cases same h
    cases same e
    cases same e1
    cases same e2
    intro sh lt
    refine ⟨0#u32,0#u32,?_,?_,le_rfl,Nat.zero_le _,?_⟩
    · simp only [bald_input_types.COMDAT_OFFSETS_ZERO,Array.make_val]
      interval_cases sh <;> rfl
    · simp only [bald_input_types.COMDAT_OFFSETS_ZERO,Array.make_val]
      interval_cases sh <;> rfl
    · rfl
  · peel h with lld _flag
    peel h with r _places
    obtain ⟨ps,words⟩ := r
    peel h with kept _copied
    peel h with r _run
    pass h with gs e
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    · peel h with r _rows
      pass h with rows e
      peel h with r sorted
      obtain ⟨order,offsets⟩ := r
      cases same h
      exact sharded small count sorted
    · peel h with r _rows
      peel h with r sorted
      obtain ⟨order,offsets⟩ := r
      cases same h
      exact sharded small count sorted

#print axioms table_source
#print axioms tables_order
end bald_input_parse.DriverReadIdentity
