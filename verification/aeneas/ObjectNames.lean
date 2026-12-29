import GroupTables

/-! The hashes of an object's names, wherever they come from, and the rows
that the parser gives to a relink cache. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Relr.Elf.Objects (readInfoAs)
open bald_elf_abi (Sym)
open bald_input_parse_groups
open bald_input_types (SectionId)
variable {σ : Type} [Foreign σ] [Calls σ] {τ : Type} [bald_output_apply_types.Foreign τ]

/-- The rows for binding names belong to the names that the reference reads, with or without a relink cache and an archive scan. In LLD mode
this is about objects without versions in their names, as in `object_file_reads_any`. -/
theorem object_file_names_any {look : BaldStage.Lookup} (layouts : Layouts σ) {par storage options} {nm : Str}
    {d : Slice Std.U8} {a f} {u : BaldStage.Parsed τ} (mode : options.lld = true → a.versioned_globals = false) (law : ∀ keys, KeysOf (σ := σ) storage keys → Names look keys)
    (cache : CacheHolds storage options a) (before : ScanHolds storage options a) (small : d.val.length < 2^32)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) (same_ : Carried a u.file)
    (carried : u.file.gsym_meta.val = a.gsym_meta.val.map nameRow) (ok : readInfoAs 8 1 (bytes d.val) = .ok f) :
    List.Forall₂ (fun m s => m.len.val = s.name.length ∧ m.c.val = look.hash s.name ∧ m.h.val % 16 = look.route s.name)
      u.file.gsym_meta.val (f.symbols.toList.drop u.file.first_global.val) := by
  obtain ⟨hs,scan,t,ob,_,keys,lookup,o,record,ct,metas,g,looked,_⟩ := object_stores_any layouts mode run ok
  exact names_indexed (law keys g.hashing) ob same_ (reads_of ob same_ ok) small carried (rows_hashed (cache.fit ob g looked) before ob metas g ok)

/-- The same in GNU mode, for every object. -/
theorem object_file_names {look : BaldStage.Lookup} (layouts : Layouts σ) {par storage options} {nm : Str}
    {d : Slice Std.U8} {a f} {u : BaldStage.Parsed τ} (gnu : options.lld = false) (law : ∀ keys, KeysOf (σ := σ) storage keys → Names look keys)
    (cache : CacheHolds storage options a) (before : ScanHolds storage options a) (small : d.val.length < 2^32)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) (same_ : Carried a u.file)
    (carried : u.file.gsym_meta.val = a.gsym_meta.val.map nameRow) (ok : readInfoAs 8 1 (bytes d.val) = .ok f) :
    List.Forall₂ (fun m s => m.len.val = s.name.length ∧ m.c.val = look.hash s.name ∧ m.h.val % 16 = look.route s.name)
      u.file.gsym_meta.val (f.symbols.toList.drop u.file.first_global.val) :=
  object_file_names_any layouts (fun yes => by rw [gnu] at yes; cases yes) law cache before small run same_ carried ok

#print axioms object_file_names
#print axioms object_file_names_any

omit [bald_output_apply_types.Foreign τ] in
/-- `group_row` returns the second part of what `read_group` returns. -/
theorem row_read {o : Object (σ := σ)} {n p kept row} (h : group_row (σ := σ) o n p kept = ok (.Ok row)) :
    ∃ g, read_group o n p kept = ok (.Ok (g,row)) := by
  unfold group_row at h
  peel h with r run
  pass h with v e
  subst e
  obtain ⟨g,row'⟩ := v
  cases same h
  exact ⟨g,run⟩

/-- The rows that the parser records for the groups of a file are fit for a later run on the same file, whether they are new or come from a cache with such rows. -/
theorem recorded {o : Object (σ := σ)} {ids : Slice SectionId} {ct} (ids_ : Ids σ) (few : o.headers.sections.val.length < 4294967296)
    (gnu : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) o.storage = ok false)
    (fits : ∀ x ∈ o.headers.sections.val, x.sh_type.val = 17 → x.sh_size.val ≤ o.headers.data.val.length)
    (groups : ∀ id ∈ ids.val, ∀ x, o.headers.sections.val[id.val]? = some x → x.sh_type.val = 17)
    (roomy : ids.val.length * o.headers.data.val.length ≤ Std.Usize.max) (cached : AllCached o ids)
    (h : comdat_tables o ids true = ok (.Ok ct)) {n : Nat} {m id x} (get : ct.signatures.val[n]? = some m)
    (nth : (wanted o.headers.sections.val false ids.val)[n]? = some id) (here : o.headers.sections.val[id.val]? = some x) :
    Known o (UScalar.cast .Usize x.sh_info : Std.Usize).val m := by
  unfold comdat_tables at h
  peel h with b none_
  obtain ⟨yes,h⟩ | ⟨_,h⟩ := tested h
  · peel h with s e
    peel h with s1 e1
    peel h with s2 e2
    cases same h
    rw [← same e2] at get
    simp [Std.Array.empty] at get
  peel h with lld flag
  cases same (flag.symm.trans gnu)
  peel h with r listed'
  obtain ⟨ps,words⟩ := r
  have placed := places_ok fits groups roomy listed'
  rw [← placed.sections,List.getElem?_map,Option.map_eq_some_iff] at nth
  obtain ⟨p,nth,rfl⟩ := nth
  peel h with kept copied
  peel h with r run
  pass h with gs e
  subst e
  replace h := (tested h).resolve_right fun ⟨no,_⟩ => no rfl
  obtain ⟨_,h⟩ := h
  peel h with r run
  pass h with rows e
  subst e
  peel h with r _r
  cases same h
  obtain ⟨_,made⟩ := filled (fun i r g call => by
    simp only [comdat_tables.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeResultGsymMetaError.call_mut] at call
    peel call with p at_
    peel call with r run
    cases same call
    rfl) run
  obtain ⟨n',is,call⟩ := made _ _ get
  subst is
  simp only [comdat_tables.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeResultGsymMetaError.call_mut] at call
  peel call with q at_
  peel call with r row
  obtain ⟨rfl,_⟩ := Prod.mk.inj (same call)
  simp only [alloc.vec.Vec.index] at at_
  have at_ : ps.val[n'.val]? = some q := by
    have := at_ok at_
    rwa [alloc.vec.Vec.val]
  obtain rfl : q = p := Option.some.inj (at_.symm.trans nth)
  obtain ⟨g,read⟩ := row_read row
  obtain ⟨j,y,w,number_,there,_,keep⟩ := read_group_ok ids_ few read
  rw [number_ok number_] at there
  cases there.symm.trans here
  refine signature_ok (cached n' _ _ ?_ here) keep.signature
  rw [← placed.sections,List.getElem?_map,nth]
  rfl

#print axioms recorded
end bald_input_parse
