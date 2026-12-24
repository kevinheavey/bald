import GroupFill
import GroupList

/-! `comdat_tables` and the section groups of the object that the parser
returns. They are the groups that the reference reads. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Relr.Elf.Objects (readInfoAs)
open bald_elf_abi (Sym)
open bald_input_parse_groups
open bald_input_types (SectionId)
variable {σ : Type} [Foreign σ] [Calls σ] {τ : Type} [bald_output_apply_types.Foreign τ]

omit [bald_output_apply_types.Foreign τ] in
/-- `group` returns the first part of what `read_group` returns. -/
theorem group_read {o : Object (σ := σ)} {n p kept g} (h : group (σ := σ) o n p kept = ok (.Ok g)) :
    ∃ row, read_group o n p kept = ok (.Ok (g,row)) := by
  unfold group at h
  peel h with r run
  pass h with v e
  subst e
  obtain ⟨g',row⟩ := v
  cases same h
  exact ⟨row,run⟩

/-- The loop reads group `i` from place `i`. -/
theorem listed_ok {o : Object (σ := σ)} {ps : alloc.vec.Vec Place} {kept : Slice Std.U32} {gs copy_}
    (h : bald_input_storage.LinkStorage.try_fill (σ := σ) copy_
      comdat_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultComdatGroupError o.storage (alloc.vec.Vec.len ps) (o,ps,kept) = ok (.Ok gs)) :
    List.Forall₂ (fun p g => ∃ n row, read_group o n p kept = ok (.Ok (g,row))) ps.val gs.val := by
  obtain ⟨len,made⟩ := filled (fun i r g call => by
    simp only [comdat_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultComdatGroupError.call_mut] at call
    peel call with p at_
    peel call with r run
    cases same call
    rfl) h
  refine List.forall₂_iff_get.mpr ⟨by rw [len]; simp,fun i lt rt => ?_⟩
  obtain ⟨n,is,call⟩ := made i _ (List.getElem?_eq_getElem rt)
  simp only [comdat_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultComdatGroupError.call_mut] at call
  peel call with p at_
  peel call with r run
  obtain ⟨rfl,_⟩ := Prod.mk.inj (same call)
  obtain ⟨row,run⟩ := group_read run
  have place : ps.val[i]? = some p := by
    simp only [alloc.vec.Vec.index] at at_
    have := at_ok at_
    rw [is] at this
    rwa [alloc.vec.Vec.val]
  rw [List.getElem?_eq_getElem lt] at place
  simp only [List.get_eq_getElem,Option.some.inj place]
  exact ⟨n,row,run⟩

/-- The groups that `comdat_tables` returns are those of the reference, in the same order. -/
theorem comdats_same {look : BaldStage.Lookup} {d : Slice Std.U8} {hs f scan t} {a : bald_input_types.ObjectFile (σ := σ)}
    {u : BaldStage.Parsed τ} {o : Object (σ := σ)} (layouts : Layouts σ) (ids_ : Ids σ) (law : Names look o.keys) (ob : ObjectOf d hs scan t a)
    (same_ : Carried a u.file) (reads : BaldStage.ReadsTables u (bytes d.val) f) (small : d.val.length < 4294967296) (feeds : Feeds o d a t)
    {ids : Slice SectionId} {record ct}
    (gnu : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) o.storage = ok false)
    (walked : ids.val = scan.groups.val)
    (roomy : ids.val.length * d.val.length ≤ Std.Usize.max)
    (h : comdat_tables o ids record = ok (.Ok ct)) :
    List.Forall₂ (BaldStage.SameGroup look (bytes d.val) f) (ct.groups.val.map groupRow)
      (f.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size)) := by
  unfold comdat_tables at h
  peel h with b none_
  obtain ⟨yes,h⟩ | ⟨_,h⟩ := tested h
  · have empty : ids.val = [] := by
      have := same none_
      rw [← this] at yes
      simpa using yes
    have found := found_of ob (LinkObjects.tables reads.read) small
    rw [← walked,empty] at found
    peel h with s e
    peel h with s1 e1
    peel h with s2 e2
    cases same h
    have none_ : f.sections.toList.filter (fun s => s.kind == 17 && decide (4 ≤ s.size)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro s mem yes
      obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
      have : i ∈ (List.range f.sections.toList.length).filter fun i => (f.sections.toList[i]?).any (·.kind == 17) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr lt,by
          rw [List.getElem?_eq_getElem lt]
          simp only [Bool.and_eq_true] at yes
          simpa using yes.1⟩
      rw [← found] at this
      simp at this
    rw [none_,← same e]
    simp [Std.Array.empty]
  · peel h with lld flag
    cases same (flag.symm.trans gnu)
    peel h with r listed
    obtain ⟨ps,words⟩ := r
    peel h with kept copied
    peel h with r run
    pass h with gs e
    subst e
    have each_ := listed_ok run
    have done_ : ct.groups = gs := by
      obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
      · peel h with r _r
        pass h with rows e
        peel h with r _r
        cases same h
        rfl
      · peel h with r _r
        peel h with r _r
        cases same h
        rfl
    rw [done_]
    exact groups_same layouts ids_ law ob same_ reads small feeds walked roomy listed copied each_

/-- Bald keeps the section groups that the reference reads, with its names and in its order. This is about an object that Bald reads without
a relink cache and without the hashes of an archive scan, with any options except lld's. -/
theorem object_file_groups {look : BaldStage.Lookup} (layouts : Layouts σ) (ids_ : Ids σ) {par storage options} {nm : Str}
    {d : Slice Std.U8} {a f} {u : BaldStage.Parsed τ} (gnu : options.lld = false)
    (law : ∀ keys, Names (σ := σ) look keys)
    (gnu_ : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (fresh : ∀ cache hs t key r, lookup_cache (σ := σ) cache hs t key = ok r → r.tables = none)
    (alone : options.prehashed_globals = none)
    (small : d.val.length < 4294967296) (roomy : d.val.length * d.val.length ≤ Std.Usize.max)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) (same_ : Carried a u.file)
    (ok : readInfoAs 8 1 (bytes d.val) = .ok f) :
    List.Forall₂ (BaldStage.SameGroup look (bytes d.val) f) (a.comdat_groups.val.map groupRow)
      (f.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size)) := by
  obtain ⟨hs,scan,t,ob,keys,cache,hs',key,lookup,looked,metas,o,record,ct,g⟩ := object_run layouts gnu run ok
  have tables := fresh _ _ _ _ _ looked
  have signatures : cached_signatures lookup = Result.ok none := by simp [cached_signatures,tables,core.option.Option.map]
  have reads := reads_of ob same_ ok
  rw [g.groups]
  have fits : scan.groups.val.length ≤ d.val.length := by
    rw [← List.length_map (·.val),ob.seen.groups (by
      rw [← ob.repaired.length_eq]
      have := ob.headers.sections.fits
      omega)]
    have := ob.headers.sections.fits
    have := ob.repaired.length_eq
    refine Nat.le_trans ((List.length_filter_le _ _).trans (by simp)) (?_ : a.sections.val.length ≤ _)
    omega
  refine comdats_same layouts ids_ (law _) ob same_ reads small
    ⟨g.data,g.sections,g.shstrtab,g.symbols,same (g.cached.symm.trans signatures),?_⟩ (g.storage ▸ gnu_)
    (by simp [alloc.vec.Vec.deref]) (Nat.le_trans (Nat.mul_le_mul_right _ (by simpa [alloc.vec.Vec.deref] using fits)) roomy) g.run
  rw [g.keys,g.globals]
  cases metas with
  | cached there => rw [tables] at there; cases there
  | scanned there => rw [alone] at there; cases there
  | fresh rows => exact rows

#print axioms object_file_groups
end bald_input_parse
