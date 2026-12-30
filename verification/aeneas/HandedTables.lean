import AssembledTables
import DrainedGroups
import RecordWords

/-! What `precompute` hands to the marking, in the terms of `GcDriven`: whose the pinned sections are, and that the groups of unwind records have the records of
their files. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_pre
open bald_input_types (InputSectionId ObjectFile)
open ScanSection FileScan ArmedRecords RecordGroups
open AssembledTables (Kept Known file)
namespace HandedTables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- These words are whole records. -/
private def Full (ws : List Nat) : Prop := ∀ words : List Std.U32, words.map (·.val) = ws → Whole words

private theorem full_section {obj : ObjectFile (σ := σ)} {si : Std.Usize} {f g : Findings} (s : ScanSection.Section obj si f g) (full : Full f.words) : Full g.words := by
  obtain ⟨c,source,alloc,root,_,_,_,_,yes,no⟩ := s
  by_cases read : source = true ∨ obj.may_have_link_order = true ∧ ∃ h, obj.sections.val[si.val]? = some h ∧ h.sh_flags.val &&& 0x80 ≠ 0
  · obtain ⟨k,_,adds⟩ := yes read
    unfold Adds at adds
    split at adds
    · rw [adds]; exact full
    · split at adds
      · obtain ⟨_,_,_,_,_,_,_,_,_,records,t,ws,last,_,walk,is,_⟩ := adds
        intro words same
        rw [is] at same
        obtain ⟨a,b,rfl,ha,hb⟩ := List.map_eq_append_iff.mp same
        exact (full a ha).append (RecordWords.read_back walk b hb).choose_spec.2.2
      · obtain ⟨_,_,_,_,_,is⟩ := adds
        rw [is]; exact full
  · rw [no read]; exact full

private theorem full_scan {obj : ObjectFile (σ := σ)} {stop n : Nat} {x y : List (Set Nat) × Findings} (s : Scanned obj stop n x y) (full : Full x.2.words) : Full y.2.words := by
  induction s with
  | done => exact full
  | step _ one _ ih => exact ih (full_section one full)

/-- The stream of a file is a list of whole records. -/
theorem whole {obj : ObjectFile (σ := σ)} {w : Writers} {g : bald_gc_edges.GcFileEdges} (m : PreparedScan.Made obj w g) : Whole w.fdes.val := by
  obtain ⟨rows,f,scanned,fills,_⟩ := m.scanned
  exact full_scan scanned (fun words same => by rw [List.map_eq_nil_iff.mp same]; exact .nil) _ fills.words.symm

private theorem file_val {i : Nat} (few : i < 2^32) : UScalar.val (ty := .U32) (file i) = i := Nat.mod_eq_of_lt few

/-- **What `precompute` hands on of each file**: the tables of its scan, its pinned sections, and all its unwind records in the groups with its number. -/
theorem handed (casts : Casts (σ := σ)) {files : Slice ObjectFile} {pre : GcPre} (few : files.val.length < 2^32) (sound : ∀ obj ∈ files.val, ScanRows.Sound obj)
    (kept : Kept pre files.val) :
    (∀ t ∈ pre.pinned.val, UScalar.val (ty := .U32) t.file < files.val.length) ∧ (∀ g ∈ pre.fde_groups.val, UScalar.val (ty := .U32) g.file < files.val.length) ∧
    ∀ (i : Nat) obj, files.val[i]? = some obj → ∃ w g words records, pre.per_file.val[i]? = some g ∧ PreparedScan.Made obj w g ∧ words = w.referenced.words ∧
      (∀ t : InputSectionId, UScalar.val (ty := .U32) t.file = i → (t ∈ pre.pinned.val ↔ UScalar.val (ty := .U32) t.section ∈ w.pinned.val.map (·.val))) ∧
      (∀ (targets : Slice (Slice bald_gc_closure.GcTarget)) table, targets.val[i]? = some table → DrainedGroups.Held pre targets files i obj words table records) ∧
      records.val = w.fdes.val ∧ ∀ r, r ∈ parse records.val ↔ ∃ g ∈ pre.fde_groups.val, UScalar.val (ty := .U32) g.file = i ∧ r ∈ parse (cut records.val g) := by
  obtain ⟨ws,len,known,pins,groups,all,count,cuts⟩ := kept
  have at_ {i : Nat} (low : i < files.val.length) : ∃ obj w g, files.val[i]? = some obj ∧ ws[i]? = some w ∧ groups[i]? = some g :=
    ⟨_,_,_,List.getElem?_eq_getElem low,List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)⟩
  have group {i : Nat} {g} (hg : groups[i]? = some g) : ∃ obj w words records, files.val[i]? = some obj ∧ ws[i]? = some w ∧ Known pre i obj w words records ∧
      g.val.flatMap (fun g => parse (cut records.val g)) = parse records.val ∧ ∀ x ∈ g.val, x.file = file i := by
    have low := (List.getElem?_eq_some_iff.mp hg).choose
    obtain ⟨obj,w,_,ho,hw,_⟩ := at_ (i := i) (by omega)
    obtain ⟨words,records,k⟩ := known i obj w ho hw
    obtain ⟨_,_,made⟩ := k.edges
    have := cut_exact casts (file i) records (by rw [k.fdes.2]; exact whole made) k.few _ (cuts i records g k.fdes.1 hg)
    exact ⟨obj,w,words,records,ho,hw,k,this.1,fun x mem => (this.2 x mem).1⟩
  have pinned_ (t : InputSectionId) : t ∈ pre.pinned.val ↔ ∃ (i : Nat) (w : Writers), ws[i]? = some w ∧ t.file = file i ∧ t.section ∈ w.pinned.val := by
    rw [pins,List.mem_flatMap]
    constructor
    · rintro ⟨⟨w,i⟩,mem,here⟩
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp here
      exact ⟨i,w,by simpa using List.mem_zipIdx_iff_getElem?.mp mem,rfl,hs⟩
    · rintro ⟨i,w,hw,ft,ht⟩
      refine ⟨(w,i),List.mem_zipIdx_iff_getElem?.mpr (by simpa using hw),List.mem_map.mpr ⟨t.section,ht,?_⟩⟩
      cases t; cases ft; rfl
  refine ⟨fun t mem => ?_,fun g mem => ?_,fun i obj ho => ?_⟩
  · obtain ⟨i,w,hw,ft,_⟩ := (pinned_ t).mp mem
    have := (List.getElem?_eq_some_iff.mp hw).choose
    rw [ft,file_val (by omega)]; omega
  · rw [all] at mem
    obtain ⟨xs,hx,mem⟩ := List.mem_flatten.mp mem
    obtain ⟨gs,hg,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,low,rfl⟩ := List.getElem_of_mem hg
    obtain ⟨_,_,_,_,_,_,_,_,own⟩ := group (List.getElem?_eq_getElem low)
    rw [own g mem,file_val (by omega)]; omega
  · have low := (List.getElem?_eq_some_iff.mp ho).choose
    obtain ⟨_,_,gs,_,_,hg⟩ := at_ low
    obtain ⟨obj',w,words,records,ho',hw,k,parts,own⟩ := group hg
    obtain rfl := Option.some.inj (ho.symm.trans ho')
    obtain ⟨g,hg_,made⟩ := k.edges
    refine ⟨w,g,words,records,hg_,made,k.referenced.2,fun t same => ?_,fun targets table ht => ?_,k.fdes.2,fun r => ?_⟩
    · rw [pinned_]
      constructor
      · rintro ⟨j,w',hw',ft,hs⟩
        have := (List.getElem?_eq_some_iff.mp hw').choose
        obtain rfl : j = i := by rw [← same,ft,file_val (by omega)]
        obtain rfl := Option.some.inj (hw.symm.trans hw')
        exact List.mem_map_of_mem hs
      · intro mem
        obtain ⟨s,hs,eq⟩ := List.mem_map.mp mem
        exact ⟨i,w,hw,UScalar.eq_of_val_eq (same.trans (file_val (by omega)).symm),(UScalar.eq_of_val_eq eq : s = t.section) ▸ hs⟩
    · exact ⟨ho,k.referenced.1,ht,k.fdes.1,k.rank,k.room,fun j s hs => (sound obj (List.mem_of_getElem? ho)).row j s hs,k.few⟩
    · rw [← parts,List.mem_flatMap]
      constructor
      · rintro ⟨g,mem,hr⟩
        exact ⟨g,by rw [all]; exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (List.mem_of_getElem? hg),mem⟩,by rw [own g mem,file_val (by omega)],hr⟩
      · rintro ⟨g,mem,same,hr⟩
        rw [all] at mem
        obtain ⟨xs,hx,mem⟩ := List.mem_flatten.mp mem
        obtain ⟨gs',hg',rfl⟩ := List.mem_map.mp hx
        obtain ⟨j,low',rfl⟩ := List.getElem_of_mem hg'
        obtain ⟨_,_,_,_,_,_,_,_,own'⟩ := group (List.getElem?_eq_getElem low')
        obtain rfl : j = i := by rw [← same,own' g mem,file_val (by omega)]
        rw [List.getElem?_eq_getElem low'] at hg
        exact ⟨g,Option.some.inj hg ▸ mem,hr⟩

#print axioms handed
end HandedTables
