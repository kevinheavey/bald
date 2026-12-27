import DriverScanTargetsPlaced

/-! The serial binner for any number of files. Use the earlier proof
about the complete run to discharge the per-output bounds. The scanner
may use a later copy of a placement with a different offset. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverScanTargetsSerial
open DriverScanTargets DriverScanTargetsPlaced DriverScanSeeds DriverProductionSlots
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
open StoreLink

private theorem fewer {α : Type} [DecidableEq α] (xs : List α) :
    xs.eraseDups.length ≤ xs.length := by
  induction h : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp
    | cons a xs =>
      rw [List.eraseDups_cons,List.length_cons]
      have f := List.length_filter_le (fun x => !x == a) xs
      rw [List.length_cons] at h
      have := ih _ (by omega) (xs.filter fun x => !x == a) rfl
      omega

variable {r : Lookup} {initial last : OutSecs} {fs : List (List SerialRows.Step)}
  {tables : List (Slice bald_layout_bin_serial.bald_layout_placement.Placement)} {s : BaldStage.Sections}

/-- Only a bound on the number of inputs to be copied, independent
of the IDs chosen for any particular output. -/
structure Run (r : Lookup) (initial last : OutSecs) (fs : List (List SerialRows.Step))
    (tables : List (Slice bald_layout_bin_serial.bald_layout_placement.Placement)) : Prop where
  rule : Rule r
  files : SerialRows.Files r initial fs last tables
  start : Start initial
  once : ∀ es ∈ fs, (es.map Prod.fst).Nodup
  room : (fs.flatMap SerialRows.stored).length ≤ 2^32 - 3
  fit : ∀ e ∈ fs.flatMap SerialRows.stored, r.Fit e.1

theorem copied (run : Run r initial last fs tables)
    (extend : last.secs.val.length ≤ s.outputs.length)
    {f : Nat} {es : List SerialRows.Step} {ps : Slice bald_layout_bin_serial.bald_layout_placement.Placement}
    {n : Std.Usize} {x id off} {row : bald_layout_bin_serial.bald_layout_placement.Placement} (steps : fs[f]? = some es) (table : tables[f]? = some ps)
    (mem : (n,some (x,id,off)) ∈ es)
    (here : ps.val[n.val]? = some row) : DriverScanTargets.Stored s row.out_sec := by
  have room := run.room
  obtain ⟨laid,rows⟩ := SerialRows.serial_exact run.rule run.files run.start run.once (by omega) run.fit
  obtain ⟨_,_,atFile,atRow,sum,_⟩ := rows f es steps n x id off mem
  cases Option.some.inj (table.symm.trans atFile)
  cases Option.some.inj (here.symm.trans atRow)
  have member : (x,id,off) ∈ fs.flatMap SerialRows.stored :=
    List.mem_flatMap.mpr ⟨es,List.mem_of_getElem? steps,List.mem_filterMap.mpr ⟨_,mem,rfl⟩⟩
  have home := laid.homes _ (List.mem_map_of_mem member)
  have bound : id.val < last.secs.val.length := by
    simpa only [Lookup.keys,List.length_map] using (List.getElem?_eq_some_iff.mp home).1
  have small : last.secs.val.length ≤ (fs.flatMap SerialRows.stored).length := by
    have le := fewer (((fs.flatMap SerialRows.stored).map fun e => (e.1,e.2.1.val,e.2.2.val)).map
      (fun m => r.key m.1))
    rw [← laid.keys] at le
    simpa only [Lookup.keys,List.length_map] using le
  exact .whole id (by omega) (by omega) sum

variable {σ : Type} [bald_reloc_scan_x86_64.Foreign σ] [bald_reloc_scan_x86_64.Calls σ]
  {a : Access σ} {p : Inputs σ} {program : BaldStage.Program σ}

/-- At the first scan the stage and the caller see the binner's flags
in order. Files with no stored sections are allowed. For a section
without a store, account for its early exit in the binner. -/
theorem sections (run : Run r initial last fs tables) (static : DriverScanSeeds.Static p)
    {es ps} (steps : fs[p.file.val]? = some es) (table : tables[p.file.val]? = some ps)
    (files : p.options.files.val = program.files.map (·.file))
    (size : ps.val.length = p.obj.sections.val.length)
    (stage : ∀ j, (s.placements p.file.val j).map (·.out_sec) = ps.val[j]?.map (·.out_sec))
    (borrow : (a.view p.places).val.map (·.out_sec) = ps.val.map (·.out_sec))
    (outputs : s.outputs.map (·.flags) = last.secs.val.map (·.flags))
    (flags : p.common.section_flags.val = last.secs.val.map (·.flags))
    (regular : DriverGnuDomain.regular (BaldStage.bytesOf p.obj.data) = true)
    (route : ∀ j row, s.placements p.file.val j = some row →
      (∃ n : Std.Usize, ∃ x id off, n.val = j ∧ (n,some (x,id,off)) ∈ es) ∨
      row.out_sec = 0#u32 ∨
      (∃ map, bald_output_apply_types.bald_layout_placement.Placement.checked_merge_map row = ok (some map)) ∨
      FrameBranch (BaldStage.bytesOf p.obj.data) j)
    (loaded : Loaded program s p) : DirectFile p ∧ scanFile p = some quiet := by
  have lengths : (a.view p.places).val.length = ps.val.length := by
    simpa only [List.length_map] using congrArg List.length borrow
  have matched : Tables a program s p := by
    refine ⟨files,?_,?_,flags.trans outputs.symm⟩
    · intro u file
      have obj := static.object
      rw [files,List.getElem?_map,file,Option.map_some] at obj
      rw [lengths,size,Option.some.inj obj]
    · intro j
      rw [stage,← List.getElem?_map,← List.getElem?_map,borrow]
  have extend : last.secs.val.length ≤ s.outputs.length := by
    exact Nat.le_of_eq (by simpa using congrArg List.length outputs.symm)
  have placed : Placed s p.file.val := by
    intro j row found
    rcases route j row found with ⟨n,x,id,off,rfl,mem⟩ | drop | ⟨map,h⟩ | branch
    · have same := stage n.val
      rw [found,Option.map_some] at same
      obtain ⟨_,here,target⟩ := Option.map_eq_some_iff.mp same.symm
      rw [← target]
      exact copied run extend steps table mem here
    · exact .drop drop
    · exact DriverScanTargetsPlaced.stored regular (.merged (j := j) h)
    · exact absurd branch (excluded regular)
  have h := DriverScanTargets.sections matched static placed loaded
  exact ⟨h,scanned h⟩

#print axioms copied
#print axioms sections
end LinkReference.Equivalence.DriverScanTargetsSerial
