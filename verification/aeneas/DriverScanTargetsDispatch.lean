import DriverScanTargets

/-! Stop at the first reader. A skipped row preserves arbitrary state.
A reader error on a loaded row propagates unchanged, even before seed
or PC32 assumptions about the scanner and the relocation records. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanTargetsDispatch
open DriverScanTargets DriverScanSeeds bald_layout_placement bald_reloc_scan_x86_64.bald_reloc_scan_loop
open _root_.Scan.Static (target quiet_debug)

variable {σ : Type} [Foreign σ] [Calls σ]
  {a : Access σ} {program : BaldStage.Program σ} {s : BaldStage.Sections} {p : Inputs σ}

/-- The load test in terms of the stage tables alone. -/
def Picks (program : BaldStage.Program σ) (s : BaldStage.Sections) (f j : Nat) : Prop :=
  ∃ u row id out head, program.files[f]? = some u ∧ s.placements f j = some row ∧
    bald_output_apply_types.bald_layout_placement.PlacementTarget.output_section row.out_sec = ok (some id) ∧
    s.outputs[id.val]? = some out ∧ u.file.sections.val[j]? = some head ∧
    out.flags &&& head.sh_flags &&& 2#u64 ≠ 0#u64

private theorem index {α : Type} {v : Slice α} {i : Std.Usize} {x : α}
    (found : v.val[i.val]? = some x) : Slice.index_usize v i = ok x := by
  rw [Slice.index_usize,Slice.getElem?_Usize_eq,found]

theorem above {t id} (run : bald_output_apply_types.bald_layout_placement.PlacementTarget.output_section t =
    ok (some id)) : 2 < t.val := by
  obtain ⟨r,found,rule⟩ := bald_output_apply_types.output_exact t
  exact ((rule id).mp (by simpa using found.symm.trans run)).1

theorem dispatch (tables : Tables a program s p) (static : DriverScanSeeds.Static p)
    (placed : Placed s p.file.val) (j : Std.Usize) (lt : j.val < p.obj.sections.val.length)
    (x : X86 (σ := σ)) (d : demands.Demands) :
    let run := scan_section (target (σ := σ)) x (context p) p.places j d
    (¬ Picks program s p.file.val j.val → run = ok (.Ok (),x,d)) ∧
    (Picks program s p.file.val j.val →
      (∀ e, bald_input_types.ObjectFile.relas_for p.obj j = ok (.Err e) → run = ok (.Err e,x,d)) ∧
      (∀ e, bald_input_types.ObjectFile.relas_for p.obj j = fail e → run = fail e)) := by
  obtain ⟨u,row,head,file,atRow,hit,ordinary,source,own,more⟩ := guard_row tables static placed j lt
  have same (n : Std.U32) : PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq row.out_sec n =
      ok (decide (row.out_sec = n)) := by
    simp only [PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq]
  have real (h : Picks program s p.file.val j.val) :
      ∃ id out, bald_output_apply_types.bald_layout_placement.PlacementTarget.output_section row.out_sec = ok (some id) ∧
        s.outputs[id.val]? = some out ∧ out.flags &&& head.sh_flags &&& 2#u64 ≠ 0#u64 := by
    obtain ⟨v,r,id,out,h',a1,a2,b,c,e,f⟩ := h
    rw [file] at a1
    rw [atRow] at a2
    cases Option.some.inj a1
    cases Option.some.inj a2
    rw [source] at e
    cases Option.some.inj e
    exact ⟨id,out,b,c,f⟩
  dsimp only
  unfold scan_section
  simp only [hit,core.option.Option.unwrap,Result.ofOption,bind_ok,DROPPED,MERGE_SEC,
    EH_FRAME_SEC,PlacementTarget.DROPPED,PlacementTarget.MERGE,PlacementTarget.EH_FRAME,same]
  by_cases drop : row.out_sec = 0#u32
  · refine ⟨fun _ => by simp only [drop,decide_true,ite_true],fun h => ?_⟩
    obtain ⟨id,_,b,_⟩ := real h
    rw [drop] at b
    exact absurd (above b) (by decide)
  by_cases merge : row.out_sec = 2#u32
  · refine ⟨fun _ => by simp only [merge]; rfl,fun h => ?_⟩
    obtain ⟨id,_,b,_⟩ := real h
    rw [merge] at b
    exact absurd (above b) (by decide)
  obtain ⟨k,out,decoded,which,value,found,flags⟩ := more drop merge
  rw [value] at found
  have iff_ : Picks program s p.file.val j.val ↔ out.flags &&& head.sh_flags &&& 2#u64 ≠ 0#u64 := by
    constructor
    · intro h
      obtain ⟨id,other,b,c,f⟩ := real h
      rw [which] at b
      simp only [ok.injEq,Option.some.injEq] at b
      subst id
      rw [found] at c
      cases Option.some.inj c
      exact f
    · exact fun h => ⟨u,row,_,out,head,file,atRow,which,found,source,h⟩
  have header : Slice.index_usize (context p).obj.sections j = ok head := index own
  have alloc : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
    rw [bald_elf_types.SHF_ALLOC,Straight.shl _ _ (by decide)]; rfl
  simp only [drop,merge,ordinary,decide_false,Bool.false_eq_true,ite_false,decoded,index flags,
    header,alloc,lift,bind_ok,quiet_debug,iff_,ne_eq,not_not]
  constructor
  · intro zero
    simp only [zero,bne_self_eq_false,Bool.false_eq_true,ite_false]
  · intro nonzero
    have test := bne_iff_ne.mpr nonzero
    constructor <;> intro e bad
    · simp [test,show bald_input_types.ObjectFile.relas_for (context p).obj j = _ from bad,
        core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp [test,show bald_input_types.ObjectFile.relas_for (context p).obj j = _ from bad]

#print axioms dispatch
end LinkReference.Equivalence.DriverScanTargetsDispatch
