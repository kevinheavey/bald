import DriverScanSeeds
import ScanFile

/-! Run a range with the same scanner and demands throughout. Dropped,
merged and unloaded sections need no row facts. EH dispatch is separate. -/
open Aeneas Aeneas.Std Result ControlFlow bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanSeeds
open Scan.Static bald_reloc_scan_loop bald_reloc_records bald_layout_placement
variable {σ : Type} [Foreign σ] [Calls σ] (p : Inputs σ)

/-- Contracts for the placement, header, relocation and byte readers.
Only ordinary output sections go through this row loop. -/
def Reads (j : Std.Usize) : Prop :=
  ∃ place, ScanTargets.get p.places j = ok (some place) ∧
    (place ≠ 0#u32 → place ≠ 2#u32 → place ≠ 1#u32 ∧
      ∃ index flags head,
        PlacementTarget.output_index place = ok index ∧
        (context p).common.section_flags.val[index.val]? = some flags ∧
        p.obj.sections.val[j.val]? = some head ∧
        (flags &&& head.sh_flags &&& 2#u64 ≠ 0#u64 →
          ∃ rows text, bald_input_types.ObjectFile.relas_for p.obj j = ok (.Ok rows) ∧
            (∀ x : X86 (σ := σ), X86.Insts.Bald_reloc_scan_loopRelocScanU8.section
              x (context p) j rows = ok (.Ok text)) ∧ Direct rows))

private theorem index_of {α : Type} {s : Slice α} {j : Std.Usize} {v : α}
    (read : s.val[j.val]? = some v) : Slice.index_usize s j = ok v := by
  have lt := (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨y,ry,vy⟩ := Straight.result (Slice.index_usize_spec s j lt)
  rw [ry,vy,Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans read)]

theorem section_kept {x : X86 (σ := σ)} (ready : Ready p x)
    (j : Std.Usize) (reads : Reads p j) (out : demands.Demands) :
    scan_section (target (σ := σ)) x (context p) p.places j out = ok (.Ok (),x,out) := by
  obtain ⟨place,get,read⟩ := reads
  have same (n : Std.U32) : PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq place n =
      ok (decide (place = n)) := by
    simp only [PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq]
  unfold scan_section
  simp only [get,core.option.Option.unwrap,Result.ofOption,bind_ok,DROPPED,MERGE_SEC,
    EH_FRAME_SEC,PlacementTarget.DROPPED,PlacementTarget.MERGE,PlacementTarget.EH_FRAME,same]
  by_cases drop : place = 0#u32
  · simp only [drop,decide_true,ite_true]
  by_cases merge : place = 2#u32
  · simp only [merge]; rfl
  obtain ⟨frames,index,flags,head,ri,output,header,more⟩ := read drop merge
  have own : Slice.index_usize (context p).obj.sections j = ok head := index_of header
  have flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
    simp only [bald_elf_types.SHF_ALLOC]; rw [Straight.shl _ _ (by decide)]; rfl
  simp only [drop,merge,frames,decide_false,Bool.false_eq_true,ite_false,ri,index_of output,
    own,flag,lift,bind_ok,quiet_debug]
  by_cases zero : flags &&& head.sh_flags &&& 2#u64 = 0#u64
  · simp only [zero,bne_self_eq_false,Bool.false_eq_true,ite_false]
  have allocFlag : (flags &&& head.sh_flags &&& 2#u64 != 0#u64) = true := bne_iff_ne.mpr zero
  have loaded : head.sh_flags &&& 2#u64 ≠ 0#u64 := by
    intro empty
    apply zero
    have assoc : flags &&& head.sh_flags &&& 2#u64 = flags &&& (head.sh_flags &&& 2#u64) :=
      UScalar.eq_of_val_eq (by simp only [UScalar.val_and,Nat.and_assoc])
    rw [assoc,empty]
    exact UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact Nat.and_zero _)
  obtain ⟨rows,text,relas,bytes,pc⟩ := more zero
  have table : bald_input_types.ObjectFile.relas_for (context p).obj j = ok (.Ok rows) := relas
  have run := rows_kept p ready j head header loaded rows text pc out
  rw [ready.ordinary] at run
  simp only [allocFlag,ite_true,table,bytes x,core.result.Result.Insts.CoreOpsTry.branch,
    ready.ordinary,run,uncurry,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,
    bind_ok]
  simp

/-- Start with any accumulated state, including fresh. The result is an
exact equality on every field, including all the optional lists. -/
theorem scan_preserves (h : Static p) (first last : Std.Usize) (all : core.ops.range.Range Std.Usize)
    (indices : ScanTargets.indices p.places = ok all)
    (range : first.val ≤ last.val ∧ last.val ≤ all.end.val)
    (reads : ∀ i : Std.Usize, first.val ≤ i.val → i.val < last.val → Reads p i) :
    ∃ x, start p = ok x ∧ Ready p x ∧ ∀ out : demands.Demands,
      scan_sections (target (σ := σ)) x (context p) p.places ⟨first,last⟩ out = ok (.Ok (),x,out) := by
  obtain ⟨x,init,ready⟩ := prepare p h
  refine ⟨x,init,ready,fun out => ?_⟩
  let cx := context p
  have a : massert (first ≤ last) = ok () := Straight.holds _ range.1
  have b : massert (last ≤ all.end) = ok () := Straight.holds _ range.2
  have once : cx.common.all_errors = false := rfl
  suffices go : ∀ k, ∀ i : Std.Usize, first.val ≤ i.val → i.val + k = last.val →
      scan_sections_loop1 (target (σ := σ)) cx ⟨i,last⟩ x cx.file cx.shared cx.has_ifuncs
        p.places out = ok (x,out,none) by
    have run := go (last.val - first.val) first (Nat.le_refl _) (by omega)
    change scan_sections _ x cx _ _ _ = _
    unfold scan_sections
    simp only [a,indices,b,once,run,uncurry,Bool.false_eq_true,ite_false,bind_ok]
  intro k
  induction k with
  | zero =>
    intro i _ at_
    unfold scan_sections_loop1
    refine LoopRounds.last ?_
    simp only [scan_sections_loop1.body,range_stop i last (by omega),uncurry,bind_ok]
  | succ k ih =>
    intro i low at_
    have lt : i.val < last.val := by omega
    have run : scan_section (target (σ := σ)) x cx p.places i out = ok (.Ok (),x,out) :=
      section_kept p ready i (reads i low lt) out
    obtain ⟨j,vj,step⟩ := range_next i last lt
    have rest := ih j (by omega) (by omega)
    unfold scan_sections_loop1 at rest ⊢
    refine (LoopRounds.more ?_).trans rest
    simp only [scan_sections_loop1.body,step,run,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]

/-- No initial slots hypothesis. The unused repeat filter stays disabled
and no GOT, PLT/import, absolute, IFUNC or deferred work is recorded. -/
theorem no_needs (h : Static p) (first last : Std.Usize) (all : core.ops.range.Range Std.Usize)
    (indices : ScanTargets.indices p.places = ok all)
    (range : first.val ≤ last.val ∧ last.val ≤ all.end.val)
    (reads : ∀ i : Std.Usize, first.val ≤ i.val → i.val < last.val → Reads p i) :
    ∃ x out, start p = ok x ∧ Ready p x ∧
      (do
        let scanner ← start p
        let initial ← seed scanner
        scan_sections (target (σ := σ)) scanner (context p) p.places ⟨first,last⟩ initial) =
          ok (.Ok (),x,out) ∧
      out = fresh ∧ out.got.val = [] ∧ out.imports.val = [] ∧ out.absolute.val = [] ∧
      out.ifunc_targets.val = [] ∧ out.canonical_ifuncs = none ∧ out.gnu_hidden_calls = none ∧
      out.gnu_relaxed_got = none ∧ out.relaxed_imports.val = [] ∧ out.consumed_deferred = none ∧
      out.has_pc_relative_imports = false ∧ out.filter = none := by
  obtain ⟨x,init,ready,run⟩ := scan_preserves p h first last all indices range reads
  refine ⟨x,fresh,init,ready,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp only [init,seed,ready.localOnly,Bool.false_eq_true,ite_false,bind_ok,run]

#print axioms no_needs
#print axioms section_kept
#print axioms scan_preserves
end LinkReference.Equivalence.DriverScanSeeds
