import DriverFirstScan
import DriverFirstScanJob

/-! A run with a section definition, a swapped byte vector and a
provider outside the two files. Test failure through the range caller. -/
open Aeneas Aeneas.Std Result bald_reloc
namespace LinkReference.Equivalence.DriverFirstScanControls
open DriverScanJoinControls DriverFirstScanJob DriverScanFlagSeed DriverGlobalFlagsExtract
open DriverProductionFlags
open ScanHeardWitness (some_)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable (v : BaldStage.Parsed World)

private theorem compute (id) :
    (walk v id).run (walk v id).call =
      (do
        let f ← global_flags_of ((walk v id).call.policy (walk v id).files (walk v id).r)
          (1#u32,func id) false
        ok [0#u8,f]) := by
  obtain ⟨l0,i,i0,_⟩ := (slot (fits v id) (n := 0) (by change 0 < 2; decide)).2
  obtain ⟨l1,j,i1,_⟩ := (slot (fits v id) (n := 1) (by change 1 < 2; decide)).2
  have a : i = 0#u32 := by scalar_tac
  have b : j = 1#u32 := by scalar_tac
  subst i j
  rw [result]
  change collect _ 0 [zero,func id] = _
  have undef (p : FlagPolicy (σ := GlobalFlags.Example.World)) :
      global_flags_of p (0#u32,zero) false = ok 0#u8 := by
    simp [zero,global_flags_of,definition_flags]
  simp only [collect,Nat.reduceAdd,l0,l1,_root_.dite_true,i0,i1,lookup,bind_ok,undef,Std.bind_assoc]

private theorem live (id) (i : Std.Usize) : swept (walk v id).r i = ok false := by
  obtain ⟨q,div,_⟩ := UScalar.div_spec i (y := 64#usize) (by decide)
  have miss : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64)
      (walk v id).r.gc_dead_globals.deref q = ok none := by
    change ok ([] : List Std.U64)[q.val]? = _
    simp
  simp only [swept,div,bind_ok,miss]

private theorem evaluate (id : Std.U32) (choice : id = 0#u32 ∨ id = 2#u32) :
    (walk v id).run (walk v id).call =
      if id = 0#u32 then ok [0#u8,6#u8] else fail .arrayOutOfBounds := by
  rw [compute]
  have files : (walk v id).files = some_ [copy (provider v),copy v.file] (by simp) := rfl
  rcases choice with rfl|rfl <;>
    simp [global_flags_of,definition_flags,section_flags,DriverScanPrepareExtract.Call.policy,func,
      bald_input_types.GlobalId.index,live,bald_input_types.FileId.index,bald_input_types.SymbolId.index,
      Slice.index_usize,files,some_,copy,castSym,provider,GlobalFlags.base,GlobalFlags.relaxable,GlobalFlags.ifunc,
      bald_elf_abi.Sym.is_abs,bald_elf_abi.Sym.sym_type,bald_elf_types.STT_GNU_IFUNC,
      bald_elf_abi.SHN_ABS,show 18#u8 &&& 15#u8 = 2#u8 by decide,lift]; decide

theorem built : (walk v 0#u32).run (walk v 0#u32).call = ok [0#u8,6#u8] := by
  rw [evaluate v _ (.inl rfl),ite_eq_left rfl]

theorem missing :
    DriverFirstScan.launch (walk v 2#u32) (template v) = fail .arrayOutOfBounds := by
  apply DriverFirstScan.failed
  rw [evaluate v _ (.inr rfl),ite_eq_right (by decide)]

theorem reordered (q : DriverScanSeeds.Inputs World)
    (h : DriverScanFlagSeed.first (walk v 0#u32) (template v) = ok q) :
    q.common.global_flags.val ≠ [6#u8,0#u8] := by
  obtain ⟨_,eq,out⟩ := first_from_walk (built v) (template v)
  cases ok.injEq.mp (eq.symm.trans h)
  rw [out]
  decide

#print axioms built
#print axioms missing
#print axioms reordered
end LinkReference.Equivalence.DriverFirstScanControls
