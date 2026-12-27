import DriverAliasStateRun
import DriverAliasStateCaller
import DriverAliasStateExport

/-! The GNU post-GC transfer. An empty alias list needs no bounds on the
file or discard tables. For a nonempty list, only visited rows matter. -/
open Aeneas Aeneas.Std Result
namespace bald_script_gc_roots.DriverAliasState
open bald_input_types bald_resolve_types alloc.vec

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {σ : Type} [Foreign σ] {r : Resolution (σ := σ)}
  {files : Slice (ObjectFile (σ := σ))} {discarded : Discarded}

private theorem wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

private theorem liveBit (row : Option (Vec Bool)) (s : Std.U16)
    (alive : ∀ bits, row = some bits → bits.val[s.val]? = some false) :
    core.option.Option.is_some_and testBit row (UScalar.cast .U32 s) = ok false := by
  cases row with
  | none => rfl
  | some bits =>
    have cast : (UScalar.cast .U32 s : Std.U32).val = s.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    simp only [core.option.Option.is_some_and,testBit,bitCode,SectionId.index,bind_ok,
      Vec.index_usize,Vec.getElem?_Nat_eq,wide,cast,alive bits rfl]

private theorem retainedStep {id : GlobalId} (live : Retained r files discarded id)
    (it : Iter) (n : Nat) :
    run files discarded (n+4) 8 (.item it id) r =
      run files discarded n 4 (.iter it) r := by
  obtain ⟨g,ref,obj,s,row,global,defined,file,symbol,nz,lo,mask,alive⟩ := live
  have get : Vec.index_mut_usize r.globals (UScalar.cast .Usize id) =
      ok (g,r.globals.set (UScalar.cast .Usize id)) := by
    simp [Vec.index_mut_usize,Vec.index_usize,Vec.getElem?_Nat_eq,global]
  have source : Slice.index_usize files (UScalar.cast .Usize ref.file) = ok obj := by
    simp [Slice.index_usize,file]
  have section_ := ordinary_section obj (UScalar.cast .Usize ref.sym) s (by rw [wide]; exact symbol) nz lo
  have read : Slice.index_usize discarded (UScalar.cast .Usize ref.file) = ok row := by
    simp [Slice.index_usize,mask]
  simp only [run,at8,GlobalId.index,get,defined,at11,FileId.index,source,SymbolId.index,
    section_,at15,read,core.option.Option.as_ref,liveBit row _ alive,bind_ok,at20,
    Bool.false_eq_true,ite_false]

private theorem traverse (live : ∀ id ∈ r.defsym_aliases.val, Retained r files discarded id)
    (xs : List GlobalId) (i : Nat) (rest : r.defsym_aliases.val.drop i = xs) :
    run files discarded (xs.length * 5 + 2) 4 (.iter ⟨r.defsym_aliases.deref,i⟩) r = ok r := by
  induction xs generalizing i with
  | nil =>
    have stop := LoopRounds.noItem r.defsym_aliases.deref i (by simpa [Vec.deref] using rest)
    simp only [List.length_nil,Nat.zero_mul,run,at4,stop,bind_ok,at6]
  | cons id xs ih =>
    obtain ⟨next,tail,mem⟩ := LoopRounds.item r.defsym_aliases.deref i id xs (by simpa [Vec.deref] using rest)
    rw [List.length_cons,Nat.add_mul,Nat.one_mul,show xs.length * 5 + 5 + 2 =
      xs.length * 5 + 2 + 4 + 1 by omega]
    have step := retainedStep (live id (by simpa [Vec.deref] using mem))
      ⟨r.defsym_aliases.deref,i+1⟩ (xs.length * 5 + 2)
    have later := ih (i+1) (by simpa [Vec.deref] using tail)
    generalize xs.length * 5 + 2 = n at step later ⊢
    simp only [run,at4,next,bind_ok,at8,GlobalId.index] at step ⊢
    exact step.trans later

theorem gnu_retained (live : ∀ id ∈ r.defsym_aliases.val, Retained r files discarded id) :
    discardedAliasValues r files discarded false = ok r := by
  unfold discardedAliasValues
  simp only [run,at0,Bool.false_eq_true,ite_false,at2,alloc.vec.IntoIteratorSharedVec.into_iter,
    core.slice.Slice.iter,bind_ok]
  exact traverse live _ 0 List.drop_zero

theorem gnu_empty (empty : r.defsym_aliases.val = []) :
    discardedAliasValues r files discarded false = ok r :=
  gnu_retained (by simp [empty])

/-- Rest::alias (bald-resolve-run/src/steps.rs:269) binds return field 1
to alias_globals, exported at lib.rs:430 as Resolution.defsym_aliases.
The caller must transport that field to resolution.rs:471. No condition on
the other fields of the post-GC resolution is needed. -/
theorem gnu_from_options (opts : Slice (String × String)) (empty : opts.val = [])
    (exported : aliasIds opts = ok r.defsym_aliases) :
    discardedAliasValues r files discarded false = ok r := by
  rw [empty_ids opts empty] at exported
  exact gnu_empty (by rw [← ok_injective exported]; rfl)

/-- At caller_operands, _264 can have arbitrary post-GC fields. Supply
only the field selected by bind_aliases and export_aliases. The result
contains the same complete record, including the very same globals. -/
theorem gnu_produced (opts : Slice (String × String)) (empty : opts.val = [])
    (state : Resolution (σ := σ)) (objects : Slice (ObjectFile (σ := σ)))
    (rows : Vec (Option (Vec Bool))) :
    ∃ ids, aliasIds opts = ok ids ∧ ids.val = [] ∧
      discardedAliasValues {state with defsym_aliases := ids} objects rows.deref false =
        ok {state with defsym_aliases := ids} :=
  ⟨_,empty_ids opts empty,rfl,gnu_empty rfl⟩

#print axioms gnu_produced
#print axioms gnu_retained
#print axioms gnu_empty
#print axioms gnu_from_options
end bald_script_gc_roots.DriverAliasState
