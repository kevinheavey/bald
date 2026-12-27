import DriverAliasStateProof
import DriverAliasStateControls

open Aeneas Aeneas.Std Result bald_script_gc_roots
namespace DriverAliasStateControls
open DriverAliasState bald_resolve_types bald_input_types
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def files : Slice (ObjectFile (σ := Unit)) := Slice.from [obj] (by scalar_tac)
def rows (dead : Bool) : Discarded := Slice.from [some (mask dead)] (by scalar_tac)

theorem retained : discardedAliasValues resolution files (rows false) false = ok resolution := by
  apply gnu_retained
  intro id mem
  have eq : id = 0#u32 := by simpa [resolution] using mem
  subst id
  refine ⟨global,⟨0#u32,1#u32⟩,obj,symbol,some (mask false),rfl,rfl,rfl,rfl,
    by decide,by decide,rfl,?_⟩
  rintro bits h
  cases h
  rfl

def zeroed : Resolution (σ := Unit) :=
  { resolution with globals := resolution.globals.set 0#usize { global with «def» := .Absolute 0#u64 0#u64 0#u8 false } }

/-- The same GNU walk writes only the alias definition if its section dies. -/
theorem discarded : discardedAliasValues resolution files (rows true) false = ok zeroed := by
  let ids := resolution.defsym_aliases.deref
  have first := (LoopRounds.item ids 0 (0#u32 : GlobalId) [] (by
    simp [ids,resolution,alloc.vec.Vec.deref])).1
  have last := LoopRounds.noItem ids 1 (by simp [ids,resolution,alloc.vec.Vec.deref])
  dsimp only [ids] at first last
  have get : resolution.globals.index_mut_usize 0#usize =
      ok (global,resolution.globals.set 0#usize) := by
    simp [alloc.vec.Vec.index_mut_usize,alloc.vec.Vec.index_usize,resolution]
  have file : Slice.index_usize files 0#usize = ok obj := by simp [Slice.index_usize,files]
  have home : obj.sym_real_section 1#usize = ok (some 1#u32) :=
    ordinary_section obj 1#usize symbol rfl (by decide) (by decide)
  have read : Slice.index_usize (rows true) 0#usize = ok (some (mask true)) := by
    simp [Slice.index_usize,rows]
  have bit : core.option.Option.is_some_and testBit (some (mask true)) 1#u32 = ok true := by
    simp [core.option.Option.is_some_and,testBit,bitCode,SectionId.index,alloc.vec.Vec.index_usize,mask]
  have cast0 : UScalar.cast .Usize (0#u32 : Std.U32) = 0#usize := by apply UScalar.eq_of_val_eq; simp
  have cast1 : UScalar.cast .Usize (1#u32 : Std.U32) = 1#usize := by apply UScalar.eq_of_val_eq; simp
  have defined : global.def = .Section ⟨0#u32,1#u32⟩ := rfl
  change run files (rows true) 9 0 (.arg false) resolution = _
  simp only [run,at0,at2,at4,at8,at11,at15,at19,at6,Bool.false_eq_true,ite_false,ite_true,
    alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter,bind_ok,first,last,
    GlobalId.index,FileId.index,SymbolId.index,cast0,cast1,get,defined,file,home,read,
    core.option.Option.as_ref,bit]
  rfl

theorem sensitive : discardedAliasValues resolution files (rows true) false ≠ ok resolution := by
  rw [discarded]
  intro h
  have eq := congrArg (fun r : Resolution (σ := Unit) => r.globals.val.head?.map (·.def)) (ok_injective h)
  change some (.Absolute 0#u64 0#u64 0#u8 false : Definition) = some (.Section ⟨0#u32,1#u32⟩) at eq
  cases eq

/-- The early return ignores the very same discarded section. -/
theorem lld_control : discardedAliasValues resolution files (rows true) true = ok resolution := by
  change run files (rows true) 9 0 (.arg true) resolution = _
  simp only [run,at0,ite_true,at1]

theorem ordinary :
    let r := { resolution with defsym_aliases := alloc.vec.Vec.new _ }
    discardedAliasValues r files (rows true) false = ok r := by
  exact gnu_from_options (Slice.new _) rfl (empty_ids _ rfl)

#print axioms retained
#print axioms discarded
#print axioms sensitive
#print axioms lld_control
#print axioms ordinary
end DriverAliasStateControls
