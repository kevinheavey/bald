import RunForward
import GrownAll
import GrownStorageCases

/-! `grow_exact` for the names of `GrownStorageCases`: one grows, one goes to a library, one gets its size from the events in their order, and the last one has no storage. -/
open Aeneas Aeneas.Std Result bald_resolve_dso_commons GrownStorageCases RunForward
open bald_dso_definitions (DsoSym)
open bald_dynamic (SharedObject)
namespace GrownExample
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- What the libraries define, and the alignments that Bald works out for that. -/
def defs (n : Slice Std.U8) (u : SharedObject (σ := Unit)) : Option DsoSym := match n.val with | x :: _ => (u.defs.find? fun d => d.1 = x).map (·.2) | [] => none
def aligns (u : SharedObject (σ := Unit)) (d : DsoSym) : Nat := match (u.copy_alignment d).match with | .ok a => a.val | _ => 0

theorem told : Told defs aligns where
  definition _ _ := rfl
  alignment u d a h := by unfold aligns; rw [h]; rfl

/-- The events of `c`: the libraries, the weak definition and the storage. -/
def events : Slice GrownEvents.Ev := list [(1#usize,0#usize,.Shared 16#u64),(3#usize,0#usize,.Shared 12#u64),(0#usize,1#usize,.Weak),(2#usize,1#usize,.Common 4#u64)]
def sorted : Slice GrownEvents.Ev := list [(0#usize,1#usize,.Weak),(1#usize,0#usize,.Shared 16#u64),(2#usize,1#usize,.Common 4#u64),(3#usize,0#usize,.Shared 12#u64)]

/-- The events in their order. -/
noncomputable def inOrder (s : Slice GrownEvents.Ev) : Slice GrownEvents.Ev := (sort_ok s).choose

theorem sorts (s : Slice GrownEvents.Ev) : alloc.slice.Slice.sort_by_key lld.grow.closure_6.Insts.CoreOpsFunctionFnMutTupleShared9TupleUsizeUsizeEventPairUsizeUsize
    (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) s () = ok (inOrder s) := (sort_ok s).choose_spec.1

theorem order {h} : inOrder (Slice.from [(1#usize,0#usize,.Shared 16#u64),(3#usize,0#usize,.Shared 12#u64),(0#usize,1#usize,.Weak),(2#usize,1#usize,.Common 4#u64)] h) = sorted := by
  have is := (sort_ok events).choose_spec.2
  have order : (events.val.map view).mergeSort before = sorted.val.map view := by
    simp [events,sorted,list,view,List.mergeSort,List.MergeSort.Internal.splitInTwo,before]
  have injective : Function.Injective view := fun a b h => by
    simp only [view,Prod.mk.injEq] at h
    exact Prod.ext (UScalar.eq_of_val_eq h.1) (Prod.ext (UScalar.eq_of_val_eq h.2.1) h.2.2)
  exact Slice.ext _ _ (List.map_injective_iff.mpr injective (is.trans order))

/-- A map with one name is read in the only order there is. -/
theorem ties_one {α : Type} (x : α) : (core.slice.Slice.ties [x]).val = [x] := List.perm_singleton.mp (core.slice.Slice.ties [x]).property

theorem zeros4 : core.num.U64.trailing_zeros 16#u64 = 4#u32 := by decide +kernel
theorem zeros3 : core.num.U64.trailing_zeros 4104#u64 = 3#u32 := by decide +kernel
theorem eight : Std.U64.wrapping_shl 1#u64 3#u32 = 8#u64 := by decide +kernel
theorem eight' : (1#u64 <<< 3#u32 : Result Std.U64) = ok 8#u64 := rfl
theorem binds : (33#u8 >>> 4#i32 : Result Std.U8) = ok 2#u8 := rfl

theorem runs : ∃ out, lld.grow .alone names libraries objects ranks none = ok out ∧ out.1.globals.val.map shown = [[64,8],[0,1,8],[12,8],[]] := by
  refine ⟨?_,?_,?_⟩
  rotate_left
  · forward [lld.grow,names,libraries,objects,ranks,library,object,list,vec,variable_,sections,head,none_,weak,common,global,calls,
      bald_par.Items.of,bald_par.Par.cut,bald_par.Cut.runs,bald_par.Adapts.adapted,bald_par.Items.mapRuns,bald_par.Runs.mapRuns,bald_par.Runs.items,bald_par.Items.all,bald_par.numbered,bald_par.index,
      bald_par.each,bald_par.kept,bald_par.chosen,bald_par.vec,zeros3,zeros4,eight,eight',binds,Std.U32.rMax,core.cmp.impls.OrdU64.max,core.cmp.impls.OrdU32.min,
      bald_elf_abi.SHN_COMMON,bald_elf_abi.SHN_UNDEF,bald_elf_types.SHN_COMMON,bald_elf_types.SHT_NOBITS,bald_elf_types.STB_WEAK,bald_elf_types.STT_FUNC,bald_elf_types.STT_GNU_IFUNC,bald_elf_types.STT_NOTYPE,bald_elf_types.STT_OBJECT,bald_resolve_types.RANK_UNDEF,↓sorts,order,events,sorted,ties_one]
    exact rfl
  · rfl

/-- A weak definition stood before the storage of `c`, and of no other name. -/
theorem interrupted : ∀ k : Std.U32, Interrupted names.positional_history.val names.globals.val k ↔ k = 2#u32 := by
  intro k
  constructor
  · rintro ⟨⟨f,mem⟩,_⟩
    simp only [names,vec,alloc.vec.Vec.from_val,List.mem_singleton,bald_resolve_types.PositionalHistory.WeakDefinition.injEq] at mem
    exact mem.1
  · rintro rfl
    exact ⟨⟨0#u32,by simp [names,vec]⟩,global 99#u8 (.Common 4#u64 4#u64),4#u64,4#u64,by simp [names,vec],rfl⟩

/-- **`grow_exact` for this link.** `a` grows to 64 bytes, `b` goes to the first library, and `c` gets the 12 bytes of the second one:
the weak definition took the place of the first one, which has 16. -/
theorem outcomes : ∃ r back gave, lld.grow .alone names libraries objects ranks none = ok (r,back) ∧ r.globals.val.map shown = [[64,8],[0,1,8],[12,8],[]] ∧
    ∀ (k : bald_input_types.GlobalId) g, names.globals.val[k.val]? = some g → isCommon g = true →
      ∃ n g1, Outcome defs aligns libraries.val objects.val ranks none names r gave k g n g1 := by
  obtain ⟨⟨r,back⟩,ran,is⟩ := runs
  obtain ⟨gave,_,_,_,_,_,each⟩ := grow_exact told (by simp [libraries,list]) (by simp [names,vec]) ran
  exact ⟨r,back,gave,ran,is,each⟩

#print axioms outcomes
end GrownExample
