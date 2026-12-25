import IfuncOrigins
import LoopRounds
/-! An IFUNC for which `shared` and `one_function` say something: its file calls it `f` and nobody else can, and `g` is a global alias. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases
-- The fields of an object are found one by one.
set_option linter.unusedTactic false
namespace IfuncOrigins
open MapLooks IfuncSlots
open bald_got_key (GotTarget)
namespace Example

inductive World : Type
instance : Foreign World := by constructor <;> exact Unit

/-- Nothing that the names don't use. -/
def rest : bald_resolve_types.Resolution (σ := World) := by
  repeat' first
  | exact alloc.vec.Vec.new _
  | exact none
  | exact false
  | exact 0#usize
  | exact ⟨[]⟩
  | exact ()
  | constructor!

/-- The resolver at the start of section 1. -/
def symbol : bald_elf_abi.Sym := ⟨1#u32,10#u8,0#u8,1#u16,0#u64,0#u64⟩

def bare : bald_input_types.ObjectFile (σ := World) := by
  repeat' first
  | exact none
  | exact false
  | exact 0#usize
  | exact 0#u64
  | exact 0#u32
  | exact 0#u16
  | exact 0#u8
  | exact ()
  | exact Array.repeat _ 0#u32
  | exact .from [] (by simp)
  | constructor!

/-- The file. One symbol is enough, because both names have the same place. -/
def files : Slice (bald_input_types.ObjectFile (σ := World)) := .from [{bare with symbols := .from [symbol] (by simp; scalar_tac)}] (by simp; scalar_tac)

/-- The name `g`, which stands for that symbol. -/
def named : bald_resolve_types.Global := ⟨(.from [103#u8] (by simp; scalar_tac) : Slice Std.U8),0#u32,.Section ⟨0#u32,0#u32⟩,0#u8,10#u8,0#u8,0#u8,.None,false,false,0#u8⟩

def names : bald_resolve_types.Resolution (σ := World) := {rest with globals := .from [named] (by simp; scalar_tac)}

def f : GotTarget := .Local 0#u32 0#u32
def g : GotTarget := .Global 0#u32

private theorem read {T : Type} (x : T) : Slice.index_usize (.from [x] (by simp; scalar_tac)) (UScalar.cast .Usize (0#u32 : Std.U32)) = ok x := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq]
  simp

private theorem place_ : (do
      let i ← bald_input_types.FileId.index 0#u32
      let object ← Slice.index_usize files i
      let j ← bald_input_types.SymbolId.index 0#u32
      let sec ← bald_input_types.ObjectFile.sym_real_section object j
      let sym ← Slice.index_usize object.symbols j
      ok (some ((0#u32 : bald_input_types.FileId),sec,sym.st_value))) = ok (some (0#u32,some 1#u32,0#u64)) := by
  have section_ : bald_input_types.ObjectFile.sym_real_section {bare with symbols := .from [symbol] (by simp; scalar_tac)} (UScalar.cast .Usize (0#u32 : Std.U32)) = ok (some 1#u32) := by
    unfold bald_input_types.ObjectFile.sym_real_section
    simp only [read,bind_ok]
    have a : bald_elf_types.SHN_UNDEF = 0#u16 := by unfold bald_elf_types.SHN_UNDEF; rfl
    have b : bald_elf_types.SHN_LORESERVE = 65280#u16 := by unfold bald_elf_types.SHN_LORESERVE; rfl
    have one : (UScalar.cast .U32 (1#u16 : Std.U16) : Std.U32) = 1#u32 := UScalar.eq_of_val_eq (by simp)
    simp only [symbol,a,b]
    simp [lift,one,bald_input_types.SectionId.from_u32]
  simp only [bald_input_types.FileId.index,bald_input_types.SymbolId.index,bind_ok,files,read,section_]
  rfl

theorem place_f : resolver_place files names f = ok (some (0#u32,some 1#u32,0#u64)) := by
  unfold resolver_place f
  exact (bind_tc_ok _ _).trans place_

theorem stands : Leads names 0#u32 ⟨0#u32,0#u32⟩ := .defined (g := named) (by simp [names]) rfl

theorem place_g : resolver_place files names g = ok (some (0#u32,some 1#u32,0#u64)) := by
  have origin_ : lld.origin names 0#u32 = ok (some ⟨0#u32,0#u32⟩) := by
    have found : lld.definition names 0#u32 = ok (.Ok ⟨0#u32,0#u32⟩) := by
      have at_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_resolve_types.Global) names.globals (UScalar.cast .Usize (0#u32 : Std.U32)) = ok named := read named
      unfold lld.definition
      simp only [bald_input_types.GlobalId.index,bind_ok,at_]
      rw [show bald_resolve_types.Definition.section named.def = ok (some ⟨0#u32,0#u32⟩) from rfl]
      exact bind_ok _ _
    unfold lld.origin lld.origin_loop
    refine (bind_tc_ok _ _).trans (LoopRounds.last ?_)
    simp only [lld.origin_loop.body]
    obtain ⟨n,it,next⟩ : ∃ n it, core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepUsize ⟨0#usize,names.script_symbols.len,false⟩ = ok (some n,it) := by
      have none_ : names.script_symbols.len = 0#usize := rfl
      rw [none_]
      have le_ : core.iter.range.StepUsize.partialOrdInst.le 0#usize 0#usize = ok (decide ((0#usize : Std.Usize).val ≤ (0#usize : Std.Usize).val)) := rfl
      have lt_ : core.iter.range.StepUsize.partialOrdInst.lt 0#usize 0#usize = ok (decide ((0#usize : Std.Usize).val < (0#usize : Std.Usize).val)) := rfl
      have clone_ : core.iter.range.StepUsize.cloneInst.clone 0#usize = ok 0#usize := rfl
      exact ⟨0#usize,_,by
        unfold core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.ops.range.RangeInclusive.is_empty
        simp only [le_,lt_,clone_,pure]
        simp
        rfl⟩
    rw [next]
    simp only [bind_ok,uncurry]
    rw [show lld.definition _ _ = _ from found]
    exact bind_ok _ _
  unfold resolver_place g
  simp only [origin_,bind_ok]
  exact (bind_tc_ok _ _).trans place_

/-- The place of each name in a table that has only these two. -/
def place (k : GotTarget) : Option Place := if k = f ∨ k = g then some (0#u32,some 1#u32,0#u64) else none

def empty : bald_iplt_table.IpltTable := ⟨⟨[]⟩,alloc.vec.Vec.new _,⟨[]⟩,⟨[]⟩⟩

theorem empty_shared : Shared place empty ⟨[]⟩ := by
  constructor
  · constructor <;> intro _ _ h <;> simp [empty,look] at h
  · intro _ _ _ h; simp [empty,look] at h
  · intro _ _ h; simp [look] at h
end Example
open Example

/-- **The assumptions of `shared` and `one_function` hold together.** The file computes the address of `f`, and `g` gets the same stub as its address. -/
theorem one_function_holds : ∃ t places marks c, add_targets empty ⟨[]⟩ (files,names) (.from [g,f] (by simp; scalar_tac)) false = ok (true,t,places) ∧
    mark_stubs t (.from [f] (by simp; scalar_tac)) (.from [false,false] (by simp; scalar_tac)) = ok marks ∧ share_stubs t (.from [g,f] (by simp; scalar_tac)) marks ⟨[]⟩ = ok c ∧
    look t.slots f ≠ none ∧ look t.slots f = look t.slots g ∧ f ∈ c.keys ∧ g ∈ c.keys := by
  have knows : ∀ k ∈ (Slice.from [g,f] (by simp; scalar_tac) : Slice GotTarget).val, resolver_place files names k = ok (place k) := by
    simp only [Slice.from_val,List.mem_cons,List.not_mem_nil,or_false]
    rintro k (rfl | rfl)
    · rw [place_g]; simp [place]
    · rw [place_f]; simp [place]
  obtain ⟨t,places,run,h,gains⟩ := shared names files (.from [g,f] (by simp; scalar_tac)) false place empty_shared (by simp [empty]) (by simpa using knows)
  have has (k) (mem : k ∈ [g,f]) : look t.slots k ≠ none := gains.all k (by simpa using mem)
  have slots : ∀ k ∈ (Slice.from [g,f] (by simp; scalar_tac) : Slice GotTarget).val, ∃ s, look t.slots k = some s ∧ s.val < (Slice.from [false,false] (by simp; scalar_tac) : Slice Bool).val.length := by
    intro k mem
    obtain ⟨s,s_⟩ := Option.ne_none_iff_exists'.1 (has k (by simpa using mem))
    obtain ⟨j,at_,_⟩ := h.stubs.right k s s_
    have := (List.getElem?_eq_some_iff.1 at_).1
    have := gains.size
    simp [empty] at this
    exact ⟨s,s_,by simp; omega⟩
  have among : ∀ k ∈ (Slice.from [f] (by simp; scalar_tac) : Slice GotTarget).val, k ∈ (Slice.from [g,f] (by simp; scalar_tac) : Slice GotTarget).val := by simp
  obtain ⟨c,run2,same⟩ := one_function files names h _ _ _ ⟨[]⟩ among (by simp) slots knows
  obtain ⟨_,run3,direct,_⟩ := one_address t _ _ _ ⟨[]⟩ among (by simp) slots
  cases ParseRun.same (run2.symm.trans run3)
  obtain ⟨marks,first,second⟩ := ParseRun.bind_ok.1 run2
  obtain ⟨alike,both⟩ := same f g ⟨0#u32,0#u32⟩ (by simp) (by simp) (by simp [place]) (by simp [place]) rfl stands
  have marked : f ∈ c.keys := direct f (by simp)
  exact ⟨t,places,marks,c,run,first,second,has f (by simp),alike,marked,both.1 marked⟩
#print axioms one_function_holds
end IfuncOrigins
