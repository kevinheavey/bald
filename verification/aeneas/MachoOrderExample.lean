import MachoOrder
import RunForward

/-! Two files with three atoms and one, of which the second goes first. An order file names the last atom of the first file. -/
open Aeneas Aeneas.Std Result bald_macho_order_file RunForward
namespace MachoOrderExample

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h
def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : alloc.vec.Vec α := .from l h

def part : bald_macho_input.MachoSection := ⟨slice [],slice [],0#u64,8#u64,0#u32,2#u32,0#u64,0#u32,0#u32,vec [],none⟩
def object (layout : Std.U32) (sections : alloc.vec.Vec bald_macho_input.MachoSection) : bald_macho_input.MachoObject := {
  copy_hashes := none, «name» := "a.o", data := slice [], cputype := 0#i32, cpusubtype := 0#i32, flags := 0#u32, layout_order := layout, platform := 0#u8, minimum_os := 0#u32
  has_weak_definitions := false, lto_generated := false, lto_mtime := 0#u32, lto_weak_losers := none, sections, symbols := vec [], references := (), has_indirect_symbols := false
  sym_name_lens := slice [], sym_name_starts := slice [], sym_name_hashes := slice [], linker_options := vec [], optimization_hints := vec [], data_in_code := (0#u32,0#u32), sym_sect := vec []
  strtab_off := 0#usize, strtab_len := 0#usize }
def objects : Slice bald_macho_input.MachoObject := slice [object 2#u32 (vec [part,part,part]),object 1#u32 (vec [part])]

/-- Only the third section of a file has a rank. -/
def rank : core.ops.function.FnMut Unit Std.Usize (Option Std.Usize) :=
  ⟨⟨fun _ s => ok (if s = 2#usize then some 7#usize else none)⟩,fun _ s => ok (if s = 2#usize then some 7#usize else none,())⟩
def ranks : core.ops.function.Fn Unit bald_macho_input.MachoObject Unit := ⟨⟨⟨fun _ _ => ok ()⟩,fun _ _ => ok ((),())⟩,fun _ _ => ok ()⟩

theorem small_ : MachoOrder.Small objects.val := by
  rw [show objects.val = _ from Slice.from_val _ _]
  refine ⟨by decide,fun o m => ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> simp [object,vec]

theorem plain : every objects (slice [1#usize,0#usize]) = ok (vec [⟨1#u32,0#u32⟩,⟨0#u32,0#u32⟩,⟨0#u32,1#u32⟩,⟨0#u32,2#u32⟩]) := by
  forward [slice,vec,objects,object,part,U32.rMax]

theorem single (x : MachoOrder.Row) (h : [x].length ≤ Std.Usize.max) : core.slice.Slice.sort_unstable MachoOrder.ord (.from [x] h) = ok (.from [x] h) := by
  obtain ⟨t,run,perm,_⟩ := Straight.result (core.slice.Slice.sort_unstable.spec MachoOrder.ord (.from [x] h) _ MachoOrder.ordered)
  rw [Slice.from_val] at perm
  exact run.trans (congrArg ok ((Slice.eq_iff ..).mpr ((List.perm_singleton.mp perm).trans (Slice.from_val _ _).symm)))

theorem named : ranked rank ranks objects (slice [1#usize,0#usize]) () = ok ⟨vec [⟨0#u32,2#u32⟩,⟨1#u32,0#u32⟩,⟨0#u32,0#u32⟩,⟨0#u32,1#u32⟩],1#usize⟩ := by
  have sort := single
  unfold core.slice.Slice.sort_unstable at sort
  forward [slice,vec,objects,object,part,U32.rMax,rank,ranks,↓sort]

/-- **Both lists have the four atoms**, each once. -/
theorem all : (∃ l, every objects (slice [1#usize,0#usize]) = ok l ∧ l.val.length = 4 ∧ l.val.Nodup) ∧
    ∃ l, ranked rank ranks objects (slice [1#usize,0#usize]) () = ok l ∧ l.atoms.val.length = 4 ∧ l.atoms.val.Nodup ∧ ∃ a ∈ l.atoms.val, a.object.val = 0 ∧ a.section.val = 1 := by
  have files : ((slice [1#usize,0#usize]).val.map (·.val)).Perm (List.range objects.val.length) := by
    rw [show (slice [1#usize,0#usize]).val = _ from Slice.from_val _ _,show objects.val = _ from Slice.from_val _ _]; decide
  refine ⟨⟨_,plain,?_,(MachoOrder.listed files (.of_eq (MachoOrder.every_is small_ plain))).once⟩,_,named,?_,(MachoOrder.listed files (MachoOrder.ranked_is small_ files named)).once,?_⟩
  · simp [vec]
  · simp [vec]
  · refine ((MachoOrder.listed files (MachoOrder.ranked_is small_ files named)).has 0 1).mpr ⟨object 2#u32 (vec [part,part,part]),?_,?_⟩
    · rw [show objects.val = _ from Slice.from_val _ _]; rfl
    · simp [object,vec]

#print axioms all
end MachoOrderExample
