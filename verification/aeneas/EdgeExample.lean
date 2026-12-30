import ImageEnds
import ImageSections
import NamedBounds
import RowFollows
import NamedBoundsCases

/-! The ends of an image with code at 0x1000, constants, data at 0x3000 and an empty `.bss`, and the values of names such as `__init_array_start`. -/
open Aeneas Aeneas.Std Result
open bald_layout_symbol_range bald_layout_symbol_range.bald_layout_merge_types
open LinkReference LinkObjects
open NamedBoundsCases (item every letter)
namespace EdgeExample

noncomputable def text := item (6#u64,1#u32,0x1000#u64)
noncomputable def rodata := item (2#u64,1#u32,0x2000#u64)
noncomputable def data := item (3#u64,1#u32,0x3000#u64)
/-- An empty `.bss` with alignment 64. -/
noncomputable def bss : OutputSection (σ := Unit) := { item (3#u64,8#u32,0#u64) with size := 0#u64, align := 64#u64 }

noncomputable def image : Slice (OutputSection (σ := Unit)) := .from [text,rodata,data] (by simp; scalar_tac)
theorem image_ : image.val = [text,rodata,data] := Slice.from_val _ _

theorem fetch {i : Std.Usize} {x} (h : [text,rodata,data][i.val]? = some x) : image.index_usize i = ok x := by
  simp only [Slice.index_usize,Slice.getElem?_Usize_eq,image_,h]

theorem sum (x y z : Std.U64) (_ : x.val+y.val < 2^64) (is : z.val = x.val+y.val) : x+y = ok z ∧ U64.wrapping_add x y = z := by
  obtain ⟨w,run,wrap,w_⟩ := Straight.plus64 x y (by scalar_tac)
  obtain rfl : w = z := UScalar.eq_of_val_eq (w_.trans is.symm)
  exact ⟨run,wrap⟩

theorem last_data : ∃ k : Std.Usize, edges.last_initialized edges.stocked.closure.Insts.CoreOpsFunctionFnTupleShared3OutputSectionBool image (.X86_64,false) (0#u64,0#u64) () =
    ok (some k) ∧ k.val = 2 := by
  obtain ⟨d,run,none_,some_⟩ := ImageEnds.data_exact edges.stocked.closure.Insts.CoreOpsFunctionFnTupleShared3OutputSectionBool () image (0#u64,0#u64) (fun _ _ => rfl)
  rw [image_] at none_ some_
  have yes : ImageEnds.initialized (0#u64,0#u64) data = true := by decide +kernel
  cases d with
  | none => have := none_ rfl data (by simp); rw [yes] at this; cases this
  | some k =>
    obtain ⟨⟨s,at_,-⟩,later⟩ := some_ k rfl
    have lt : k.val < 3 := (List.getElem?_eq_some_iff.mp at_).1
    refine ⟨k,run,?_⟩
    by_contra ne
    have := later 2 data (by omega) rfl
    rw [yes] at this; cases this

theorem last_text : ∃ c : Std.Usize, edges.last_code image = ok (some c) ∧ c.val = 0 := by
  obtain ⟨r,run,none_,some_⟩ := ImageEnds.code_exact image
  rw [image_] at none_ some_
  cases r with
  | none => exact absurd (by unfold ImageEnds.code; decide +kernel) (none_ rfl text (by simp))
  | some c =>
    obtain ⟨a,le,all_,-,lt,-⟩ := some_ c rfl
    refine ⟨c,run,?_⟩
    have lt : c.val < 3 := lt
    by_contra ne
    have : ∀ s ∈ [rodata,data],¬ImageEnds.code s := by unfold ImageEnds.code; decide +kernel
    rcases (by omega : c.val = 1 ∨ c.val = 2) with h | h
    · exact this rodata (by simp) (all_ 1 rodata (by omega) (by omega) rfl)
    · exact this data (by simp) (all_ 2 data (by omega) (by omega) rfl)

/-- **The code ends at 0x1010, the data at 0x3010, and `__bss_start` and `_end` are behind that on a multiple of 64.** -/
theorem ends : ∃ e : edges.Ends, edges.stocked image (some bss) (0#u64,0#u64) = ok (some e) ∧ e.code = 0x1010#u64 ∧ e.data = 0x3010#u64 ∧ e.bss.val = 0x3040 := by
  obtain ⟨k,data_,k_⟩ := last_data
  obtain ⟨c,code_,c_⟩ := last_text
  have three : (Slice.len image).val = 3 := by rw [Slice.len_val,Slice.length,image_]; rfl
  obtain ⟨n,sub,wrap,n_⟩ := Straight.minusSize (Slice.len image) 1#usize (by rw [three]; decide)
  have n_ : n.val = 2 := by rw [n_,three]; rfl
  obtain ⟨a1,a2⟩ := sum 0x3000#u64 16#u64 0x3010#u64 (by decide) rfl
  obtain ⟨b1,b2⟩ := sum 0x1000#u64 16#u64 0x1010#u64 (by decide) rfl
  obtain ⟨s,t,run,start,-⟩ := ImageEnds.stocked_exact (some bss) data_ code_ (x := data) (y := text) (w := data) (vc := 0x1010#u64) (vd := 0x3010#u64) (vz := 0x3010#u64)
    ⟨fetch (by rw [k_]; rfl),by decide +kernel,a1,a2⟩ ⟨fetch (by rw [c_]; rfl),b1,b2⟩ ⟨n,sub,wrap,fetch (by rw [n_]; rfl),a1,a2⟩ (by decide)
    (by rintro s ⟨⟩ _ _; exact ⟨6,by decide +kernel,by decide,by decide⟩)
  exact ⟨_,run,rfl,rfl,(start.2 rfl rfl).trans (by decide +kernel)⟩

/-- For a `.bss` with bytes in the file the general way decides, and here the one above. -/
theorem taken (general) : ∃ e : edges.Ends, edges.stocked image (some bss) (0#u64,0#u64) = ok (some e) ∧ edges.proved general image (some bss) (0#u64,0#u64) = ok (e.code,e.data,e.bss,e.image) := by
  obtain ⟨e,run,-⟩ := ends
  exact ⟨e,run,ImageEnds.proved_exact general run (by rintro s ⟨⟩; exact .inl rfl)⟩
theorem general (g) : edges.proved g image (some data) (0#u64,0#u64) = ok g := ImageEnds.proved_stored g image _ (by decide +kernel) (by decide +kernel)

/-- The sections with memory, in the order of the link: a section without memory is left out. -/
noncomputable def comment := item (0#u64,1#u32,0#u64)
theorem placed_two : ∃ v, edges.placed (σ := Unit) (.from [data,comment,text] (by simp; scalar_tac)) (.from [2#u32,1#u32,0#u32] (by simp; scalar_tac)) false none = ok v ∧ v.val = [text,data] := by
  obtain ⟨v,run,is⟩ := ImageSections.placed_exact (outsecs := .from [data,comment,text] (by simp; scalar_tac)) (order := .from [2#u32,1#u32,0#u32] (by simp; scalar_tac))
    (picked := [text,comment,data]) (by
      unfold ImageSections.Picks
      rw [Slice.from_val,Slice.from_val]
      exact .cons rfl (.cons rfl (.cons rfl .nil)))
  exact ⟨v,run,is.trans (by simp [ImageSections.counted,text,data,comment,item])⟩

/-- Sections and what a later stage makes of them stay in step. -/
theorem same : ∃ image : List Nat, List.Forall₂ (fun s n => n = s.addr.val) ([text,comment,data].filter ImageSections.counted) image ∧ image.Sublist [0x1000,0,0x3000] := by
  obtain ⟨l,a,b,-⟩ := ImageSections.rows (R := fun (s : OutputSection (σ := Unit)) (n : Nat) => n = s.addr.val) (picked := [text,comment,data]) (after := [0x1000,0,0x3000])
    (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
  exact ⟨l,a,b⟩

/-! ## Names -/

noncomputable def outs : NamedBounds.Outputs Unit := .from [data] (by simp; scalar_tac)

theorem found : NamedBounds.lookup Unit [(letter,0#u32)] letter = ok (some 0#u32) ∧ NamedBounds.has Unit [(letter,0#u32)] letter = ok true ∧
    NamedBounds.lookup Unit [] letter = ok none ∧ NamedBounds.has Unit [] letter = ok false := ⟨rfl,rfl,rfl,rfl⟩

theorem bounds_absent : ∃ r, section_bounds outs [] letter false none = ok r ∧ r = (0#u64,0#u64) := by
  obtain ⟨r,run⟩ : ∃ r, section_bounds outs [] letter false none = ok r := by
    have f := found.2.2.1
    unfold NamedBounds.lookup at f
    refine ⟨(0#u64,0#u64),?_⟩
    unfold section_bounds
    simp only [f,bind_ok,core.option.Option.map,core.option.Option.unwrap_or_else,section_bounds.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairU64U64.call_once,
      core.option.Option.filter,lift,core.option.Option.unwrap_or]
    simp
  exact ⟨r,run,NamedBounds.absent rfl run⟩

-- The builds add in different ways.
set_option linter.unusedSimpArgs false in
/-- **`__start_x` and `__stop_x`** of a section that exists. -/
theorem array_there : ∃ r, array_bounds outs [(letter,0#u32)] letter 7#u64 none = ok r ∧ r.1 = 0x3000#u64 ∧ r.2.val = 0x3010 := by
  have here : outs.val[(0#u32 : Std.U32).val]? = some data := by rw [show outs.val = _ from Slice.from_val _ _]; rfl
  obtain ⟨r,run⟩ : ∃ r, array_bounds outs [(letter,0#u32)] letter 7#u64 none = ok r := by
    have f := found.1
    have g := found.2.1
    unfold NamedBounds.lookup at f
    unfold NamedBounds.has at g
    have at_ : outs.index_usize (UScalar.cast .Usize 0#u32) = ok data := by
      have same : (UScalar.cast .Usize 0#u32 : Std.Usize).val = (0#u32 : Std.U32).val := by scalar_tac
      simp only [Slice.index_usize,Slice.getElem?_Usize_eq,same,here]
    obtain ⟨p1,p2⟩ := sum 0x3000#u64 16#u64 0x3010#u64 (by decide) rfl
    have p1 : data.addr + data.size = ok 0x3010#u64 := p1
    have p2 : U64.wrapping_add data.addr data.size = 0x3010#u64 := p2
    refine ⟨(data.addr,0x3010#u64),?_⟩
    unfold array_bounds section_bounds
    simp [f,g,core.option.Option.map,core.option.Option.unwrap_or_else,section_bounds.closure.Insts.CoreOpsFunctionFnOnceTupleShared3OutputSectionIdPairU64U64.call_once,
      OutputSectionId.index,at_,p1,p2,lift]
  exact ⟨r,run,NamedBounds.array found.2.1 found.1 here (by decide +kernel) run⟩

/-- One that doesn't exist is empty. -/
theorem array_empty : ∃ r, array_bounds outs [] letter 7#u64 none = ok r ∧ r.1 = r.2 := by
  obtain ⟨r,run⟩ : ∃ r, array_bounds outs [] letter 7#u64 none = ok r := by
    have g := found.2.2.2
    unfold NamedBounds.has at g
    refine ⟨(7#u64,7#u64),?_⟩
    unfold array_bounds
    simp [g,core.option.Option.map_or]
  exact ⟨r,run,NamedBounds.no_array rfl run⟩

/-- A section `numbers` keeps its name in the output, and `.text.numbers` is another one. -/
theorem kept : Named.outputName (LinkReserved.ascii "numbers") = LinkReserved.ascii "numbers" ∧ Named.outputName (LinkReserved.ascii ".text.numbers") ≠ LinkReserved.ascii "numbers" := by
  have id_ : sectionIdentifier (LinkReserved.ascii "numbers") = true := by decide +kernel
  have other : LinkReserved.ascii "numbers" ≠ LinkReserved.ascii "LARGE_COMMON" := by decide +kernel
  exact ⟨(RowFollows.c_name id_ other (LinkReserved.ascii "numbers")).mp (by decide +kernel),fun h => absurd ((RowFollows.c_name id_ other (LinkReserved.ascii ".text.numbers")).mpr h) (by decide +kernel)⟩

#print axioms ends
#print axioms taken
#print axioms general
#print axioms placed_two
#print axioms same
#print axioms bounds_absent
#print axioms array_there
#print axioms array_empty
#print axioms kept
end EdgeExample
