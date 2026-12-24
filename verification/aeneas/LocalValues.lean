import LayoutLocalValue

/-! The value that `visit` gives a local symbol, for each kind of definition. The function for
absolute symbols and merged sections, `section_sym_value`, is arbitrary here: `SymbolValues`
proves what it gives. The theorems are about calls that return. -/
open Aeneas Aeneas.Std Result
namespace LocalValues
open bald_layout_local_value bald_layout_local_value.bald_input_types bald_layout_local_value.bald_layout_placement
open bald_layout_local_value.bald_layout_merge_types
variable {σ : Type} [Foreign σ] [Calls σ]
abbrev Tables (σ : Type) [Foreign σ] := LocalLayout (σ := σ)
abbrev Object (σ : Type) [Foreign σ] := ObjectFile (σ := σ)
abbrev Place := Option (SectionId × Placement)

/-- The call returned and left this value in the slot of the symbol. -/
def Gives (l : Tables σ) (file : Std.Usize) (obj : Object σ) (i : Std.Usize) (v : SymbolValue) : Prop :=
  ∃ wide old flag placed dropped flag', eager.visit wide l file obj i old flag = ok ((placed,dropped),v,flag')

private theorem split {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (do let x ← m; f x) = ok y) :
    ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

private theorem evaluated {l : Tables σ} {file i : Std.Usize} {obj : Object σ} {v : SymbolValue} (run : Gives l file obj i v) :
    ∃ placed dropped, evaluate l file obj i = ok (v,placed,dropped) := by
  obtain ⟨_,_,_,_,_,_,run⟩ := run
  unfold eager.visit at run
  obtain ⟨⟨a,p,d⟩,one,run⟩ := split run
  simp only [uncurry_apply_pair,SymbolValue.resolved,bind_ok] at run
  iterate 5 (obtain ⟨_,-,run⟩ := split run)
  simp only [Result.ok.injEq,Prod.mk.injEq] at run
  exact ⟨p,d,by rw [one,run.2.1]⟩

/-- The symbol, and the place of its section if the file has one. -/
structure Reads (l : Tables σ) (file : Std.Usize) (obj : Object σ) (i : Std.Usize) (s : bald_elf_abi.Sym) (at_ : Place) : Prop where
  symbol : obj.symbols.index_usize i = ok s
  /-- Bald numbers symbols with 32 bits. -/
  few : i.val < 2^32
  place : ∃ row, l.placements.index_usize file = ok row ∧ placed obj i row = ok at_

/-- An undefined symbol, such as the first one of each table, is zero. -/
theorem undefined {l : Tables σ} {file i : Std.Usize} {obj : Object σ} {v : SymbolValue} {s at_} (reads : Reads l file obj i s at_)
    (none_ : s.st_shndx.val = 0) (run : Gives l file obj i v) : v.val = 0 := by
  obtain ⟨p,d,run⟩ := evaluated run
  obtain ⟨row,here,place⟩ := reads.place
  have zero : s.st_shndx = 0#u16 := UScalar.eq_of_val_eq none_
  unfold evaluate at run
  simp only [reads.symbol,here,place,bind_ok,bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF,zero] at run
  obtain ⟨_,-,run⟩ := split run
  simp at run
  rw [← run.1]
  rfl

private theorem kept {p : Placement} (dropped : p.out_sec.val ≠ 0) (frame : p.out_sec.val ≠ 1) (sec : SectionId) :
    core.option.Option.is_some_and evaluate.closure.Insts.CoreOpsFunctionFnOnceTuplePairSectionIdShared3PlacementBool
      (some (sec,p)) () = ok false := by
  have a : p.out_sec ≠ (0#u32 : Std.U32) := fun h => dropped (by rw [h]; rfl)
  have b : p.out_sec ≠ (1#u32 : Std.U32) := fun h => frame (by rw [h]; rfl)
  simp [core.option.Option.is_some_and,evaluate.closure.Insts.CoreOpsFunctionFnOnceTuplePairSectionIdShared3PlacementBool.call_once,
    PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,DROPPED,EH_FRAME_SEC,PlacementTarget.DROPPED,PlacementTarget.EH_FRAME,a,b]

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem numbered {file i : Std.Usize} {id : InputSymbolId} (few : i.val < 2^32)
    (run : InputSymbolId.from_usize_unchecked file i = ok id) : id.sym.val = i.val := by
  unfold InputSymbolId.from_usize_unchecked at run
  obtain ⟨_,-,run⟩ := split run
  obtain ⟨sym,number,run⟩ := split run
  have number : sym = UScalar.cast .U32 i := by
    -- Only the build with overflow checks asserts the bound.
    unfold SymbolId.from_usize_unchecked at number
    simp only [lift,bind_ok,massert] at number
    first
      | (split at number
         · simpa using number.symm
         · simp at number)
      | simpa using number.symm
  simp only [InputSymbolId.new,Result.ok.injEq] at run
  subst run number
  simp
  exact few

/-- A symbol of a kept section gets what `section_address` gives. -/
private theorem addressed {l : Tables σ} {file i : Std.Usize} {obj : Object σ} {v : SymbolValue} {s sec} {p : Placement}
    (reads : Reads l file obj i s (some (sec,p))) (defined : s.st_shndx.val ≠ 0) (dropped : p.out_sec.val ≠ 0)
    (frame : p.out_sec.val ≠ 1) (elf64 : obj.elf32 = false) (run : Gives l file obj i v) :
    ∃ id, id.sym.val = i.val ∧ section_address l obj (id,s) (some (sec,p)) = ok v := by
  obtain ⟨_,_,run⟩ := evaluated run
  obtain ⟨row,here,place⟩ := reads.place
  have some_ : s.st_shndx ≠ 0#u16 := fun h => defined (by rw [h]; rfl)
  have label : frame_label l file (some (sec,p)) s.st_value = ok none := by
    simp [frame_label,core.option.Try.branch,core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default,PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,
      EH_FRAME_SEC,PlacementTarget.EH_FRAME,frame]
  unfold evaluate at run
  simp only [reads.symbol,here,place,bind_ok,bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF,kept dropped frame,label,
    elf64,core.option.Option.is_none] at run
  simp only [some_,decide_false,Bool.false_eq_true,ite_false] at run
  obtain ⟨id,number,run⟩ := split run
  obtain ⟨x,address,run⟩ := split run
  simp only [Result.ok.injEq,Prod.mk.injEq] at run
  exact ⟨id,numbered reads.few number,run.1 ▸ address⟩

/-- A symbol of a section that is copied as a whole gets the address of its place. -/
theorem ordinary {l : Tables σ} {file i : Std.Usize} {obj : Object σ} {v : SymbolValue} {s sec} {p : Placement}
    (reads : Reads l file obj i s (some (sec,p))) (defined : s.st_shndx.val ≠ 0) (abs : s.st_shndx.val ≠ 0xfff1)
    (elf64 : obj.elf32 = false) {o : OutputSectionId} (output : p.out_sec.output_section = ok (some o)) {x : OutputSection}
    (there : l.outsecs.val[o.val]? = some x) (run : Gives l file obj i v) :
    v.val = (x.addr.val + p.offset.val + s.st_value.val) % 2^64 := by
  have big : 2 < p.out_sec.val := by
    unfold PlacementTarget.output_section at output
    simp only [PlacementTarget.MERGE] at output
    split at output
    · rename_i h; exact h
    · simp at output
  obtain ⟨id,number,run⟩ := addressed reads defined (by omega) (by omega) elf64 run
  have far : s.st_shndx ≠ 65521#u16 := fun h => abs (by rw [h]; rfl)
  have at_ : l.outsecs.index_usize (UScalar.cast .Usize o) = ok x := by
    have same : (UScalar.cast .Usize o : Std.Usize).val = o.val := by scalar_tac
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq,same,there]
  have is : ordinary_address l.outsecs (some (sec,p)) false s.st_value =
      ok (some (core.num.U64.wrapping_add (core.num.U64.wrapping_add x.addr p.offset) s.st_value)) := by
    simp [ordinary_address,core.option.Try.branch,output,OutputSectionId.index,at_,lift]
  simp only [section_address,uncurry_apply_pair,bind_ok,bald_elf_abi.Sym.is_abs,bald_elf_abi.SHN_ABS,far,decide_false,
    is,Result.ok.injEq] at run
  rw [← run]
  simp only [core.num.U64.wrapping_add_val_eq,UScalar.size]
  scalar_tac

/-- A symbol of a merged section gets the result of `section_sym_value`. -/
theorem merged {l : Tables σ} {file i : Std.Usize} {obj : Object σ} {v w : SymbolValue} {s sec} {p : Placement}
    (reads : Reads l file obj i s (some (sec,p))) (defined : s.st_shndx.val ≠ 0) (kind : p.out_sec.val = 2)
    (elf64 : obj.elf32 = false)
    (value : ∀ id del, id.sym.val = i.val →
      bald_layout_local_value.bald_layout_assign_symbols.section_sym_value obj id (some (sec,p)) l.outsecs l.merge del = ok (.Ok w))
    (run : Gives l file obj i v) : v = w := by
  obtain ⟨id,number,run⟩ := addressed reads defined (by omega) (by omega) elf64 run
  have low : p.out_sec.output_section = ok none := by
    have : ¬p.out_sec > (2#u32 : Std.U32) := by scalar_tac
    simp only [PlacementTarget.output_section,PlacementTarget.MERGE,this,ite_false]
  have none_ (b : Bool) : ordinary_address l.outsecs (some (sec,p)) b s.st_value = ok none := by
    cases b <;> simp [ordinary_address,core.option.Try.branch,low,core.option.FromResidual.from_residual]
  simp only [section_address,uncurry_apply_pair,bind_ok,bald_elf_abi.Sym.is_abs,none_] at run
  obtain ⟨_,-,run⟩ := split run
  simp only [value _ _ number,bind_ok,core.result.Result.unwrap_or,Result.ok.injEq] at run
  exact run.symm

#print axioms undefined
#print axioms ordinary
#print axioms merged
end LocalValues
