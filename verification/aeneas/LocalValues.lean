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
  place : placed l file obj i = ok at_

/-- An undefined symbol, such as the first one of each table, is zero. -/
theorem undefined {l : Tables σ} {file i : Std.Usize} {obj : Object σ} {v : SymbolValue} {s at_} (reads : Reads l file obj i s at_)
    (none_ : s.st_shndx.val = 0) (run : Gives l file obj i v) : v.val = 0 := by
  obtain ⟨p,d,run⟩ := evaluated run
  have zero : s.st_shndx = 0#u16 := UScalar.eq_of_val_eq none_
  unfold evaluate at run
  simp only [reads.symbol,reads.place,bind_ok,bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF,zero,decide_true,ite_true] at run
  obtain ⟨_,-,run⟩ := split run
  simp only [Result.ok.injEq,Prod.mk.injEq] at run
  rw [← run.1]
  rfl

private theorem kept {p : Placement} (dropped : p.out_sec.val ≠ 0) (frame : p.out_sec.val ≠ 1) (sec : SectionId) :
    without_place (some (sec,p)) = ok false := by
  have a : p.out_sec ≠ (0#u32 : Std.U32) := fun h => dropped (by rw [h]; rfl)
  have b : p.out_sec ≠ (1#u32 : Std.U32) := fun h => frame (by rw [h]; rfl)
  simp [without_place,core.option.Option.is_some_and,without_place.closure.Insts.CoreOpsFunctionFnOnceTuplePairSectionIdShared1PlacementBool.call_once,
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

/-- A defined symbol in the terms of `ordinary_address` and what follows it. -/
private theorem defined_ {l : Tables σ} {file i : Std.Usize} {obj : Object σ} {v : SymbolValue} {s sec} {p : Placement} {r : Option Std.U64}
    (reads : Reads l file obj i s (some (sec,p))) (defined : s.st_shndx.val ≠ 0) (elf64 : obj.elf32 = false)
    (address : ordinary_address l.outsecs (some (sec,p)) (decide (s.st_shndx = 65521#u16)) s.st_value = ok r)
    (run : Gives l file obj i v) :
    r = some v ∨ r = none ∧ (p.out_sec.val ≠ 0 → p.out_sec.val ≠ 1 → other_address l obj (file,i) (some (sec,p)) = ok v) := by
  obtain ⟨_,_,run⟩ := evaluated run
  have some_ : s.st_shndx ≠ 0#u16 := fun h => defined (by rw [h]; rfl)
  unfold evaluate at run
  simp only [reads.symbol,reads.place,bind_ok,bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF,some_,decide_false,Bool.false_eq_true,
    ite_false,bald_elf_abi.Sym.is_abs,bald_elf_abi.SHN_ABS,address,wrapped,elf64] at run
  cases r with
  | some x =>
    simp only [Result.ok.injEq,Prod.mk.injEq] at run
    exact .inl (by rw [run.1])
  | none =>
    refine .inr ⟨rfl,fun dropped frame => ?_⟩
    simp only [kept dropped frame,bind_ok,core.option.Option.is_none,Bool.false_eq_true,ite_false] at run
    obtain ⟨x,other,run⟩ := split run
    simp only [Result.ok.injEq,Prod.mk.injEq] at run
    exact run.1 ▸ other

/-- A symbol of a section that is copied as a whole gets the address of its place. -/
theorem ordinary {l : Tables σ} {file i : Std.Usize} {obj : Object σ} {v : SymbolValue} {s sec} {p : Placement}
    (reads : Reads l file obj i s (some (sec,p))) (defined : s.st_shndx.val ≠ 0) (abs : s.st_shndx.val ≠ 0xfff1)
    (elf64 : obj.elf32 = false) {o : OutputSectionId} (output : p.out_sec.output_section = ok (some o)) {x : OutputSection}
    (there : l.outsecs.val[o.val]? = some x) (run : Gives l file obj i v) :
    v.val = (x.addr.val + p.offset.val + s.st_value.val) % 2^64 := by
  have far : s.st_shndx ≠ 65521#u16 := fun h => abs (by rw [h]; rfl)
  have at_ : l.outsecs.index_usize (UScalar.cast .Usize o) = ok x := by
    have same : (UScalar.cast .Usize o : Std.Usize).val = o.val := by scalar_tac
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq,same,there]
  have is : ordinary_address l.outsecs (some (sec,p)) false s.st_value =
      ok (some (core.num.U64.wrapping_add (core.num.U64.wrapping_add x.addr p.offset) s.st_value)) := by
    simp [ordinary_address,core.option.Try.branch,output,OutputSectionId.index,at_,lift]
  have run := (defined_ reads defined elf64 (by simpa only [far,decide_false] using is) run).resolve_right fun h => by simp at h
  rw [← Option.some.inj run]
  simp only [core.num.U64.wrapping_add_val_eq,UScalar.size]
  scalar_tac

/-- A symbol of a merged section gets the result of `section_sym_value`. -/
theorem merged {l : Tables σ} {file i : Std.Usize} {obj : Object σ} {v w : SymbolValue} {s sec} {p : Placement}
    (reads : Reads l file obj i s (some (sec,p))) (defined : s.st_shndx.val ≠ 0) (kind : p.out_sec.val = 2)
    (elf64 : obj.elf32 = false)
    (value : ∀ id del, id.sym.val = i.val →
      bald_layout_local_value.bald_layout_assign_symbols.section_sym_value obj id (some (sec,p)) l.outsecs l.merge del = ok (.Ok w))
    (run : Gives l file obj i v) : v = w := by
  have low : p.out_sec.output_section = ok none := by
    have : ¬p.out_sec > (2#u32 : Std.U32) := by scalar_tac
    simp only [PlacementTarget.output_section,PlacementTarget.MERGE,this,ite_false]
  have none_ (b : Bool) : ordinary_address l.outsecs (some (sec,p)) b s.st_value = ok none := by
    cases b <;> simp [ordinary_address,core.option.Try.branch,low,core.option.FromResidual.from_residual]
  have run := ((defined_ reads defined elf64 (none_ _) run).resolve_left (by simp)).2 (by omega) (by omega)
  simp only [other_address,uncurry_apply_pair] at run
  obtain ⟨_,number,run⟩ := split run
  obtain ⟨_,-,run⟩ := split run
  simp only [value _ _ (numbered reads.few number),bind_ok,core.result.Result.unwrap_or,Result.ok.injEq] at run
  exact run.symm

/-- An absolute symbol has the result of `section_sym_value`, which is its own value (`SymbolValues.absolute`). -/
theorem absolute {l : Tables σ} {file i : Std.Usize} {obj : Object σ} {v w : SymbolValue} {s}
    (reads : Reads l file obj i s none) (abs : s.st_shndx.val = 0xfff1) (elf64 : obj.elf32 = false)
    (value : ∀ id del, id.sym.val = i.val →
      bald_layout_local_value.bald_layout_assign_symbols.section_sym_value obj id none l.outsecs l.merge del = ok (.Ok w))
    (run : Gives l file obj i v) : v = w := by
  obtain ⟨_,_,run⟩ := evaluated run
  have is : s.st_shndx = 65521#u16 := UScalar.eq_of_val_eq abs
  unfold evaluate at run
  simp only [reads.symbol,reads.place,bind_ok,bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF,is,bald_elf_abi.Sym.is_abs,bald_elf_abi.SHN_ABS,
    ordinary_address,without_place,core.option.Option.is_some_and,core.option.Option.is_none,wrapped,elf64,other_address,uncurry_apply_pair,
    decide_true,ite_true,Bool.false_eq_true,ite_false] at run
  simp only [show ¬((65521#u16 : Std.U16) = 0#u16) by decide,decide_false,Bool.false_eq_true,ite_false,Option.isNone_none,ite_true] at run
  obtain ⟨x,other,run⟩ := split run
  simp only [Result.ok.injEq,Prod.mk.injEq] at run
  obtain ⟨_,number,other⟩ := split other
  obtain ⟨_,-,other⟩ := split other
  simp only [value _ _ (numbered reads.few number),bind_ok,core.result.Result.unwrap_or,Result.ok.injEq] at other
  rw [← run.1,← other]

#print axioms absolute
#print axioms undefined
#print axioms ordinary
#print axioms merged
end LocalValues
