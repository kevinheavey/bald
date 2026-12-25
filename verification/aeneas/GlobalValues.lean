import LayoutAssignValues

/-! The value that `resolve_general` gives a global, for each kind of definition. The
functions that it calls and that build symbol table rows are arbitrary here. So the
theorems hold whatever they do, if the call succeeds. -/
open Aeneas Aeneas.Std Result
namespace GlobalValues
open bald_layout_assign_values bald_layout_assign_values.bald_resolve_types
open bald_layout_assign_values.bald_input_types
variable {σ : Type} [Foreign σ] [Calls σ]
abbrev Context (σ : Type) [Foreign σ] := GlobalResolveContext (σ := σ)
abbrev Name (σ : Type) [Foreign σ] := bald_resolve_types.Global (σ := σ)

/-- The call returned and reported no error. -/
def Gives (c : Context σ) (n : Std.Usize) (g : Name σ) (old v : SymbolValue) : Prop :=
  ∃ row g', GlobalResolveContext.resolve_general c n (g,old) = ok (.Ok row,g',v)

private theorem split {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (do let x ← m; f x) = ok y) :
    ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

omit [Calls σ] in
private theorem done_ {a b : core.result.Result (Option GlobalOut) anyhow.Error} {g h : Name σ} {x y : SymbolValue}
    (e : (ok (a,g,x) : Result _) = ok (b,h,y)) : a = b ∧ y = x := by
  simp only [Result.ok.injEq,Prod.mk.injEq] at e
  exact ⟨e.1,e.2.2.symm⟩

/-- A COMMON symbol keeps the address that its block gave it. -/
theorem common {c : Context σ} {n : Std.Usize} {g : Name σ} {old v : SymbolValue} {size align : Std.U64}
    (kind : g.def = .Common size align) (run : Gives c n g old v) : v = old := by
  obtain ⟨row,g',run⟩ := run
  rw [GlobalResolveContext.resolve_general.eq_def] at run
  simp only [uncurry_apply_pair,kind] at run
  obtain ⟨_,-,run⟩ := split run
  split at run
  · obtain ⟨_,-,run⟩ := split run
    rw [(done_ run).2]
  · rw [(done_ run).2]

theorem absolute {c : Context σ} {n : Std.Usize} {g : Name σ} {old v : SymbolValue} {value size : Std.U64} {t : Std.U8}
    {named : Bool} (kind : g.def = .Absolute value size t named) (run : Gives c n g old v) : v = value := by
  obtain ⟨row,g',run⟩ := run
  rw [GlobalResolveContext.resolve_general.eq_def] at run
  simp only [uncurry_apply_pair,kind,SymbolValue.resolved,bind_ok] at run
  split at run
  · obtain ⟨_,-,run⟩ := split run
    rw [(done_ run).2]
  · rw [(done_ run).2]

omit [Calls σ] [Foreign σ] in
private theorem zero : SymbolValue.ZERO.val = 0 := by simp [SymbolValue.ZERO]

/-- A name whose definition is gone, or that relaxation should have consumed. -/
theorem gone {c : Context σ} {n : Std.Usize} {g : Name σ} {old v : SymbolValue}
    (kind : g.def = .DeferredUndef ∨ ∃ size, g.def = .DiscardedCommon size) (run : Gives c n g old v) : v.val = 0 := by
  obtain ⟨row,g',run⟩ := run
  rw [GlobalResolveContext.resolve_general.eq_def] at run
  rcases kind with kind|⟨_,kind⟩
  · simp only [uncurry_apply_pair,kind] at run
    split at run
    · obtain ⟨_,-,run⟩ := split run
      rw [(done_ run).2]; exact zero
    · rw [(done_ run).2]; exact zero
  · simp only [uncurry_apply_pair,kind] at run
    rw [(done_ run).2]; exact zero

/-- A weak name without a definition is zero. Only AArch64 gives `_DYNAMIC` an address here. -/
theorem weak {c : Context σ} {n : Std.Usize} {g : Name σ} {old v : SymbolValue} (kind : g.def = .WeakUndef)
    (arch : c.prep.arch = .X86_64) (run : Gives c n g old v) : v.val = 0 := by
  obtain ⟨row,g',run⟩ := run
  have other : bald_elf_types.Arch.is_aarch64 c.prep.arch = ok false := by rw [arch]; rfl
  rw [GlobalResolveContext.resolve_general.eq_def] at run
  simp only [uncurry_apply_pair,kind,other,bind_ok] at run
  repeat' first
    | (rw [(done_ run).2]; exact zero)
    | simp only [Bool.false_eq_true,ite_false] at run
    | split at run
    | (obtain ⟨_,-,run⟩ := split run)

omit [Calls σ] in
/-- An error ends the call. -/
private theorem went {r : core.result.Result Std.U64 anyhow.Error} {g : Name σ} {old v : SymbolValue}
    {f : Std.U64 → Result (core.result.Result (Option GlobalOut) anyhow.Error × Name σ × SymbolValue)}
    {row : Option GlobalOut} {g' : Name σ}
    (run : (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => f val
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (Option GlobalOut)
          (core.convert.FromSame anyhow.Error) residual
        ok (r1,g,old)) = ok (.Ok row,g',v)) : ∃ w, r = .Ok w ∧ f w = ok (.Ok row,g',v) := by
  cases r with
  | Ok w => exact ⟨w,rfl,by simpa [core.result.Result.Insts.CoreOpsTry.branch] using run⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    obtain ⟨x,back,run⟩ := split run
    obtain ⟨rfl,-⟩ := done_ run
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at back

/-- A definition in an input section has the value that its section gives it. Not for a
section that is left out, unwind records or an IFUNC. -/
theorem defined {c : Context σ} {n : Std.Usize} {g : Name σ} {old v w : SymbolValue} {id : InputSymbolId}
    (kind : g.def = .Section id) {file : ObjectFile} {sym : bald_elf_abi.Sym} {row : Slice bald_layout_placement.Placement}
    (here : Slice.index_usize c.files (UScalar.cast .Usize id.file) = ok file)
    (symbol : Slice.index_usize file.symbols (UScalar.cast .Usize id.sym) = ok sym)
    (rows : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice bald_layout_placement.Placement))
      c.layout.sections.placements (UScalar.cast .Usize id.file) = ok row)
    {placed : Option (SectionId × bald_layout_placement.Placement)} (place : placed_section file id row = ok placed)
    (kept : ∀ s p, placed = some (s,p) → p.out_sec ≠ (0#u32 : Std.U32) ∧ p.out_sec ≠ (1#u32 : Std.U32))
    (plain : sym.st_info &&& 15#u8 ≠ 10#u8)
    (value : ∀ merge, bald_layout_placement.merge.MergeRows.Insts.CoreOpsDerefDerefSliceFragMap.deref c.layout.sections.merge = ok merge →
      bald_layout_assign_values.bald_layout_assign_symbols.section_sym_value file id placed (alloc.vec.Vec.deref c.layout.sections.outsecs) merge c.deletions =
        ok (.Ok w))
    (run : Gives c n g old v) : v = w := by
  obtain ⟨out,g',run⟩ := run
  rw [GlobalResolveContext.resolve_general.eq_def] at run
  simp only [uncurry_apply_pair,kind,FileId.index,SymbolId.index,bind_ok,here,symbol,rows,place] at run
  obtain ⟨_,-,run⟩ := split run
  have stays : core.option.Option.is_some_and
      GlobalResolveContext.resolve_general.closure.Insts.CoreOpsFunctionFnOnceTuplePairSectionIdShared3PlacementBool
      placed () = ok false := by
    cases placed with
    | none => rfl
    | some x =>
      obtain ⟨s,p⟩ := x
      have := (kept s p rfl).1
      simp [core.option.Option.is_some_and,
        GlobalResolveContext.resolve_general.closure.Insts.CoreOpsFunctionFnOnceTuplePairSectionIdShared3PlacementBool.call_once,
        bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,bald_layout_placement.DROPPED,
        bald_layout_placement.PlacementTarget.DROPPED,this]
  have whole : unwind_section placed = ok none := by
    cases placed with
    | none => simp [unwind_section,core.option.Try.branch,core.option.FromResidual.from_residual]
    | some x =>
      obtain ⟨s,p⟩ := x
      have := (kept s p rfl).2
      simp [unwind_section,core.option.Try.branch,bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,
        bald_layout_placement.EH_FRAME_SEC,bald_layout_placement.PlacementTarget.EH_FRAME,this]
  simp only [stays,whole,bind_ok,Bool.false_eq_true,ite_false] at run
  obtain ⟨merge,same,run⟩ := split run
  simp only [value merge same,core.result.Result.Insts.AnyhowContext.with_context,bind_ok] at run
  obtain ⟨w',same,run⟩ := went run
  cases same
  obtain ⟨_,-,run⟩ := split run
  obtain ⟨target,-,run⟩ := split run
  obtain ⟨_,-,run⟩ := split run
  obtain ⟨final,stub,run⟩ := split run
  have none_ : ifunc_slot c.layout.synthetic.iplt sym target = ok none := by
    have other : (sym.st_info &&& 15#u8 != bald_elf_types.STT_GNU_IFUNC) = true := by
      rw [bald_elf_types.STT_GNU_IFUNC]; exact bne_iff_ne.mpr plain
    simp only [ifunc_slot,bald_elf_abi.Sym.sym_type,bind_ok,other,ite_true]
  simp only [GlobalResolveContext.callable_value,none_,bind_ok,SymbolValue.resolved,Result.ok.injEq] at stub
  have : v = final := by
    split at run
    · obtain ⟨_,-,run⟩ := split run
      obtain ⟨record,-,run⟩ := split run
      cases record with
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
        exact (done_ run).2
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
        obtain ⟨x,back,run⟩ := split run
        obtain ⟨rfl,-⟩ := done_ run
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at back
    · exact (done_ run).2
  rw [this,← stub]

/-- A name that the linker defines gets the value of `linker_value`, or the address of a
stub. A table or header that the image lacks is zero. -/
theorem linked {c : Context σ} {n : Std.Usize} {g : Name σ} {old v : SymbolValue} (kind : g.def = .LinkerDefined)
    (arch : c.prep.arch = .X86_64) (run : Gives c n g old v) :
    ∃ s, Global.impl.name g = ok s ∧ ((GlobalResolveContext.unused_anchor c s = ok true ∧ v.val = 0) ∨
      ∃ w id stub, GlobalResolveContext.linker_value c s = ok (.Ok w) ∧ GlobalId.from_usize_unchecked n = ok id ∧
        GlobalResolveContext.anchor_value c id w = ok (v,stub)) := by
  obtain ⟨out,g',run⟩ := run
  rw [GlobalResolveContext.resolve_general.eq_def] at run
  simp only [uncurry_apply_pair,kind] at run
  obtain ⟨s,named,run⟩ := split run
  refine ⟨s,named,?_⟩
  obtain ⟨b,unused,run⟩ := split run
  cases b with
  | true => simp only [ite_true] at run; exact .inl ⟨unused,by rw [(done_ run).2]; exact zero⟩
  | false =>
    right
    simp only [Bool.false_eq_true,ite_false] at run
    obtain ⟨o,-,run⟩ := split run
    cases o with
    | some file =>
      simp only at run
      iterate 9 (obtain ⟨_,-,run⟩ := split run)
      cases (done_ run).1
    | none =>
      simp only at run
      obtain ⟨r,value,run⟩ := split run
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
        obtain ⟨x,back,run⟩ := split run
        obtain ⟨rfl,-⟩ := done_ run
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at back
      | Ok w =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      obtain ⟨id,number,run⟩ := split run
      obtain ⟨⟨raw,stub⟩,anchor,run⟩ := split run
      simp only [uncurry_apply_pair] at run
      obtain ⟨word,short,run⟩ := split run
      refine ⟨w,id,stub,value,number,?_⟩
      have same : word = raw := by
        have wide : bald_elf_types.Arch.is_32bit c.prep.arch = ok false := by
          rw [arch]; simp [bald_elf_types.Arch.is_32bit]
        have x32 : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq c.prep.arch .X32 = ok false := by
          rw [arch]; simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,
            bald_elf_types.Arch.read_discriminant]
        simp only [GlobalResolveContext.anchor_word,wide,x32,bind_ok,Bool.false_eq_true,ite_false,SymbolValue.resolved,
          Result.ok.injEq] at short
        exact short.symm
      have : v = word := by
        split at run
        · obtain ⟨_,-,run⟩ := split run
          exact (done_ run).2
        · exact (done_ run).2
      rw [this,same]
      exact anchor

#print axioms common
#print axioms absolute
#print axioms gone
#print axioms weak
#print axioms defined
#print axioms linked

end GlobalValues
