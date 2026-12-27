import ResolveWalk

/-! The production Report implementation for region::Clashes, after a collision has
reached it. In GNU mode the reporter reads the two symbol tables and metadata.
The projections here retain the error kind and both places, leaving the rendered
message to the formatting library. -/
open Aeneas Aeneas.Std Result bald_resolve_walk
open bald_input_types bald_resolve_types bald_args_diagnostics region

namespace DriverReportExtract
variable {σ : Type} [Foreign σ]

/-- A global symbol with a metadata row and no JUST_SYMBOLS_SECTION bit. -/
structure Ordinary (obj : ObjectFile (σ := σ)) (i : Std.Usize) : Prop where
  global : obj.first_global.val ≤ i.val
  flags : ∃ m, obj.gsym_meta.val[i.val - obj.first_global.val]? = some m ∧ (m.flags &&& 32#u32) = 0#u32
  regular : ∃ s, obj.symbols.val[i.val]? = some s ∧ s.st_shndx ≠ bald_elf_abi.SHN_ABS

theorem ordinary_clear {obj : ObjectFile (σ := σ)} {i : Std.Usize} (h : Ordinary obj i) :
    just_section obj i = ok false := by
  obtain ⟨m,at_,clear⟩ := h.flags
  have sub := Usize.checked_sub_bv_spec i obj.first_global
  cases e : Usize.checked_sub i obj.first_global with
  | none => rw [e] at sub; exact (Nat.not_lt.mpr h.global sub).elim
  | some j =>
    rw [e] at sub
    rw [← sub.2.1] at at_
    simp only [just_section,lift,e,bind_ok,core.option.Option.and_then,
      just_section.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared1GsymMeta.call_once,
      ObjectFile.gsym_meta_all,core.slice.Slice.get]
    rw [show obj.gsym_meta[j]? = some m from at_]
    simp [core.option.Option.is_some_and,
      just_section.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1GsymMetaBool.call_once,
      bald_input_facts.member.GsymMeta.JUST_SYMBOLS_SECTION,clear,lift]

private theorem lookup {α : Type} {xs : Slice α} {i : Std.Usize} {x : α}
    (h : xs.val[i.val]? = some x) : Slice.index_usize xs i = ok x := by
  unfold Slice.index_usize
  rw [show xs[i]? = some x from h]

abbrev wide (x : Std.U32) : Std.Usize := UScalar.cast .Usize x

theorem distinct {files : Slice (ObjectFile (σ := σ))} {old obj : ObjectFile (σ := σ)}
    {p : InputSymbolId} {i : Std.Usize} (prior : files.val[(wide p.file).val]? = some old)
    (a : Ordinary old (wide p.sym)) (b : Ordinary obj i) :
    same_absolute files (.Section p) obj i false = ok false := by
  obtain ⟨first,at₁,notAbs⟩ := a.regular
  obtain ⟨second,at₂,_⟩ := b.regular
  simp only [same_absolute,FileId.index,SymbolId.index,bind_ok,lookup prior,
    lookup at₁,lookup at₂,bald_elf_abi.Sym.is_abs,notAbs,decide_false,Bool.false_eq_true,ite_false]

variable [Calls σ]

/-- The two vectors to which the reporter appends. The error text is unspecified
in Aeneas. The previous definition must use the position variant, not text. -/
def Appends (before after : Clashes (σ := σ)) (p : InputSymbolId) (file symbol : Std.Usize) : Prop :=
  (∃ text, after.errors.val = before.errors.val ++ [⟨text,.Duplicate⟩]) ∧
  after.places.val = before.places.val ++ [⟨.Ok (wide p.file,wide p.sym),file,symbol⟩]

/-- A reached, ordinary collision in strict GNU mode. Only the external name
read and display-name conversion need successful answers. No condition on the
result of the reporter, its suppression tests, or either push is assumed. -/
theorem strict_gnu (c : Clashes (σ := σ)) (g : Global (σ := σ)) (p : InputSymbolId)
    (file symbol : Std.Usize) (old obj : ObjectFile (σ := σ))
    (strict : c.inputs.policy = ⟨false,false⟩) (defined : g.def = .Section p)
    (prior : c.inputs.files.val[(wide p.file).val]? = some old)
    (current : c.inputs.files.val[file.val]? = some obj)
    (a : Ordinary old (wide p.sym)) (b : Ordinary obj symbol)
    {bytes : Slice Std.U8} {shown : alloc.borrow.Cow Str String}
    (read : bald_global_name.ShortBytes.get g.name = ok bytes)
    (display : symbol_name bytes c.demangle false = ok shown)
    (errors : c.errors.val.length < Std.Usize.max) (places : c.places.val.length < Std.Usize.max) :
    ∃ out, Clashes.Insts.Bald_resolve_walkReport.report c g file symbol ⟨false⟩ = ok out ∧
      Appends c out p file symbol := by
  let err : ResolveError := ⟨core.fmt.Arguments.text (),.Duplicate⟩
  let pos : DefinedTwice := ⟨.Ok (wide p.file,wide p.sym),file,symbol⟩
  have he := alloc.vec.Vec.push_spec c.errors err errors
  cases pe : alloc.vec.Vec.push c.errors err <;> simp [pe] at he
  have hp := alloc.vec.Vec.push_spec c.places pos places
  cases pp : alloc.vec.Vec.push c.places pos <;> simp [pp] at hp
  rename_i es ps
  refine ⟨{c with errors := es, places := ps},?_,⟨_,he⟩,hp⟩
  simp only [Clashes.Insts.Bald_resolve_walkReport.report,lookup current,bind_ok,strict,
    Bool.false_eq_true,ite_false,ordinary_clear b,defined,FileId.index,SymbolId.index,
    lookup prior,ordinary_clear a,distinct prior a b,Definition.section,core.option.Option.map_or_else,
    ReportLinkClashes.report.closure_3.Insts.CoreOpsFunctionFnOnceTupleInputSymbolIdResultPairUsizeUsizeString.call_once,
    Global.impl.name,read,display,core.fmt.rt.Argument.new_display,core.fmt.Arguments.new,
    alloc.fmt.format,core.hint.must_use,ResolveError.new,core.fmt.Arguments,core.fmt.rt.Argument]
  change (do
    let v ← alloc.vec.Vec.push c.errors err
    let w ← alloc.vec.Vec.push c.places pos
    ok {c with errors := v, places := w}) = _
  simp only [Bind.bind,pe,pp,bind_ok]

#print axioms ordinary_clear
#print axioms distinct
#print axioms strict_gnu
end DriverReportExtract
