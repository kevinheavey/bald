import DriverProductionCarryRows
import ClassSteps

/-! A loaded section never needs the foreign lazy decoder. Even when a
different section is deferred and this slot is empty, the binary search
terminates and misses. No assumption about the order of the lazy keys. -/
open Aeneas Aeneas.Std Result ParseReturns LinkBytes
namespace bald_input_parse.DriverProductionCarry
open bald_reloc_records (Relocations)
open bald_input_relocations (RelaTables)
open Relr.Elf.Objects (readInfoAs)

variable {σ : Type} [Foreign σ] [Calls σ]

omit [Calls σ] in
private theorem miss {a : bald_input_types.ObjectFile (σ := σ)} {i : Std.Usize} {x}
    (later : ∀ z ∈ a.lazy_relas.val, ∃ h, a.sections.val[z.target.val]? = some h ∧ ¬Loaded h)
    (here : a.sections.val[i.val]? = some x) (loaded : Loaded x) :
    ∃ j, core.slice.Slice.binary_search_by_key
      bald_input_types.ObjectFile.lazy_relas_for.closure.Insts.CoreOpsFunctionFnMutTupleShared1LazyRelocationsUsize
      core.cmp.OrdUsize a.lazy_relas i () = ok (.Err j) := by
  let key := bald_input_types.ObjectFile.lazy_relas_for.closure.Insts.CoreOpsFunctionFnMutTupleShared1LazyRelocationsUsize (σ := σ)
  have total : Returns (core.slice.Slice.binary_search_by_key key core.cmp.OrdUsize a.lazy_relas i ()) :=
    search_returns (fun f z => by
      refine step (m := key.call_mut f z) ?_ fun _ _ => step ⟨_,rfl⟩ fun _ _ => value
      unfold key
      simp only [bald_input_types.ObjectFile.lazy_relas_for.closure.Insts.CoreOpsFunctionFnMutTupleShared1LazyRelocationsUsize.call_mut,
        bald_input_relocations.lazy.LazyRelocations.impl.target,lift,bind_ok]
      exact value) _
  obtain ⟨r,run⟩ := total
  cases r with
  | Err j => exact ⟨j,run⟩
  | Ok j =>
    obtain ⟨f,g,z,at_,equal⟩ := search_ok _ run
    obtain ⟨h,target,no⟩ := later z (List.mem_of_getElem? at_)
    simp only [key,
      bald_input_types.ObjectFile.lazy_relas_for.closure.Insts.CoreOpsFunctionFnMutTupleShared1LazyRelocationsUsize.call_mut,
      bald_input_relocations.lazy.LazyRelocations.impl.target,lift,bind_ok,bind_tc_ok,liftFun2] at equal
    have cmp : core.cmp.impls.OrdUsize.cmp (UScalar.cast .Usize z.target) i = .eq :=
      congrArg Prod.fst (ParseRun.same equal)
    simp only [core.cmp.impls.OrdUsize.cmp,ParseRun.widened] at cmp
    rw [Nat.compare_eq_eq.mp cmp,here] at target
    cases target
    exact (no loaded).elim

/-- The translated callee returns the eager slot, even if the slot has
zero rows and the object has deferred tables. -/
theorem loaded_lookup {a : bald_input_types.ObjectFile (σ := σ)} {i : Std.Usize} {x t}
    (later : ∀ z ∈ a.lazy_relas.val, ∃ h, a.sections.val[z.target.val]? = some h ∧ ¬Loaded h)
    (here : a.sections.val[i.val]? = some x) (loaded : Loaded x)
    (slot : RelaTables.get a.relas i = ok t) :
    bald_input_types.ObjectFile.relas_for (σ := σ) a i = ok (.Ok t) := by
  obtain ⟨j,search⟩ := miss later here loaded
  obtain ⟨b,empty⟩ := rows_empty_returns (r := t)
  have absent : bald_input_types.ObjectFile.lazy_relas_for (σ := σ) a i = ok none := by
    unfold bald_input_types.ObjectFile.lazy_relas_for
    simp only [core.slice.Slice.is_empty,bind_ok,slot,empty,search]
    split
    · rfl
    · cases b <;> simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual]
  unfold bald_input_types.ObjectFile.relas_for
  simp only [absent,bind_ok,slot]

/-- Read the stored slots by section number. Out-of-range queries and
failures have no rows here. The proof below rules out failure at every
loaded section of a successful ordinary object. -/
def rows (t : RelaTables) (n : Nat) : List bald_output_apply_types.bald_elf_abi.Rela :=
  if h : n < 2^UScalarTy.Usize.numBits then
    match (RelaTables.get t (Std.Usize.ofNatCore n h)).match with
    | .ok r => (entries r).map rela
    | _ => []
  else []

theorem rows_of {t : RelaTables} {i : Std.Usize} {r} (slot : RelaTables.get t i = ok r) :
    rows t i.val = (entries r).map rela := by
  have eq : Std.Usize.ofNatCore i.val i.hBounds = i := UScalar.eq_of_val_eq (by simp)
  simp only [rows,dite_eq_left i.hBounds,eq,slot,Result.match.ok]

/-- Both the loaded callee and the stage's indexed reads are determined by
the parser. No relocation list or successful lookup is supplied. -/
theorem loaded_rows (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {a f}
    (gnu : options.lld = false)
    (validation : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a)))
    (read : readInfoAs 8 1 (bytes d.val) = .ok f)
    {i : Std.Usize} {x} (here : a.sections.val[i.val]? = some x) (loaded : Loaded x) :
    ∃ r, bald_input_types.ObjectFile.relas_for (σ := σ) a i = ok (.Ok r) ∧
      RelaTables.get a.relas i = ok r ∧ rows a.relas i.val = (entries r).map rela ∧
      ∀ k : Std.Usize, bald_output_apply_types.bald_reloc_records.Relocations.get (table r) k =
        ok (rows a.relas i.val)[k.val]? := by
  obtain ⟨_,_,_,o,⟨p,relocs,isRelas,isLazy⟩,_⟩ := object_run layouts gnu run read
  have tables_ := LinkObjects.tables read
  have few : a.sections.val.length < 2^32 := by
    rw [← o.repaired.length_eq,(rows_agree o.headers tables_).1]
    exact tables_.2.1
  obtain ⟨_,_,_,_,_,later,all⟩ := reader_ok validation few (fun none_ j y at_ is => by
    have := o.seen.rows none_ j y (List.getElem?_eq_some_iff.mp at_).1 at_
    unfold IsTable at is
    omega) relocs
  obtain ⟨r,slot⟩ := all i (List.getElem?_eq_some_iff.mp here).1
  rw [← isRelas] at slot
  refine ⟨r,loaded_lookup (by rw [isLazy]; exact later) here loaded slot,slot,rows_of slot,fun k => ?_⟩
  rw [rows_of slot,get]

theorem beside (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {a f}
    (gnu : options.lld = false)
    (validation : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a)))
    (read : readInfoAs 8 1 (bytes d.val) = .ok f) : Beside a (rows a.relas) := by
  intro i x here loaded
  obtain ⟨r,call,_,eq,_⟩ := loaded_rows layouts gnu validation run read here loaded
  exact ⟨r,call,fun l h => by rw [(listed r l).mp h,eq]⟩

#print axioms loaded_lookup
#print axioms rows_of
#print axioms loaded_rows
#print axioms beside
end bald_input_parse.DriverProductionCarry
