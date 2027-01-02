import DriverProductionCarry
import ScanHeld

/-! Transfer the parser's physical tables through the output projection
to the x86 scan. SharedTypes identifies the output and scan records, but
the scan has its own slot getter and its own deferred-table search. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
namespace LinkReference.Equivalence.DriverScanText
open bald_input_parse.DriverProductionCarry
open bald_reloc_records bald_input_relocations
open Scan.Static

theorem get_same : @Relocations.get = @bald_output_apply_types.bald_reloc_records.Relocations.get := by
  funext r i
  cases r with
  | Full _ => rfl
  | Compact l =>
    have same : @CompactRela.decode = @bald_output_apply_types.bald_reloc_records.CompactRela.decode := by
      funext c
      unfold CompactRela.decode bald_output_apply_types.bald_reloc_records.CompactRela.decode
        bald_reloc_records.CompactRela.INFO bald_output_apply_types.bald_reloc_records.CompactRela.INFO
      rfl
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice CompactRela) l i =
        ok l.val[i.val]? := rfl
    simp only [Relocations.get,bald_output_apply_types.bald_reloc_records.Relocations.get,get,bind_ok]
    cases l.val[i.val]? with
    | none => rfl
    | some c =>
      simp only [core.option.Option.map,
        Relocations.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CompactRelaRela.call_once,
        bald_output_apply_types.bald_reloc_records.Relocations.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CompactRelaRela.call_once,
        same]

set_option linter.unusedSimpArgs false in
/-- The scan-side getter agrees on absent slots, physical tables and
subranges of the shared compact buffer. -/
theorem slot_scan {t : bald_input_parse.bald_input_relocations.RelaTables} {i : Std.Usize} {r}
    (slot : bald_input_parse.bald_input_relocations.RelaTables.get t i = ok r) :
    RelaTables.get (tables t) i = ok (table r) := by
  have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32)
      t.slots i = ok t.slots.val[i.val]? := rfl
  have scan : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32)
      (tables t).slots i = ok t.slots.val[i.val]? := read
  have copy (o : Option Std.U32) : core.option.Option.copied core.marker.CopyU32 o = ok o := rfl
  have pick (v : Std.U32) : lift (core.option.Option.unwrap_or (some v) 0#u32) = ok v := rfl
  unfold RelaTables.get
  rw [scan,Std.bind_ok,copy,Std.bind_ok]
  cases at_ : t.slots.val[i.val]? with
  | none =>
    unfold bald_input_parse.bald_input_relocations.RelaTables.get at slot
    rw [read,Std.bind_ok,at_,copy,Std.bind_ok] at slot
    have none_ : lift (core.option.Option.unwrap_or (none : Option Std.U32) 0#u32) = ok 0#u32 := rfl
    rw [none_,Std.bind_ok,ite_eq_left rfl] at slot ⊢
    simp only [lift,Std.bind_ok] at slot ⊢
    cases ParseRun.same slot
    rfl
  | some v =>
    rw [pick,Std.bind_ok]
    by_cases zero : v = 0#u32
    · subst v
      unfold bald_input_parse.bald_input_relocations.RelaTables.get at slot
      rw [read,Std.bind_ok,at_,copy,Std.bind_ok,pick,Std.bind_ok,ite_eq_left rfl] at slot
      rw [ite_eq_left rfl]
      simp only [lift,Std.bind_ok] at slot ⊢
      cases ParseRun.same slot
      rfl
    rw [ite_eq_right zero]
    have pos : v.val ≠ 0 := fun e => zero (UScalar.eq_of_val_eq e)
    have wide := ParseRun.widened v
    rcases stored slot at_ pos with ⟨le,there⟩ | ⟨big,a,b,s,first,last,slice_,eq⟩
    · have small : UScalar.cast .Usize v ≤ (tables t).tables.len := by
        rwa [UScalar.le_equiv,Slice.len_val,wide]
      obtain ⟨n,sub,wraps,is⟩ := Straight.minusSize (UScalar.cast .Usize v) 1#usize
        (by change 1 ≤ _; omega)
      have idx : n.val = v.val - 1 := by rw [is,wide]; rfl
      rw [← idx] at there
      have get : Slice.index_usize (tables t).tables n = ok (table r) := by
        have lt := (List.getElem?_eq_some_iff.mp there).1
        obtain ⟨y,run,eq⟩ := Straight.result (Slice.index_usize_spec (tables t).tables n lt)
        rw [run,eq,Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans there)]
      simp only [lift,Std.bind_ok,ite_eq_left small,sub,wraps,get]
    · have large : ¬ UScalar.cast .Usize v ≤ (tables t).tables.len := by
        rw [UScalar.le_equiv,Slice.len_val,wide]
        exact Nat.not_le.mpr big
      obtain ⟨m,k,sub,wrap,shr,wrapped,add,sum,start,stop⟩ := bald_input_parse.ShortTables.split_slot v
      have ai : a = (UScalar.cast .Usize v &&& m) := UScalar.eq_of_val_eq (first.trans start.symm)
      have bk : b = k := UScalar.eq_of_val_eq (by rw [last,first,stop])
      subst a b
      have range : FIRST_RANGE = bald_input_parse.bald_input_relocations.FIRST_RANGE := by
        unfold FIRST_RANGE bald_input_parse.bald_input_relocations.FIRST_RANGE
        unfold LENGTH_SHIFT bald_input_parse.bald_input_relocations.LENGTH_SHIFT
        rfl
      have shift : LENGTH_SHIFT = bald_input_parse.bald_input_relocations.LENGTH_SHIFT := by
        unfold LENGTH_SHIFT bald_input_parse.bald_input_relocations.LENGTH_SHIFT
        rfl
      simp only [lift,Std.bind_ok,ite_eq_right large,range,shift,bald_input_parse.ShortTables.first_range.1,
        sub,wrap,shr,wrapped,add,sum,slice_,eq]

theorem table_count (r : bald_input_parse.bald_reloc_records.Relocations) :
    count (table r) = ((entries r).map bald_input_parse.rela).length := by
  cases r <;> simp [count,table,entries,across]

-- Give the shared projection of the current scanner precedence over
-- the concrete Kept instance (the model parameter is an outParam).
local instance (priority := high) shared {τ : Type} [f : Foreign τ] : SharedTypes.Foreign τ :=
  f.toForeign

variable {σ τ : Type} [bald_input_parse.Foreign σ] [Foreign τ] [Calls τ]

/-- The only foreign lazy operation used is the target accessor.
No constraints on decoding, placement, or unrelated calls. -/
def Targets (v : Views σ τ) : Prop :=
  ∀ z, lazy.LazyRelocations.target (σ := τ) (v.deferred z) =
    bald_input_parse.bald_input_relocations.lazy.LazyRelocations.impl.target (σ := σ) z

open ParseReturns in
/-- The comparator need only return on members of the searched slice. -/
private theorem on_slice {F T : Type} {cmp : core.ops.function.FnMut F T Ordering} {s : Slice T}
    (h : ∀ f x, x ∈ s.val → Returns (cmp.call_mut f x)) :
    ∀ (size : Nat) {f base bound}, Returns (core.slice.Slice.binary_search_by.search cmp s f base size bound) := by
  intro size
  induction size using Nat.strongRecOn with
  | _ size ih =>
    intro f base bound
    rw [core.slice.Slice.binary_search_by.search]
    split
    · exact step (h _ _ (List.getElem_mem _)) fun p _ => by
        obtain ⟨_,_⟩ := p
        exact ih _ (by omega)
    · split
      · exact step (h _ _ (List.getElem_mem _)) fun p _ => by
          obtain ⟨o,_⟩ := p
          cases o <;> exact value
      · exact value

/-- No hit is possible, even when an empty eager slot triggers a search
among other sections' deferred tables. -/
theorem loaded_scan {u : BaldStage.Parsed τ} {i : Std.Usize} {r}
    (away : ∀ z ∈ u.file.lazy_relas.val, ∃ t, lazy.LazyRelocations.target (σ := τ) z = ok t ∧
      t.val ≠ i.val)
    (slot : RelaTables.get u.file.relas i = ok r) :
    bald_input_types.ObjectFile.relas_for u.file i = ok (.Ok r) := by
  let key := bald_input_types.ObjectFile.lazy_relas_for.closure.Insts.CoreOpsFunctionFnMutTupleShared1LazyRelocationsUsize (σ := τ)
  have keyed (f z t) (is : lazy.LazyRelocations.target (σ := τ) z = ok t) :
      key.call_mut f z = ok (UScalar.cast .Usize t,()) := by
    unfold key
    simp only [bald_input_types.ObjectFile.lazy_relas_for.closure.Insts.CoreOpsFunctionFnMutTupleShared1LazyRelocationsUsize.call_mut,
      is,lift,bind_ok]
  have ends : ParseReturns.Returns
      (core.slice.Slice.binary_search_by_key key core.cmp.OrdUsize u.file.lazy_relas i ()) :=
    on_slice (fun f z mem => by
      obtain ⟨t,is,_⟩ := away z mem
      exact ParseReturns.step (m := key.call_mut f z) ⟨_,keyed f z t is⟩ fun _ _ =>
        ParseReturns.step ⟨_,rfl⟩ fun _ _ => ParseReturns.value) _
  obtain ⟨result,run⟩ := ends
  have miss : ∃ j, result = .Err j := by
    cases result with
    | Err j => exact ⟨j,rfl⟩
    | Ok j =>
      obtain ⟨f,g,z,at_,equal⟩ := bald_input_parse.search_ok _ run
      obtain ⟨t,is,ne⟩ := away z (List.mem_of_getElem? at_)
      simp only [keyed _ _ _ is,bind_tc_ok,liftFun2] at equal
      have cmp : core.cmp.impls.OrdUsize.cmp (UScalar.cast .Usize t) i = .eq :=
        congrArg Prod.fst (ParseRun.same equal)
      simp only [core.cmp.impls.OrdUsize.cmp,ParseRun.widened] at cmp
      exact (ne (Nat.compare_eq_eq.mp cmp)).elim
  obtain ⟨j,rfl⟩ := miss
  unfold key at run
  obtain ⟨n,len,_⟩ := len_exact r
  have absent : bald_input_types.ObjectFile.lazy_relas_for u.file i = ok none := by
    unfold bald_input_types.ObjectFile.lazy_relas_for
    simp only [core.slice.Slice.is_empty,bind_ok,slot,Relocations.is_empty,len,run]
    split
    · rfl
    · split <;> simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual]
  simp only [bald_input_types.ObjectFile.relas_for,absent,bind_ok,slot]

variable [bald_input_parse.Calls σ]

open bald_input_parse (Layouts Loaded object_run reader_ok rows_agree IsTable)
open LinkBytes (bytes)

/-- Prove Beside for the object passed to layout. Origin stamping is
irrelevant to the physical readers, so the conclusion allows any origin. -/
theorem beside (v : Views σ τ) (keys : Targets v) (layouts : Layouts σ)
    {par storage options} {nm : Str} {d : Slice Std.U8} {a f}
    (gnu : options.lld = false)
    (validation : bald_input_parse.bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (run : bald_input_parse.object_file (σ := σ) par storage nm d options = ok (.Ok (some a)))
    (read : Relr.Elf.Objects.readInfoAs 8 1 (bytes d.val) = .ok f)
    (origin : bald_input_origin.Origin) :
    Scan.Reads.Beside (σ := τ)
      {materialize v a with file := {file v a with origin := origin}} := by
  obtain ⟨_,_,_,o,⟨q,relocs,_,isLazy⟩,_⟩ := object_run layouts gnu run read
  have tables_ := LinkObjects.tables read
  have few : a.sections.val.length < 2^32 := by
    rw [← o.repaired.length_eq,(rows_agree o.headers tables_).1]
    exact tables_.2.1
  obtain ⟨_,_,_,_,_,later,_⟩ := reader_ok validation few (fun none_ j y at_ is => by
    have := o.seen.rows none_ j y (List.getElem?_eq_some_iff.mp at_).1 at_
    unfold IsTable at is
    omega) relocs
  intro i h here loaded
  change (across bald_input_parse.shdr a.sections).val[i.val]? = some h at here
  simp only [across,Slice.from_val,List.getElem?_map] at here
  obtain ⟨x,at_,rfl⟩ := Option.map_eq_some_iff.mp here
  have alloc : Loaded x := by
    intro zero
    have bit := congrArg UScalar.val zero
    simp only [UScalar.val_and] at bit
    exact loaded bit
  obtain ⟨r,_,slot,rowsEq,each⟩ := loaded_rows layouts gnu validation run read at_ alloc
  refine ⟨table r,loaded_scan ?_ (slot_scan slot),?_,?_⟩
  · intro z mem
    change z ∈ (across v.deferred a.lazy_relas).val at mem
    simp only [isLazy,across,Slice.from_val] at mem
    obtain ⟨w,belongs,rfl⟩ := List.mem_map.mp mem
    obtain ⟨y,target,no⟩ := later w belongs
    refine ⟨w.target,keys w,fun eq => ?_⟩
    rw [eq,at_] at target
    cases target
    exact no alloc
  · change count (table r) = (rows a.relas i.val).length
    rw [rowsEq,table_count]
  · intro k y got
    rw [get_same,each] at got
    exact ParseRun.same got

#print axioms get_same
#print axioms slot_scan
#print axioms table_count
#print axioms loaded_scan
#print axioms beside
end LinkReference.Equivalence.DriverScanText
