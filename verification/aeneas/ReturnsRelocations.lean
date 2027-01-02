import ReturnsShort
import ReaderFile

/-! The reader of relocations returns: it does not panic, and its loop ends. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns LinkBytes
namespace bald_input_parse
open bald_elf_abi (Shdr Rela)
open bald_input_relocations bald_reloc_records
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
theorem source_returns {x : Shdr} : Returns (bald_section_class.gc_source_header x) := by
  unfold bald_section_class.gc_source_header
  through

theorem wire_of_returns {a b c d} : Returns (bald_reloc_wire.Wire.of a b c d) := by
  unfold bald_reloc_wire.Wire.of
  through

theorem form_returns {p a b} : Returns (bald_reloc_wire.form p a b) := by
  unfold bald_reloc_wire.form
  obtain ⟨_,_⟩ := p
  through
  all_goals exact wire_of_returns

theorem other_table_returns {a b : Option Std.Usize} :
    Returns (core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption core.cmp.PartialEqUsize) a b) := by
  unfold core.cmp.PartialEq.ne.trait_default
  refine step ?_ fun _ _ => value
  show Returns (core.option.PartialEqOption.eq _ _ _)
  cases a <;> cases b <;> exact ⟨_,rfl⟩

omit [Foreign σ] [Calls σ] in
theorem filter_returns {T P : Type} {pred : core.ops.function.FnOnce P T Bool} {o : Option T} {p} (h : ∀ x, Returns (pred.call_once p x)) :
    Returns (core.option.Option.filter pred o p) := by
  cases o with
  | none => exact ⟨_,rfl⟩
  | some x =>
    simp only [core.option.Option.filter]
    exact step (h x) fun b _ => by cases b <;> exact value

attribute [returns ↓] source_returns form_returns other_table_returns

variable [QuietTables σ] [Quiet σ]

omit [Calls σ] [QuietTables σ] [Quiet σ] in
/-- The accepted copy of the symbols does not limit what a table may add. -/
theorem copied_yields {n tables slots} {f : Found} {l : Later (σ := σ)} {c m} (h : Yields m (Read n tables slots f { l with repeated := c })) :
    Yields m (Read n tables slots f l) :=
  h.imp fun _ ⟨ran,h⟩ => ⟨ran,⟨h.grown.rows,h.grown.lazy,h.grown.deferred,h.grown.other⟩,h.tables,h.slots,h.stored,h.filled⟩

set_option maxHeartbeats 1000000 in
/-- Every header of a table is read, or refused. -/
theorem read_table_yields {lld : Bool} (layout : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) {q : Inputs (σ := σ)} {x n tables slots}
    {f : Found} {l : Later (σ := σ)} (gnu : x.sh_type.val = 9 → bald_input_storage.LinkStorage.lld_input_validation (σ := σ) q.storage = ok false) (x86 : q.machine = 62#u16) (wide : Wide q.data)
    (room : Roomy n f l) (few : q.data.val.length ≤ n) (whole : slots.val.length = q.sections.val.length) (free : f.stored.val < tables.val.length) :
    Yields (read_table (σ := σ) lld q x slots tables f l) (Read n tables slots f l) := by
  have plain : Read n tables slots f l (.Err (),tables,l,slots,f) :=
    ⟨⟨Nat.le_add_right _ _,Nat.le_succ _,Nat.le_succ _,room.other⟩,rfl,rfl,Nat.le_succ _,id⟩
  unfold read_table
  refine Yields.step ⟨_,rfl⟩ fun target named => ?_
  refine Yields.step ⟨_,rfl⟩ fun o there => ?_
  refine Yields.next (Q := fun r => ∀ y, r = some y → target.val < slots.val.length) ?_ fun r _ inside => ?_
  · cases o with
    | none => exact Yields.value nofun
    | some y =>
      have target_in : target.val < q.sections.val.length := (List.getElem?_eq_some_iff.mp (got there).symm).1
      have test : Returns (read_table.closure.Insts.CoreOpsFunctionFnOnceTupleShared7Shared5ShdrBool.call_once lld target y) := by
        unfold read_table.closure.Insts.CoreOpsFunctionFnOnceTupleShared7Shared5ShdrBool.call_once is_table is_relocation_table
        through
      simp only [core.option.Option.filter]
      refine Yields.step test fun b _ => ?_
      cases b with
      | false => exact Yields.value nofun
      | true => exact Yields.value fun _ _ => whole ▸ target_in
  cases r with
  | none => yields; exact plain
  | some y =>
  have inside := inside y rfl
  dsimp only
  refine Yields.step (by called) fun g source => ?_
  refine Yields.next (Q := fun r => ∀ v, r = some v → v = target ∧ slots.val[target.val]? = some 0#u32) ?_ fun r _ vacant => ?_
  · unfold VacantTarget.check
    refine Yields.step (slot_there inside) fun i at_ => ?_
    unfold core.bool.Bool.then_some
    split
    · rename_i zero
      exact Yields.value fun v is => ⟨(Option.some.inj is).symm,by rw [at_ok at_,of_decide_eq_true zero]⟩
    · exact Yields.value nofun
  cases r with
  | none => yields; exact plain
  | some v =>
  obtain ⟨same_,vacant⟩ := vacant v rfl
  subst same_
  -- With a second symbol table the rest starts from a changed `l`.
  have room (c) : Roomy n f { l with repeated := c } := ⟨room.rows,room.lazy,room.deferred,room.other⟩
  yields
  all_goals first
    | exact plain
    | exact copied_yields (stored_yields (t := ⟨x,v,y,g⟩) wire_table_keeps (wire_table_yields (room _) few) vacant free)
    | exact copied_yields (stored_yields (t := ⟨x,v,y,g⟩) implicit_table_keeps (implicit_table_yields (room _) (gnu (by simp [show x.sh_type = bald_elf_types.SHT_REL by assumption,bald_elf_types.SHT_REL]))) vacant free)
    | exact copied_yields (stored_yields (t := ⟨x,v,y,g⟩) rela_table_keeps (rela_table_yields layout (room _) few) vacant free)
    | exact copied_yields (ShortTables.stored_short (t := ⟨x,v,y,g⟩) (scanned_ok source) x86 wide (room _) few vacant free)

/-- After `k` headers the counters are small enough for the others. -/
structure Counted (q : Inputs (σ := σ)) (k : Nat) (row : Slice Std.U32) (kept : Slice (core.mem.maybe_uninit.MaybeUninit Relocations))
    (f : Found) (l : Later (σ := σ)) : Prop where
  slots : row.val.length = q.sections.val.length
  tables : (q.sections.val.countP tabled) ≤ kept.val.length
  stored : f.stored.val ≤ (q.sections.val.take k).countP tabled
  filled : Written f.stored.val kept
  rows : f.alloc_rela_count.val ≤ k * q.data.val.length
  lazy : l.lazy.val.length ≤ k
  deferred : l.deferred.val.length ≤ k
  other : f.allocated_ordered = false

omit [Calls σ] [QuietTables σ] [Quiet σ] in
theorem Counted.under {q : Inputs (σ := σ)} {k slots tables f l} (h : Counted q k slots tables f l) : f.stored.val ≤ tables.val.length :=
  h.stored.trans (((List.take_sublist _ _).countP_le).trans h.tables)

theorem headers_yield {lld : Bool} (layout : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) {q : Inputs (σ := σ)} {tables slots}
    {f : Found} {l : Later (σ := σ)} (gnu : ∀ x ∈ q.sections.val, x.sh_type.val = 9 → bald_input_storage.LinkStorage.lld_input_validation (σ := σ) q.storage = ok false) (x86 : q.machine = 62#u16) (wide : Wide q.data)
    (fits : q.sections.val.length * q.data.val.length ≤ Std.Usize.max) (start : Counted q 0 slots tables f l) :
    Yields (read_headers (σ := σ) lld q slots tables f l) fun r => Written r.2.2.2.2.stored.val r.2.1 ∧ r.2.2.2.2.stored.val ≤ r.2.1.val.length := by
  unfold read_headers
  refine Yields.step ⟨_,rfl⟩ fun it first => ?_
  cases same first
  refine Yields.next (Q := fun z => Written z.2.2.2.1.stored.val z.2.2.1 ∧ z.2.2.2.1.stored.val ≤ z.2.2.1.val.length) ?_ fun r _ is => ?_
  case refine_2 => obtain ⟨_,_,_,_,_⟩ := r; exact Yields.value is
  unfold read_headers_loop
  refine Yields.loops (fun p => ∃ k, k ≤ q.sections.val.length ∧ p.1 = ⟨q.sections,k⟩ ∧ Counted q k p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun p => q.sections.val.length - p.1.i) ?_ _ ⟨0,Nat.zero_le _,rfl,start⟩
  rintro ⟨it,s,t,f,l⟩ ⟨k,upto,at_,old⟩
  dsimp only at at_ old ⊢
  subst at_
  unfold read_headers_loop.body
  refine Yields.step iter_returns fun p took => ?_
  obtain ⟨o,it'⟩ := p
  obtain ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩ := take_ok took
  · exact Yields.value ⟨old.filled,old.under⟩
  dsimp only [Std.uncurry]
  have inside : k < q.sections.val.length := (List.getElem?_eq_some_iff.mp here).1
  have total : (k+1) * q.data.val.length ≤ Std.Usize.max := (Nat.mul_le_mul_right _ inside).trans fits
  have more : k * q.data.val.length + q.data.val.length = (k+1) * q.data.val.length := (Nat.succ_mul _ _).symm
  have top := q.sections.property
  have counts : (q.sections.val.take (k+1)).countP tabled = (q.sections.val.take k).countP tabled + if tabled x then 1 else 0 := by
    rw [List.take_add_one,here,List.countP_append]
    simp [List.countP_cons]
  have all := ((List.take_sublist (k+1) q.sections.val).countP_le (p := tabled)).trans old.tables
  refine Yields.step (by unfold is_relocation_table; through) fun b kind => ?_
  refine Yields.either (fun yes => ?_) fun _ => ?_
  · have is : tabled x = true := by
      have := (is_table_ok kind).mp yes
      unfold IsTable at this
      simp only [tabled,Bool.or_eq_true,beq_iff_eq]; omega
    rw [is,ite_eq_left rfl] at counts
    have stored := old.stored
    refine Yields.next (read_table_yields (q := q) layout (gnu x (List.mem_of_getElem? here)) x86 wide ⟨by have := old.rows; omega,by have := old.lazy; omega,by have := old.deferred; omega,old.other⟩
      (Nat.le_refl _) old.slots (by omega)) fun r _ read => ?_
    obtain ⟨r,t1,l1,s1,f1⟩ := r
    have a := read.grown.rows
    have b := read.grown.lazy
    have c := read.grown.deferred
    have d := read.tables
    have e := read.stored
    have g := old.rows
    have h := old.lazy
    have i := old.deferred
    dsimp only at a b c d e ⊢
    refine Yields.step branch fun cf _ => ?_
    rcases cf with u | u <;> dsimp only
    · refine Yields.value ⟨⟨k+1,inside,rfl,?_⟩,by dsimp only; omega⟩
      exact ⟨read.slots.trans old.slots,by dsimp only; rw [d]; exact old.tables,by dsimp only; omega,read.filled old.filled,by dsimp only; omega,
        by dsimp only; omega,by dsimp only; omega,read.grown.other⟩
    · refine Yields.step residual fun _ _ => Yields.value ⟨read.filled old.filled,?_⟩
      dsimp only; omega
  · refine Yields.value ⟨⟨k+1,inside,rfl,?_⟩,by dsimp only; omega⟩
    have stored := old.stored
    have g := old.rows
    have h := old.lazy
    have i := old.deferred
    exact ⟨old.slots,old.tables,by dsimp only; omega,old.filled,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega,old.other⟩

omit [QuietTables σ] in
omit [Calls σ] [Quiet σ] in
theorem lazy_kept_returns {storage} {v : alloc.vec.Vec (lazy.LazyRelocations (σ := σ))} : Returns (keep_lazy (σ := σ) storage v) := by
  unfold keep_lazy
  refine step ⟨_,rfl⟩ fun b _ => either (fun _ => value) fun _ => ?_
  refine step ⟨_,rfl⟩ fun p there => ?_
  cases same there
  dsimp only [Std.uncurry]
  refine step (specified (core.slice.Slice.sort_unstable_by_key.spec _ _ v.slice () _ targets_order)) fun _ _ => ?_
  refine step (by called) fun _ _ => ⟨_,rfl⟩

omit [Foreign σ] [Calls σ] [QuietTables σ] [Quiet σ] in
theorem all_there {t w : Slice (core.mem.maybe_uninit.MaybeUninit Relocations)} {n : Std.Usize} (all : Written n.val t) (inside : n.val ≤ t.val.length)
    (cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice _) t { «end» := n } = ok w) :
    Returns (core.mem.maybe_uninit.SliceMaybeUninit.assume_init_ref w) := by
  have spec := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ t inside
  rw [show core.slice.index.SliceIndexRangeToUsizeSlice.index _ t = ok w from cut] at spec
  have whole : w.val = t.val.take n.val := by simpa using ((Std.WP.spec_ok _).mp spec).1
  unfold core.mem.maybe_uninit.SliceMaybeUninit.assume_init_ref
  rw [ite_eq_left]
  · exact value
  · rw [whole,List.all_eq_true]
    intro x mem
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
    have lt : i < n.val := by have := (List.getElem?_eq_some_iff.mp at_).1; simp at this; omega
    rw [List.getElem?_take_of_lt lt] at at_
    obtain ⟨y,there⟩ := all i lt
    cases at_.symm.trans there
    rfl

/-- For an x86-64 file the reader of the relocations returns. -/
theorem relocations_returns {lld : Bool} (layout : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) {par storage nm} {d : Slice Std.U8}
    {sections : Slice Shdr} {p : Std.Usize × Option Std.Usize} {n : Std.Usize}
    (gnu : ∀ x ∈ sections.val, x.sh_type.val = 9 → bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (long : 20 ≤ d.val.length) (x86 : Relr.Elf.number (bytes d.val) 18 2 = 62) (wide : Wide d)
    (fits : sections.val.length * d.val.length ≤ Std.Usize.max) (enough : sections.val.countP tabled ≤ n.val) :
    Returns (parse_with_mode (σ := σ) par storage nm d sections p n lld) := by
  unfold parse_with_mode
  suffices Returns (parse_impl (σ := σ) lld par storage nm d sections p n) by
    cases lld
    · exact either (fun no => by cases no) fun _ => this
    · exact either (fun _ => this) fun no => (no rfl).elim
  unfold parse_impl
  obtain ⟨count,own⟩ := p
  dsimp only
  refine step ⟨_,rfl⟩ fun slots made => ?_
  refine step ?_ fun o cut => ?_
  · simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
    split <;> exact value
  refine step ?_ fun machine word => ?_
  · cases o with
    | none => exact ⟨_,rfl⟩
    | some s =>
      have two : s.val.length = 2 := by
        simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get] at cut
        split at cut
        · cases same cut; simp [List.slice]; omega
        · cases same cut
      show Returns (parse_impl.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU8U16.call_once lld () s)
      unfold parse_impl.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU8U16.call_once
      exact step (slot_there (by simp [two])) fun _ _ => step (slot_there (by simp [two])) fun _ _ => value
  cases machine_ok ⟨o,cut,word⟩ long x86
  refine step ⟨false,rfl⟩ fun ordered in_order => ?_
  cases same in_order
  refine either (fun _ => by through) fun _ => ?_
  refine step ⟨_,rfl⟩ fun tables uninit => ?_
  refine step value fun nsyms _ => ?_
  refine step ?_ fun symtab _ => ?_
  · refine filter_returns fun i => ?_
    refine step ⟨_,rfl⟩ fun o _ => ?_
    cases o <;> exact ⟨_,rfl⟩
  refine step ?_ fun kind _ => ?_
  · unfold bald_reloc_wire.image_kind
    exact step ⟨_,rfl⟩ fun _ _ => step byte_test_returns fun _ _ => step ⟨_,rfl⟩ fun _ _ => step byte_test_returns fun _ _ => value
  refine step ?_ fun image _ => ?_
  · refine filter_returns fun i => ?_
    obtain ⟨a,b⟩ := i
    cases a <;> exact ⟨_,rfl⟩
  refine step (by called) fun gc _ => ?_
  refine step ⟨_,rfl⟩ fun late _ => ?_
  refine step ⟨_,ShortTables.first_range.1⟩ fun limit _ => ?_
  refine step ?_ fun sr _ => ?_
  · unfold bald_input_relocation_rows.short.ShortRows.Insts.CoreDefaultDefault.default
    exact step ⟨_,rfl⟩ fun _ _ => value
  have blank : slots.val.length = sections.val.length := by
    unfold bald_input_storage.LinkStorage.relocation_slots at made
    rw [← same made]
    simp
  have empty : tables.val.length = n.val := by
    unfold bald_input_storage.LinkStorage.slice_uninit at uninit
    rw [← same uninit]
    simp
  have run := headers_yield (lld := lld) (q := ⟨storage,nm,d,sections,nsyms,symtab,62#u16,image,gc,late⟩) (slots := slots) (tables := tables)
    (f := ⟨0#usize,0#usize,false⟩) (l := ⟨decide (Slice.len sections < limit),sr,false,alloc.vec.Vec.new _,alloc.vec.Vec.new _,none⟩) layout gnu rfl wide fits
    ⟨blank,by rw [empty]; exact enough,by simp,fun i lt => by simp at lt,by simp,by simp,by simp,rfl⟩
  obtain ⟨r,run,full,below⟩ := run
  refine step ⟨r,run⟩ fun r' again => ?_
  cases same (run.symm.trans again)
  obtain ⟨pass,t1,later,s1,found⟩ := r
  dsimp only [Std.uncurry] at full below ⊢
  refine step (by called) fun checked_ _ => ?_
  refine step branch fun cf _ => ?_
  rcases cf with _ | _ <;> dsimp only
  case Break => called
  refine step branch fun cf _ => ?_
  rcases cf with _ | _ <;> dsimp only
  case Break => called
  refine step lazy_kept_returns fun _ _ => ?_
  refine step (prefix_returns below) fun w cut => ?_
  refine step (all_there full below cut) fun _ _ => ?_
  refine step ?_ fun _ _ => value
  unfold bald_input_relocation_rows.short.ShortRows.finish
  refine step ⟨_,rfl⟩ fun _ _ => ?_
  split <;> exact ⟨_,rfl⟩

#print axioms relocations_returns

end bald_input_parse
