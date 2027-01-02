import ReturnsNames
import ReaderRows
import CrelWords
import RowCheck

/-! The reader of one table of relocations returns, and counts at most as many rows as the file has bytes. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns

namespace bald_input_parse
open bald_elf_abi (Shdr Rela)
open bald_input_relocations bald_reloc_records
variable {σ : Type} [Foreign σ] [Calls σ]

/-- How many rows a table has. -/
def size : Relocations → Nat
  | .Full rows => rows.val.length
  | .Compact rows => rows.val.length

/-- The functions that the reader of relocations calls outside the translation return. A CREL table has at least a byte for each
row, and `CrelTable::parse` checks this. -/
class QuietTables (σ : Type) [Foreign σ] [Calls σ] : Prop where
  slot : Returns (core.sync.atomic.AtomicRawPtrMutTAlign8RawPtrMutT.Insts.CoreDefaultDefault.default (σ := σ) Unit)

attribute [returns ↓] QuietTables.slot

omit [Foreign σ] [Calls σ] in
@[returns ↓] theorem crel_parses {b} : Returns (bald_elf_crel.CrelTable.parse b) := bald_elf_crel.parse_yields.returns

attribute [returns ↓] bald_elf_crel.count_returns

omit [Foreign σ] [Calls σ] in
@[returns ↓] theorem explicit_returns {c} : Returns (bald_elf_crel.CrelTable.explicit c) := by
  unfold bald_elf_crel.CrelTable.explicit
  refine ParseReturns.step ParseReturns.value fun i _ => ?_
  unfold core.bool.Bool.then_some
  split <;> exact ParseReturns.value

omit [Foreign σ] [Calls σ] in
/-- A CREL table has at least a byte for each row. -/
theorem decode_short_ {b c} (parsed : bald_elf_crel.CrelTable.parse b = ok (.Ok c)) :
    Yields (bald_elf_crel.CrelTable.decode c) fun r => ∀ v, r = .Ok v → v.val.length ≤ b.val.length := by
  obtain ⟨r,run,_⟩ := bald_elf_crel.decode_yields parsed
  refine ⟨r,run,fun v is => ?_⟩
  subst is
  obtain ⟨t,is,_,same_⟩ := decode_ok parsed run
  have := (bald_elf_crel.decode_counts is).1
  rwa [LinkBytes.bytes_size,← same_.length_eq] at this

omit [Calls σ] in
theorem retained_short {b c s} (parsed : bald_elf_crel.CrelTable.parse b = ok (.Ok c)) :
    Yields (bald_input_relocation_rows.retained (σ := σ) s c) fun r => ∀ v, r = .Ok v → size v.1 ≤ b.val.length := by
  obtain ⟨r,run,_⟩ := retained_yields (storage := s) parsed
  refine ⟨r,run,fun v is => ?_⟩
  subst is
  obtain ⟨t,is,_,_,l,listed,same_⟩ := retained_ok parsed run
  have few := (bald_elf_crel.decode_counts is).1
  rw [LinkBytes.bytes_size,← same_.length_eq] at few
  obtain ⟨rows,m⟩ := v
  cases rows with
  | Full s => rw [show l = s.val from listed] at few; exact few
  | Compact s => rw [← List.Forall₂.length_eq (show List.Forall₂ _ s.val l from listed)] at few; exact few

omit [Foreign σ] [Calls σ] in
theorem len_yields {rows : Relocations} : Yields (Relocations.len rows) fun n => n.val = size rows := by
  unfold Relocations.len size
  cases rows <;> exact ⟨_,rfl,rfl⟩

/-! Loops over the rows. -/

/-- The counters have room for one more table of `n` rows. -/
structure Roomy (n : Nat) (f : Found) (l : Later (σ := σ)) : Prop where
  rows : f.alloc_rela_count.val + n ≤ Std.Usize.max
  lazy : l.lazy.val.length < Std.Usize.max
  deferred : l.deferred.val.length < Std.Usize.max
  /-- Only the parser for RISC-V and LoongArch looks whether the offsets are in order. -/
  other : f.allocated_ordered = false

/-- One table adds at most `n` rows. -/
structure Grown (n : Nat) (f : Found) (l : Later (σ := σ)) (r : Later (σ := σ) × Found) : Prop where
  rows : r.2.alloc_rela_count.val ≤ f.alloc_rela_count.val + n
  lazy : r.1.lazy.val.length ≤ l.lazy.val.length + 1
  deferred : r.1.deferred.val.length ≤ l.deferred.val.length + 1
  other : r.2.allocated_ordered = false

theorem push_yields {T : Type} {v : alloc.vec.Vec T} {x} (h : v.val.length < Std.Usize.max) :
    Yields (alloc.vec.Vec.push v x) fun w => w.val.length = v.val.length + 1 := by
  obtain ⟨w,run,all⟩ := Straight.result (alloc.vec.Vec.push_spec v x h)
  exact ⟨w,run,by dsimp only; rw [all]; simp⟩

variable [QuietTables σ]

omit [QuietTables σ] in
/-- The check of a table returns. -/
theorem check_table_yields [Quiet σ] {q : Inputs (σ := σ)} {t rows c n} {f : Found} {l : Later (σ := σ)} (room : Roomy n f l) (few : size rows ≤ n) :
    Yields (check_table (σ := σ) q t rows c f l) fun r => Grown n f l r.2 := by
  have plain : Grown n f l (l,f) := ⟨Nat.le_add_right _ _,Nat.le_succ _,Nat.le_succ _,room.other⟩
  have count {l' : Later (σ := σ)} {m : Std.Usize → Result Std.Usize} (lazy_ : l'.lazy = l.lazy)
      (put : l'.deferred.val.length ≤ l.deferred.val.length + 1) (sum : ∀ i, i.val = size rows → Yields (m i) fun c => c.val = f.alloc_rela_count.val + i.val) :
      Yields (do
        let i ← Relocations.len rows
        let i1 ← m i
        ok (core.result.Result.Ok (T := Unit) (E := anyhow.Error) (),l',({ stored := f.stored, alloc_rela_count := i1, allocated_ordered := false } : Found))) fun r => Grown n f l r.2 := by
    refine Yields.next len_yields fun i _ is => ?_
    refine Yields.next (sum i is) fun i1 _ sum => Yields.value ?_
    exact ⟨by dsimp only; omega,by dsimp only; rw [lazy_]; omega,put,rfl⟩
  have fits {i : Std.Usize} (is : i.val = size rows) : f.alloc_rela_count.val + i.val ≤ Std.Usize.max := by have := room.rows; omega
  unfold check_table
  simp only [room.other,Bool.false_eq_true,ite_false]
  yields
  all_goals first
    | exact plain
    | exact count rfl (Nat.le_succ _) fun i is => by sums (fits is)
    | (refine Yields.next (push_yields room.deferred) fun v _ more => ?_
       yields
       first
         | exact count rfl (Nat.le_of_eq more) fun i is => by sums (fits is)
         | exact ⟨Nat.le_add_right _ _,Nat.le_succ _,Nat.le_of_eq more,room.other⟩)
    | exact ⟨Nat.le_add_right _ _,Nat.le_succ _,Nat.le_succ _,room.other⟩

theorem sliced {d : Slice Std.U8} {a b} : Yields (bald_binary_read.slice_u64 d a b) fun o => ∀ s, o = some s → s.val.length ≤ d.val.length := by
  obtain ⟨o,run⟩ := slice64_returns (d := d) (a := a) (b := b)
  refine ⟨o,run,fun s is => ?_⟩
  subst is
  obtain ⟨fits,whole⟩ := slice64_ok run
  rw [whole]; simp only [Stub.field,List.length_take,List.length_drop]; omega

omit [Foreign σ] [Calls σ] [QuietTables σ] in
theorem wire_count_yields {w : bald_reloc_wire.Wire} {n : Std.Usize} :
    Yields (bald_reloc_wire.Wire.count w n) fun o => ∀ m, o = some m → m.val ≤ n.val := by
  unfold bald_reloc_wire.Wire.count
  refine Yields.next (entry_yields w) fun s _ pos => ?_
  refine Yields.step ⟨_,rfl⟩ fun b _ => Yields.either (fun _ => ?_) fun _ => Yields.value nofun
  obtain ⟨z,run,is⟩ := UScalar.div_spec n (y := s) (by omega)
  refine Yields.step ⟨z,run⟩ fun y again => Yields.value fun m is' => ?_
  have e : z = y := by simpa using run.symm.trans again
  have e' : y = m := Option.some.inj is'
  have := congrArg UScalar.val (e.trans e')
  rw [← this,is]
  exact Nat.div_le_self _ _

theorem lazy_new_returns {st i e} : Returns (lazy.LazyRelocations.new (σ := σ) st i e) := by
  unfold lazy.LazyRelocations.new
  through

attribute [returns ↓] lazy_new_returns

theorem wire_table_yields {q : Inputs (σ := σ)} {t w n} {f : Found} {l : Later (σ := σ)} (room : Roomy n f l) (few : q.data.val.length ≤ n) :
    Yields (wire_table (σ := σ) q t w f l) fun r => Grown n f l r.2 := by
  have plain : Grown n f l (l,f) := ⟨Nat.le_add_right _ _,Nat.le_succ _,Nat.le_succ _,room.other⟩
  unfold wire_table
  refine Yields.step (by called) fun i _ => ?_
  refine Yields.step (by called) fun i1 _ => ?_
  refine Yields.either (fun _ => by yields; exact plain) fun _ => ?_
  refine Yields.either (fun _ => by yields; exact plain) fun _ => ?_
  refine Yields.next sliced fun o _ short => ?_
  cases o with
  | none => known; known; yields; exact plain
  | some s =>
  known; known
  refine Yields.step (by called) fun o1 _ => ?_
  cases o1 with
  | none => known; known; yields; exact plain
  | some s1 =>
  known; known
  refine Yields.next wire_count_yields fun o2 _ small => ?_
  cases o2 with
  | none =>
    refine Yields.next (no_value ?_) fun r _ is => ?_
    · show Returns (wire_table.closure_2.Insts.CoreOpsFunctionFnOnceTupleError.call_once q.name ())
      unfold wire_table.closure_2.Insts.CoreOpsFunctionFnOnceTupleError.call_once
      through
    obtain ⟨e,rfl⟩ := is
    known; yields; exact plain
  | some m =>
  known; known
  have small : m.val ≤ n := (small m rfl).trans ((short s rfl).trans few)
  have := room.rows
  refine Yields.next (Q := fun g => g.alloc_rela_count.val ≤ f.alloc_rela_count.val + n ∧ g.allocated_ordered = false) ?_ fun g _ gs => ?_
  · refine Yields.either (fun _ => ?_) fun _ => Yields.value ⟨Nat.le_add_right _ _,room.other⟩
    refine Yields.next (by sums (show f.alloc_rela_count.val + m.val ≤ _ by omega)) fun c _ sum => Yields.value ⟨?_,room.other⟩
    dsimp only; omega
  refine Yields.next (Q := fun v => v.val.length ≤ l.lazy.val.length + 1) ?_ fun v _ vs => ?_
  · refine Yields.either (fun _ => ?_) fun _ => Yields.value (Nat.le_succ _)
    refine Yields.step (by called) fun _ _ => Yields.step (by called) fun _ _ => ?_
    obtain ⟨v,run,more⟩ := push_yields (x := _) room.lazy
    exact ⟨v,run,Nat.le_of_eq more⟩
  yields
  exact ⟨gs.1,vs,Nat.le_succ _,gs.2⟩

/-- In GNU mode a REL table is an LLVM profile, or an error. -/
theorem implicit_table_yields {q : Inputs (σ := σ)} {t n} {f : Found} {l : Later (σ := σ)} (room : Roomy n f l)
    (gnu : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) q.storage = ok false) :
    Yields (implicit_table (σ := σ) q t f l) fun r => Grown n f l r.2 := by
  have plain : Grown n f l (l,f) := ⟨Nat.le_add_right _ _,Nat.le_succ _,Nat.le_succ _,room.other⟩
  unfold implicit_table
  refine Yields.step ⟨_,gnu⟩ fun b run => ?_
  cases same (gnu.symm.trans run)
  refine Yields.either (fun no => by cases no) fun _ => ?_
  yields
  all_goals first
    | exact plain
    | (refine Yields.next (push_yields room.lazy) fun v _ more => ?_
       yields
       exact ⟨Nat.le_add_right _ _,Nat.le_of_eq more,Nat.le_succ _,room.other⟩)

omit [QuietTables σ] in
theorem records_yields (layout : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) [Quiet σ] {b : Slice Std.U8} :
    Yields (rela_records (σ := σ) b) fun o => ∀ v, o = some v → v.val.length ≤ b.val.length := by
  unfold rela_records
  refine Yields.step (Quiet.try_cast _ _) fun r tried => ?_
  cases r with
  | Err e => exact Yields.value nofun
  | Ok v =>
    refine Yields.value fun w is => ?_
    cases is
    have := (layout.tried _ _ tried).1
    omega

/-- After the check, only its result is passed on. -/
macro "checked" few:term : tactic =>
  `(tactic| (refine Yields.next (check_table_yields ‹Roomy _ _ _› $few) fun r _ grown => ?_
             obtain ⟨_,_,_⟩ := r
             yields
             all_goals exact grown))

omit [QuietTables σ] in
theorem rela_table_yields {lld} (layout : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) [Quiet σ] {q : Inputs (σ := σ)} {t n}
    {f : Found} {l : Later (σ := σ)} (room : Roomy n f l) (few : q.data.val.length ≤ n) :
    Yields (rela_table (σ := σ) lld q t f l) fun r => Grown n f l r.2 := by
  have plain : Grown n f l (l,f) := ⟨Nat.le_add_right _ _,Nat.le_succ _,Nat.le_succ _,room.other⟩
  unfold rela_table
  refine Yields.either (fun _ => ?_) fun _ => ?_
  on_goal 2 =>
    refine Yields.step (Quiet.size_of _) fun i _ => ?_
    refine Yields.step (by called) fun i1 _ => ?_
    refine Yields.either (fun _ => by yields; exact plain) fun _ => ?_
  all_goals
    refine Yields.next sliced fun o _ short => ?_
    cases o with
    | none => known; known; yields; exact plain
    | some s =>
    known; known
    refine Yields.next (records_yields layout) fun o _ small => ?_
    cases o with
    | none =>
      refine Yields.next (no_value ?_) fun r _ is => ?_
      · show Returns (rela_table.closure_1.Insts.CoreOpsFunctionFnOnceTupleError.call_once false q.name ())
        unfold rela_table.closure_1.Insts.CoreOpsFunctionFnOnceTupleError.call_once
        through
      obtain ⟨e,rfl⟩ := is
      known; yields; exact plain
    | some v =>
    known; known
    checked ((small v rfl).trans ((short s rfl).trans few))

theorem find_symbol_returns {b i p} : Returns (core.iter.traits.iterator.Iterator.find.default
    iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela (crel_table.closure_7.Insts.CoreOpsFunctionFnMutTupleShared4RelaBool b) i p) := by
  refine rows_find_returns fun p x => ?_
  show Returns (crel_table.closure_7.Insts.CoreOpsFunctionFnMutTupleShared4RelaBool.call_mut b p x)
  unfold crel_table.closure_7.Insts.CoreOpsFunctionFnMutTupleShared4RelaBool.call_mut
  through

theorem symbol_or_returns {b o m} : Returns (core.option.Option.map_or
    (crel_table.closure_8.Insts.CoreOpsFunctionFnOnceTupleRelaU32 b) o m ()) := by
  cases o with
  | none => exact ⟨_,rfl⟩
  | some x => exact sym_returns (r := x)

attribute [returns ↓] find_symbol_returns symbol_or_returns

/-- What the decoders have in common. -/
def Few (n : Nat) (r : core.result.Result (Relocations × Std.U32 × Option Std.U64) anyhow.Error) : Prop := ∀ v, r = .Ok v → size v.1 ≤ n

omit [QuietTables σ] in
theorem implicit_yields [Quiet σ] {lld n b c d m st} {h : Shdr} (x86 : m = 62#u16) (parsed : bald_elf_crel.CrelTable.parse b = ok (.Ok c)) (few : b.val.length ≤ n) :
    Yields (do
      let r4 ← bald_elf_crel.CrelTable.decode c
      let r5 ← core.result.Result.and_then (crel_table.closure_3.Insts.CoreOpsFunctionFnOnceTupleVecRelaResultPairRelocationsU32Error (σ := σ) lld)
        r4 (st,d,h,m)
      core.result.Result.map (crel_table.closure_4.Insts.CoreOpsFunctionFnOnceTuplePairRelocationsU32TupleRelocationsU32OptionU64 lld) r5 ()) (Few n) := by
  refine Yields.next (decode_short_ parsed) fun r _ short => ?_
  cases r with
  | Err e => known; exact Yields.value nofun
  | Ok v =>
    subst x86
    refine Yields.next (addends_yields (σ := σ) (lld := lld) (st := st) (d := d) (target := h) (xs := v)
      (fun _ => owner_returns) Quiet.stream) fun r _ is => ?_
    cases r with
    | Err => exact Yields.value nofun
    | Ok p =>
      obtain ⟨rows,m⟩ := p
      simp only [core.result.Result.map,crel_table.closure_4.Insts.CoreOpsFunctionFnOnceTuplePairRelocationsU32TupleRelocationsU32OptionU64.call_once,
        uncurry_apply_pair,bind_tc_ok]
      refine Yields.value fun w e => ?_
      cases e
      obtain ⟨l,rows_,moved,_⟩ := is
      change rows = _ at rows_
      subst rows
      show l.val.length ≤ n
      rw [← moved.length_eq]
      exact (short v rfl).trans few

omit [Foreign σ] [Calls σ] [QuietTables σ] in
theorem byte_test_returns {a : Option Std.U8} {b} : Returns (core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) a (some b)) := by
  cases a <;> exact ⟨_,rfl⟩

omit [Foreign σ] [Calls σ] [QuietTables σ] in
@[returns ↓] theorem offset_checked {b o h} : Returns (core.option.Option.is_some_and
    (crel_table.closure_6.Insts.CoreOpsFunctionFnOnceTupleU64Bool b) o h) := by
  cases o <;> exact ⟨_,rfl⟩

omit [Foreign σ] [Calls σ] [QuietTables σ] in
theorem scaled_count {g : Bool} {i : Std.Usize} :
    Yields (core.convert.num.FromUsizeBool.from g * i) (fun k => k.val ≤ i.val) ∧
    Yields (lift (Std.Usize.wrapping_mul (core.convert.num.FromUsizeBool.from g) i)) (fun k => k.val ≤ i.val) := by
  have bound : (core.convert.num.FromUsizeBool.from g).val * i.val ≤ i.val := by
    cases g <;> simp [core.convert.num.FromUsizeBool.from]
  obtain ⟨k,run,wrap,prod⟩ := Straight.timesSize _ _ (bound.trans (by scalar_tac))
  rw [← prod] at bound
  exact ⟨⟨k,run,bound⟩,⟨k,by rw [wrap];rfl,bound⟩⟩


macro "scale_row_count" : tactic => `(tactic| first | exact scaled_count.1 | exact scaled_count.2)

set_option maxHeartbeats 2000000 in
theorem crel_table_yields [Quiet σ] {lld} {q : Inputs (σ := σ)} (x86 : q.machine = 62#u16) (wide : Wide q.data) {t n} {f : Found} {l : Later (σ := σ)} (room : Roomy n f l) (few : q.data.val.length ≤ n) :
    Yields (crel_table (σ := σ) lld q t f l) fun r => Grown n f l r.2 := by
  have plain : Grown n f l (l,f) := ⟨Nat.le_add_right _ _,Nat.le_succ _,Nat.le_succ _,room.other⟩
  unfold crel_table
  refine Yields.next sliced fun o _ short => ?_
  cases o with
  | none => known; known; yields; exact plain
  | some s =>
  known; known
  have short := (short s rfl).trans few
  refine Yields.step (by called) fun r parsed => ?_
  cases r with
  | Err e => known; known; yields; exact plain
  | Ok c =>
  known; known
  refine Yields.step (by called) fun count _ => Yields.step ⟨_,rfl⟩ fun mark there => Yields.step byte_test_returns fun elf32 test => ?_
  cases not_wide wide there test
  simp only [Bool.false_eq_true,ite_false]
  have new_ {st} : Yields (do
      let r ← bald_input_relocation_rows.retained (σ := σ) st c
      core.result.Result.map (crel_table.closure_5.Insts.CoreOpsFunctionFnOnceTupleTupleRelocationsU32U64TupleRelocationsU32OptionU64 lld) r ()) (Few n) := by
    refine Yields.next (retained_short (σ := σ) (s := st) parsed) fun r _ is => ?_
    cases r with
    | Err => exact Yields.value nofun
    | Ok p =>
      obtain ⟨rows,m,high⟩ := p
      simp only [core.result.Result.map,crel_table.closure_5.Insts.CoreOpsFunctionFnOnceTupleTupleRelocationsU32U64TupleRelocationsU32OptionU64.call_once,
        uncurry_apply_pair,bind_tc_ok]
      exact Yields.value fun v e => by cases e; exact (is _ rfl).trans short
  have other {st} : Yields _ (Few n) := implicit_yields (lld := lld) (d := q.data) (m := q.machine) (h := t.target_header) (st := st) x86 parsed short
  yields
  all_goals first
    | (refine Yields.next (push_yields room.lazy) fun v _ more => ?_
       yields
       exact ⟨Nat.le_add_right _ _,Nat.le_of_eq more,Nat.le_succ _,room.other⟩)
    | (refine Yields.next (by first | exact new_ | exact other) fun r _ small => ?_
       cases r with
       | Err e => known; known; yields; exact plain
       | Ok v =>
         known; known
         have small := small v rfl
         yields
         all_goals first
           | exact plain
           | (refine Yields.next (check_table_yields room small) fun r _ grown => ?_
              obtain ⟨_,_,_⟩ := r
              yields
              all_goals exact grown)
           | (refine Yields.next len_yields fun i len_ is => ?_
              rename_i factor cast
              have same_ : core.convert.num.FromUsizeBool.from t.graph_source = factor := ParseRun.same cast
              subst factor
              refine Yields.next (Q := fun k => k.val ≤ i.val) (by scale_row_count) fun k _ le => ?_
              have fits : f.alloc_rela_count.val + k.val ≤ Std.Usize.max := by have := room.rows; omega
              refine Yields.next (Q := fun c => c.val = f.alloc_rela_count.val + k.val) (by sums fits) fun c _ counted => Yields.value ?_
              exact ⟨by dsimp only; omega,Nat.le_succ _,Nat.le_succ _,room.other⟩))

/-- Only the translation with overflow checks has the assertion that the slot is empty. -/
macro "empty_slot " vacant:ident inside:ident : tactic =>
  `(tactic| first
      | (refine ParseReturns.step (slot_there $inside) fun a at_ => ?_
         refine ParseReturns.step ?_ fun _ _ => ?_
         · show Returns (massert _)
           unfold massert
           rw [ite_eq_left (Option.some.inj ((at_ok at_).symm.trans $vacant))]
           exact ParseReturns.value)
      | skip)

-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false in
/-- There is a slot for the target and room for the table. -/
theorem install_yields {tables : Slice (core.mem.maybe_uninit.MaybeUninit Relocations)} {n : Std.Usize} {slots : Slice Std.U32} {v : Std.Usize} {rows}
    (vacant : slots.val[v.val]? = some 0#u32) (room : n.val < tables.val.length) :
    Yields (install tables n slots v rows) fun r => r.1.val.length = tables.val.length ∧ r.2.1.val = n.val + 1 ∧ r.2.2.val.length = slots.val.length ∧
      r.1.val = tables.val.set n.val (some rows) := by
  have inside := (List.getElem?_eq_some_iff.mp vacant).1
  have done_ : Returns (install tables n slots v rows) := by
    unfold install
    empty_slot vacant inside
    refine ParseReturns.step ?_ fun p _ => ?_
    · unfold Slice.index_mut_usize
      exact ParseReturns.step (slot_there room) fun _ _ => ParseReturns.value
    obtain ⟨x,back⟩ := p
    refine ParseReturns.step ⟨_,rfl⟩ fun p _ => ?_
    obtain ⟨y,wb⟩ := p
    refine ParseReturns.step (Yields.returns (P := fun c => c.val = n.val + (1#usize : Std.Usize).val) (by sums (by have := tables.property; simp; omega))) fun m _ => ?_
    refine ParseReturns.step ParseReturns.value fun i _ => ?_
    exact ParseReturns.step (store_returns inside) fun _ _ => ParseReturns.value
  obtain ⟨r,run⟩ := done_
  obtain ⟨t,m,s⟩ := r
  obtain ⟨_,more,set_,i,_,placed⟩ := install_ok run
  exact ⟨_,run,by dsimp only; rw [set_]; simp,more,by dsimp only; rw [placed]; simp,set_⟩

/-- The first `n` places have a table. -/
def Written (n : Nat) (t : Slice (core.mem.maybe_uninit.MaybeUninit Relocations)) : Prop := ∀ i < n, ∃ x, t.val[i]? = some (some x)

/-- One header adds at most one table. -/
structure Read (n : Nat) (old : Slice (core.mem.maybe_uninit.MaybeUninit Relocations)) (slots : Slice Std.U32) (f : Found) (l : Later (σ := σ))
    (r : core.result.Result Unit anyhow.Error × Slice (core.mem.maybe_uninit.MaybeUninit Relocations) × Later (σ := σ) × Slice Std.U32 × Found) : Prop where
  grown : Grown n f l (r.2.2.1,r.2.2.2.2)
  tables : r.2.1.val.length = old.val.length
  slots : r.2.2.2.1.val.length = slots.val.length
  stored : r.2.2.2.2.stored.val ≤ f.stored.val + 1
  filled : Written f.stored.val old → Written r.2.2.2.2.stored.val r.2.1

omit [Calls σ] [QuietTables σ] in
theorem stored_yields {m : Result (core.result.Result Relocations anyhow.Error × Later (σ := σ) × Found)} {n} {f : Found} {l : Later (σ := σ)}
    {tables : Slice (core.mem.maybe_uninit.MaybeUninit Relocations)} {slots : Slice Std.U32} {v : Std.Usize} {t : bald_input_relocations.Table} (keeps : Every m fun r => Step t f l r.2) (h : Yields m fun r => Grown n f l r.2)
    (vacant : slots.val[v.val]? = some 0#u32) (room : f.stored.val < tables.val.length) :
    Yields (do
      let (r,later1,found1) ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => do
        let (tables1,i,slots1) ← install tables found1.stored slots v val
        ok (core.result.Result.Ok (),tables1,later1,slots1,{ found1 with stored := i })
      | core.ops.control_flow.ControlFlow.Break left => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame anyhow.Error) left
        ok (r1,tables,later1,slots,found1)) (Read n tables slots f l) := by
  refine Yields.next h fun r run grown => ?_
  have same_ := (keeps _ run).1
  have same_v := congrArg UScalar.val same_
  obtain ⟨r,l1,f1⟩ := r
  dsimp only at same_ same_v grown ⊢
  refine Yields.step branch fun cf _ => ?_
  rcases cf with rows | e <;> dsimp only
  · refine Yields.next (install_yields vacant (by rw [same_]; exact room)) fun p _ is => ?_
    obtain ⟨t1,i,s1⟩ := p
    refine Yields.value ⟨⟨grown.rows,grown.lazy,grown.deferred,grown.other⟩,is.1,is.2.2.1,?_,fun old j lt => ?_⟩
    · have := is.2.1
      dsimp only at this ⊢
      omega
    · obtain ⟨_,more,_,set_⟩ := is
      dsimp only at more set_ lt ⊢
      rw [set_]
      by_cases here : f1.stored.val = j
      · exact ⟨rows,by rw [here,List.getElem?_set_self (by omega)]⟩
      · rw [List.getElem?_set_ne here]
        exact old j (by omega)
  · yields
    exact ⟨grown,rfl,rfl,by dsimp only; omega,fun old => by dsimp only; rw [same_v]; exact old⟩

end bald_input_parse
