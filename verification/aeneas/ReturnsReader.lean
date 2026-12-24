import ReturnsNames
import ReaderRows

/-! The reader of one table of relocations returns, and counts at most as many rows as the file has bytes. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns

/-- The call returns a value that has the property. -/
def Yields {α : Type} (m : Result α) (P : α → Prop) : Prop := ∃ r, m = ok r ∧ P r

namespace Yields
variable {α β : Type} {P : α → Prop}

theorem value {x : α} (h : P x) : Yields (ok x) P := ⟨x,rfl,h⟩

theorem step {m : Result β} {k : β → Result α} (h : Returns m) (rest : ∀ x, m = ok x → Yields (k x) P) : Yields (Bind.bind m k) P := by
  obtain ⟨x,run⟩ := h
  obtain ⟨r,done_,good⟩ := rest x run
  exact ⟨r,bind_ok.mpr ⟨x,run,done_⟩,good⟩

theorem next {Q : β → Prop} {m : Result β} {k : β → Result α} (h : Yields m Q) (rest : ∀ x, m = ok x → Q x → Yields (k x) P) :
    Yields (Bind.bind m k) P := by
  obtain ⟨x,run,is⟩ := h
  obtain ⟨r,done_,good⟩ := rest x run is
  exact ⟨r,bind_ok.mpr ⟨x,run,done_⟩,good⟩

theorem either {c : Prop} [Decidable c] {a b : Result α} (x : c → Yields a P) (y : ¬c → Yields b P) : Yields (if c then a else b) P := by
  by_cases h : c
  · rw [ite_eq_left h]; exact x h
  · rw [ite_eq_right h]; exact y h

theorem returns {m : Result α} (h : Yields m P) : Returns m := h.imp fun _ h => h.1

/-- A loop whose steps return, keep an invariant and lower a number returns a value with the property. -/
theorem loops {γ : Type} {body : γ → Result (ControlFlow γ α)} (Inv : γ → Prop) (left : γ → Nat)
    (goes : ∀ x, Inv x → Yields (body x) fun r => match r with | .cont y => Inv y ∧ left y < left x | .done z => P z) :
    ∀ x, Inv x → Yields (loop body x) P := by
  intro x
  induction h : left x using Nat.strongRecOn generalizing x with
  | _ n ih =>
    intro inv
    rw [loop]
    refine next (goes x inv) fun r _ is => ?_
    cases r with
    | cont y => exact ih _ (h ▸ is.2) y rfl is.1
    | done y => exact value is

/-- Go through a program whose calls return. What is left are the claims about the values at its ends, and calls that need a reason. -/
macro "yields" : tactic =>
  `(tactic| repeat' first
      | with_reducible refine Yields.value ?_
      | ((with_reducible_and_instances refine Yields.step ParseReturns.branch fun cf _ => ?_); rcases cf with _ | _ <;> dsimp only)
      | ((with_reducible_and_instances refine Yields.step ?_ fun _ _ => ?_); focus first | called | (through; done))
      | with_reducible_and_instances refine Yields.either (fun _ => ?_) (fun _ => ?_)
      | dsimp only [Aeneas.Std.uncurry]
      | split)

end Yields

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
  gc : ∀ s, Returns (bald_input_storage.LinkStorage.gc_names_enabled (σ := σ) s)
  repeats : ∀ d l o i, Returns (repeats_symbol_table (σ := σ) d l o i)
  deferred : ∀ par nm n l, Returns (check_deferred (σ := σ) par nm n l)
  scan : ∀ rows, Returns (bounds.Walked.scan (σ := σ) check_table.closure_1.Insts.CoreOpsFunctionFnMutTupleRelaTuple rows ())
  check : ∀ w nm n b s, Returns (bounds.Walked.check (σ := σ) w nm n b s)
  entry : ∀ w, Yields (bald_reloc_wire.Wire.entry_size (σ := σ) w) fun n => 0 < n.val
  slot : ∀ T, Returns (core.sync.atomic.AtomicRawPtrMutTAlign8RawPtrMutT.Insts.CoreDefaultDefault.default (σ := σ) T)
  parse : ∀ b, Returns (bald_elf_crel.CrelTable.parse (σ := σ) b)
  count : ∀ c, Returns (bald_elf_crel.CrelTable.count (σ := σ) c)
  explicit : ∀ c, Returns (bald_elf_crel.CrelTable.explicit (σ := σ) c)
  decode : ∀ {b c}, bald_elf_crel.CrelTable.parse (σ := σ) b = ok (.Ok c) →
    Yields (bald_elf_crel.CrelTable.decode (σ := σ) c) fun r => ∀ v, r = .Ok v → v.val.length ≤ b.val.length
  retained : ∀ {b c s}, bald_elf_crel.CrelTable.parse (σ := σ) b = ok (.Ok c) →
    Yields (decoded.retained (σ := σ) s c) fun r => ∀ v, r = .Ok v → size v.1 ≤ b.val.length
  retained32 : ∀ {b s}, Yields (decoded.retained32 (σ := σ) s b) fun r => ∀ v, r = .Ok v → size v.1 ≤ b.val.length
  addends : ∀ {s d h m l rows}, Yields (decoded.addends (σ := σ) s d h m l rows) fun r => ∀ v, r = .Ok v → size v.1 = rows.val.length

attribute [returns ↓] QuietTables.gc QuietTables.repeats QuietTables.deferred QuietTables.scan QuietTables.check QuietTables.slot
  QuietTables.parse QuietTables.count QuietTables.explicit

omit [Foreign σ] [Calls σ] in
theorem len_yields {rows : Relocations} : Yields (Relocations.len rows) fun n => n.val = size rows := by
  unfold Relocations.len size
  cases rows <;> exact ⟨_,rfl,rfl⟩

/-! Loops over the rows. -/

omit [Foreign σ] [Calls σ] in
set_option linter.unusedSimpArgs false in
@[returns ↓] theorem sym_returns {r : Rela} : Returns (bald_elf_abi.Rela.sym r) := by
  have shift : r.r_info >>> 32#i32 = ok ⟨r.r_info.bv >>> 32⟩ := Straight.shr r.r_info 32#i32 (by decide)
  have small : (⟨r.r_info.bv >>> 32⟩ : Std.U64).val < 2^32 := by
    change (r.r_info.bv >>> 32).toNat < _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; have := r.r_info.bv.isLt; omega
  obtain ⟨n,run,fits,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec ⟨r.r_info.bv >>> 32⟩)
  obtain ⟨u,rfl,_⟩ := fits (by rw [U32.max_eq]; omega)
  exact ⟨u,by simp only [bald_elf_abi.Rela.sym,shift,Straight.shrU64 _ 32#i32 (by decide),show (32#i32).toNat = 32 from rfl,
    core.result.Result.expect,lift,Std.bind_ok,Std.bind_tc_ok,run]⟩

omit [Foreign σ] [Calls σ] in
set_option linter.unusedSimpArgs false in
/-- As `expands` in CrelCompact, for this crate's translation. -/
theorem compact_row_returns {c : CompactRela} : Returns (CompactRela.decode c) := by
  unfold CompactRela.decode
  have k : KIND_BITS.val < 32 := by simp [KIND_BITS]
  obtain ⟨w,sub,sub',_⟩ := Straight.minus32 ⟨(1#u32 : Std.U32).bv <<< KIND_BITS.val⟩ 1#u32 (by simp [KIND_BITS]; decide)
  have wrap : Std.U32.wrapping_shl 1#u32 KIND_BITS = ⟨(1#u32 : Std.U32).bv <<< KIND_BITS.val⟩ :=
    (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (1#u32 : Std.U32).bv.shiftLeft (Nat.mod_eq_of_lt k))
  have one : (1#u32 : Std.U32) <<< KIND_BITS = ok ⟨(1#u32 : Std.U32).bv <<< KIND_BITS.val⟩ := Straight.shlBy _ _ k
  have down : c.info >>> KIND_BITS = ok ⟨c.info.bv >>> KIND_BITS.val⟩ := Straight.shrBy _ _ k
  have up (x : Std.U64) : x <<< 32#i32 = ok ⟨x.bv <<< 32⟩ := Straight.shl x 32#i32 (by decide)
  simp only [lift,one,wrap,down,up,sub,sub',Std.bind_ok]
  exact ⟨_,rfl⟩

/-- How many rows are left. -/
def ahead : iter.Iter → Nat
  | .Full i => i.slice.val.length - i.i
  | .Compact i => i.slice.val.length - i.i

omit [Foreign σ] [Calls σ] in
theorem row_next {i : iter.Iter} : Yields (iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next i) fun r =>
    r.1 = none ∨ ahead r.2 < ahead i := by
  unfold iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next
  cases i with
  | Full i =>
    dsimp only
    refine Yields.step iter_returns fun r run => ?_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩ := take_ok run
    · exact Yields.step ⟨none,rfl⟩ fun _ run => Yields.value (.inl (same run).symm)
    · refine Yields.step ⟨some x,rfl⟩ fun _ _ => Yields.value (.inr ?_)
      have := (List.getElem?_eq_some_iff.mp here).1
      simp only [ahead]; omega
  | Compact i =>
    dsimp only
    refine Yields.step iter_returns fun r run => ?_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩ := take_ok run
    · exact Yields.step ⟨none,rfl⟩ fun _ run => Yields.value (.inl (same run).symm)
    · refine Yields.step ?_ fun _ _ => Yields.value (.inr ?_)
      · simp only [core.option.Option.map]
        exact ParseReturns.step compact_row_returns fun _ _ => ParseReturns.value
      · have := (List.getElem?_eq_some_iff.mp here).1
        simp only [ahead]; omega

omit [Foreign σ] [Calls σ] in
/-- A search over the rows returns if the test does. -/
theorem rows_find_returns {P : Type} {pred : core.ops.function.FnMut P Rela Bool} (h : ∀ p x, Returns (pred.call_mut p x)) {i p} :
    Returns (core.iter.traits.iterator.Iterator.find.default iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela pred i p) := by
  unfold core.iter.traits.iterator.Iterator.find.default
  refine looped (fun _ => True) (fun a => ahead a.1) ?_ ?_ _ trivial
  · rintro ⟨it,p⟩ _
    refine ParseReturns.step (row_next (i := it)).returns fun r _ => ?_
    obtain ⟨o,it'⟩ := r
    cases o with
    | none => exact ParseReturns.value
    | some x =>
      refine ParseReturns.step (h p x) fun r _ => ?_
      obtain ⟨b,q⟩ := r
      show Returns (if b = true then _ else _)
      split <;> exact ParseReturns.value
  · rintro ⟨it,p⟩ y _ run
    refine ⟨trivial,?_⟩
    dsimp only at run
    peel run with r step
    obtain ⟨_,again,less⟩ := row_next (i := it)
    cases same (again.symm.trans step)
    obtain ⟨o,it'⟩ := r
    cases o with
    | none => cases same run
    | some x =>
      peel run with r call
      obtain ⟨b,q⟩ := r
      obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
      · cases same run
      · cases same run
        exact less.resolve_left nofun

omit [Foreign σ] [Calls σ] in
theorem rows_iter_returns {r : Relocations} : Returns (Relocations.iter r) := by
  unfold Relocations.iter
  cases r <;> exact ParseReturns.step ⟨_,rfl⟩ fun _ _ => ParseReturns.value

attribute [returns ↓] rows_iter_returns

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

/-- A sum that fits, with or without overflow checks. -/
theorem checked_sum {a b : Std.Usize} (h : a.val + b.val ≤ Std.Usize.max) : Yields (a + b) fun c => c.val = a.val + b.val := by
  obtain ⟨c,run,sum⟩ := Straight.result (Std.Usize.add_spec h)
  exact ⟨c,run,sum⟩

theorem wrapping_sum {a b : Std.Usize} (h : a.val + b.val ≤ Std.Usize.max) :
    Yields (lift (Std.Usize.wrapping_add a b)) fun c => c.val = a.val + b.val :=
  ⟨_,rfl,wrapped rfl (m := .ofNatCore Std.Usize.max (by scalar_tac)) (by simpa using h)⟩

macro "sums " h:term : tactic => `(tactic| first | exact checked_sum $h | exact wrapping_sum $h)

variable [QuietTables σ]

/-- The check of a table returns. -/
theorem check_table_yields {q : Inputs (σ := σ)} {t rows c n} {f : Found} {l : Later (σ := σ)} (room : Roomy n f l) (few : size rows ≤ n) :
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

/-- The next call has a known value. -/
macro "known" : tactic => `(tactic| (refine Yields.step ⟨_,rfl⟩ fun _ run => ?_; cases ParseRun.same run; try dsimp only))

theorem sliced {d : Slice Std.U8} {a b} : Yields (bald_binary_read.slice_u64 d a b) fun o => ∀ s, o = some s → s.val.length ≤ d.val.length := by
  obtain ⟨o,run⟩ := slice64_returns (d := d) (a := a) (b := b)
  refine ⟨o,run,fun s is => ?_⟩
  subst is
  obtain ⟨fits,whole⟩ := slice64_ok run
  rw [whole]; simp only [Stub.field,List.length_take,List.length_drop]; omega

theorem wire_count_yields {w : bald_reloc_wire.Wire} {n : Std.Usize} :
    Yields (bald_reloc_wire.Wire.count (σ := σ) w n) fun o => ∀ m, o = some m → m.val ≤ n.val := by
  unfold bald_reloc_wire.Wire.count
  refine Yields.next (QuietTables.entry w) fun s _ pos => ?_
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

omit [QuietTables σ] [Foreign σ] [Calls σ] in
/-- No value is an error. -/
theorem no_value {T E F : Type} {inst : core.ops.function.FnOnce F Unit E} {f} (h : Returns (inst.call_once f ())) :
    Yields (core.option.Option.ok_or_else inst (none : Option T) f) fun r => ∃ e, r = .Err e := by
  obtain ⟨e,run⟩ := h
  exact ⟨.Err e,by simp [core.option.Option.ok_or_else,run],e,rfl⟩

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

theorem rela_table_yields (layout : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) [Quiet σ] {q : Inputs (σ := σ)} {t n}
    {f : Found} {l : Later (σ := σ)} (room : Roomy n f l) (few : q.data.val.length ≤ n) :
    Yields (rela_table (σ := σ) false q t f l) fun r => Grown n f l r.2 := by
  have plain : Grown n f l (l,f) := ⟨Nat.le_add_right _ _,Nat.le_succ _,Nat.le_succ _,room.other⟩
  unfold rela_table
  refine Yields.either (fun no => by cases no) fun _ => ?_
  refine Yields.step (Quiet.size_of _) fun i _ => ?_
  refine Yields.step (by called) fun i1 _ => ?_
  refine Yields.either (fun _ => by yields; exact plain) fun _ => ?_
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
    iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela (crel_table.closure_3.Insts.CoreOpsFunctionFnMutTupleShared4RelaBool b) i p) := by
  refine rows_find_returns fun p x => ?_
  show Returns (crel_table.closure_3.Insts.CoreOpsFunctionFnMutTupleShared4RelaBool.call_mut b p x)
  unfold crel_table.closure_3.Insts.CoreOpsFunctionFnMutTupleShared4RelaBool.call_mut
  through

theorem symbol_or_returns {b o m} : Returns (core.option.Option.map_or
    (crel_table.closure_4.Insts.CoreOpsFunctionFnOnceTupleRelaU32 b) o m ()) := by
  cases o with
  | none => exact ⟨_,rfl⟩
  | some x => exact sym_returns (r := x)

attribute [returns ↓] find_symbol_returns symbol_or_returns

/-- What the decoders have in common. -/
def Few (n : Nat) (r : core.result.Result (Relocations × Std.U32) anyhow.Error) : Prop := ∀ v, r = .Ok v → size v.1 ≤ n

theorem implicit_yields {n b c d m st} {h : Shdr} (parsed : bald_elf_crel.CrelTable.parse (σ := σ) b = ok (.Ok c)) (few : b.val.length ≤ n) :
    Yields (do
      let r4 ← bald_elf_crel.CrelTable.decode (σ := σ) c
      core.result.Result.and_then (crel_table.closure_2.Insts.CoreOpsFunctionFnOnceTupleVecRelaResultPairRelocationsU32Error (σ := σ) false)
        r4 (st,d,h,m)) (Few n) := by
  refine Yields.next (QuietTables.decode parsed) fun r _ short => ?_
  cases r with
  | Err e => exact Yields.value nofun
  | Ok v =>
    obtain ⟨r,run,is⟩ := QuietTables.addends (σ := σ) (s := st) (d := d) (h := h) (m := m) (l := false) (rows := v)
    exact ⟨r,run,fun w e => by rw [is w e]; exact (short v rfl).trans few⟩

set_option maxHeartbeats 2000000 in
theorem crel_table_yields {q : Inputs (σ := σ)} {t n} {f : Found} {l : Later (σ := σ)} (room : Roomy n f l) (few : q.data.val.length ≤ n) :
    Yields (crel_table (σ := σ) false q t f l) fun r => Grown n f l r.2 := by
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
  have old {st} : Yields (decoded.retained32 (σ := σ) st s) (Few n) := by
    obtain ⟨r,run,is⟩ := QuietTables.retained32 (σ := σ) (b := s) (s := st)
    exact ⟨r,run,fun v e => (is v e).trans short⟩
  have new_ {st} : Yields (decoded.retained (σ := σ) st c) (Few n) := by
    obtain ⟨r,run,is⟩ := QuietTables.retained (σ := σ) (s := st) parsed
    exact ⟨r,run,fun v e => (is v e).trans short⟩
  have other {st} : Yields _ (Few n) := implicit_yields (d := q.data) (m := q.machine) (h := t.target_header) (st := st) parsed short
  yields
  all_goals first
    | (refine Yields.next (push_yields room.lazy) fun v _ more => ?_
       yields
       exact ⟨Nat.le_add_right _ _,Nat.le_of_eq more,Nat.le_succ _,room.other⟩)
    | (refine Yields.next (by first | exact old | exact new_ | exact other) fun r _ small => ?_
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
              all_goals exact grown))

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
