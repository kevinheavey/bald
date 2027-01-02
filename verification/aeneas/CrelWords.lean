import CrelAddends
import CrelReturns
import StreamReturns

/-! Reading the addends of a compact relocation table from the contents of the section returns. It fails only for a place that the reference refuses. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns LinkBytes
namespace bald_input_parse
open bald_elf_abi (Rela Shdr)
open bald_input_relocations
open LinkReference.StaticRelocations (width)
variable {σ : Type} [Foreign σ] [Calls σ]
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false in
theorem sym_yields {r : Rela} : Yields (bald_elf_abi.Rela.sym r) fun n => n.val = r.r_info.val / 2^32 := by
  have shift : r.r_info >>> 32#i32 = ok ⟨r.r_info.bv >>> 32⟩ := Straight.shr r.r_info 32#i32 (by decide)
  have value_ : (⟨r.r_info.bv >>> 32⟩ : Std.U64).val = r.r_info.val / 2^32 := by
    change (r.r_info.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  have small : (⟨r.r_info.bv >>> 32⟩ : Std.U64).val < 2^32 := by rw [value_]; have : r.r_info.val < 2^64 := r.r_info.hBounds; omega
  obtain ⟨n,run,fits,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec ⟨r.r_info.bv >>> 32⟩)
  obtain ⟨u,rfl,is⟩ := fits (by rw [U32.max_eq]; omega)
  exact ⟨u,by simp only [bald_elf_abi.Rela.sym,shift,Straight.shrU64 _ 32#i32 (by decide),show (32#i32).toNat = 32 from rfl,
    core.result.Result.expect,lift,Std.bind_ok,Std.bind_tc_ok,run],is.trans value_⟩

@[returns ↓] theorem sym_returns {r : Rela} : Returns (bald_elf_abi.Rela.sym r) := sym_yields.returns

@[returns ↓] theorem rtype_returns {r : Rela} : Returns (bald_elf_abi.Rela.rtype r) := by
  unfold bald_elf_abi.Rela.rtype
  refine step ParseReturns.value fun m mask => step ParseReturns.value fun i low => ?_
  cases same mask
  cases same low
  have small : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val < 2^32 := by
    have : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = r.r_info.val % 2^32 := by
      change r.r_info.val &&& (2^32-1) = _
      exact Nat.and_two_pow_sub_one_eq_mod _ _
    omega
  obtain ⟨o,run,fits,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX))
  obtain ⟨u,rfl,_⟩ := fits (by rw [U32.max_eq]; omega)
  exact step ⟨_,run⟩ fun _ again => by cases same (run.symm.trans again); exact ⟨_,rfl⟩

/-- What Bald knows of a field. -/
def Shape (r : core.result.Result (Std.U64 × Std.U64) anyhow.Error) : Prop :=
  ∀ w s, r = .Ok (w,s) → (w.val = 0 ∨ w.val = 1 ∨ w.val = 2 ∨ w.val = 4 ∨ w.val = 8) ∧ s.val ≤ 8

theorem field_known {m : Result (core.result.Result (Std.U64 × Std.U64) anyhow.Error)} {a b : Std.U64} (h : m = ok (.Ok (a,b)))
    (x : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 4 ∨ a.val = 8) (y : b.val ≤ 8) : Yields m Shape :=
  ⟨_,h,fun w s e => by cases e; exact ⟨x,y⟩⟩

theorem field_unknown {kind : Std.U32} (h : kind.val = 5 ∨ kind.val = 39 ∨ kind.val = 40 ∨ 51 < kind.val) : Yields (bald_reloc_wire.implicit.field 62#u16 kind) Shape := by
  have no (n : Std.U32) (small : n.val ≤ 51) (other : n.val ≠ 5 ∧ n.val ≠ 39 ∧ n.val ≠ 40) : kind ≠ n := fun e => by subst e; omega
  have a (l : 27#u32 ≤ kind) (r : kind ≤ 31#u32) : False := by change 27 ≤ kind.val at l; change kind.val ≤ 31 at r; omega
  have b (l : 19#u32 ≤ kind) (r : kind ≤ 23#u32) : False := by change 19 ≤ kind.val at l; change kind.val ≤ 23 at r; omega
  have c (l : 41#u32 ≤ kind) (r : kind ≤ 51#u32) : False := by change 41 ≤ kind.val at l; change kind.val ≤ 51 at r; omega
  unfold bald_reloc_wire.implicit.field
  split
  · exact (no _ (by decide) (by decide) rfl).elim
  split
  · split
    all_goals first
      | exact (no _ (by decide) (by decide) rfl).elim
      | (yields
         all_goals first
           | (intro w s e; cases e; done)
           | exact (a ‹_› ‹_›).elim
           | exact (b ‹_› ‹_›).elim
           | exact (c ‹_› ‹_›).elim)
  all_goals first | exact absurd ‹(62#u16 : Std.U16) = _› (by decide) | (rename_i a _ _ _ _ _ _; exact (a rfl).elim)

theorem field_yields {kind : Std.U32} : Yields (bald_reloc_wire.implicit.field 62#u16 kind) Shape := by
  by_cases odd : kind.val = 5 ∨ kind.val = 39 ∨ kind.val = 40 ∨ 51 < kind.val
  · exact field_unknown odd
  generalize at_ : kind.val = k at odd
  have low : k ≤ 51 := by omega
  have is : kind = ⟨BitVec.ofNat 32 k⟩ := UScalar.eq_of_val_eq (by rw [at_]; simp [UScalar.val]; omega)
  subst is
  clear at_
  interval_cases k
  all_goals first
    | exact (odd (by decide)).elim
    | exact field_known rfl (by simp) (by simp)

/-- Bald knows the width of each field that the reference knows. -/
theorem field_some {kind : Std.U32} {n} (ref : width kind.val = .ok n) : ∃ w s, bald_reloc_wire.implicit.field 62#u16 kind = ok (.Ok (w,s)) ∧ w.val = n ∧ s.val = 0 := by
  have low := width_low ref
  generalize at_ : kind.val = k at ref low
  have is : kind = ⟨BitVec.ofNat 32 k⟩ := UScalar.eq_of_val_eq (by rw [at_]; simp [UScalar.val]; omega)
  subst is
  clear at_
  interval_cases k <;> first | (cases ref; done) | (cases ref; exact ⟨_,_,rfl,rfl,rfl⟩)

theorem signed_returns {x : Std.U64} {b : Std.U32} (h : 0 < b.val ∧ b.val ≤ 64) : Returns (bald_reloc_wire.implicit.signed x b) := by
  unfold bald_reloc_wire.implicit.signed
  refine step (by first | exact ParseReturns.value | exact ParseReturns.minus (by show b.val ≤ 64; omega)) fun i less => ?_
  have by_ : i.val = 64 - b.val := bald_elf_crel.minus (a := 64#u32) (by show b.val ≤ 64; omega) (by first | exact .inl less | exact .inr less)
  refine step (by first | exact ParseReturns.value | exact bald_elf_crel.up_returns (by omega)) fun _ _ => step ParseReturns.value fun y _ => ?_
  first
    | exact step ParseReturns.value fun _ _ => ParseReturns.value
    | (change Returns (IScalar.shiftRight y i.val)
       unfold IScalar.shiftRight
       rw [ite_eq_left (by show i.val < 64; omega)]
       exact ParseReturns.value)

/-- Turning a slice in place returns. Only the addends of a big-endian file need it. -/
theorem turned (s : Slice Std.U8) (n : Std.Usize) (fits : n.val ≤ s.val.length) : Returns (core.slice.Slice.rotate_right s n) := by
  unfold core.slice.Slice.rotate_right
  rw [_root_.dite_eq_left fits]
  exact ParseReturns.value

theorem addend_returns {kind : Std.U32} {f : Slice Std.U8} {big} (size : f.val.length = 1 ∨ f.val.length = 2 ∨ f.val.length = 4 ∨ f.val.length = 8) :
    Returns (bald_reloc_wire.implicit.addend 62#u16 kind f big) := by
  have len : f.len.val = f.val.length := rfl
  unfold bald_reloc_wire.implicit.addend
  dsimp only
  refine step (m := core.array.Array.index_mut _ _ _) ?_ fun p open_ => ?_
  · simp only [core.array.Array.index_mut,core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
    refine step ?_ fun _ _ => ParseReturns.value
    refine ParseReturns.either (fun _ => ParseReturns.value) fun no => (no ?_).elim
    simp; omega
  obtain ⟨s,back⟩ := p
  dsimp only [Std.uncurry]
  have long : s.val.length = f.val.length := by
    simp only [core.array.Array.index_mut,core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at open_
    peel open_ with q cut
    obtain ⟨_,cut⟩ | ⟨_,cut⟩ := tested cut
    case inr => exact (failed cut).elim
    cases same cut
    cases same open_
    simp; omega
  refine step ?_ fun s1 _ => ?_
  · unfold core.slice.Slice.copy_from_slice
    refine ParseReturns.either (fun _ => ParseReturns.value) fun no => (no ?_).elim
    exact UScalar.eq_of_val_eq long
  simp only [show ¬(62#u16 : Std.U16) = 183#u16 by decide,show ¬(62#u16 : Std.U16) = 22#u16 by decide,ite_false]
  refine step ParseReturns.value fun q open2 => ?_
  cases same open2
  dsimp only [Std.uncurry]
  refine step ?_ fun raw _ => ?_
  · refine ParseReturns.either (fun _ => ?_) fun _ => ParseReturns.value
    refine step ParseReturns.value fun q open3 => ?_
    cases same open3
    dsimp only [Std.uncurry]
    refine step (by first | exact ParseReturns.value | exact ParseReturns.minus (by rw [len]; show f.val.length ≤ 8; omega)) fun n less => ?_
    have less : n.val = 8 - f.val.length := by
      obtain ⟨z,run,is⟩ := Straight.result (UScalar.sub_spec (x := 8#usize) (y := f.len) (by rw [len]; show f.val.length ≤ 8; omega))
      first
        | (cases same (run.symm.trans less); rw [is.1,len]; rfl)
        | (rw [← same less]
           show (UScalar.wrapping_sub _ _).val = _
           rw [UScalar.wrapping_sub_val_eq,UScalar.size_def,len]
           have a := (8#usize : Std.Usize).hBounds
           change 8 < _ at a
           show (8 + (2^UScalarTy.Usize.numBits - _)) % _ = _
           rw [show 8 + (2^UScalarTy.Usize.numBits - f.val.length) = 8 - f.val.length + 2^UScalarTy.Usize.numBits by omega,Nat.add_mod_right]
           exact Nat.mod_eq_of_lt (by omega))
    exact step (turned _ _ (by simp [Array.to_slice_mut,Array.to_slice]; omega)) fun _ _ => ParseReturns.value
  refine step ParseReturns.value fun i2 cast_ => ?_
  have wide : i2.val = f.val.length := by
    rw [← same cast_,UScalar.cast_val_eq,len]
    exact Nat.mod_eq_of_lt (by simp; omega)
  refine step (by first | exact ParseReturns.value | exact ParseReturns.times (by rw [wide]; scalar_tac)) fun i3 times_ => ?_
  have width_ : i3.val = 8*f.val.length := by
    have : i3.val = i2.val * 8 := by
      first
        | exact times times_
        | (rw [← same times_,Std.U32.wrapping_mul_val_eq]
           exact Nat.mod_eq_of_lt (by rw [wide]; simp [UScalar.size_def]; omega))
    omega
  exact step (signed_returns (by omega)) fun _ _ => ParseReturns.value

/-- A sum that fits, with or without overflow checks. -/
theorem checked_sum {a b : Std.Usize} (h : a.val + b.val ≤ Std.Usize.max) : Yields (a + b) fun c => c.val = a.val + b.val := by
  obtain ⟨c,run,sum⟩ := Straight.result (Std.Usize.add_spec h)
  exact ⟨c,run,sum⟩

theorem wrapping_sum {a b : Std.Usize} (h : a.val + b.val ≤ Std.Usize.max) :
    Yields (lift (Std.Usize.wrapping_add a b)) fun c => c.val = a.val + b.val :=
  ⟨_,rfl,wrapped rfl (m := .ofNatCore Std.Usize.max (by scalar_tac)) (by simpa using h)⟩

macro "sums " h:term : tactic => `(tactic| first | exact checked_sum $h | exact wrapping_sum $h)

/-- No value is an error. -/
theorem no_value {T E F : Type} {inst : core.ops.function.FnOnce F Unit E} {f} (h : Returns (inst.call_once f ())) :
    Yields (core.option.Option.ok_or_else inst (none : Option T) f) fun r => ∃ e, r = .Err e := by
  obtain ⟨e,run⟩ := h
  exact ⟨.Err e,by simp [core.option.Option.ok_or_else,run],e,rfl⟩

/-- The addend of a relocation may change, but not its place, symbol or type. -/
def Moved (x y : Rela) : Prop := y.r_offset = x.r_offset ∧ y.r_info = x.r_info

/-- The highest symbol of the first `k` rows, if it is not zero. -/
def Top (l : List Rela) (k : Nat) (m : Std.U32) : Prop :=
  (∀ j < k, ∀ x, l[j]? = some x → x.r_info.val / 2^32 ≤ m.val) ∧ (m.val = 0 ∨ ∃ j < k, ∃ x, l[j]? = some x ∧ x.r_info.val / 2^32 = m.val)

/-- The reference does not find the field of this row in so many bytes. -/
def Outside (size : Nat) (x : Rela) : Prop := ∀ n, width (x.r_info.val % 2^32) = .ok n → ¬x.r_offset.val + n ≤ size

/-- Reading the addend of one row returns. -/
theorem word_yields {d : Slice Std.U8} {contents : Option (Slice Std.U8)} {size : Std.U64} {target : Shdr} {l : List Rela}
    {it : core.slice.iter.IterMut Rela} {back k top} (whole : ∀ c, contents = some c → c.val.length = size.val)
    (at_ : it.i = k) (cur : it.slice.val = l) (seen : Turns Moved l k back) (high : Top l k top) :
    Yields (bald_input_relocation_rows.read_addends_loop.body (σ := σ) d contents size target 62#u16 it back top) fun y => match y with
      | .cont (it',back',top') => it'.i = k+1 ∧ k < l.length ∧ it'.slice.val = l ∧ Turns Moved l (k+1) back' ∧ Top l (k+1) top'
      | .done (r,im) => match r with
        | .Ok m => List.Forall₂ Moved l im.slice.val ∧ Top l l.length m
        | .Err _ => ∃ x ∈ l, Outside size.val x ∨ contents = none ∧ target.sh_type.val ≠ 8 := by
  obtain ⟨sl,i⟩ := it
  dsimp only at at_ cur
  subst at_ cur
  unfold bald_input_relocation_rows.read_addends_loop.body core.slice.iter.IteratorIterMut.next
  by_cases lt : i < sl.val.length
  case neg =>
    simp only [show ¬i < sl.len.val from lt,_root_.dite_false]
    known
    obtain ⟨size,rest⟩ := seen ⟨sl,i⟩ rfl
    refine Yields.value ⟨?_,?_⟩
    · rw [List.forall₂_iff_get]
      exact ⟨size.symm,fun j a b => (rest j).1 (by omega) _ _ (List.getElem?_eq_getElem a) (List.getElem?_eq_getElem b)⟩
    · refine ⟨fun j _ x here => high.1 j (by have := (List.getElem?_eq_some_iff.mp here).1; omega) x here,high.2.imp id fun ⟨j,_,x,here,is⟩ => ⟨j,(List.getElem?_eq_some_iff.mp here).1,x,here,is⟩⟩
  have here : sl.val[i]? = some sl[i] := List.getElem?_eq_getElem lt
  simp only [show i < sl.len.val from lt,_root_.dite_true]
  generalize sl[i] = x at here
  have mem : x ∈ sl.val := List.mem_of_getElem? here
  known
  refine Yields.next sym_yields fun sym _ sym_ => ?_
  refine Yields.step ParseReturns.value fun top' top_ => ?_
  have top_ : Top sl.val (i+1) top' := by
    have most : top'.val = max top.val sym.val := by
      rw [← same top_]
      simp only [core.cmp.impls.OrdU32.max]
      split <;> scalar_tac
    refine ⟨fun j lt' y here' => ?_,?_⟩
    · by_cases eq : j = i
      · rw [eq,here] at here'; cases here'; omega
      · have := high.1 j (by omega) y here'; omega
    · by_cases more : top.val < sym.val
      · exact .inr ⟨i,by omega,x,here,by omega⟩
      · exact high.2.imp (by omega) fun ⟨j,lt',y,here',is⟩ => ⟨j,by omega,y,here',by omega⟩
  refine Yields.step rtype_returns fun code coded => ?_
  have code_ := rtype_ok coded
  refine Yields.next field_yields fun r fielded shape => ?_
  have finish {y' : Rela} (is : Moved x y') : Turns Moved sl.val (i+1) fun im => back { im with slice := im.slice.setAtNat i y' } := seen.next here is
  cases r with
  | Err e =>
    known; refused
    refine Yields.value ⟨x,mem,.inl fun n ref => ?_⟩
    rw [← code_] at ref
    obtain ⟨_,_,run,_⟩ := field_some ref
    cases same (run.symm.trans fielded)
  | Ok p =>
  obtain ⟨w,skip_⟩ := p
  obtain ⟨size_,skipped⟩ := shape w skip_ rfl
  known
  have known_ {n} (ref : width (x.r_info.val % 2^32) = .ok n) : w.val = n ∧ skip_.val = 0 := by
    rw [← code_] at ref
    obtain ⟨_,_,run,is⟩ := field_some ref
    cases same (run.symm.trans fielded)
    exact is
  have off_ : x.r_offset.val < 2^64 := x.r_offset.hBounds
  have all_ : size.val < 2^64 := size.hBounds
  refine Yields.next (Q := fun p => p.2 = (fun r1 im => { im with slice := im.slice.setAtNat i r1 }) ∧ (p.1 = true ↔ x.r_offset.val + (w.val + skip_.val) ≤ size.val)) ?_ fun p _ is => ?_
  · refine Yields.either (fun le => ?_) fun no => Yields.value ⟨rfl,by
      have no : ¬x.r_offset.val ≤ size.val := no
      simp; omega⟩
    have le : x.r_offset.val ≤ size.val := le
    refine Yields.next (Q := fun i2 => i2.val = w.val + skip_.val) ?_ fun i2 _ sum => ?_
    · obtain ⟨z,run,is⟩ := Straight.result (UScalar.add_spec (x := w) (y := skip_) (by scalar_tac))
      first
        | exact ⟨z,run,is⟩
        | exact ⟨_,rfl,by
            show (UScalar.wrapping_add _ _).val = _
            rw [UScalar.wrapping_add_val_eq,UScalar.size_def]
            exact Nat.mod_eq_of_lt (by simp; omega)⟩
    refine Yields.next (Q := fun i3 => i3.val = size.val - x.r_offset.val) ?_ fun i3 _ rest => Yields.value ⟨rfl,?_⟩
    · obtain ⟨z,run,is⟩ := Straight.result (UScalar.sub_spec (x := size) (y := x.r_offset) le)
      first
        | exact ⟨z,run,is.1⟩
        | exact ⟨_,rfl,by
            show (UScalar.wrapping_sub _ _).val = _
            rw [UScalar.wrapping_sub_val_eq,UScalar.size_def]
            simp only [UScalarTy.numBits]
            omega⟩
    · rw [decide_eq_true_eq]
      show i2.val ≤ i3.val ↔ _
      omega
  obtain ⟨b,back1⟩ := p
  obtain ⟨rfl,room⟩ := is
  dsimp only [Std.uncurry]
  refine Yields.next (Q := fun c => c = !b) ⟨_,rfl,rfl⟩ fun b1 _ neg => ?_
  refine Yields.either (fun yes => ?_) fun in_ => ?_
  · refine Yields.step ⟨_,rfl⟩ fun _ _ => Yields.step ⟨_,rfl⟩ fun _ _ => Yields.value ⟨x,mem,.inl fun n ref fits => ?_⟩
    obtain ⟨a,b_⟩ := known_ ref
    rw [neg] at yes
    have : b = true := room.mpr (by omega)
    rw [this] at yes
    cases yes
  have room := room.mp (by rw [neg] at in_; simpa using in_)
  refine Yields.either (fun some_ => ?_) fun _ => Yields.value ⟨rfl,lt,rfl,finish ⟨rfl,rfl⟩,top_⟩
  have some_ : w.val ≠ 0 := by simpa [UScalar.eq_equiv] using some_
  refine Yields.either (fun held => ?_) fun _ => Yields.value ⟨rfl,lt,rfl,finish ⟨rfl,rfl⟩,top_⟩
  have held : target.sh_type.val ≠ 8 := by simpa [UScalar.eq_equiv,bald_elf_types.SHT_NOBITS] using held
  refine Yields.next (Q := fun a => a.val = x.r_offset.val + skip_.val) ?_ fun a _ start => ?_
  · obtain ⟨z,run,is⟩ := Straight.result (UScalar.add_spec (x := x.r_offset) (y := skip_) (by scalar_tac))
    first
      | exact ⟨z,run,is⟩
      | exact ⟨_,rfl,by
          show (UScalar.wrapping_add _ _).val = _
          rw [UScalar.wrapping_add_val_eq,UScalar.size_def]
          exact Nat.mod_eq_of_lt (by simp; omega)⟩
  refine Yields.step to_usize fun r narrow => ?_
  cases contents with
  | none =>
    cases r with
    | Err e => known; reported; exact Yields.value ⟨x,mem,.inr ⟨rfl,held⟩⟩
    | Ok p =>
      known
      refine Yields.next (no_value ?_) fun r _ is => ?_
      · show Returns (bald_input_relocation_rows.read_addends.closure.Insts.CoreOpsFunctionFnOnceTupleError.call_once () ())
        unfold bald_input_relocation_rows.read_addends.closure.Insts.CoreOpsFunctionFnOnceTupleError.call_once
        through
      obtain ⟨e,rfl⟩ := is
      known; refused
      exact Yields.value ⟨x,mem,.inr ⟨rfl,held⟩⟩
  | some c =>
  have long := whole c rfl
  have := c.property
  cases r with
  | Err e =>
    exfalso
    obtain ⟨r,run,fine,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec a)
    obtain ⟨y,rfl,_⟩ := fine (by omega)
    cases same (run.symm.trans narrow)
  | Ok p =>
  have p_ := usize_ok narrow
  known
  known
  known
  refine Yields.step ParseReturns.value fun n cast_ => ?_
  have n_ : n.val = w.val := by
    rw [← same cast_,UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega : w.val ≤ 8) (by simp; scalar_tac))
  refine Yields.next (Q := fun q => q.val = p.val + n.val) (by sums (show p.val + n.val ≤ Std.Usize.max by omega)) fun q _ stop => ?_
  refine Yields.next (Q := fun o => ∃ f, o = some f ∧ f.val.length = w.val) ?_ fun o _ found => ?_
  · simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
    refine Yields.either (fun _ => Yields.value ⟨_,rfl,?_⟩) fun no => (no ⟨?_,?_⟩).elim
    · simp [List.slice]; omega
    · show p.val ≤ q.val; omega
    · show q.val ≤ c.val.length; omega
  obtain ⟨f,rfl,wide⟩ := found
  known; known
  have equal (o : Option Std.U8) : Returns (core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) o (some 2#u8)) := by
    cases o <;> exact ⟨_,rfl⟩
  refine Yields.step ⟨_,rfl⟩ fun _ _ => Yields.step (equal _) fun _ _ => ?_
  refine Yields.step (ParseReturns.either (fun _ => ParseReturns.value) fun _ => step ⟨_,rfl⟩ fun _ _ => equal _) fun big _ => ?_
  refine Yields.step rtype_returns fun _ _ => ?_
  refine Yields.step (addend_returns (by omega)) fun _ _ => ?_
  exact Yields.value ⟨rfl,lt,rfl,finish ⟨rfl,rfl⟩,top_⟩

/-- The addends of all rows, read from contents of the given size. -/
theorem words_yields {xs : Slice Rela} {d : Slice Std.U8} {contents : Option (Slice Std.U8)} {size : Std.U64} {target : Shdr}
    (whole : ∀ c, contents = some c → c.val.length = size.val) :
    Yields (bald_input_relocation_rows.read_addends (σ := σ) xs d contents size target 62#u16) fun p => match p.1 with
      | .Ok m => List.Forall₂ Moved xs.val p.2.val ∧ Top xs.val xs.val.length m
      | .Err _ => ∃ x ∈ xs.val, Outside size.val x ∨ contents = none ∧ target.sh_type.val ≠ 8 := by
  unfold bald_input_relocation_rows.read_addends
  known
  dsimp only [Std.uncurry]
  unfold bald_input_relocation_rows.read_addends_loop
  refine Yields.next (Yields.loops (P := fun q => match q.1 with
      | .Ok m => List.Forall₂ Moved xs.val q.2.slice.val ∧ Top xs.val xs.val.length m
      | .Err _ => ∃ x ∈ xs.val, Outside size.val x ∨ contents = none ∧ target.sh_type.val ≠ 8) (fun p => p.1.slice.val = xs.val ∧ Turns Moved xs.val p.1.i p.2.1 ∧ Top xs.val p.1.i p.2.2) (fun p => xs.val.length - p.1.i) ?_ _
    ⟨rfl,fun im len => ⟨len,fun j => ⟨fun no => absurd no (Nat.not_lt_zero _),fun _ => rfl⟩⟩,⟨fun j no => absurd no (Nat.not_lt_zero _),.inl rfl⟩⟩) fun q _ is => ?_
  · rintro ⟨it,back,top⟩ ⟨cur,seen,high⟩
    obtain ⟨y,run,is⟩ := word_yields (d := d) (target := target) whole rfl cur seen high
    refine ⟨y,run,?_⟩
    rcases y with ⟨it',back',top'⟩ | ⟨r,im⟩
    · obtain ⟨at_,lt,cur',seen',high'⟩ := is
      dsimp only at *
      exact ⟨⟨cur',by rw [at_]; exact seen',by rw [at_]; exact high'⟩,by omega⟩
    · exact is
  · obtain ⟨r,im⟩ := q
    exact Yields.value is

/-- Why the addends of a table cannot be read. -/
inductive Unread (d : Slice Std.U8) (target : Shdr) (st : bald_input_storage.LinkStorage (σ := σ)) (xs : List Rela) : Prop
  | absent : bald_binary_read.slice_u64 d target.sh_offset target.sh_size = ok none → target.sh_type.val ≠ 8 ∨ target.sh_flags.val &&& 0x800 ≠ 0 → xs ≠ [] → Unread d target st xs
  | place {x} : target.sh_flags.val &&& 0x800 = 0 → x ∈ xs → Outside target.sh_size.val x → Unread d target st xs
  | packed {lld raw e} : target.sh_flags.val &&& 0x800 ≠ 0 → bald_binary_read.slice_u64 d target.sh_offset target.sh_size = ok (some raw) →
      bald_input_decompress.decompress_section (σ := σ) st raw target false false lld = ok (.Err e) → Unread d target st xs
  | within {lld raw v a x} : target.sh_flags.val &&& 0x800 ≠ 0 → bald_binary_read.slice_u64 d target.sh_offset target.sh_size = ok (some raw) →
      bald_input_decompress.decompress_section (σ := σ) st raw target false false lld = ok (.Ok (v,a)) → x ∈ xs → Outside v.val.length x → Unread d target st xs

/-- Expanding a section returns, if the decoder does. -/
theorem expand_returns (owner : ∀ s, Returns (bald_input_storage.LinkStorage.Insts.CoreOpsDerefDerefStorageOwner.deref (σ := σ) s))
    (stream : ∀ s, Returns (bald_input_decompress.Stream.decode (σ := σ) s)) {st raw} {x : Shdr} {lld} (flag : (x.sh_flags &&& 0x800#u64 != 0#u64) = true) :
    Returns (bald_input_decompress.decompress_section (σ := σ) st raw x false false lld) := by
  unfold bald_input_decompress.decompress_section
  refine step (stream_returns (.inl flag)) fun r _ => ?_
  refine step ParseReturns.branch fun cf _ => ?_
  rcases cf with p | e
  · obtain ⟨s,a⟩ := p
    refine step (owner _) fun _ _ => step (stream _) fun r _ => step ParseReturns.branch fun cf _ => ?_
    rcases cf with p | e
    · exact step ⟨_,rfl⟩ fun _ _ => ⟨_,rfl⟩
    · exact ParseReturns.residual
  · exact ParseReturns.residual

/-- What follows after the addends were read. -/
macro "stored " owner:ident : tactic => `(tactic| (
  known
  refine Yields.step ($owner _) fun _ _ => ?_
  known; known))

/-- The parser reads the addends of a table without them, or says why it cannot. -/
theorem addends_yields (owner : ∀ s, Returns (bald_input_storage.LinkStorage.Insts.CoreOpsDerefDerefStorageOwner.deref (σ := σ) s))
    (stream : ∀ s, Returns (bald_input_decompress.Stream.decode (σ := σ) s)) {st d} {target : Shdr} {xs : alloc.vec.Vec Rela} :
    Yields (bald_input_relocation_rows.addends (σ := σ) st d target 62#u16 lld xs) fun r => match r with
      | .Ok (rows,m) => ∃ l, rows = .Full l ∧ List.Forall₂ Moved xs.val l.val ∧ Top xs.val xs.val.length m
      | .Err _ => Unread d target st xs.val := by
  unfold bald_input_relocation_rows.addends
  obtain ⟨contents,cut⟩ := slice64_returns (d := d) (a := target.sh_offset) (b := target.sh_size)
  refine Yields.step ⟨_,cut⟩ fun contents' again => ?_
  cases same (cut.symm.trans again)
  refine Yields.step ⟨_,compressed_flag⟩ fun i mask => ?_
  cases same (compressed_flag.symm.trans mask)
  known
  have whole : ∀ c, contents = some c → c.val.length = target.sh_size.val := by
    intro c is
    subst is
    obtain ⟨fits,eq⟩ := slice64_ok cut
    rw [eq]; simp [Stub.field]; omega
  have flag_ : (target.sh_flags &&& 0x800#u64 != 0#u64) = true ↔ target.sh_flags.val &&& 0x800 ≠ 0 := by
    simp only [bne_iff_ne,ne_eq,UScalar.eq_equiv,UScalar.val_and]; rfl
  refine Yields.either (fun yes => ?_) fun no => ?_
  · have flag := flag_.mp yes
    refine Yields.next (Q := fun b => b = xs.val.isEmpty) ⟨_,rfl,by cases h : xs.val <;> simp [alloc.vec.Vec.length,h]⟩ fun b _ empty => ?_
    refine Yields.either (fun yes_ => ?_) fun some_ => ?_
    · have none_ : xs.val = [] := by rw [yes_] at empty; simpa using empty.symm
      known
      dsimp only [Std.uncurry]
      refine Yields.next (words_yields whole) fun p _ is => ?_
      obtain ⟨r,out⟩ := p
      cases r with
      | Err e => obtain ⟨x,mem,_⟩ := is; have mem : x ∈ xs.val := mem; rw [none_] at mem; cases mem
      | Ok m => stored owner; exact Yields.value ⟨_,rfl,by simpa [alloc.vec.Vec.deref,alloc.vec.Vec.val,alloc.vec.Vec.deref_mut] using is.1,is.2⟩
    · have some_ : xs.val ≠ [] := by intro e; rw [e] at empty; exact some_ empty
      cases contents with
      | none =>
        refine Yields.next (no_value ?_) fun r _ is => ?_
        · show Returns (bald_input_relocation_rows.addends.closure.Insts.CoreOpsFunctionFnOnceTupleError.call_once () ())
          unfold bald_input_relocation_rows.addends.closure.Insts.CoreOpsFunctionFnOnceTupleError.call_once
          through
        obtain ⟨e,rfl⟩ := is
        known
        exact ⟨_,bald_elf_crel.passed_on,.absent cut (.inr flag) some_⟩
      | some raw =>
      known; known
      refine Yields.step (expand_returns owner stream yes) fun r opened => ?_
      cases r with
      | Err e => known; exact ⟨_,bald_elf_crel.passed_on,.packed flag cut opened⟩
      | Ok p =>
      obtain ⟨v,a⟩ := p
      known; known; known
      dsimp only [Std.uncurry]
      have long : (UScalar.cast UScalarTy.U64 v.len).val = v.val.length := by
        rw [widened64]; rfl
      refine Yields.next (words_yields (contents := some v) (size := UScalar.cast UScalarTy.U64 v.len) fun c is => by cases is; exact long.symm) fun p _ is => ?_
      obtain ⟨r,out⟩ := p
      cases r with
      | Err e =>
        obtain ⟨x,mem,out | ⟨no,_⟩⟩ := is
        · known; exact ⟨_,bald_elf_crel.passed_on,.within flag cut opened mem (by rw [← long]; exact out)⟩
        · cases no
      | Ok m => stored owner; exact Yields.value ⟨_,rfl,by simpa [alloc.vec.Vec.deref,alloc.vec.Vec.val,alloc.vec.Vec.deref_mut] using is.1,is.2⟩
  · have flag : target.sh_flags.val &&& 0x800 = 0 := by by_contra e; exact no (flag_.mpr e)
    known
    dsimp only [Std.uncurry]
    refine Yields.next (words_yields whole) fun p _ is => ?_
    obtain ⟨r,out⟩ := p
    cases r with
    | Err e =>
      known
      refine ⟨_,bald_elf_crel.passed_on,?_⟩
      obtain ⟨x,mem,out | ⟨no,held⟩⟩ := is
      · exact .place flag mem out
      · subst no; exact .absent cut (.inl held) (List.ne_nil_of_mem mem)
    | Ok m => stored owner; exact Yields.value ⟨_,rfl,by simpa [alloc.vec.Vec.deref,alloc.vec.Vec.val,alloc.vec.Vec.deref_mut] using is.1,is.2⟩

#print axioms addends_yields

end bald_input_parse
