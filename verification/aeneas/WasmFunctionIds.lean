import WasmMemoryTypes
import WasmFunctionSpace
import KeyedSort
import WasmCut
import OverflowMode

/-! `FinalFunctions::number` gives each function the number of its place in one list, `WasmFunctionSpace.space`. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_types PartialLoop
namespace WasmFunctionIds
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open KeyedSort (ok_inj)

abbrev Key := Std.Usize × Std.Usize
abbrev Table := List (List (Option Std.U32))
def look (t : Table) (k : Key) : Option (Option Std.U32) := (t[k.1.val]?).bind (·[k.2.val]?)

/-- Two borrows, of a row and of its entry, end with the entry replaced. -/
theorem put_ok {t : Table} {k : Key} {a : Std.U32} {s s1 : Slice (Option Std.U32)} {back}
    (one : bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut t k.1 = ok (s, back))
    (two : Slice.update s k.2 (some a) = ok s1) :
    look (back s1) k = some (some a) ∧ ∀ k', k' ≠ k → look (back s1) k' = look t k' := by
  unfold bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut at one
  split at one
  next row h =>
    split at one
    next small =>
      have := (by simpa using one : (Slice.from row small, _) = (s, back))
      cases this
      unfold Slice.update at two
      split at two
      · simp at two
      next old here =>
        have room : k.2.val < row.length := by
          have := (List.getElem?_eq_some_iff.mp here).1
          simpa using this
        have := (by simpa using two : _ = s1)
        subst this
        obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
        refine ⟨by simp [look, List.getElem?_set, lt, room], fun k' ne => ?_⟩
        unfold look
        simp only [Slice.from_val]
        rw [List.getElem?_set]
        by_cases same : k.1.val = k'.1.val
        · have other : k.2.val ≠ k'.2.val := fun e => ne (Prod.ext (UScalar.eq_of_val_eq same.symm) (UScalar.eq_of_val_eq e.symm))
          rw [← same, ite_eq_left rfl, ite_eq_left lt, h, Option.bind_some, Option.bind_some, List.getElem?_set, ite_eq_right other]
        · rw [ite_eq_right same]
    · simp at one
  · simp at one

/-- Each function has the number that `f` gives its place, and the table has no other numbers than `old`. -/
structure Numbered (fs : List Key) (old t : Table) (f : Nat → Nat) : Prop where
  here : ∀ (i : Nat) k, fs[i]? = some k → ∃ x : Std.U32, look t k = some (some x) ∧ x.val = f i
  rest : ∀ k, k ∉ fs → look t k = look old k

theorem renumber_ok {T : Type} (inst : core.ops.function.Fn T Std.Usize Std.U32) (self : NativeFunctions) (once : self.chunks.val.Nodup)
    (index_of : T) (f : Nat → Nat) (calls : ∀ (i : Std.Usize) x, i.val < self.chunks.val.length → inst.call index_of i = ok x → x.val = f i.val) :
    Gives (NativeFunctions.renumber inst self index_of) fun r => r.chunks = self.chunks ∧ Numbered self.chunks.val self.ids r.ids f := by
  unfold NativeFunctions.renumber
  refine Gives.step fun it iter => Gives.step fun e enum => Gives.step fun t walked => Gives.ret ⟨rfl, ?_⟩
  have iter := ok_inj iter
  subst iter
  have enum := ok_inj enum
  subst enum
  have deref : (self.chunks.deref : Slice Key).val = self.chunks.val := by simp [alloc.vec.Vec.deref]
  unfold NativeFunctions.renumber_loop at walked
  refine Gives.loops (inv := fun x => x.1.iter.slice = self.chunks.deref ∧ x.1.count.val = x.1.iter.i ∧ x.1.iter.i ≤ self.chunks.val.length ∧
    (∀ (i : Nat) k, i < x.1.iter.i → self.chunks.val[i]? = some k → ∃ y : Std.U32, look x.2 k = some (some y) ∧ y.val = f i) ∧
    ∀ k, k ∉ self.chunks.val → look x.2 k = look self.ids k) (post := fun t => Numbered self.chunks.val self.ids t f) ?_
    ⟨rfl, rfl, Nat.zero_le _, by simp, fun _ _ => rfl⟩ _ walked
  rintro ⟨⟨it, count⟩, t1⟩ ⟨slice, counted, le, done, rest⟩
  simp only at slice counted le done rest
  unfold NativeFunctions.renumber_loop.body
  refine Gives.step fun ⟨a, e'⟩ took => ?_
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at took
  obtain ⟨⟨a', it'⟩, one, took⟩ := PartialLoop.bound took
  obtain ⟨slice', ends, more⟩ := next_element _ one
  cases a' with
  | none =>
    have took := (by simpa using took : none = a ∧ _)
    obtain ⟨rfl, _⟩ := took
    have := (ends rfl).1
    rw [slice, deref] at this
    change _ ≤ it.i at this
    refine Gives.ret ⟨fun i k at_ => done i k ?_ at_, rest⟩
    have := (List.getElem?_eq_some_iff.mp at_).1
    show i < it.i
    omega
  | some k =>
    obtain ⟨here, moved⟩ := more _ rfl
    rw [slice, deref] at here
    simp only at slice' moved took
    obtain ⟨count', plus, took⟩ := PartialLoop.bound took
    have took := (by simpa using took : some (count, k) = a ∧ _)
    obtain ⟨rfl, rfl⟩ := took
    have lt := (List.getElem?_eq_some_iff.mp here).1
    refine Gives.step fun x called => Gives.step fun ⟨s, back⟩ lent => Gives.step fun s1 set => Gives.ret ?_
    obtain ⟨new, others⟩ := put_ok lent set
    have x_is := calls count x (by rw [counted]; exact lt) called
    have fits := self.chunks.property
    have near : count.val < Std.Usize.max := by rw [counted]; exact Nat.lt_of_lt_of_le lt fits
    refine ⟨slice'.trans slice, ?_, by rw [moved]; exact lt, ?_, ?_⟩
    · obtain ⟨v, add, eq⟩ := Wasm.Cut.returned (Std.Usize.add_spec (x := count) (y := 1#usize) (by simp; omega))
      have := ok_inj (add.symm.trans plus)
      subst this
      rw [eq, moved, counted]; rfl
    · intro i k' small at_
      rw [moved] at small
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with l | l
      · have ne : k' ≠ k := by
          intro e
          subst e
          obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp at_
          obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp here
          exact absurd ((once.getElem_inj_iff).mp (ei.trans ej.symm)) (Nat.ne_of_lt l)
        obtain ⟨y, a, b⟩ := done i k' l at_
        exact ⟨y, by rw [others k' ne]; exact a, b⟩
      · subst l
        have : k' = k := Option.some.inj (at_.symm.trans here)
        subst this
        exact ⟨x, new, by rw [x_is, counted]⟩
    · intro k' out
      rw [others k' fun e => out (e ▸ List.mem_of_getElem? here)]
      exact rest k' out

/-- The functions that are `first` go to the front, and the result is their count. Nothing else changes. -/
theorem prioritize_ok {T : Type} (inst : core.ops.function.Fn T Key Bool) (self : NativeFunctions) (first : T) (p : Key → Bool)
    (pure_ : ∀ k, inst.call first k = ok (p k)) (again : ∀ k, inst.FnMutInst.call_mut first k = ok (p k, first)) :
    Gives (NativeFunctions.prioritize inst self first) fun r => r.2.chunks.val.Perm self.chunks.val ∧ r.2.ids = self.ids ∧
      r.1.val ≤ r.2.chunks.val.length ∧ (∀ k ∈ r.2.chunks.val.take r.1.val, p k = true) ∧
      (∀ k ∈ r.2.chunks.val.drop r.1.val, p k = false) ∧ (r.1.val = 0 → r.2.chunks.val = self.chunks.val) := by
  unfold NativeFunctions.prioritize
  refine Gives.step fun ⟨s, back⟩ split_ => Gives.step fun s1 sorted => ?_
  have split_ := (by simpa [lift, alloc.vec.Vec.deref_mut] using split_ : _ = s ∧ _ = back)
  obtain ⟨rfl, rfl⟩ := split_
  obtain ⟨perm, order⟩ := KeyedSort.sorted (rank := Bool.toNat) (ord := Bool.Insts.CoreCmpOrd) (by intro a b; cases a <;> cases b <;> rfl) s1 sorted
  refine Gives.step fun n cut => Gives.ret ?_
  have mono : Wasm.Cut.monotone p s1.val := by
    refine order.imp fun {a b} h pb => ?_
    have := h (!p a) (!p b) first first (by simp [NativeFunctions.prioritize.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeUsizeBool.call_mut, pure_])
      (by simp [NativeFunctions.prioritize.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeUsizeBool.call_mut, pure_])
    cases e : p a with
    | true => rfl
    | false => rw [e, pb] at this; exact absurd this (by decide)
  obtain ⟨m, run, count⟩ := Wasm.Cut.partition inst.FnMutInst first p s1 mono again
  obtain ⟨l, r, whole, taken, yes, no⟩ := Wasm.Cut.halves mono
  have view : (alloc.vec.Vec.deref ⟨s1⟩ : Slice Key) = s1 := Slice.ext _ _ (by simp [alloc.vec.Vec.deref]; rfl)
  rw [view] at cut
  have same : m = n := ok_inj (run.symm.trans cut)
  subst same
  have size : m.val = l.length := by rw [count, taken]
  have chunks : (⟨s1⟩ : alloc.vec.Vec Key).val = s1.val := rfl
  refine ⟨perm, rfl, ?_, ?_, ?_, fun zero => ?_⟩
  · simp only [chunks, whole, size, List.length_append]; omega
  · simp only [chunks, whole, size, List.take_left']; exact yes
  · simp only [chunks, whole, size, List.drop_left']; exact no
  · have none_ : ∀ k ∈ self.chunks.val, p k = false := by
      intro k hk
      have hk : k ∈ s1.val := perm.mem_iff.mpr hk
      have nil : l = [] := List.eq_nil_of_length_eq_zero (by rw [← size]; exact zero)
      rw [whole, nil] at hk
      exact no k (by simpa using hk)
    have := KeyedSort.unmoved (rank := Bool.toNat) (n := 1) (ord := Bool.Insts.CoreCmpOrd) (by intro a b; cases a <;> cases b <;> rfl) (by
      intro k hk b g called
      have called : (do let b ← inst.call first k; ok (¬ b, first) : Result (Bool × T)) = ok (b, g) := called
      rw [pure_, none_ k hk] at called
      have called := (by simpa using called : _ ∧ _)
      rw [called.1]; rfl) s1 sorted
    rw [chunks, this]; rfl

/-- What the Rust knows of the functions before those of the input. -/
def before (p : FunctionPrefix) : WasmFunctionSpace.Before where
  imported := p.imported.val
  constructors := p.ctors
  thread := p.tls
  stubs := p.signature_stubs.val
  missing := p.weak_stubs.val
  data := p.data_relocs
  memory := p.action.isSome
  globals := p.global_relocs

def places (fs : List Key) : List (Nat × Nat) := fs.map fun k => (k.1.val, k.2.val)

/-- An optional function's number. -/
def Has (id : Option Std.U32) (space : List WasmFunctionSpace.Fun) (is : Bool) (f : WasmFunctionSpace.Own) : Prop :=
  if is then ∃ x, id = some x ∧ space[x.val]? = some (.own f) else id = none

/-- **The functions and their numbers.** `space` has all functions in order. -/
structure All (p : WasmFunctionSpace.Before) (fs : List Key) (r : FinalFunctions) (ids : Table) : Prop where
  input : ∀ (i : Nat) k, fs[i]? = some k → ∃ x : Std.U32, look ids k = some (some x) ∧ x.val = p.number i ∧
    (WasmFunctionSpace.space p (places fs))[x.val]? = some (.input k.1.val k.2.val)
  constructors : Has r.ctors_id (WasmFunctionSpace.space p (places fs)) p.constructors .constructors
  thread : Has r.tls_id (WasmFunctionSpace.space p (places fs)) p.thread .thread
  data : Has r.data_relocs_id (WasmFunctionSpace.space p (places fs)) p.data .data
  memory : Has (r.initializer.map (·.id)) (WasmFunctionSpace.space p (places fs)) p.memory .memory
  globals : Has r.global_relocs_id (WasmFunctionSpace.space p (places fs)) p.globals .globals
  start : Has r.start_id (WasmFunctionSpace.space p (places fs)) p.start .start
  missing : ∀ i < p.missing, (WasmFunctionSpace.space p (places fs))[r.weak_start.val+i]? = some (.missing i)
  count : p.imported+r.function_count.val = (WasmFunctionSpace.space p (places fs)).length
  stubs : r.signature_prefix.val = p.stubs

/-- A sum of 32-bit numbers, whether or not the build checks for overflow. -/
theorem plus32 {x y z : Std.U32} (h : x + y = ok z ∨ lift (Std.U32.wrapping_add x y) = ok z) (room : x.val+y.val < 2^32) : z.val = x.val+y.val := by
  obtain ⟨v, add, eq⟩ := Wasm.Cut.returned (Std.U32.add_spec (x := x) (y := y) (by scalar_tac))
  rcases h with h | h
  · rw [← ok_inj (add.symm.trans h)]; exact eq
  · rw [← ok_inj h, ← eq]
    have spec := UScalar.add_equiv x y
    rw [add] at spec
    exact congrArg UScalar.val ((UScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm)

theorem bool32 (b : Bool) : (core.convert.num.FromU32Bool.from b).val = b.toNat := by cases b <;> rfl

theorem cast32 {n : Std.Usize} (h : n.val < 2^32) : (UScalar.cast .U32 n).val = n.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt h

theorem minus32 {x y z : Std.U32} (h : x - y = ok z ∨ lift (Std.U32.wrapping_sub x y) = ok z) (room : y.val ≤ x.val) : z.val = x.val-y.val := by
  obtain ⟨v, sub, eq⟩ := Wasm.Cut.returned (Std.U32.sub_spec (x := x) (y := y) room)
  have eq : v.val = x.val-y.val := by scalar_tac
  rcases h with h | h
  · rw [← ok_inj (sub.symm.trans h)]; exact eq
  · rw [← ok_inj h, ← eq]
    have spec := UScalar.sub_equiv x y
    rw [sub] at spec
    exact congrArg UScalar.val ((UScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm)

theorem minusSize {x y z : Std.Usize} (h : x - y = ok z ∨ lift (Std.Usize.wrapping_sub x y) = ok z) (room : y.val ≤ x.val) : z.val = x.val-y.val := by
  obtain ⟨v, sub, eq⟩ := Wasm.Cut.returned (Std.Usize.sub_spec (x := x) (y := y) room)
  have eq : v.val = x.val-y.val := by scalar_tac
  rcases h with h | h
  · rw [← ok_inj (sub.symm.trans h)]; exact eq
  · rw [← ok_inj h, ← eq]
    exact congrArg UScalar.val (OverflowMode.subSize sub).2

/-- What a step computes, in either kind of build. -/
macro "sum" h:ident : tactic => `(tactic| first
  | replace $h := plus32 (Or.inl $h) (by omega) | replace $h := plus32 (Or.inr $h) (by omega)
  | replace $h := minus32 (Or.inl $h) (by omega) | replace $h := minus32 (Or.inr $h) (by omega)
  | replace $h := minusSize (Or.inl $h) (by omega) | replace $h := minusSize (Or.inr $h) (by omega))

theorem flag {b : Bool} {x : Std.U32} (h : lift (core.convert.num.FromU32Bool.from b) = ok x) : x.val = b.toNat := by
  rw [← ok_inj h]; exact bool32 b

theorem has {b : Bool} {x : Std.U32} {o : Option Std.U32} {space f} (h : core.bool.Bool.then_some b x = ok o)
    (at_ : b = true → space[x.val]? = some (.own f)) : Has o space b f := by
  have h : (if b then some x else none) = o := ok_inj h
  unfold Has
  cases b with
  | true => exact ⟨x, h.symm, at_ rfl⟩
  | false => exact h.symm

theorem number_ok (p : FunctionPrefix) (reserved : Bool) (native : NativeFunctions) (once : native.chunks.val.Nodup)
    (few : p.signature_stubs.val ≤ native.chunks.val.length) (kept : reserved = true → p.ctors = true)
    (room : (WasmFunctionSpace.space (before p) (places native.chunks.val)).length < 2^32) {old : Table}
    (sofar : p.signature_stubs.val = 0 → ∀ (i : Nat) k, native.chunks.val[i]? = some k → ∃ x : Std.U32, look native.ids k = some (some x) ∧
      x.val = p.imported.val+reserved.toNat+i) (other : ∀ k, k ∉ native.chunks.val → look native.ids k = look old k) :
    Gives (FinalFunctions.number p reserved native) fun r => r.2.chunks = native.chunks ∧ All (before p) native.chunks.val r.1.1 r.2.ids ∧
      ∀ k, k ∉ native.chunks.val → look r.2.ids k = look old k := by
  have few' : (before p).stubs ≤ (places native.chunks.val).length := by simpa [before, places] using few
  rw [WasmFunctionSpace.length few'] at room
  have whole : (places native.chunks.val).length = native.chunks.val.length := by simp [places]
  simp only [WasmFunctionSpace.Before.rest, before, whole] at room
  have flags := fun b : Bool => Bool.toNat_le b
  have f1 := flags p.ctors
  have fits := native.chunks.property
  let sp := WasmFunctionSpace.space (before p) (places native.chunks.val)
  unfold FinalFunctions.number
  refine Gives.step fun i c => Gives.step fun tls_id a1 => ?_
  have c := flag c
  sum a1
  refine Gives.step fun i1 c1 => Gives.step fun signature_start a2 => ?_
  have c1 := flag c1
  sum a2
  refine Gives.step fun i2 c2 => Gives.step fun weak_start a3 => ?_
  have c2 : i2.val = p.signature_stubs.val := by rw [← ok_inj c2]; exact cast32 (by omega)
  sum a3
  refine Gives.step fun data_id a4 => ?_
  sum a4
  refine Gives.step fun i3 c3 => Gives.step fun memory_id a5 => ?_
  have c3 := flag c3
  sum a5
  refine Gives.step fun i4 c4 => Gives.step fun globals_id a6 => ?_
  have c4 : i4.val = p.action.isSome.toNat := flag c4
  sum a6
  refine Gives.step fun i5 c5 => Gives.step fun start_id a7 => ?_
  have c5 := flag c5
  sum a7
  refine Gives.step fun start both => ?_
  have both : start = (before p).start := by
    simp only [WasmFunctionSpace.Before.start, before]
    cases e : p.global_relocs <;> rw [e] at both <;> simp at both <;> simp [← both] <;> rfl
  have startNat : (p.global_relocs && p.action.isSome).toNat = start.toNat := by rw [both]; rfl
  simp only [WasmFunctionSpace.Before.start] at room
  refine Gives.step fun i6 c6 => Gives.step fun rest a8 => ?_
  have c6 := flag c6
  sum a8
  have rest_is : rest.val = (before p).rest := by
    show rest.val = p.imported.val+p.ctors.toNat+p.tls.toNat+p.signature_stubs.val+p.weak_stubs.val+p.data_relocs.toNat+p.action.isSome.toNat+
      p.global_relocs.toNat+(before p).start.toNat
    rw [← both]; omega
  refine Gives.step fun moved move => Gives.step fun native1 done => ?_
  have numbered : native1.chunks = native.chunks ∧ Numbered native.chunks.val old native1.ids (before p).number := by
    have first : native.chunks.val.length ≤ p.signature_stubs.val+(native.chunks.val.length-p.signature_stubs.val) := by omega
    cases moved with
    | true =>
      have done : NativeFunctions.renumber FinalFunctions.number.closure.Insts.CoreOpsFunctionFnTupleUsizeU32 native (p.signature_stubs, signature_start, rest) = ok native1 := by simpa using done
      refine (renumber_ok _ native once _ (before p).number (fun j x small called => ?_) _ done).imp id
        fun h => ⟨h.here, fun k out => (h.rest k out).trans (other k out)⟩
      have called : FinalFunctions.number.closure.Insts.CoreOpsFunctionFnTupleUsizeU32.call (p.signature_stubs, signature_start, rest) j = ok x := called
      unfold FinalFunctions.number.closure.Insts.CoreOpsFunctionFnTupleUsizeU32.call at called
      change (if j < p.signature_stubs then _ else _) = ok x at called
      split at called
      next lt =>
        have lt : j.val < p.signature_stubs.val := by scalar_tac
        obtain ⟨y, c, called⟩ := PartialLoop.bound called
        have c : y.val = j.val := by rw [← ok_inj c]; exact cast32 (by omega)
        sum called
        rw [WasmFunctionSpace.Before.number_lt _ lt]
        show _ = p.imported.val+p.ctors.toNat+p.tls.toNat+j.val
        omega
      next ge =>
        have ge : ¬ j.val < p.signature_stubs.val := by scalar_tac
        obtain ⟨d, less, called⟩ := PartialLoop.bound called
        sum less
        obtain ⟨y, c, called⟩ := PartialLoop.bound called
        have c : y.val = d.val := by rw [← ok_inj c]; exact cast32 (by omega)
        sum called
        rw [WasmFunctionSpace.Before.number_ge _ ge, ← rest_is]
        show _ = rest.val+(j.val-p.signature_stubs.val)
        omega
    | false =>
      have done : native = native1 := by simpa using done
      subst done
      refine ⟨rfl, ⟨fun j k at_ => ?_, other⟩⟩
      split at move
      · simp at move
      next none_ =>
        have none_ : p.signature_stubs.val = 0 := by scalar_tac
        obtain ⟨x, there, is⟩ := sofar none_ j k at_
        refine ⟨x, there, ?_⟩
        obtain ⟨y, c, move⟩ := PartialLoop.bound move
        have c := flag c
        obtain ⟨z, plus, move⟩ := PartialLoop.bound move
        have := flags reserved
        have : p.imported.val+reserved.toNat < 2^32 := by
          have : reserved.toNat ≤ p.ctors.toNat := by
            cases reserved with
            | true => rw [kept rfl]
            | false => exact Nat.zero_le _
          omega
        sum plus
        have move : rest = z := by simpa using move
        rw [WasmFunctionSpace.Before.number_ge _ (show ¬ j < p.signature_stubs.val by omega), ← rest_is, move, is]
        show _ = z.val+(j-p.signature_stubs.val)
        omega
  obtain ⟨same, numbers⟩ := numbered
  refine Gives.step fun o h => Gives.step fun o1 h1 => Gives.step fun o2 h2 => Gives.step fun o3 h3 => Gives.step fun o4 h4 => Gives.step fun o5 h5 => ?_
  refine Gives.step fun i7 s1 => Gives.step fun s listed => Gives.step fun i9 s2 => Gives.step fun i10 c10 => Gives.step fun i11 a9 => Gives.ret ?_
  sum s1
  have listed : s.val = native1.chunks.val := by
    rw [← (by simpa [NativeFunctions.impl.chunks] using listed : _ = s)]; simp [alloc.vec.Vec.deref]
  have long : (Slice.len s).val = native.chunks.val.length := by rw [← same, ← listed]; simp
  sum s2
  have c10 : i10.val = i9.val := by rw [← ok_inj c10]; exact cast32 (by omega)
  sum a9
  have startNat : (before p).start.toNat = start.toNat := by rw [both]
  refine ⟨same, ?_, numbers.rest⟩
  constructor
  · intro j k at_
    obtain ⟨x, there, is⟩ := numbers.here j k at_
    refine ⟨x, there, is, ?_⟩
    rw [is]
    exact WasmFunctionSpace.input_at (k := (k.1.val, k.2.val)) few' (by simp [places, at_])
  · exact has h fun h => WasmFunctionSpace.constructors_at (p := before p) h
  · refine has h1 fun h => ?_
    have := WasmFunctionSpace.thread_at (p := before p) (fs := places native.chunks.val) h
    rwa [show (before p).imported+(before p).constructors.toNat = tls_id.val by simp only [before]; omega] at this
  · refine has h2 fun h => ?_
    have := WasmFunctionSpace.data_at (p := before p) few' h
    rwa [show (before p).imported+(before p).constructors.toNat+(before p).thread.toNat+(before p).stubs+(before p).missing = data_id.val by
      simp only [before]; omega] at this
  · have here := WasmFunctionSpace.memory_at (p := before p) few'
    rw [show (before p).imported+(before p).constructors.toNat+(before p).thread.toNat+(before p).stubs+(before p).missing+(before p).data.toNat =
      memory_id.val by simp only [before]; omega] at here
    unfold Has
    have none_or : (before p).memory = p.action.isSome := rfl
    rw [none_or] at here ⊢
    cases e : p.action with
    | none => rw [e] at h3; cases ok_inj h3; rfl
    | some a =>
      rw [e] at h3 here
      have h3 : (ok (some ⟨memory_id, a⟩) : Result (Option Initializer)) = ok o3 := by
        rw [← h3]
        simp [core.option.Option.map, FinalFunctions.number.closure_1.Insts.CoreOpsFunctionFnOnceTupleInitializationInitializer.call_once]
      cases ok_inj h3
      exact ⟨memory_id, rfl, here rfl⟩
  · refine has h4 fun h => ?_
    have := WasmFunctionSpace.globals_at (p := before p) few' h
    rwa [show (before p).imported+(before p).constructors.toNat+(before p).thread.toNat+(before p).stubs+(before p).missing+(before p).data.toNat+
      (before p).memory.toNat = globals_id.val by simp only [before]; omega] at this
  · rw [← both]
    refine has h5 fun h => ?_
    have := WasmFunctionSpace.start_at (p := before p) few' (both ▸ h)
    rwa [show (before p).imported+(before p).constructors.toNat+(before p).thread.toNat+(before p).stubs+(before p).missing+(before p).data.toNat+
      (before p).memory.toNat+(before p).globals.toNat = start_id.val by simp only [before]; omega] at this
  · intro j lt
    have := WasmFunctionSpace.missing_at (p := before p) few' lt
    rwa [show (before p).imported+(before p).constructors.toNat+(before p).thread.toNat+(before p).stubs+j = weak_start.val+j by
      simp only [before]; omega] at this
  · rw [WasmFunctionSpace.length few', ← rest_is, whole]
    simp only [before]; omega
  · rfl

theorem new_ok {T I : Type} (inst : core.iter.traits.collect.IntoIterator T Std.Usize I) (chunks : alloc.vec.Vec Key) (once : chunks.val.Nodup)
    (lengths : T) (first : Std.U32) (room : first.val+chunks.val.length < 2^32) :
    Gives (NativeFunctions.new inst chunks lengths first) fun r => r.chunks = chunks ∧
      (∀ (i : Nat) k, chunks.val[i]? = some k → ∃ x : Std.U32, look r.ids k = some (some x) ∧ x.val = first.val+i) ∧
      ∀ k x, look r.ids k = some (some x) → k ∈ chunks.val := by
  unfold NativeFunctions.new
  refine Gives.step fun t filled => ?_
  have empty : ∀ k x, look t k ≠ some (some x) := by
    intro k x
    unfold bald_ragged_table.RaggedTable.filled at filled
    obtain ⟨_, _, filled⟩ := bound filled
    obtain ⟨sizes, _, filled⟩ := bound filled
    rw [← ok_inj filled]
    unfold look
    rw [List.getElem?_map]
    cases sizes[k.1.val]? with
    | none => simp
    | some n => simp [List.getElem?_replicate]
  refine (renumber_ok _ ⟨chunks, t⟩ once first (first.val+·) (fun i x small called => ?_)).imp fun r h => ⟨h.1, h.2.here, fun k x at_ => ?_⟩
  · have small : i.val < chunks.val.length := small
    obtain ⟨y, c, called⟩ := bound (called : (do let y ← lift (UScalar.cast .U32 i); _) = ok x)
    have c : y.val = i.val := by rw [← ok_inj c]; exact cast32 (by omega)
    sum called
    omega
  · by_contra out
    exact empty k x ((h.2.rest k out).symm.trans at_)

/-- What layout does with the functions of the input: they are numbered, some of them may move to the front, and all functions get their
final numbers. -/
def layout {T I F : Type} (inst : core.iter.traits.collect.IntoIterator T Std.Usize I) (front : core.ops.function.Fn F Key Bool)
    (chunks : alloc.vec.Vec Key) (lengths : T) (first : Std.U32) (reserved : Bool) (adapters : Option F) (p : FunctionPrefix) :
    Result ((FinalFunctions × Bool) × NativeFunctions) := do
  let native ← NativeFunctions.new inst chunks lengths first
  let (stubs, native) ← match adapters with
    | some f => NativeFunctions.prioritize front native f
    | none => ok (0#usize, native)
  FinalFunctions.number { p with signature_stubs := stubs } reserved native

/-- **Bald's functions have the numbers of their places in one list.** The list has all functions, each once. -/
theorem layout_ok {T I F : Type} (inst : core.iter.traits.collect.IntoIterator T Std.Usize I) (front : core.ops.function.Fn F Key Bool)
    (chunks : alloc.vec.Vec Key) (once : chunks.val.Nodup) (lengths : T) (first : Std.U32) (reserved : Bool) (adapters : Option F) (adapts : Key → Bool)
    (pure_ : ∀ f k, front.call f k = ok (adapts k)) (again : ∀ f k, front.FnMutInst.call_mut f k = ok (adapts k, f)) (p : FunctionPrefix)
    (kept : reserved = true → p.ctors = true) (follows : first.val = p.imported.val+reserved.toNat)
    (room : p.imported.val+p.weak_stubs.val+chunks.val.length+6 < 2^32) :
    Gives (layout inst front chunks lengths first reserved adapters p) fun r => r.2.chunks.val.Perm chunks.val ∧
      ∃ stubs, All { before p with stubs } r.2.chunks.val r.1.1 r.2.ids ∧ (WasmFunctionSpace.space { before p with stubs } (places r.2.chunks.val)).Nodup ∧
        (∀ k ∈ r.2.chunks.val.take stubs, adapts k = true) ∧ ∀ k x, look r.2.ids k = some (some x) → k ∈ chunks.val := by
  have small := Bool.toNat_le reserved
  unfold layout
  refine Gives.step fun native made => ?_
  obtain ⟨list, numbers, listed⟩ := new_ok inst chunks once lengths first (by omega) native made
  refine Gives.step fun ⟨stubs, native1⟩ moved => ?_
  have moved : native1.chunks.val.Perm chunks.val ∧ native1.ids = native.ids ∧ stubs.val ≤ native1.chunks.val.length ∧
      (∀ k ∈ native1.chunks.val.take stubs.val, adapts k = true) ∧ (stubs.val = 0 → native1.chunks.val = chunks.val) := by
    cases adapters with
    | none =>
      have moved := (by simpa using moved : 0#usize = stubs ∧ native = native1)
      obtain ⟨rfl, rfl⟩ := moved
      exact ⟨list ▸ .rfl, rfl, Nat.zero_le _, by simp, fun _ => by rw [list]⟩
    | some f =>
      obtain ⟨a, b, c, d, _, e⟩ := prioritize_ok front native f adapts (pure_ f) (again f) _ moved
      rw [list] at a e
      exact ⟨a, b, c, d, e⟩
  obtain ⟨perm, ids, few, front_, still⟩ := moved
  have once' := perm.nodup_iff.mpr once
  have size := perm.length_eq
  refine (number_ok { p with signature_stubs := stubs } reserved native1 once' few kept ?_ (old := native.ids) (fun zero i k at_ => ?_)
    (fun k _ => by rw [ids])).imp fun r h => ?_
  · have few' : (before { p with signature_stubs := stubs }).stubs ≤ (places native1.chunks.val).length := by simpa [before, places] using few
    rw [WasmFunctionSpace.length few']
    have flags := fun b : Bool => Bool.toNat_le b
    have := flags p.ctors
    have := flags p.tls
    have := flags p.data_relocs
    have := flags p.action.isSome
    have := flags p.global_relocs
    have := flags (before { p with signature_stubs := stubs }).start
    show p.imported.val+p.ctors.toNat+p.tls.toNat+stubs.val+p.weak_stubs.val+p.data_relocs.toNat+p.action.isSome.toNat+p.global_relocs.toNat+
      (before { p with signature_stubs := stubs }).start.toNat+((places native1.chunks.val).length-stubs.val) < 2^32
    have : (places native1.chunks.val).length = native1.chunks.val.length := by simp [places]
    omega
  · rw [still zero] at at_
    rw [ids]
    show ∃ x : Std.U32, _ ∧ x.val = p.imported.val+reserved.toNat+i
    rw [← follows]
    exact numbers i k at_
  · obtain ⟨same, all, rest⟩ := h
    rw [same]
    refine ⟨perm, stubs.val, all, WasmFunctionSpace.once ?_, front_, fun k x at_ => ?_⟩
    · exact once'.map fun a b e => Prod.ext (UScalar.eq_of_val_eq (congrArg Prod.fst e)) (UScalar.eq_of_val_eq (congrArg Prod.snd e))
    · by_contra out
      exact out (listed k x (by rw [← rest k fun mem => out (perm.mem_iff.mp mem)]; exact at_))

#print axioms renumber_ok
#print axioms prioritize_ok
#print axioms number_ok
#print axioms new_ok
#print axioms layout_ok
end WasmFunctionIds
