import WasmPatchSteps

/-! `Patcher::value` computes `Records.field`. -/
open Aeneas Aeneas.Std Result bald_wasm_patch WasmLink.Meaning
namespace WasmPatch
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ] {p : Patcher} {object : Nat → Nat}

/-- A relocation record, as the Lean linker reads it. -/
def fixup (r : bald_wasm_object.object.Reloc) : WasmLink.Fixup :=
  ⟨r.offset.val, r.kind.val, if r.kind.val = 6 then .type r.index.val else .symbol r.index.val, r.addend.val⟩

theorem map_or_ok {o : Option Std.U32} {n w : Std.U64}
    (h : core.option.Option.map_or Patcher.adjusted.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U32U64 o n () = ok w) :
    w.val = (o.map (·.val)).getD n.val := by
  cases o with
  | none => simp [core.option.Option.map_or] at h; simp [h]
  | some x =>
    have : (ok (core.convert.num.FromU64U32.from x) : Result Std.U64) = ok w := by
      rw [← h]; simp [core.option.Option.map_or, Patcher.adjusted.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U32U64,
        Patcher.adjusted.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U32U64.call_once]
    rw [← ok_inj this]; simp

/-- What a symbol's number `n` becomes, by what the relocation asks for. -/
def Step (p : Patcher) (object : Nat → Nat) (oi : Std.Usize) (r : bald_wasm_object.object.Reloc) (t : Key) (n w : Std.U64)
    (d : Option Std.Usize) : Role → Prop
  | .global => w.val = ((records p object).got (row t)).getD n.val
  | .slot => r.kind.val ∈ [1, 2, 18, 19] ∧ Patcher.slot p r.kind n false = ok (.Ok w)
  | .slotFromBase => r.kind.val ∈ [12, 24] ∧ Patcher.slot p r.kind n false = ok (.Ok w)
  | .address | .fromBase | .fromThread | .fromHere => Patcher.address p oi r t n d false = ok (.Ok w)
  | _ => w = n

theorem adjusted_ok {oi : Std.Usize} {r : bald_wasm_object.object.Reloc} {t : Key} {n w : Std.U64} {d : Option Std.Usize} {f role}
    (known : field? r.kind.val = some (f, role)) (h : Patcher.adjusted p oi r t n d false = ok (.Ok w)) :
    Step p object oi r t n w d role := by
  have global_ : ∀ {w}, (do
      let o ← alloc.collections.btree.map.BTreeMap.get core.alloc.AllocatorCloneGlobal (core.borrow.Borrow.Blanket (Std.Usize × Std.Usize))
        (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) p.got t
      let i ← core.option.Option.map_or Patcher.adjusted.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U32U64 o n ()
      ok (core.result.Result.Ok i) : Result (core.result.Result Std.U64 anyhow.Error)) = ok (.Ok w) →
      w.val = ((records p object).got (row t)).getD n.val := by
    intro w h
    obtain ⟨o, ho, h1⟩ := bind_ok_ex h
    obtain ⟨i, hi, h2⟩ := bind_ok_ex h1
    cases fine h2
    rw [got_ok ho]
    exact map_or_ok hi
  obtain ⟨k, off, ix, add⟩ := r
  dsimp only at known h ⊢
  unfold Patcher.adjusted at h
  dsimp only at h
  have plain : k.val ∉ [7, 13, 1, 2, 12, 18, 19, 24, 11, 21, 23, 25, 27] →
      (if 3 ≤ k.val ∧ k.val ≤ 5 ∨ 14 ≤ k.val ∧ k.val ≤ 17 then
        Patcher.address p oi { kind := k, offset := off, index := ix, addend := add } t n d false = ok (.Ok w) else w = n) →
      Step p object oi { kind := k, offset := off, index := ix, addend := add } t n w d role := by
    intro ne h
    generalize same : k.val = m at known ne h
    have small : m < 28 := by
      by_contra big
      unfold field? at known
      split at known <;> first | omega | cases known
    interval_cases m <;> first
      | exact absurd (by decide) ne
      | (cases known; exact h)
      | cases known
  split at h
  case h_14 =>
    refine plain ?_ ?_
    · intro mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      repeat' rcases mem with mem | mem
      all_goals exact absurd (WasmField.literal mem) (by assumption)
    · simp only [UScalar.le_equiv] at h
      have three : (3#u8 : Std.U8).val = 3 := rfl
      have five : (5#u8 : Std.U8).val = 5 := rfl
      have low : (14#u8 : Std.U8).val = 14 := rfl
      have high : (17#u8 : Std.U8).val = 17 := rfl
      rw [three, five, low, high] at h
      split <;> repeat' split at h
      all_goals first | exact h | exact (fine h).symm | omega
  all_goals
    cases known
    first
    | exact global_ h
    | exact h
    | exact ⟨by repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem), h⟩

theorem role_kinds {k : Nat} {f role} (known : field? k = some (f, role)) :
    (role = .func ↔ k ∈ [0, 26]) ∧ (role = .type ↔ k = 6) ∧ (role = .global ↔ k ∈ [7, 13]) ∧ (role = .table ↔ k = 20) ∧
    (role = .slot ↔ k ∈ [1, 2, 18, 19]) ∧ (role = .slotFromBase ↔ k ∈ [12, 24]) ∧ (role = .tag ↔ k = 10) ∧
    (role = .address ↔ k ∈ [3, 4, 5, 14, 15, 16]) ∧ (role = .fromThread ↔ k ∈ [21, 25]) ∧
    (f.encoding = .fixed ∧ role = .slot ↔ k ∈ [2, 19]) ∧ (f.encoding = .fixed ∧ role = .address ↔ k ∈ [5, 16]) ∧
    (role = .slotFromBase ∨ role = .fromBase ∨ role = .fromThread ∨ role = .fromHere ↔ k ∈ [11, 12, 17, 21, 23, 24, 25, 27]) := by
  unfold field? at known
  split at known <;> cases known <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Fields.** The number that `Patcher::value` returns is that of `Records.field`. -/
theorem value_ok {oi : Std.Usize} {r : bald_wasm_object.object.Reloc} {d : Option Std.Usize} {w : Std.U64} {f role} {wide : Bool}
    (known : field? r.kind.val = some (f, role)) (top : WasmField.Limit wide p.address_limit)
    (h : Patcher.value p oi r d = ok (.Ok w)) :
    ∃ n, (records p object).field oi.val (d.map (·.val)) (fixup r) = some n ∧ Low w n := by
  obtain ⟨func, type, global_, table, slot, fromSlot, tag, address, thread, fixedSlot, fixedAddress, relative⟩ := role_kinds known
  unfold Patcher.value at h
  obtain ⟨tg, htg, h1⟩ := bind_ok_ex h
  unfold Records.field
  rw [show (fixup r).kind = r.kind.val from rfl, known]
  simp only [Option.bind_some]
  unfold bald_wasm_object.object.Reloc.target at htg
  have wideI : (UScalar.cast .Usize r.index).val = r.index.val := by simp
  split at htg
  next k6 =>
    have k6 : r.kind.val = 6 := by simpa [UScalar.eq_equiv] using k6
    cases ok_inj htg
    cases type.mpr k6
    simp only [lift, Std.bind_ok] at h1
    obtain ⟨rows, hrows, h2⟩ := bind_ok_ex h1
    have : rows = p.inputs.rows := by simpa [bald_wasm_object.numbering.FinalInputs.impl.rows, eq_comm] using hrows
    subst this
    obtain ⟨v, hv, h3⟩ := bind_ok_ex h2
    obtain ⟨x, hx, h4⟩ := bind_ok_ex h3
    cases fine h4
    have hv := slice_at hv
    have hx := at_ok hx
    rw [wideI] at hx
    refine ⟨x.val, ?_, ?_⟩
    · simp [fixup, k6, records, hv, hx]
    · have := low_nat (core.convert.num.FromU64U32.from x)
      simpa using this
  next k6 =>
  have k6 : r.kind.val ≠ 6 := by simpa [UScalar.eq_equiv] using k6
  cases ok_inj htg
  have nt : role ≠ .type := fun e => k6 (type.mp e)
  simp only [lift, Std.bind_ok] at h1
  obtain ⟨t, ht, h2⟩ := bind_ok_ex h1
  have goes : (records p object).resolve (oi.val, r.index.val) = row t := by
    have : key (oi.val, r.index.val) = (oi, UScalar.cast .Usize r.index) := by
      rw [← wideI]; exact key_row (oi, UScalar.cast .Usize r.index)
    simp [records, this, ht]
  rw [show (fixup r).target = .symbol r.index.val by simp [fixup, k6]]
  simp only [goes]
  obtain ⟨g, hg, h3⟩ := bind_ok_ex h2
  have : g = decide (r.kind.val ∈ [0, 26]) := by
    generalize r.kind = k at hg
    types hg
  subst this
  split at h3
  next x =>
    cases func.mpr (of_decide_eq_true x)
    obtain ⟨o, ho, h4⟩ := bind_ok_ex h3
    cases context_ok _ h4
    exact ⟨w.val, by simp [function_ok ho], low_nat _⟩
  next x =>
  have nf : role ≠ .func := fun e => x (decide_eq_true (func.mp e))
  obtain ⟨os, hos, h4⟩ := bind_ok_ex h3
  have : os = p.inputs.objects := by simpa [bald_wasm_object.numbering.FinalInputs.impl.objects, eq_comm] using hos
  subst this
  obtain ⟨o, ho, h5⟩ := bind_ok_ex h4
  obtain ⟨s, hs, h6⟩ := bind_ok_ex h5
  obtain ⟨u, hu, h7⟩ := bind_ok_ex h6
  have sym := symbol_ok (object := object) (at_ok ho) (at_ok hs)
  have undef : ((records p object).symbol (row t)).undefined = u := by rw [sym, undefined_ok hu]; rfl
  have marked : ((records p object).symbol (row t)).marked = (s.flags &&& 256#u32 != 0#u32) := by
    rw [sym]
    rw [Bool.eq_iff_iff]
    simp [resolved, bne_iff_ne, UScalar.eq_equiv, UScalar.val_and]
  have isFunc : ((records p object).symbol (row t)).func = decide (s.kind.val = 0) := by rw [sym]; rfl
  obtain ⟨q, hq, h8⟩ := bind_ok_ex h7
  cases q with
  | Err e => simp only [branch_err, Std.bind_ok] at h8; exact (residual _ _ h8).elim
  | Ok zero =>
  simp only [branch_ok, Std.bind_ok] at h8
  have stored := loaded_ok (object := object) hq
  have fetch : ∀ {k : Nat}, k ∈ [2, 5, 16, 19] ↔ k ∈ [2, 19] ∨ k ∈ [5, 16] := by intro k; simp; omega
  have zeroed : (records p object).loaded (row t) role (f.encoding = .fixed) d.isSome = zero ∧
      ((f.encoding = .fixed ∧ (role = .slot ∨ role = .address)) → (records p object).pic = true → d ≠ none) := by
    rw [← marked, ← undef] at stored
    by_cases a : r.kind.val ∈ [2, 5, 16, 19]
    · rw [ite_eq_left a] at stored
      obtain ⟨need, value⟩ := stored
      refine ⟨?_, fun _ => need⟩
      rw [value]
      unfold Records.loaded
      rcases fetch.mp a with a | a
      · obtain ⟨e, rfl⟩ := fixedSlot.mpr a
        have b : r.kind.val ∉ [5, 16] := by simp at a ⊢; omega
        simp only [e, a, b, decide_true, decide_false]; simp
      · obtain ⟨e, rfl⟩ := fixedAddress.mpr a
        have b : r.kind.val ∉ [2, 19] := by simp at a ⊢; omega
        simp only [e, a, b, decide_true, decide_false]; simp
    · rw [ite_eq_right a] at stored
      have a := mt fetch.mpr a
      constructor
      · rw [stored]
        unfold Records.loaded
        by_cases e : f.encoding = .fixed
        · have b1 : role ≠ .slot := fun x => a (.inl (fixedSlot.mp ⟨e, x⟩))
          have b2 : role ≠ .address := fun x => a (.inr (fixedAddress.mp ⟨e, x⟩))
          simp [b1, b2]
        · simp [e]
      · rintro ⟨e, x | x⟩
        · exact absurd (.inl (fixedSlot.mp ⟨e, x⟩)) a
        · exact absurd (.inr (fixedAddress.mp ⟨e, x⟩)) a
  obtain ⟨zeroed, inData⟩ := zeroed
  have some_ : (d.map (·.val)).isSome = d.isSome := by cases d <;> rfl
  have none_ : (d.map (·.val)).isNone = d.isNone := by cases d <;> rfl
  have start : ¬(f.encoding = .fixed ∧ role = .slot ∧ (records p object).pic = true ∧ d = none) ∧
      ¬((f.encoding = .fixed ∧ role = .address) ∧ (records p object).pic = true ∧ d = none) :=
    ⟨fun ⟨a, b, c, e⟩ => inData ⟨a, .inl b⟩ c e, fun ⟨⟨a, b⟩, c, e⟩ => inData ⟨a, .inr b⟩ c e⟩
  have gone : d.map (·.val) = none ↔ d = none := by simp
  cases zero with
  | true =>
    simp only [ite_true] at h8
    cases fine h8
    have which : role = .slot ∨ role = .address := by
      unfold Records.loaded at zeroed
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at zeroed
      exact zeroed.1.2
    refine ⟨0, ?_, by unfold Low; rfl⟩
    rcases which with rfl | rfl
    · have a : (decide (f.encoding = .fixed) && (records p object).pic && (d.map (·.val)).isNone) = false := by
        rw [none_, Bool.eq_false_iff]
        intro e
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at e
        exact start.1 ⟨e.1.1, rfl, e.1.2, e.2⟩
      simp only [Records.slotField, a, some_, zeroed, Bool.false_eq_true, ite_false, ite_true]
    · simp only [Records.addressField, some_, zeroed, ite_true, gone]
      rw [ite_eq_right (by simpa using start.2), ite_eq_right (by simp)]
  | false =>
  simp only [Bool.false_eq_true, ite_false] at h8
  obtain ⟨g1, hg1, h9⟩ := bind_ok_ex h8
  have : g1 = decide (r.kind.val ∈ [21, 25]) := by
    generalize r.kind = k at hg1
    types hg1
  subst this
  obtain ⟨nowhere, hnw, h10⟩ := bind_ok_ex h9
  cases nowhere with
  | true =>
    simp only [ite_true] at h10
    obtain ⟨_, _, h10⟩ := bind_ok_ex h10
    exact (not_err h10).elim
  | false =>
  have known_ : ¬(role = .fromThread ∧ u = true) := by
    rintro ⟨a, rfl⟩
    rw [ite_eq_left (decide_eq_true (thread.mp a))] at hnw
    simp at hnw
  simp only [Bool.false_eq_true, ite_false] at h10
  obtain ⟨n, hn, h11⟩ := bind_ok_ex h10
  have num := number_ok (object := object) hn
  clear h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hg hg1 hnw stored
  cases n with
  | none =>
    obtain ⟨g2, hg2, h12⟩ := bind_ok_ex h11
    have : g2 = decide (r.kind.val ∈ [1, 2, 18, 19]) := by
      generalize r.kind = k at hg2
      types hg2
    subst this
    obtain ⟨c, hc, h13⟩ := bind_ok_ex h12
    obtain ⟨c', hc', h14⟩ := bind_ok_ex h13
    cases not_ok hc'
    cases c with
    | false =>
      simp only [Bool.not_false, ite_true] at h14
      obtain ⟨_, _, h14⟩ := bind_ok_ex h14
      obtain ⟨_, _, h14⟩ := bind_ok_ex h14
      exact (not_err h14).elim
    | true =>
    cases fine h14
    split at hc
    case isFalse => cases ok_inj hc
    next x =>
    have x := of_decide_eq_true x
    cases slot.mpr x
    split at hc
    case isFalse => cases ok_inj hc
    next fk =>
    cases ok_inj hc
    have fk : ((records p object).symbol (row t)).func = true := by rw [isFunc]; simpa [UScalar.eq_equiv] using fk
    have : r.kind.val ∉ [7, 13] := by simp at x ⊢; omega
    rw [ite_eq_right this] at num
    have a : (decide (f.encoding = .fixed) && (records p object).pic && (d.map (·.val)).isNone) = false := by
      rw [none_, Bool.eq_false_iff]
      intro e
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at e
      exact start.1 ⟨e.1.1, rfl, e.1.2, e.2⟩
    refine ⟨0, ?_, by unfold Low; rfl⟩
    simp only [Records.slotField, a, some_, zeroed, Bool.false_eq_true, ite_false, ← num, Option.map_none, fk, undef]
    rfl
  | some n =>
  obtain ⟨g2, hg2, h12⟩ := bind_ok_ex h11
  have reach := reachable_ok (object := object) hg2
  cases g2 with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h12
    obtain ⟨_, _, h12⟩ := bind_ok_ex h12
    exact (not_err h12).elim
  | true =>
  simp only [ite_true] at h12
  have step := adjusted_ok (object := object) known h12
  clear h11 h12 hg2
  have own : role ≠ .global → (records p object).value (row t) = some n.val := by
    intro x
    rw [ite_eq_right (mt global_.mpr x)] at num
    exact num.symm
  have still : r.kind.val ∉ [7, 13, 20] → r.kind.val ∉ [11, 12, 17, 21, 23, 24, 25, 27] → r.kind.val ∉ [5, 16] →
      (records p object).dynamic (row t) = false := by
    intro a b c
    simpa only [decide_eq_false a, decide_eq_false b, decide_eq_false c, Bool.and_false, Bool.false_and, Bool.false_or,
      Bool.not_eq_true', eq_comm (a := true)] using reach
  have reaches : (role = .slot → (records p object).dynamic (row t) = false) ∧
      ¬((records p object).dynamic (row t) = true ∧ ¬((f.encoding = .fixed ∧ role = .address) ∧ (records p object).pic = true ∧ u = false) ∧
        ¬(role ≠ .address ∧ u = false) ∧ role ∈ [.address, .fromBase, .fromThread, .fromHere]) ∧
      (role = .slotFromBase → u = true → (records p object).dynamic (row t) = false) := by
    have k7 : role ∈ [.slot, .slotFromBase, .address, .fromBase, .fromThread, .fromHere] → r.kind.val ∉ [7, 13, 20] := by
      intro mem k
      have : role = .global ∨ role = .table := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at k
        rcases k with k | k | k
        · exact .inl (global_.mpr (by simp [k]))
        · exact .inl (global_.mpr (by simp [k]))
        · exact .inr (table.mpr k)
      rcases this with rfl | rfl <;> simp at mem
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have k := slot.mp rfl
      exact still (by simp at k ⊢; omega) (by simp at k ⊢; omega) (by simp at k ⊢; omega)
    · rintro ⟨dyn, a, b, mem⟩
      rw [decide_eq_false (k7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))), dyn] at reach
      cases u with
      | true => simp at reach
      | false =>
        have : role = .address := by simpa using b
        subst this
        have n1 : r.kind.val ∉ [11, 12, 17, 21, 23, 24, 25, 27] := fun x => by simpa using relative.mpr x
        rw [decide_eq_false n1] at reach
        by_cases k : r.kind.val ∈ [5, 16]
        · rw [decide_eq_true k] at reach
          exact a ⟨fixedAddress.mpr k, by simpa using reach.symm, rfl⟩
        · rw [decide_eq_false k] at reach; simp at reach
    · rintro rfl rfl
      rw [decide_eq_false (k7 (by simp))] at reach
      simpa using reach
  have addressed : role ∈ [.address, .fromBase, .fromThread, .fromHere] → Patcher.address p oi r t n d false = ok (.Ok w) →
      ∃ m, (records p object).addressField oi.val (row t) f role (d.map (·.val)) r.offset.val r.addend.val = some m ∧ Low w m := by
    intro mem run
    obtain ⟨m, hm, low⟩ := address_ok (object := object) known mem top run
    refine ⟨m, ?_, low⟩
    have ng : role ≠ .global := by rintro rfl; simp at mem
    simp only [Records.addressField, some_, zeroed, own ng, undef, gone, Option.bind_some, Bool.false_eq_true, ite_false]
    rw [ite_eq_right start.2, ite_eq_right known_, ite_eq_right (fun x => reaches.2.1 ⟨x.1, x.2.1, x.2.2, mem⟩)]
    exact hm
  cases role with
  | func => exact absurd rfl nf
  | type => exact absurd rfl nt
  | global =>
    rw [ite_eq_left (global_.mp rfl)] at num
    refine ⟨w.val, ?_, low_nat _⟩
    simp only [Step] at step
    cases g : (records p object).got (row t) with
    | some g' => simp [g] at step; simp [step]
    | none => simp [g] at step num; simp [← num, step]
  | table =>
    cases step
    exact ⟨w.val, by simp [own nofun], low_nat _⟩
  | tag =>
    cases step
    have k := tag.mp rfl
    refine ⟨w.val, ?_, low_nat _⟩
    simp [own nofun, still (by simp [k]) (by simp [k]) (by simp [k])]
  | slot =>
    obtain ⟨m, hm, low⟩ := slot_ok (object := object) (t := t) false (by simpa using slot.mp rfl) step.2
    refine ⟨m, ?_, low⟩
    have k := slot.mp rfl
    have a : (decide (f.encoding = .fixed) && (records p object).pic && (d.map (·.val)).isNone) = false := by
      rw [none_, Bool.eq_false_iff]
      intro e
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at e
      exact start.1 ⟨e.1.1, rfl, e.1.2, e.2⟩
    have dyn := still (by simp at k ⊢; omega) (by simp at k ⊢; omega) (by simp at k ⊢; omega)
    simp only [Records.slotField, a, some_, zeroed, Bool.false_eq_true, ite_false, own nofun, dyn, Bool.false_and]
    exact hm
  | slotFromBase =>
    obtain ⟨m, hm, low⟩ := slot_ok (object := object) (t := t) true (by simpa using fromSlot.mp rfl) step.2
    refine ⟨m, ?_, low⟩
    have k := fromSlot.mp rfl
    have fixed : f.encoding ≠ .fixed := by
      intro e
      generalize r.kind.val = m at known
      unfold field? at known
      split at known <;> cases known <;> cases e
    simp only [Records.slotField, some_, zeroed, own nofun, undef, decide_eq_false fixed, Bool.false_and, Bool.false_eq_true, ite_false,
      ite_true, Bool.not_true]
    have here_ : ((records p object).dynamic (row t) && !(true && !u)) = false := by
      cases u with
      | false => simp
      | true => rw [reaches.2.2 rfl rfl]; rfl
    rw [here_]
    exact hm
  | address => exact addressed (by simp) step
  | fromBase => exact addressed (by simp) step
  | fromThread => exact addressed (by simp) step
  | fromHere => exact addressed (by simp) step

#print axioms value_ok

end WasmPatch
