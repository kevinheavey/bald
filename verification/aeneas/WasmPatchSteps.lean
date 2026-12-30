import WasmPatchView

/-! What each step of `Patcher::value` computes. -/
open Aeneas Aeneas.Std Result bald_wasm_patch WasmLink.Meaning
namespace WasmPatch
set_option linter.unusedSimpArgs false
-- Of `x + y` and `wrapping_add`, each overflow mode has one.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

theorem bind_ok_ex {α β : Type} {m : Result α} {k : α → Result β} {r : β} (h : (Bind.bind m k) = ok r) : ∃ x, m = ok x ∧ k x = ok r := by
  cases m using Result.cases <;> simp_all

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

theorem lift_inj {α : Type} {a b : α} (h : (lift a : Result α) = ok b) : b = a := by simpa [lift, eq_comm] using h

theorem fine {α : Type} {a b : α} (h : (ok (core.result.Result.Ok a) : Result (core.result.Result α anyhow.Error)) = ok (.Ok b)) : a = b := by
  simpa using h

theorem not_err {α : Type} {e : anyhow.Error} {b : α} (h : (ok (core.result.Result.Err e) : Result (core.result.Result α anyhow.Error)) = ok (.Ok b)) : False := by
  simp at h

theorem find_ok {α : Type} {r : Result (Option α)} {o : Option α} (h : r = ok o) : find r = o := by
  subst h; simp [find]

theorem contains (m : alloc.collections.btree.map.BTreeMap Key Std.U32 alloc.alloc.Global) (k : Key) {b : Bool}
    (h : alloc.collections.btree.map.BTreeMap.contains_key core.alloc.AllocatorCloneGlobal (core.borrow.Borrow.Blanket Key)
      (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) m k = ok b) :
    (find (global m k)).isSome = b := by
  unfold alloc.collections.btree.map.BTreeMap.contains_key at h
  obtain ⟨x, hx, h⟩ := bind_ok_ex h
  have : global m k = ok (x.map Prod.snd) := by
    unfold global alloc.collections.btree.map.BTreeMap.get
    rw [hx]; simp
  rw [find_ok this, ← ok_inj h]
  cases x <;> rfl

/-- What a `match` on the type of a relocation says about its number. -/
macro "types" h:ident : tactic => `(tactic| (
  split at $h:ident <;> cases ok_inj $h <;> first
    | rfl
    | (symm
       apply decide_eq_false
       intro mem
       simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
       repeat' rcases mem with mem | mem
       all_goals exact absurd (WasmField.literal mem) (by assumption))))

/-- The number of `v`, as a field gets it. -/
def Low (v : Std.U64) (n : Int) : Prop := (v.val : Int) = n % 2^64

theorem low_nat (v : Std.U64) : Low v v.val := by
  have := v.hBounds
  unfold Low; scalar_tac

variable {p : Patcher} {object : Nat → Nat}

theorem stub_ok {v : Std.U64} {b : Bool} (h : Patcher.is_stub p v = ok b) : (records p object).stub v.val = b := by
  simp [records, h]

/-- What `?` and `context` make of an option. -/
theorem context_ok {α C : Type} (i : core.fmt.Display C) {o : Option α} {c : C} {x : α}
    (h : core.option.Option.Insts.AnyhowContextTNever.context i o c = ok (.Ok x)) : o = some x := by
  cases o <;> simp [core.option.Option.Insts.AnyhowContextTNever.context] at h ⊢
  exact h

/-- Table entries. -/
theorem slot_ok {k : Std.U8} {t : Key} {n w : Std.U64} (relative : Bool)
    (kind : k.val ∈ (if relative then [12, 24] else [1, 2, 18, 19] : List Nat))
    (run : Patcher.slot p k n false = ok (.Ok w)) :
    ∃ m, (if (records p object).stub n.val then some ((records p object).fromSlot relative 0)
      else ((records p object).slot (row t) n.val).map ((records p object).fromSlot relative)) = some m ∧ Low w m := by
  have make : ∀ s v, bald_wasm_patch.bald_wasm_reloc_field.slot k s p.opts.module.table_base = ok v →
      Low v ((records p object).fromSlot relative s.val) := by
    intro s v h
    unfold bald_wasm_patch.bald_wasm_reloc_field.slot at h
    obtain ⟨b, hb, h⟩ := bind_ok_ex h
    have : b = decide (k.val ∈ [12, 24]) := by types hb
    subst this
    cases relative with
    | true =>
      rw [ite_eq_left (by simpa using kind)] at h
      cases ok_inj h
      unfold Low
      have := s.hBounds
      have := p.opts.module.table_base.hBounds
      rw [core.num.U64.wrapping_sub_val_eq]
      simp only [Records.fromSlot, records, ite_true]
      scalar_tac
    | false =>
      rw [ite_eq_right (by simp at kind ⊢; omega)] at h
      cases ok_inj h
      exact low_nat _
  unfold Patcher.slot at run
  obtain ⟨b, hb, run⟩ := bind_ok_ex run
  rw [stub_ok hb]
  split at run
  next stub =>
    obtain ⟨v, hv, run⟩ := bind_ok_ex run
    cases fine run
    exact ⟨_, by simp [stub], make _ _ hv⟩
  next stub =>
    obtain ⟨o, ho, run⟩ := bind_ok_ex run
    cases o with
    | none =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨_, _, run⟩ := bind_ok_ex run
      obtain ⟨_, _, run⟩ := bind_ok_ex run
      exact (not_err run).elim
    | some s =>
      obtain ⟨v, hv, run⟩ := bind_ok_ex run
      cases fine run
      refine ⟨_, ?_, make _ _ hv⟩
      simp [stub, records, find_ok ho]

theorem function_ok {t : Key} {o : Option Std.U64} (h : Patcher.function_value p t = ok o) :
    (records p object).call (row t) = o.map (·.val) := by
  simp [records, find_ok h]

theorem got_ok {t : Key} {o : Option Std.U32} (h : global p.got t = ok o) : (records p object).got (row t) = o.map (·.val) := by
  simp [records, find_ok h]

theorem dynamic_ok {t : Key} {b : Bool}
    (h : alloc.collections.btree.map.BTreeMap.contains_key core.alloc.AllocatorCloneGlobal (core.borrow.Borrow.Blanket Key)
      (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) p.dynamic_got t = ok b) :
    (records p object).dynamic (row t) = b := by
  simp [records, contains _ _ h]

theorem value_of {t : Key} {o : Option Std.U64} (h : bald_wasm_values.values.SymbolValues.get p.values t = ok o) :
    (records p object).value (row t) = o.map (·.val) := by
  simp [records, find_ok h]

theorem pic_ok {b : Bool} (h : bald_wasm_options.Options.pic p.opts = ok b) : (records p object).pic = b := by simp [records, h]
theorem shared_ok {b : Bool} (h : bald_wasm_options.Options.shared_memory p.opts = ok b) : (records p object).shared = b := by simp [records, h]
theorem threads_ok {b : Bool} (h : bald_wasm_options.Options.multithreaded p.opts = ok b) : (records p object).threads = b := by simp [records, h]

/-- The number of a symbol, or the global that stands for it. -/
theorem number_ok {k : Std.U8} {t : Key} {o : Option Std.U64} (h : Patcher.number p k t = ok o) :
    o.map (·.val) = if k.val ∈ [7, 13] then ((records p object).value (row t)).or ((records p object).got (row t))
      else (records p object).value (row t) := by
  unfold Patcher.number at h
  obtain ⟨x, hx, h⟩ := bind_ok_ex h
  rw [value_of hx]
  cases x with
  | some x => cases ok_inj h; simp
  | none =>
    obtain ⟨b, hb, h⟩ := bind_ok_ex h
    have : b = decide (k.val ∈ [7, 13]) := by types hb
    subst this
    split at h
    next x =>
      obtain ⟨y, hy, h⟩ := bind_ok_ex h
      rw [got_ok hy, ite_eq_left (of_decide_eq_true x)]
      cases y with
      | none => cases ok_inj h; rfl
      | some y =>
        have : (ok (some (core.convert.num.FromU64U32.from y)) : Result (Option Std.U64)) = ok o := by
          rw [← h]; simp [core.option.Option.map, Patcher.number.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32U64,
            Patcher.number.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32U64.call_once]
        cases ok_inj this
        simp
    next x => cases ok_inj h; rw [ite_eq_right (of_decide_eq_false (by simpa using x))]

theorem both {c : Prop} [Decidable c] {x : Result Bool} {b : Bool} (h : (if c then x else ok false) = ok b) : (b = true → c ∧ x = ok true) ∧ (c → x = ok b) := by
  split at h
  · exact ⟨fun e => ⟨‹_›, e ▸ h⟩, fun _ => h⟩
  · cases ok_inj h; exact ⟨nofun, fun x => absurd x ‹_›⟩

theorem not_ok {b c : Bool} (h : anyhow.__private.not Bool.Insts.Anyhow__privateNotBool b = ok c) : c = !b := by
  simpa [anyhow.__private.not, Bool.Insts.Anyhow__privateNotBool, Bool.Insts.Anyhow__privateNotBool.not, eq_comm] using h

@[simp] theorem branch_ok {α : Type} (v : α) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result α anyhow.Error) = ok (.Continue v) := rfl
@[simp] theorem branch_err {α : Type} (e : anyhow.Error) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α anyhow.Error) = ok (.Break (.Err e)) := rfl

theorem residual {α : Type} (x : core.result.Result Never anyhow.Error) (b : α) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame anyhow.Error) x ≠ ok (.Ok b) := by
  cases x with
  | Ok x => cases x
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]

theorem reachable_ok {k : Std.U8} {t : Key} {u b : Bool} (h : Patcher.reachable p k t u = ok b) :
    b = (decide (k.val ∈ [7, 13, 20]) || (!u && decide (k.val ∈ [11, 12, 17, 21, 23, 24, 25, 27])) ||
      (!u && decide (k.val ∈ [5, 16]) && (records p object).pic) || !(records p object).dynamic (row t)) := by
  unfold Patcher.reachable at h
  obtain ⟨a, ha, h⟩ := bind_ok_ex h
  have : a = decide (k.val ∈ [7, 13, 20]) := by types ha
  subst this
  have dyn : ∀ {c : Bool}, alloc.collections.btree.map.BTreeMap.contains_key core.alloc.AllocatorCloneGlobal (core.borrow.Borrow.Blanket Key)
      (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) p.dynamic_got t = ok c →
      (records p object).dynamic (row t) = c := dynamic_ok
  split at h
  next x => cases ok_inj h; simp only [x, Bool.true_or]
  next x =>
    have x : decide (k.val ∈ [7, 13, 20]) = false := by simpa using x
    rw [x]
    cases u with
    | true =>
      simp only [ite_true] at h
      obtain ⟨c, hc, h⟩ := bind_ok_ex h
      cases ok_inj h
      rw [dyn hc]; simp
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨c, hc, h⟩ := bind_ok_ex h
      have : c = decide (k.val ∈ [11, 12, 17, 21, 23, 24, 25, 27]) := by
        unfold bald_wasm_patch.bald_wasm_reloc_field.module_relative at hc
        types hc
      subst this
      split at h
      next y => cases ok_inj h; simp only [y, Bool.not_false, Bool.true_and, Bool.false_or, Bool.true_or]
      next y =>
        have y : decide (k.val ∈ [11, 12, 17, 21, 23, 24, 25, 27]) = false := by simpa using y
        rw [y]
        obtain ⟨d, hd, h⟩ := bind_ok_ex h
        have : d = decide (k.val ∈ [5, 16]) := by types hd
        subst this
        split at h
        next z =>
          obtain ⟨e, he, h⟩ := bind_ok_ex h
          rw [z, pic_ok he]
          split at h
          next w => cases ok_inj h; simp [w]
          next w =>
            obtain ⟨c, hc, h⟩ := bind_ok_ex h
            cases ok_inj h
            rw [dyn hc]; simp [w]
        next z =>
          obtain ⟨c, hc, h⟩ := bind_ok_ex h
          cases ok_inj h
          rw [dyn hc, show decide (k.val ∈ [5, 16]) = false by simpa using z]; simp

theorem loaded_ok {k : Std.U8} {t : Key} {u m : Bool} {d : Option Std.Usize} {b : Bool} (h : Patcher.loaded p k t u m d = ok (.Ok b)) :
    if k.val ∈ [2, 5, 16, 19] then
      ((records p object).pic = true → d ≠ none) ∧
      b = (d.isSome && if (records p object).pic then
        ((records p object).dynamic (row t) && !(k.val ∈ [5, 16] && !u)) || u || m ||
          (decide (k.val ∈ [2, 19]) && (((records p object).value (row t)).any fun n =>
            ((records p object).slot (row t) n).isNone || (records p object).stub n))
        else (records p object).dynamic (row t))
    else b = false := by
  unfold Patcher.loaded at h
  obtain ⟨a, ha, h⟩ := bind_ok_ex h
  have : a = decide (k.val ∈ [2, 5, 16, 19]) := by types ha
  subst this
  split at h
  next x =>
    rw [ite_eq_left (of_decide_eq_true x)]
    obtain ⟨i, hi, h⟩ := bind_ok_ex h
    obtain ⟨c, hc, h⟩ := bind_ok_ex h
    rw [pic_ok hc, dynamic_ok hi]
    cases c with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      cases i <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> cases fine h <;> cases d <;> simp
    | true =>
      simp only [ite_true] at h
      obtain ⟨e, he, h⟩ := bind_ok_ex h
      cases not_ok he
      cases d with
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.not_false, ite_true] at h
        obtain ⟨_, _, h⟩ := bind_ok_ex h
        obtain ⟨_, _, h⟩ := bind_ok_ex h
        exact (not_err h).elim
      | some d =>
        simp only [core.option.Option.is_some, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false] at h
        refine ⟨nofun, ?_⟩
        simp only [Option.isSome_some, Bool.true_and, ite_true]
        split at h
        next hu => cases fine h; simp [hu]
        next hu =>
        have hu : u = false := by simpa using hu
        split at h
        next hm => cases fine h; simp [hm]
        next hm =>
        have hm : m = false := by simpa using hm
        rw [hu, hm]
        have rest : ∀ {b}, (do
            let o ← bald_wasm_values.values.SymbolValues.get p.values t
            let o1 ← core.option.Option.copied core.marker.CopyU64 o
            let r ← core.option.Option.Insts.AnyhowContextTNever.context (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) o1
              (toStr "missing relocation value")
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let o2 ← bald_wasm_values.values.TableIndices.get p.table_ids val
              let b6 := core.option.Option.is_none o2
              if b6 then ok (core.result.Result.Ok true)
              else
                let b7 ← Patcher.is_stub p val
                ok (core.result.Result.Ok b7)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Bool (core.convert.FromSame anyhow.Error) residual :
              Result (core.result.Result Bool anyhow.Error)) = ok (.Ok b) →
            b = ((records p object).value (row t)).any fun n =>
              ((records p object).slot (row t) n).isNone || (records p object).stub n := by
          intro b h
          obtain ⟨o, ho, h1⟩ := bind_ok_ex h
          obtain ⟨o', ho', h2⟩ := bind_ok_ex h1
          clear h h1
          have : o' = o := by cases o <;> simpa [core.option.Option.copied, eq_comm] using ho'
          subst this
          obtain ⟨r, hr, h3⟩ := bind_ok_ex h2
          cases r with
          | Err e =>
            simp only [branch_err, Std.bind_ok] at h3
            exact (residual _ _ h3).elim
          | Ok v =>
          simp only [branch_ok, Std.bind_ok] at h3
          obtain ⟨s, hs, h⟩ := bind_ok_ex h3
          clear h2 h3
          have := context_ok _ hr
          subst this
          have slot : (records p object).slot (row t) v.val = s.map (·.val) := by simp [records, find_ok hs]
          rw [value_of ho]
          simp only [Option.map_some, Option.any_some, slot]
          cases s with
          | none => cases fine h; simp
          | some s =>
            simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false] at h
            obtain ⟨b', hb, h⟩ := bind_ok_ex h
            cases fine h
            simp [stub_ok hb]
        have classes : k.val ∈ [2, 19] ∨ k.val ∈ [5, 16] := by
          have := of_decide_eq_true x
          simp at this ⊢; omega
        have apart : k.val ∈ [2, 19] → k.val ∉ [5, 16] := by simp; omega
        cases i with
        | true =>
          simp only [ite_true] at h
          obtain ⟨g, hg, h⟩ := bind_ok_ex h
          have : g = decide (k.val ∈ [2, 19]) := by types hg
          subst this
          split at h
          next y => cases fine h; simp [apart (of_decide_eq_true y)]
          next y =>
            have y : k.val ∉ [2, 19] := by simpa using y
            obtain ⟨g, hg, h⟩ := bind_ok_ex h
            have : g = decide (k.val ∈ [5, 16]) := by types hg
            subst this
            rw [ite_eq_left (decide_eq_true (classes.resolve_left y))] at h
            cases fine h
            simp only [decide_eq_true (classes.resolve_left y), decide_eq_false y]; simp
        | false =>
          simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨g, hg, h⟩ := bind_ok_ex h
          have : g = decide (k.val ∈ [5, 16]) := by types hg
          subst this
          split at h
          next y =>
            cases fine h
            have : k.val ∉ [2, 19] := fun z => apart z (of_decide_eq_true y)
            simp only [decide_eq_false this]; simp
          next y =>
            have y : k.val ∉ [5, 16] := by simpa using y
            rw [rest h]
            simp only [decide_eq_true (classes.resolve_right y)]; simp
  next x => rw [ite_eq_right (of_decide_eq_false (by simpa using x))]; exact (fine h).symm

theorem undefined_ok {s : bald_wasm_object.object.Symbol} {b : Bool} (h : bald_wasm_object.object.Symbol.undefined s = ok b) :
    b = decide (s.flags.val &&& 0x10 ≠ 0) := by
  unfold bald_wasm_object.object.Symbol.undefined at h
  simp only [lift, Std.bind_ok] at h
  rw [← ok_inj h]
  rw [Bool.eq_iff_iff]
  simp [bne_iff_ne, UScalar.eq_equiv, UScalar.val_and]

theorem common_ok {s : bald_wasm_object.object.Symbol} {b : Bool} (h : bald_wasm_object.object.Symbol.common s = ok b) :
    b = decide (s.flags.val &&& 3 = 3) := by
  unfold bald_wasm_object.object.Symbol.common at h
  simp only [lift, Std.bind_ok] at h
  rw [← ok_inj h]
  simp [UScalar.eq_equiv, UScalar.val_and]

theorem absolute_ok {s : bald_wasm_object.object.Symbol} {b : Bool} (h : bald_wasm_object.object.Symbol.absolute s = ok b) :
    b = decide (s.flags.val &&& 0x200 ≠ 0) := by
  unfold bald_wasm_object.object.Symbol.absolute at h
  simp only [lift, Std.bind_ok] at h
  rw [← ok_inj h]
  rw [Bool.eq_iff_iff]
  simp [bne_iff_ne, UScalar.eq_equiv, UScalar.val_and]

theorem slice_at {α : Type} {v : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  next y e => rw [← ok_inj h]; exact e

theorem at_ok {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) : v.val[i.val]? = some x := by
  exact slice_at h


/-- The symbol that a row leads to. -/
theorem symbol_ok {t : Key} {o s} (ho : p.inputs.objects.val[t.1.val]? = some o) (hs : o.symbols.val[t.2.val]? = some s) :
    (records p object).symbol (row t) = resolved o s := by
  simp [records, symbol?, row, ho, hs]

theorem storage_ok {t : Key} {a b c : Bool} (h : Patcher.storage p t = ok (a, b, c)) :
    a = ((records p object).symbol (row t)).missing ∧ b = ((records p object).symbol (row t)).placed ∧
      c = ((records p object).symbol (row t)).threadLocal := by
  unfold Patcher.storage at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  have : v = p.inputs.objects := by simpa [bald_wasm_object.numbering.FinalInputs.impl.objects, eq_comm] using hv
  subst this
  obtain ⟨o, ho, h⟩ := bind_ok_ex h
  obtain ⟨s, hs, h⟩ := bind_ok_ex h
  rw [symbol_ok (at_ok ho) (at_ok hs)]
  split at h
  next k =>
    have k : s.kind.val ≠ 1 := by simpa [UScalar.eq_equiv] using k
    simp [UScalar.eq_equiv, k] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [resolved, k]
  next k =>
    have k : s.kind.val = 1 := by simpa [UScalar.eq_equiv] using k
    obtain ⟨u, hu, h⟩ := bind_ok_ex h
    cases undefined_ok hu
    split at h
    next u =>
      simp [UScalar.eq_equiv, k] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [resolved, k, of_decide_eq_true u]
    next u =>
      have u : s.flags.val &&& 0x10 = 0 := by simpa using u
      obtain ⟨m, hm, h⟩ := bind_ok_ex h
      cases common_ok hm
      split at h
      next m =>
        simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [resolved, k, u, of_decide_eq_true m]
      next m =>
        have m : s.flags.val &&& 3 ≠ 3 := by simpa using m
        obtain ⟨q, hq, h⟩ := bind_ok_ex h
        cases absolute_ok hq
        split at h
        next q =>
          simp at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp [resolved, k, u, m, of_decide_eq_true q]
        next q =>
          have q : s.flags.val &&& 0x200 = 0 := by simpa using q
          simp only [lift, Std.bind_ok] at h
          obtain ⟨x, hx, h⟩ := bind_ok_ex h
          simp at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have := at_ok hx
          have wide : (UScalar.cast .Usize s.index).val = s.index.val := by simp
          rw [wide] at this
          simp [resolved, k, u, m, q, this]

theorem place_ok {oi off : Std.Usize} {d : Option Std.Usize} {v : Std.U64} (h : Patcher.place p oi d off = ok (.Ok v)) :
    ∃ s a, d = some s ∧ (records p object).address oi.val s.val = some a ∧ v.val = a+off.val := by
  unfold Patcher.place at h
  obtain ⟨r, hr, h1⟩ := bind_ok_ex h
  cases r with
  | Err e => simp only [branch_err, Std.bind_ok] at h1; exact (residual _ _ h1).elim
  | Ok s =>
  cases context_ok _ hr
  simp only [branch_ok, Std.bind_ok] at h1
  obtain ⟨x, hx, h2⟩ := bind_ok_ex h1
  obtain ⟨o, ho, h3⟩ := bind_ok_ex h2
  obtain ⟨r, hr, h4⟩ := bind_ok_ex h3
  cases r with
  | Err e => simp only [branch_err, Std.bind_ok] at h4; exact (residual _ _ h4).elim
  | Ok a =>
  cases context_ok _ hr
  simp only [branch_ok, Std.bind_ok, lift] at h4
  refine ⟨s, a.val, rfl, ?_, ?_⟩
  · simp [records, find, hx, ho]
  · have sum := context_ok _ h4
    have := Std.U64.checked_add_bv_spec a (UScalar.cast .U64 off)
    rw [sum] at this
    have wide : (UScalar.cast .U64 off).val = off.val := by simp
    rw [← wide]
    exact this.2.1

theorem role_types {k : Nat} {f role} (known : field? k = some (f, role)) :
    (role = .fromThread ↔ k ∈ [21, 25]) ∧ (role = .fromHere ↔ k ∈ [23, 27]) := by
  unfold field? at known
  split at known <;> cases known <;> decide

/-- Sums stay far below what 128 bits hold, so both overflow modes agree. -/
theorem plus_ok {x y z : Std.I128} (lo : -2^100 ≤ x.val ∧ -2^100 ≤ y.val) (hi : x.val < 2^100 ∧ y.val < 2^100)
    (h : x + y = ok z ∨ lift (Std.I128.wrapping_add x y) = ok z) : z.val = x.val+y.val := by
  have a : IScalar.min .I128 ≤ x.val+y.val := by rw [IScalar.min]; change -(2 : Int)^127 ≤ _; omega
  have b : x.val+y.val ≤ IScalar.max .I128 := by rw [IScalar.max]; change _ ≤ (2 : Int)^127-1; omega
  obtain ⟨w, run, v⟩ := Straight.result (IScalar.add_spec a b)
  have made := Straight.addI x y a b
  rw [run] at made
  rcases h with h | h
  · rw [run] at h; rw [← ok_inj h, v]
  · have : (w : Std.I128) = Std.I128.wrapping_add x y := ok_inj made
    simp only [lift] at h
    rw [← ok_inj h, ← this, v]

theorem minus_ok {x y z : Std.I128} (lo : -2^100 ≤ x.val ∧ -2^100 ≤ y.val) (hi : x.val < 2^100 ∧ y.val < 2^100)
    (h : x - y = ok z ∨ lift (Std.I128.wrapping_sub x y) = ok z) : z.val = x.val-y.val := by
  have a : IScalar.min .I128 ≤ x.val-y.val := by rw [IScalar.min]; change -(2 : Int)^127 ≤ _; omega
  have b : x.val-y.val ≤ IScalar.max .I128 := by rw [IScalar.max]; change _ ≤ (2 : Int)^127-1; omega
  obtain ⟨w, run, v⟩ := Straight.result (IScalar.sub_spec a b)
  rcases h with h | h
  · rw [run] at h; rw [← ok_inj h, v]
  · simp only [lift] at h
    rw [← ok_inj h, Std.I128.wrapping_sub_val_eq]
    exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Sums of numbers with 64 bits have room in 128. -/
theorem small128 (x : Std.U64) : (core.convert.num.FromI128U64.from x).val = x.val := by simp

theorem base_ok {oi : Std.Usize} {r : bald_wasm_object.object.Reloc} {d : Option Std.Usize} {tls : Bool} {b : Std.I128} {f role}
    (known : field? r.kind.val = some (f, role)) (mem : role ∈ [.address, .fromBase, .fromThread, .fromHere])
    (h : Patcher.base p oi r d tls = ok (.Ok b)) :
    (records p object).base role oi.val (d.map (·.val)) r.offset.val tls = some b.val ∧ 0 ≤ b.val ∧ b.val < 2^66 := by
  obtain ⟨k, offset, i, addend⟩ := r
  dsimp only at known h ⊢
  obtain ⟨thread, here_⟩ := role_types known
  have small : ∀ x : Std.U64, x.val < 2^64 := fun x => x.hBounds
  unfold Patcher.base at h
  dsimp only at h
  obtain ⟨g, hg, h1⟩ := bind_ok_ex h
  have : g = decide (k.val ∈ [21, 25]) := by types hg
  subst this
  split at h1
  next x =>
    have role_ := thread.mpr (of_decide_eq_true x)
    subst role_
    simp only [lift, Std.bind_ok] at h1
    cases fine h1
    refine ⟨?_, ?_, ?_⟩
    · simp [Records.base, records]
    · simp
    · have := small p.tls_base; rw [small128]; omega
  next x =>
    have other : role ≠ .fromThread := fun e => by simpa using x (decide_eq_true (thread.mp e))
    obtain ⟨block, hb, h2⟩ := bind_ok_ex h1
    have value : block.val = if tls && (records p object).shared then ((records p object).tlsBase : Int) else 0 := by
      split at hb
      next t =>
        obtain ⟨c, hc, hb⟩ := bind_ok_ex hb
        rw [shared_ok hc, t]
        cases c <;> (cases ok_inj hb; simp [records])
      next t => cases ok_inj hb; simp [show tls = false by simpa using t]
    have range : 0 ≤ block.val ∧ block.val < 2^64 := by
      have := small p.tls_base
      rw [value]; split
      · simp only [records]; omega
      · omega
    obtain ⟨g, hg, h3⟩ := bind_ok_ex h2
    have : g = decide (k.val ∈ [23, 27]) := by types hg
    subst this
    split at h3
    next y =>
      have role_ := here_.mpr (of_decide_eq_true y)
      subst role_
      obtain ⟨q, hq, h4⟩ := bind_ok_ex h3
      cases q with
      | Err e => simp only [branch_err, Std.bind_ok] at h4; exact (residual _ _ h4).elim
      | Ok v =>
      obtain ⟨s, a, rfl, ha, hv⟩ := place_ok (object := object) hq
      simp only [branch_ok, Std.bind_ok] at h4
      obtain ⟨vi, hvi, h4⟩ := bind_ok_ex h4
      cases lift_inj hvi
      obtain ⟨z, hz, h5⟩ := bind_ok_ex h4
      cases fine h5
      have := small v
      have sum := plus_ok (x := block) (y := core.convert.num.FromI128U64.from v) (by rw [small128]; omega) (by rw [small128]; omega) (by first | exact .inl hz | exact .inr hz)
      rw [small128] at sum
      refine ⟨?_, by omega, by omega⟩
      have from_ : ∀ (R : Records) o s off tl, R.base .fromHere o (some s) off tl =
          (R.address o s).bind fun place => some ((if tl && R.shared then (R.tlsBase : Int) else 0)+place+off) := fun _ _ _ _ _ => rfl
      rw [Option.map_some, from_, ha, sum, value, hv]
      simp only [Option.bind_some, Option.some.injEq]
      push_cast
      omega
    next y =>
      have : role ≠ .fromHere := fun e => by simpa using y (decide_eq_true (here_.mp e))
      cases fine h3
      refine ⟨?_, by omega, by omega⟩
      rw [value]
      cases role <;> first | rfl | exact absurd rfl other | exact absurd rfl this

theorem range_ok {k : Std.U8} {f role} {wide : Bool} {limit w : Std.U64} {n : Std.I128}
    (known : field? k.val = some (f, role)) (mem : role ∈ [.address, .fromBase, .fromThread, .fromHere])
    (top : WasmField.Limit wide limit) (r : Records) (same : r.limit = limit.val)
    (h : bald_wasm_patch.bald_wasm_reloc_field.address k n limit = ok (some w)) :
    r.inRange f role n.val = true ∧ Low w n.val := by
  change _root_.bald_wasm_reloc_field.address k n limit = _ at h
  obtain ⟨rule, hr, mr⟩ : ∃ rule, WasmLink.rule k.val = some rule ∧ WasmField.Memory rule := by
    generalize k.val = m at known
    unfold field? at known
    split at known <;> cases known <;> first | exact ⟨_, rfl, by decide⟩ | exact absurd mem (by decide)
  obtain ⟨v, hv, e⟩ := WasmField.address_ok n hr mr top
  rw [h] at e
  have e := ok_inj e
  split at e
  next fits =>
    cases Option.some.inj e
    refine ⟨?_, hv⟩
    clear h e hv
    obtain ⟨fits, most⟩ := fits
    unfold Records.inRange
    rw [same]
    unfold WasmField.Limit at top
    generalize k.val = m at known hr most
    generalize n.val = n at fits most ⊢
    generalize limit.val = l at top most ⊢
    unfold field? at known
    split at known <;> cases known <;> first
      | exact absurd mem (by decide)
      | (cases hr
         cases wide <;>
           simp [WasmLink.Rule.fits, WasmLink.Field.number, WasmLink.wrap, WasmLink.Field.bits, WasmLink.uleb32,
             WasmLink.sleb32, WasmLink.u32, WasmLink.s32, WasmLink.uleb64, WasmLink.sleb64, WasmLink.u64, WasmLink.s64, top] at fits most ⊢ <;>
           omega)
  · cases e

theorem fixed_ok {t : Key} {b : Bool} (h : Patcher.fixed p t = ok b) : b = ((records p object).symbol (row t)).absolute := by
  unfold Patcher.fixed at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  have : v = p.inputs.objects := by simpa [bald_wasm_object.numbering.FinalInputs.impl.objects, eq_comm] using hv
  subst this
  obtain ⟨o, ho, h⟩ := bind_ok_ex h
  obtain ⟨s, hs, h⟩ := bind_ok_ex h
  rw [symbol_ok (at_ok ho) (at_ok hs)]
  split at h
  next k => rw [absolute_ok h]; simp [resolved, show s.kind.val = 1 by simpa [UScalar.eq_equiv] using k]
  next k => cases ok_inj h; simp [resolved, show s.kind.val ≠ 1 by simpa [UScalar.eq_equiv] using k]

/-- Only variables in segments are `placed`. -/
theorem absolute_apart (t : Key) (h : ((records p object).symbol (row t)).absolute = true) : ((records p object).symbol (row t)).placed = false := by
  simp only [records] at h ⊢
  cases found : symbol? p (row t) with
  | none => rfl
  | some x =>
    simp only [found, Option.map_some, Option.getD_some, resolved, decide_eq_true_eq] at h ⊢
    exact decide_eq_false fun y => h.2 y.2.2.2

theorem moves_ok {k : Std.U8} {b : Bool} {f role} (known : field? k.val = some (f, role)) (mem : role ∈ [.address, .fromBase, .fromThread, .fromHere])
    (h : bald_wasm_patch.bald_wasm_reloc_field.module_relative k = ok b) : b = decide (role ≠ .address) := by
  unfold bald_wasm_patch.bald_wasm_reloc_field.module_relative at h
  have : b = decide (k.val ∈ [11, 12, 17, 21, 23, 24, 25, 27]) := by types h
  rw [this]
  generalize k.val = m at known
  unfold field? at known
  split at known <;> cases known <;> first | decide | exact absurd mem (by decide)

/-- Addresses. In custom sections (`debug`) a thread-local variable has one, like any other. -/
theorem address_any {oi : Std.Usize} {r : bald_wasm_object.object.Reloc} {t : Key} {n w : Std.U64} {d : Option Std.Usize} {f role} {wide debug : Bool}
    (known : field? r.kind.val = some (f, role)) (mem : role ∈ [.address, .fromBase, .fromThread, .fromHere])
    (top : WasmField.Limit wide p.address_limit) (h : Patcher.address p oi r t n d debug = ok (.Ok w)) :
    let R := records p object
    let s := R.symbol (row t)
    ∃ m, (if s.missing then some (n.val : Int)
      else if role ≠ .address ∧ R.pic = true ∧ s.absolute = true ∧ debug = false then none
      else if role = .fromThread ∧ R.threads = true ∧ s.placed = true ∧ s.threadLocal = false ∧ debug = false then none
      else (R.base role oi.val (d.map (·.val)) r.offset.val (s.threadLocal && !debug)).bind fun base =>
        if R.inRange f role (n.val+r.addend.val-base) then some (n.val+r.addend.val-base) else none) = some m ∧ Low w m := by
  intro R s
  have small : ∀ x : Std.U64, x.val < 2^64 := fun x => x.hBounds
  have thread := (role_types known).1
  unfold Patcher.address at h
  obtain ⟨⟨a, b, c⟩, hs, h1⟩ := bind_ok_ex h
  obtain ⟨ha, hb, hc⟩ := storage_ok (object := object) hs
  change a = s.missing at ha; change b = s.placed at hb; change c = s.threadLocal at hc
  rw [← ha, ← hb, ← hc]
  change (if a = true then _ else _) = _ at h1
  split at h1
  next x => cases fine h1; exact ⟨_, by simp [x], low_nat _⟩
  next x =>
  rw [ite_eq_right x]
  obtain ⟨g, hg, h1⟩ := bind_ok_ex h1
  obtain ⟨out, hout, h2⟩ := bind_ok_ex h1
  have quiet : out = false → ¬(role = .fromThread ∧ R.threads = true ∧ b = true ∧ c = false ∧ debug = false) := by
    rintro rfl ⟨rt, threads, rfl, rfl, rfl⟩
    have : g = true := by
      generalize r.kind = k at hg thread
      have : g = decide (k.val ∈ [21, 25]) := by types hg
      rw [this]; exact decide_eq_true (thread.mp rt)
    subst this
    simp only [ite_true, Bool.false_eq_true, ite_false] at hout
    rw [threads_ok (object := object) hout] at threads
    cases threads
  cases out with
  | true =>
    simp only [ite_true] at h2
    obtain ⟨_, _, h2⟩ := bind_ok_ex h2
    exact (not_err h2).elim
  | false =>
  simp only [Bool.false_eq_true, ite_false] at h2
  obtain ⟨apart, hap, h2⟩ := bind_ok_ex h2
  have moves : apart = false → ¬(role ≠ .address ∧ R.pic = true ∧ s.absolute = true ∧ debug = false) := by
    rintro rfl ⟨other, pic, absolute, rfl⟩
    have away : b = false := hb.trans (absolute_apart t absolute)
    simp only [away, Bool.false_eq_true, ite_false] at hap
    obtain ⟨b1, h1, hap⟩ := bind_ok_ex hap
    cases (pic_ok (object := object) h1).symm.trans pic
    simp only [ite_true] at hap
    obtain ⟨b2, h2, hap⟩ := bind_ok_ex hap
    cases (moves_ok known mem h2).trans (decide_eq_true other)
    simp only [ite_true] at hap
    have := (fixed_ok (object := object) hap).trans absolute
    cases this
  cases apart with
  | true =>
    simp only [ite_true] at h2
    obtain ⟨_, _, h2⟩ := bind_ok_ex h2
    exact (not_err h2).elim
  | false =>
  rw [ite_eq_right (moves rfl), ite_eq_right (quiet rfl)]
  simp only [Bool.false_eq_true, ite_false] at h2
  obtain ⟨vi, hvi, h2⟩ := bind_ok_ex h2
  cases lift_inj hvi
  obtain ⟨ai, hai, h2⟩ := bind_ok_ex h2
  cases lift_inj hai
  obtain ⟨sum, hsum, h3⟩ := bind_ok_ex h2
  obtain ⟨tls, htls, h4⟩ := bind_ok_ex h3
  have : tls = (c && !debug) := by cases c <;> cases debug <;> (cases ok_inj htls; simp)
  subst this
  obtain ⟨q, hq, h5⟩ := bind_ok_ex h4
  cases q with
  | Err e => simp only [branch_err, Std.bind_ok] at h5; exact (residual _ _ h5).elim
  | Ok base =>
  simp only [branch_ok, Std.bind_ok] at h5
  obtain ⟨number, hn, h6⟩ := bind_ok_ex h5
  obtain ⟨o, ho, h7⟩ := bind_ok_ex h6
  cases context_ok _ h7
  obtain ⟨hb, lo, hi⟩ := base_ok (object := object) known mem hq
  have sn := small n
  have wideA : (core.convert.num.FromI128I64.from r.addend).val = r.addend.val := BitVec.toInt_signExtend_of_le (by decide)
  have ab : -2^63 ≤ r.addend.val ∧ r.addend.val < 2^63 := by have := r.addend.hBounds; constructor <;> scalar_tac
  have s1 := plus_ok (x := core.convert.num.FromI128U64.from n) (y := core.convert.num.FromI128I64.from r.addend) (by rw [small128, wideA]; omega) (by rw [small128, wideA]; omega) (by first | exact .inl hsum | exact .inr hsum)
  rw [small128, wideA] at s1
  have s2 := minus_ok (x := sum) (y := base) (by omega) (by omega) (by first | exact .inl hn | exact .inr hn)
  obtain ⟨inside, low⟩ := range_ok known mem top R rfl ho
  rw [s2, s1] at inside low
  refine ⟨_, ?_, low⟩
  rw [show R.base _ _ _ _ _ = _ from hb]
  simp only [Option.bind_some, inside, ite_true]

theorem address_ok {oi : Std.Usize} {r : bald_wasm_object.object.Reloc} {t : Key} {n w : Std.U64} {d : Option Std.Usize} {f role} {wide : Bool}
    (known : field? r.kind.val = some (f, role)) (mem : role ∈ [.address, .fromBase, .fromThread, .fromHere])
    (top : WasmField.Limit wide p.address_limit) (h : Patcher.address p oi r t n d false = ok (.Ok w)) :
    let R := records p object
    let s := R.symbol (row t)
    ∃ m, (if s.missing then some (n.val : Int)
      else if role ≠ .address ∧ R.pic = true ∧ s.absolute = true then none
      else if role = .fromThread ∧ R.threads = true ∧ s.placed = true ∧ s.threadLocal = false then none
      else (R.base role oi.val (d.map (·.val)) r.offset.val s.threadLocal).bind fun base =>
        if R.inRange f role (n.val+r.addend.val-base) then some (n.val+r.addend.val-base) else none) = some m ∧ Low w m := by
  simpa only [Bool.not_false, Bool.and_true, and_true] using address_any (object := object) known mem top h

#print axioms slot_ok
#print axioms reachable_ok
#print axioms address_ok

end WasmPatch
