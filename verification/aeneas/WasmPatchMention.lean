import WasmPatchLoop
import WasmLinkMentions
import WasmCustomNames

/-! `Patcher::mention` computes `Records.mention`, and `Patcher::mentions` writes the number of each field over it. So the custom sections
that Bald fills in are those that stage `Customs` of the WebAssembly claim wants, if the tables of the patcher mean what `Records.Tells` says. -/
open Aeneas Aeneas.Std Result bald_wasm_patch WasmLink.Meaning
namespace WasmPatch
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ] {p : Patcher} {object : Nat → Nat} {code : bald_wasm_compress.compress.locations.Locations}

/-- The relocation record with these numbers. -/
def record (fx : WasmLink.Fixup) : Reloc :=
  ⟨⟨BitVec.ofNat _ fx.kind⟩, index fx.offset, ⟨BitVec.ofNat _ (match fx.target with | .type n => n | .symbol n => n)⟩, ⟨BitVec.ofInt _ fx.addend⟩⟩

@[simp] theorem record_fixup (r : Reloc) : record (fixup r) = r := by
  obtain ⟨k, off, i, a⟩ := r
  have hk : (⟨BitVec.ofNat _ k.val⟩ : Std.U8) = k := by
    apply UScalar.eq_of_val_eq
    show (BitVec.ofNat _ k.val).toNat = k.val
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt k.hBounds
  have hi : (⟨BitVec.ofNat _ i.val⟩ : Std.U32) = i := by
    apply UScalar.eq_of_val_eq
    show (BitVec.ofNat _ i.val).toNat = i.val
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt i.hBounds
  have ha : (⟨BitVec.ofInt _ a.val⟩ : Std.I64) = a := by
    cases a with | mk bv => exact congrArg IScalar.mk (BitVec.ofInt_toInt)
  unfold record fixup
  dsimp only
  split <;> rename_i h <;> split at h <;> cases h <;> simp [hk, hi, ha]

/-- The offset of a body in the code section, plus an addend. -/
def bodyOffset (p : Patcher) (code : bald_wasm_compress.compress.locations.Locations) (t : Key) (a : Std.I64) : Result (Option Std.U64) := do
  let b ← Patcher.body p t code
  match b with
  | none => ok none
  | some v =>
    let x ← bald_wasm_compress.compress.locations.View.relocation_address v a
    match x with
    | .Ok w => ok (some w)
    | .Err _ => ok none

/-- What the patcher looks up for custom sections. -/
def lookups (p : Patcher) (code : bald_wasm_compress.compress.locations.Locations) : Mentions where
  body t a := (find (bodyOffset p code (key t) ⟨BitVec.ofInt _ a⟩)).map (·.val)
  part o fx := (find (Patcher.section_offset p (index o) (record fx))).map (·.val)
  emitted t := (find (Patcher.emitted_value p (key t))).map (·.val)
  named t := ((symbol? p t).bind fun x => find (Patcher.named_global p x.2)).map (·.val)
  threadLocal t := (symbol? p t).any fun x => x.2.kind.val = 1 && x.2.flags.val &&& 0x100 ≠ 0 && !decide (x.2.flags.val &&& 0x10 ≠ 0)
  block := p.tls_debug

/-- What a field gets for something that is not in the module. -/
def instead (t : Tombstone) (addend : Int) : Int :=
  match t with
  | .Addend => addend
  | .MinusOne => -1
  | .MinusTwo => -2

theorem same_addend (a : Std.I64) : (⟨BitVec.ofInt _ a.val⟩ : Std.I64) = a := by
  cases a with | mk bv => exact congrArg IScalar.mk (BitVec.ofInt_toInt)

theorem instead_ok {t : Tombstone} {r : Reloc} {o : Option Std.U64} {w : Std.U64}
    (h : core.option.Option.unwrap_or_else Patcher.mention.closure.Insts.CoreOpsFunctionFnOnceTupleU64 o (t, r) = ok w) :
    Low w (((o.map (·.val)).map Int.ofNat).getD (instead t r.addend.val)) := by
  cases o with
  | some x => cases ok_inj h; exact low_nat _
  | none =>
    change Patcher.mention.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once (t, r) () = _ at h
    unfold Patcher.mention.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once at h
    simp only [lift, Std.bind_ok] at h
    cases t with
    | Addend =>
      cases ok_inj h
      show ((BitVec.signExtend 64 r.addend.bv).toNat : Int) = r.addend.bv.toInt % 2^64
      rw [BitVec.signExtend_eq, BitVec.toInt_eq_toNat_cond]
      have := r.addend.bv.isLt
      split <;> omega
    | MinusOne => cases ok_inj h; show ((core.num.U64.MAX).val : Int) = (-1) % 2^64; rfl
    | MinusTwo =>
      have : w = 18446744073709551614#u64 := by
        first
          | exact (ok_inj h).symm
          | (have : (core.num.U64.MAX - 1#u64 : Result Std.U64) = ok 18446744073709551614#u64 := by decide
             exact ok_inj (h.symm.trans this))
      subst this
      show ((18446744073709551614#u64 : Std.U64).val : Int) = (-2) % 2^64
      simp

/-- The table entry of a function. One without an entry has none to mention. -/
theorem slot_any {k : Std.U8} {t : Key} {n w : Std.U64} (kind : k.val ∈ [2, 19]) (run : Patcher.slot p k n true = ok (.Ok w)) :
    Low w (if (records p object).stub n.val then 0 else (((records p object).slot (row t) n.val).getD 0 : Nat)) := by
  have make : ∀ s v, bald_wasm_patch.bald_wasm_reloc_field.slot k s p.opts.module.table_base = ok v → v = s := by
    intro s v h
    unfold bald_wasm_patch.bald_wasm_reloc_field.slot at h
    obtain ⟨b, hb, h⟩ := bind_ok_ex h
    have : b = decide (k.val ∈ [12, 24]) := by types hb
    subst this
    rw [ite_eq_right (by simp at kind ⊢; omega)] at h
    exact (ok_inj h).symm
  unfold Patcher.slot at run
  obtain ⟨b, hb, run⟩ := bind_ok_ex run
  rw [stub_ok hb]
  split at run
  next stub =>
    obtain ⟨v, hv, run⟩ := bind_ok_ex run
    cases fine run
    cases make _ _ hv
    simp only [stub, ite_true]
    exact low_nat 0#u64
  next stub =>
    obtain ⟨o, ho, run⟩ := bind_ok_ex run
    have found : (records p object).slot (row t) n.val = o.map (·.val) := by simp [records, find_ok ho]
    rw [ite_eq_right stub, found]
    cases o with
    | none =>
      simp only [ite_true] at run
      obtain ⟨v, hv, run⟩ := bind_ok_ex run
      cases fine run
      cases make _ _ hv
      exact low_nat 0#u64
    | some s =>
      obtain ⟨v, hv, run⟩ := bind_ok_ex run
      cases fine run
      cases make _ _ hv
      exact low_nat _

/-- What a symbol's number becomes, but for thread-local variables. -/
theorem adjusted_any {oi : Std.Usize} {r : Reloc} {t : Key} {n w : Std.U64} {wide : Bool}
    (mem : r.kind.val ∈ [2, 5, 13, 16, 19, 26]) (top : WasmField.Limit wide p.address_limit)
    (h : Patcher.adjusted p oi r t n none true = ok (.Ok w)) :
    Low w (if r.kind.val ∈ [2, 19] then if (records p object).stub n.val then 0 else (((records p object).slot (row t) n.val).getD 0 : Nat)
      else if r.kind.val ∈ [5, 16] then if ((records p object).symbol (row t)).missing then (n.val : Int) else n.val+r.addend.val
      else if r.kind.val = 13 then (((records p object).got (row t)).getD n.val : Nat)
      else n.val) := by
  have address : ∀ {f}, field? r.kind.val = some (f, .address) → Patcher.address p oi r t n none true = ok (.Ok w) →
      Low w (if ((records p object).symbol (row t)).missing then (n.val : Int) else n.val+r.addend.val) := by
    intro f known run
    obtain ⟨m, hm, low⟩ := address_any (object := object) known (by simp) top run
    split at hm
    next miss => cases hm; rw [ite_eq_left miss]; exact low
    next miss =>
      rw [ite_eq_right miss]
      simp only [ne_eq, not_true_eq_false, Bool.not_true, Bool.and_false, reduceCtorEq, false_and, ite_false, Records.base, Bool.false_and, Bool.false_eq_true,
        Option.bind_some, Int.sub_zero] at hm
      split at hm <;> cases hm
      exact low
  obtain ⟨k, off, ix, add⟩ := r
  dsimp only at mem h address ⊢
  unfold Patcher.adjusted at h
  dsimp only at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with e | e | e | e | e | e
  · obtain rfl : k = 2#u8 := WasmField.literal e
    exact slot_any (by decide) h
  · obtain rfl : k = 5#u8 := WasmField.literal e
    exact address rfl h
  · obtain rfl : k = 13#u8 := WasmField.literal e
    obtain ⟨o, ho, h⟩ := bind_ok_ex h
    obtain ⟨i, hi, h⟩ := bind_ok_ex h
    cases fine h
    have := map_or_ok hi
    have got := got_ok (object := object) ho
    show Low _ (((records p object).got (row t)).getD n.val : Nat)
    rw [got, ← this]
    exact low_nat _
  · obtain rfl : k = 16#u8 := WasmField.literal e
    exact address rfl h
  · obtain rfl : k = 19#u8 := WasmField.literal e
    exact slot_any (by decide) h
  · obtain rfl : k = 26#u8 := WasmField.literal e
    cases fine h
    exact low_nat _

/-- The offset of a thread-local variable in its block. -/
theorem located_ok {oi : Std.Usize} {r : Reloc} {t : Key} {n : Std.U64} {o : Option Std.U64} {wide : Bool} {ob s}
    (mem : r.kind.val ∈ [2, 5, 13, 16, 19, 26]) (top : WasmField.Limit wide p.address_limit) (sym : symbol? p (row t) = some (ob, s))
    (h : (do
      let r1 ← Patcher.adjusted p oi r t n none true
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let from_block : Bool ←
          if p.tls_debug
          then
            do
            let b1 : Bool ←
              if 3#u8 <= r.kind
              then
                if r.kind <= 5#u8
                then ok true
                else
                  if 14#u8 <= r.kind
                  then if r.kind <= 16#u8
                       then ok true
                       else ok false
                  else ok false
              else
                if 14#u8 <= r.kind
                then if r.kind <= 16#u8
                     then ok true
                     else ok false
                else ok false
            if b1
            then
              if s.kind = 1#u8
              then
                let i2 ← lift (s.flags &&& 256#u32)
                if i2 != 0#u32
                then
                  let b2 ← bald_wasm_object.object.Symbol.undefined s
                  ok (¬ b2)
                else ok false
              else ok false
            else ok false
          else ok false
        if from_block
        then
          let val1 ← lift (core.num.U64.wrapping_sub val p.tls_base)
          ok (core.result.Result.Ok (some val1))
        else ok (core.result.Result.Ok (some val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option Std.U64) (core.convert.FromSame anyhow.Error) residual) = ok (.Ok o)) :
    ∃ w, o = some w ∧ Low w ((records p object).mentioned (lookups p code) (row t) r.kind.val n.val r.addend.val) := by
  obtain ⟨q, hq, h⟩ := bind_ok_ex h
  cases q with
  | Err e => simp only [branch_err, Std.bind_ok] at h; exact (residual _ _ h).elim
  | Ok v =>
  simp only [branch_ok, Std.bind_ok] at h
  have low := adjusted_any (object := object) mem top hq
  obtain ⟨b, hb, h⟩ := bind_ok_ex h
  have local_ : (lookups p code).threadLocal (row t) = (s.kind.val = 1 && s.flags.val &&& 0x100 ≠ 0 && !decide (s.flags.val &&& 0x10 ≠ 0)) := by
    simp [lookups, sym]
  have inside : b = (p.tls_debug && decide (r.kind.val ∈ [5, 16]) && (lookups p code).threadLocal (row t)) := by
    rw [local_]
    split at hb
    next debug =>
      rw [debug]
      obtain ⟨b1, hb1, hb⟩ := bind_ok_ex hb
      have : b1 = decide (r.kind.val ∈ [5, 16]) := by
        simp only [UScalar.le_equiv] at hb1
        have three : (3#u8 : Std.U8).val = 3 := rfl
        have five : (5#u8 : Std.U8).val = 5 := rfl
        have low : (14#u8 : Std.U8).val = 14 := rfl
        have high : (16#u8 : Std.U8).val = 16 := rfl
        rw [three, five, low, high] at hb1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        repeat' split at hb1
        all_goals
          cases ok_inj hb1
          symm
          first | (apply decide_eq_true; omega) | (apply decide_eq_false; omega)
      subst this
      split at hb
      next k =>
        rw [k]
        split at hb
        next one =>
          have one : s.kind.val = 1 := by simpa [UScalar.eq_equiv] using one
          simp only [lift, Std.bind_ok] at hb
          split at hb
          next flag =>
            have flag : s.flags.val &&& 0x100 ≠ 0 := by simpa [bne_iff_ne, UScalar.eq_equiv, UScalar.val_and] using flag
            obtain ⟨u, hu, hb⟩ := bind_ok_ex hb
            cases undefined_ok hu
            rw [← ok_inj hb]
            simp [one, flag]
          next flag =>
            have flag : s.flags.val &&& 0x100 = 0 := by simpa [bne_iff_ne, UScalar.eq_equiv, UScalar.val_and] using flag
            rw [← ok_inj hb]
            simp [flag]
        next one =>
          have one : s.kind.val ≠ 1 := by simpa [UScalar.eq_equiv] using one
          rw [← ok_inj hb]
          simp [one]
      next k =>
        rw [← ok_inj hb, Bool.eq_false_iff.mpr k]
        rfl
    next debug =>
      rw [← ok_inj hb]
      simp [debug]
  have block : (lookups p code).block = p.tls_debug := rfl
  have base : (records p object).tlsBase = p.tls_base.val := rfl
  unfold Records.mentioned
  rw [block]
  clear hb hq local_
  subst inside
  by_cases k : r.kind.val ∈ [5, 16]
  · have k2 : r.kind.val ∉ [2, 19] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at k ⊢; omega
    rw [ite_eq_right k2, ite_eq_left k] at low ⊢
    simp only [decide_eq_true k, Bool.and_true] at h
    cases own : p.tls_debug && (lookups p code).threadLocal (row t) with
    | false =>
      rw [own] at h
      simp only [Bool.false_eq_true, ite_false] at h
      cases fine h
      exact ⟨v, rfl, by simpa using low⟩
    | true =>
      rw [own] at h
      simp only [ite_true, lift, Std.bind_ok] at h
      cases fine h
      refine ⟨_, rfl, ?_⟩
      unfold Low at low ⊢
      rw [core.num.U64.wrapping_sub_val_eq, base]
      have := v.hBounds
      have := p.tls_base.hBounds
      simp only [ite_true]
      generalize (if ((records p object).symbol (row t)).missing = true then (n.val : Int) else n.val+r.addend.val) = m at low ⊢
      scalar_tac
  · simp only [decide_eq_false k, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false] at h
    cases fine h
    refine ⟨v, rfl, ?_⟩
    rw [ite_eq_right k] at low ⊢
    exact low

theorem mentioned_ok {oi : Std.Usize} {r : Reloc} {t : Key} {o : Option Std.U64} {wide : Bool}
    (mem : r.kind.val ∈ [2, 5, 13, 16, 19, 26]) (top : WasmField.Limit wide p.address_limit)
    (h : Patcher.mentioned p oi r t = ok (.Ok o)) :
    match (records p object).seen (lookups p code) (row t) with
    | none => o.map (·.val) = (lookups p code).named (row t)
    | some n => ∃ w, o = some w ∧ Low w ((records p object).mentioned (lookups p code) (row t) r.kind.val n r.addend.val) := by
  unfold Patcher.mentioned at h
  obtain ⟨os, hos, h⟩ := bind_ok_ex h
  have : os = p.inputs.objects := by simpa [bald_wasm_object.numbering.FinalInputs.impl.objects, eq_comm] using hos
  subst this
  obtain ⟨ob, ho, h⟩ := bind_ok_ex h
  obtain ⟨s, hs, h⟩ := bind_ok_ex h
  obtain ⟨g, hg, h⟩ := bind_ok_ex h
  have : g = decide (r.kind.val ∈ [21, 25]) := by
    generalize r.kind = k at hg
    types hg
  subst this
  rw [decide_eq_false (by simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢; omega)] at h
  simp only [Bool.false_eq_true, ite_false] at h
  have sym : symbol? p (row t) = some (ob, s) := by simp [symbol?, row, at_ok ho, at_ok hs]
  obtain ⟨o1, h1, h⟩ := bind_ok_ex h
  have value := value_of (object := object) h1
  cases o1 with
  | some n =>
    have seen : (records p object).seen (lookups p code) (row t) = some n.val := by simp [Records.seen, value]
    rw [seen]
    exact located_ok mem top sym h
  | none =>
    obtain ⟨o2, h2, h⟩ := bind_ok_ex h
    have emitted : (lookups p code).emitted (row t) = o2.map (·.val) := by simp [lookups, find_ok h2]
    have seen : (records p object).seen (lookups p code) (row t) = o2.map (·.val) := by simp [Records.seen, value, emitted]
    rw [seen]
    cases o2 with
    | some n => exact located_ok mem top sym h
    | none =>
      obtain ⟨o3, h3, h⟩ := bind_ok_ex h
      cases fine h
      simp [lookups, sym, find_ok h3]

/-- The offset of a body, or an error. -/
theorem place_or_error {t : Key} {a : Std.I64} {w : Std.U64} {k : Option Std.U64 → Result (core.result.Result Std.U64 anyhow.Error)}
    (h : (do
      let o ← Patcher.body p t code
      match o with
      | none => k none
      | some body => do
        let r1 ← bald_wasm_compress.compress.locations.View.relocation_address body a
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val => k (some val)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Std.U64 (core.convert.FromSame anyhow.Error) residual) = ok (.Ok w)) :
    ∃ o, bodyOffset p code t a = ok o ∧ k o = ok (.Ok w) := by
  obtain ⟨o, ho, h⟩ := bind_ok_ex h
  unfold bodyOffset
  rw [ho]
  simp only [Std.bind_ok]
  cases o with
  | none => exact ⟨none, rfl, h⟩
  | some v =>
    obtain ⟨x, hx, h⟩ := bind_ok_ex h
    simp only [hx, Std.bind_ok]
    cases x with
    | Err e => simp only [branch_err, Std.bind_ok] at h; exact (residual _ _ h).elim
    | Ok u => simp only [branch_ok, Std.bind_ok] at h; exact ⟨some u, rfl, h⟩

/-- **Mentions.** The number that `Patcher::mention` returns is that of `Records.mention`. -/
theorem mention_ok {oi : Std.Usize} {r : Reloc} {t : Tombstone} {w : Std.U64} {wide : Bool}
    (mem : r.kind.val ∈ mentionKinds) (top : WasmField.Limit wide p.address_limit)
    (h : Patcher.mention p oi r t code = ok (.Ok w)) :
    ∃ n, (records p object).mention (lookups p code) oi.val (fixup r) (instead t r.addend.val) = some n ∧ Low w n := by
  have k6 : r.kind.val ≠ 6 := by rintro e; rw [e] at mem; revert mem; decide
  unfold Patcher.mention at h
  obtain ⟨tg, htg, h⟩ := bind_ok_ex h
  unfold bald_wasm_object.object.Reloc.target at htg
  split at htg
  next x => exact absurd (by simpa [UScalar.eq_equiv] using x) k6
  cases ok_inj htg
  simp only [lift, Std.bind_ok] at h
  obtain ⟨t', ht, h⟩ := bind_ok_ex h
  have wideI : (UScalar.cast .Usize r.index).val = r.index.val := by simp
  have goes : (records p object).resolve (oi.val, r.index.val) = row t' := by
    have : key (oi.val, r.index.val) = (oi, UScalar.cast .Usize r.index) := by
      rw [← wideI]; exact key_row (oi, UScalar.cast .Usize r.index)
    simp [records, this, ht]
  unfold Records.mention
  rw [show (fixup r).target = .symbol r.index.val by simp [fixup, k6]]
  simp only [goes]
  have kind : (fixup r).kind = r.kind.val := rfl
  have addend : (fixup r).addend = r.addend.val := rfl
  rw [kind, addend]
  split at h
  case h_1 k =>
    rw [k]
    obtain ⟨o, ho, h⟩ := place_or_error (k := fun o => do
      let i ← core.option.Option.unwrap_or_else Patcher.mention.closure.Insts.CoreOpsFunctionFnOnceTupleU64 o (t, r)
      ok (core.result.Result.Ok i)) h
    obtain ⟨i, hi, h⟩ := bind_ok_ex h
    cases fine h
    refine ⟨_, rfl, ?_⟩
    have := instead_ok hi
    simpa [lookups, same_addend, find_ok ho] using this
  case h_2 k =>
    rw [k]
    obtain ⟨o, ho, h⟩ := place_or_error (k := fun o => do
      let i ← core.option.Option.unwrap_or_else Patcher.mention.closure.Insts.CoreOpsFunctionFnOnceTupleU64 o (t, r)
      ok (core.result.Result.Ok i)) h
    obtain ⟨i, hi, h⟩ := bind_ok_ex h
    cases fine h
    refine ⟨_, rfl, ?_⟩
    have := instead_ok hi
    simpa [lookups, same_addend, find_ok ho] using this
  case h_3 k =>
    rw [k]
    obtain ⟨o, ho, h⟩ := bind_ok_ex h
    obtain ⟨i, hi, h⟩ := bind_ok_ex h
    cases fine h
    refine ⟨_, rfl, ?_⟩
    have := instead_ok hi
    simpa [lookups, find_ok ho] using this
  case h_4 n8 n22 n9 =>
    have n8 : r.kind.val ≠ 8 := fun e => n8 (WasmField.literal e)
    have n22 : r.kind.val ≠ 22 := fun e => n22 (WasmField.literal e)
    have n9 : r.kind.val ≠ 9 := fun e => n9 (WasmField.literal e)
    rw [ite_eq_right (by simp [n8, n22]), ite_eq_right n9]
    obtain ⟨q, hq, h⟩ := bind_ok_ex h
    cases q with
    | Err e => simp only [branch_err, Std.bind_ok] at h; exact (residual _ _ h).elim
    | Ok o =>
    simp only [branch_ok, Std.bind_ok] at h
    obtain ⟨i, hi, h⟩ := bind_ok_ex h
    cases fine h
    have low := instead_ok hi
    have found := mentioned_ok (object := object) (code := code) (by simp only [mentionKinds, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢; omega) top hq
    cases seen : (records p object).seen (lookups p code) (row t') with
    | none =>
      rw [seen] at found
      dsimp only at found ⊢
      rw [← found]
      exact ⟨_, rfl, low⟩
    | some n =>
      rw [seen] at found
      obtain ⟨v, rfl, small⟩ := found
      refine ⟨_, rfl, ?_⟩
      cases ok_inj hi
      exact small

/-- One round. -/
private theorem mention_round {oi : Std.Usize} {t : Tombstone} {s : Slice Std.U8} {it} {x}
    (h : Patcher.mentions_loop.body p p.address_limit p.tls_base p.tls_debug p.weak_start p.weak_end oi t code s it = ok x) :
    (left it = [] ∧ x = .done (.Ok (), s)) ∨ ∃ r it', left it = r :: left it' ∧
      ((∃ e y, x = .done (.Err e, y)) ∨ ∃ (v : Std.U64) (w b : Std.Usize) (sub sub' : Slice Std.U8) (put_ : Slice Std.U8 → Slice Std.U8),
        Patcher.mention p oi r t code = ok (.Ok v) ∧ bald_wasm_object.object.Reloc.width r = ok w ∧ (r.offset + w = ok b ∨ lift (Std.Usize.wrapping_add r.offset w) = ok b) ∧
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨r.offset, b⟩ = ok (sub, put_) ∧
        bald_wasm_object.object.Reloc.store r sub v = ok (.Ok (), sub') ∧ x = .cont (put_ sub', it')) := by
  unfold Patcher.mentions_loop.body at h
  obtain ⟨⟨o, it'⟩, hn, h1⟩ := bind_ok_ex h
  rcases next_ok hn with ⟨rfl, e⟩ | ⟨r, rfl, e⟩
  · exact .inl ⟨e, (ok_inj h1).symm⟩
  · refine .inr ⟨r, it', e, ?_⟩
    obtain ⟨q, hq, h3⟩ := bind_ok_ex h1
    cases q with
    | Err e' =>
      simp only [branch_err, Std.bind_ok, passes] at h3
      exact .inl ⟨e', _, (ok_inj h3).symm⟩
    | Ok v =>
    simp only [branch_ok, Std.bind_ok] at h3
    obtain ⟨w, hw, h4⟩ := bind_ok_ex h3
    obtain ⟨b, hb, h5⟩ := bind_ok_ex h4
    obtain ⟨⟨sub, put_⟩, hi, h6⟩ := bind_ok_ex h5
    obtain ⟨⟨e', sub'⟩, hs, h7⟩ := bind_ok_ex h6
    cases e' with
    | Err e' =>
      simp [passes] at h7
      exact .inl ⟨e', _, h7.symm⟩
    | Ok u =>
    exact .inr ⟨v, w, b, sub, sub', put_, hq, hw, (by first | exact .inl hb | exact .inr hb), hi, hs, by simpa [eq_comm] using h7⟩

private theorem mention_loop {oi : Std.Usize} {t : Tombstone} {wide_ : Bool} (top : WasmField.Limit wide_ p.address_limit) (l : List Reloc)
    (known : ∀ r ∈ l, r.kind.val ∈ mentionKinds) :
    ∀ {s out : Slice Std.U8} {it}, left it = l →
      Patcher.mentions_loop p p.address_limit p.tls_base p.tls_debug p.weak_start p.weak_end oi t code s it = ok (.Ok (), out) →
      ∃ filled : List (WasmLink.Fixup × Int), filled.map (·.1) = l.map fixup ∧
        (∀ x ∈ filled, (records p object).mention (lookups p code) oi.val x.1 (instead t x.1.addend) = some x.2) ∧
        WasmField.bytes out.val = putAll (WasmField.bytes s.val) filled := by
  unfold Patcher.mentions_loop
  induction l with
  | nil =>
    intro s out it items run
    rw [unroll] at run
    obtain ⟨x, hx, run⟩ := bind_ok_ex run
    rcases mention_round hx with ⟨_, rfl⟩ | ⟨r, it', e, _⟩
    · cases ok_inj run
      exact ⟨[], rfl, nofun, rfl⟩
    · rw [items] at e; cases e
  | cons r l ih =>
    intro s out it items run
    rw [unroll] at run
    obtain ⟨x, hx, run⟩ := bind_ok_ex run
    rcases mention_round hx with ⟨e, _⟩ | ⟨r', it', e, ⟨_, _, rfl⟩ | ⟨v, w, b, sub, sub', put_, hv, hw, hb, hi, hs, rfl⟩⟩
    · rw [items] at e; cases e
    · have := ok_inj run
      simp at this
    · rw [items] at e
      obtain ⟨rfl, rest⟩ := List.cons.inj e
      obtain ⟨filled, names, values, done⟩ := ih (fun x hx => known x (List.mem_cons_of_mem _ hx)) rest.symm run
      have mem := known r List.mem_cons_self
      obtain ⟨rule, kr⟩ : ∃ rule, WasmLink.rule r.kind.val = some rule := by
        generalize r.kind.val = m at mem
        simp only [mentionKinds, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨n, field, low⟩ := mention_ok (object := object) mem top hv
      have new := stored_ok kr low (fun six => absurd mem (by rw [six]; decide)) hw hb hi hs
      refine ⟨(fixup r, n) :: filled, by simp [names], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact field
        · exact values x hx
      · rw [done, new]
        simp [putAll, fixup, kr]

/-- **Custom sections.** If Bald fills in a custom section that is no debug information without an error, each field has its number. -/
theorem mentions_ok {oi : Std.Usize} {c : bald_wasm_object.object.Chunk} {t : Tombstone} {s out : Slice Std.U8} {wide_ : Bool}
    {o : bald_wasm_object.object.Object} {l : List Reloc} (at_ : p.inputs.objects.val[oi.val]? = some o) (list : fields o c = some l)
    (top : WasmField.Limit wide_ p.address_limit) (known : ∀ r ∈ l, r.kind.val ∈ mentionKinds)
    (run : Patcher.mentions p oi c t code s = ok (.Ok (), out)) :
    ∃ filled : List (WasmLink.Fixup × Int), filled.map (·.1) = l.map fixup ∧
      (∀ x ∈ filled, (records p object).mention (lookups p code) oi.val x.1 (instead t x.1.addend) = some x.2) ∧
      WasmField.bytes out.val = putAll (WasmField.bytes s.val) filled := by
  unfold Patcher.mentions at run
  obtain ⟨os, hos, h1⟩ := bind_ok_ex run
  have : os = p.inputs.objects := by simpa [bald_wasm_object.numbering.FinalInputs.impl.objects, eq_comm] using hos
  subst this
  obtain ⟨o', ho, h2⟩ := bind_ok_ex h1
  cases at_.symm.trans (at_ok ho)
  obtain ⟨r, hr, h3⟩ := bind_ok_ex h2
  obtain ⟨it, hit, h4⟩ := bind_ok_ex h3
  have : it = r := by
    simpa [bald_wasm_object.object.relocations.Relocs.Insts.CoreIterTraitsCollectIntoIteratorRelocIter.into_iter, eq_comm] using hit
  subst this
  have items : left it = l := by simpa [fields, hr] using list
  exact mention_loop top l known items h4

/-- Bald marks what is gone as the claim has it. -/
theorem tombstone_ok {n : String} {label : Str} (named : WasmCustomNames.Named n label) {t : Tombstone} (h : tombstone label = ok t) (a : Int) :
    instead t a = WasmLink.tombstone n a := by
  unfold tombstone at h
  have eq : ∀ (k : String) (hk), CoreLink.spell k.toByteArray = k →
      core.str.traits.PartialEqStr.eq label (toStr k hk) = ok (n == k) := by
    intro k hk plain
    have := named.is (h := hk) plain
    have : (core.str.traits.PartialEqStr.eq label (toStr k hk)) = ok (decide (label = toStr k hk)) := by
      simp [core.str.traits.PartialEqStr.eq]
    rw [this, Bool.beq_eq_decide_eq]
    congr 1
    exact decide_eq_decide.mpr (named.is plain)
  rw [eq ".debug_ranges" _ (by decide +kernel), eq ".debug_loc" _ (by decide +kernel), named.starts (by decide +kernel),
    named.starts (by decide +kernel)] at h
  unfold WasmLink.tombstone
  cases a1 : n == ".debug_ranges" <;> cases a2 : n == ".debug_loc" <;> cases a3 : n.startsWith ".debug_" <;>
    cases a4 : n.startsWith "llvm.func_attr." <;> simp [a1, a2, a3, a4] at h ⊢ <;> subst h <;> rfl

/-- **Custom sections** outside of debug information. What `patch` makes of an input's section is what stage `Customs` asks for in its place, if the
tables of the patcher mean what they should. -/
theorem patch_ok {l : Link} {out : WasmLink.Module} {im : Image} {pos : Positions} {used : Nat → WasmLink.Fixup → Prop}
    (tells : (records p object).Tells (lookups p code) pos l out im used) {wide : Bool} (top : WasmField.Limit wide p.address_limit)
    {self : CustomSections} {source : CustomSource} (mine : self.patcher = p) {label : Str} (called : CustomSource.name source = ok label)
    {n : String} (named : WasmCustomNames.Named n label) (plain : n.startsWith ".debug_" = false)
    {x : Part} {c fixups} (at_ : l.custom? x.file x.custom = some (c, fixups)) (same : c.name = n)
    (bytes : WasmField.bytes source.custom.chunk.bytes.val = c.data.data.toList)
    (file : object x.file = source.owner.val)
    (list : ∃ o relocs, p.inputs.objects.val[source.owner.val]? = some o ∧ fields o source.custom.chunk = some relocs ∧ relocs.map fixup = fixups)
    (order : InOrder c.data.size 0 fixups) (uses : ∀ fx ∈ fixups, used x.file fx)
    (fits : ∀ fx ∈ fixups, ∃ q s, pos.request l im x.file n fx = .ok q ∧ q.settle = .ok s)
    {v : alloc.vec.Vec Std.U8} (run : CustomSections.patch self source code = ok (.Ok v))
    {data : ByteArray} (placed : (data.extract x.start (x.start+c.data.size)).data.toList = WasmField.bytes v.val) :
    Joined pos l im out n data x := by
  subst mine
  unfold CustomSections.patch at run
  rw [called] at run
  simp only [Std.bind_ok] at run
  obtain ⟨b, hb, h4⟩ := bind_ok_ex run
  have copy : b.val = source.custom.chunk.bytes.val := by
    obtain ⟨b', run', same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 source.custom.chunk.bytes (fun _ _ => rfl))
    rw [run'] at hb
    rw [← ok_inj hb, same]; rfl
  obtain ⟨⟨s, back⟩, hs, h5⟩ := bind_ok_ex h4
  obtain ⟨⟨r, t⟩, h, h6⟩ := bind_ok_ex h5
  cases lift_inj hs
  cases r with
  | Err e => simp [passes] at h6
  | Ok u =>
  simp at h6
  have done : v.val = t.val := by rw [← h6]; rfl
  unfold Patcher.custom_fields describes_own_code at h
  rw [named.starts (by decide +kernel), plain] at h
  simp only [Std.bind_ok, Bool.false_eq_true, ite_false] at h
  obtain ⟨stone, hstone, h⟩ := bind_ok_ex h
  obtain ⟨o, relocs, at', list, rfl⟩ := list
  have known : ∀ r ∈ relocs, r.kind.val ∈ mentionKinds := fun r hr => tells.kinds _ _ (uses _ (List.mem_map_of_mem hr))
  obtain ⟨filled, names, values, filled_⟩ := mentions_ok (object := object) at' list top known h
  refine tells.joined at_ same order uses fits names (fun y hy => ?_) ?_
  · rw [show (records self.patcher object).object x.file = source.owner.val from file, ← tombstone_ok named hstone]
    exact values y hy
  · rw [placed, done, filled_, ← bytes]
    exact congrArg (fun b => putAll (WasmField.bytes b) filled) copy

#print axioms slot_any
#print axioms located_ok
#print axioms mentioned_ok
#print axioms tombstone_ok
#print axioms patch_ok
#print axioms mention_ok
#print axioms mentions_ok

end WasmPatch
