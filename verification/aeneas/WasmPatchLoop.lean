import WasmPatchValue
import WasmLinkRecordsProofs

/-! The loops over the fields of a body or a segment write the number of each over it, one after another. -/
open Aeneas Aeneas.Std Result bald_wasm_patch WasmLink.Meaning
namespace WasmPatch
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ] {p : Patcher} {object : Nat → Nat}

theorem width_ok {k : Std.U8} {r : WasmLink.Rule} (known : WasmLink.rule k.val = some r) :
    ∃ e w, bald_wasm_patch.bald_wasm_reloc_field.RelocEncoding.for_kind k = ok e ∧
      bald_wasm_patch.bald_wasm_reloc_field.RelocEncoding.width e = ok w ∧ w.val = r.field.width := by
  open WasmField in
  each_kind k known <;> exact ⟨_, _, rfl, rfl, rfl⟩

/-- This entry has a copy of `store`. It is the one that `store_field` is about. -/
theorem store_same {k : Std.U8} {r : WasmLink.Rule} (known : WasmLink.rule k.val = some r) (f : Slice Std.U8) (v : Std.U64) :
    bald_wasm_patch.bald_wasm_reloc_field.store k f v = _root_.bald_wasm_reloc_field.store k f v := by
  unfold bald_wasm_patch.bald_wasm_reloc_field.store _root_.bald_wasm_reloc_field.store
  have pair : (bald_wasm_patch.bald_wasm_reloc_field.RelocEncoding.for_kind k = ok .Fixed32 ∧ _root_.bald_wasm_reloc_field.RelocEncoding.for_kind k = ok .Fixed32) ∨
      (bald_wasm_patch.bald_wasm_reloc_field.RelocEncoding.for_kind k = ok .Fixed64 ∧ _root_.bald_wasm_reloc_field.RelocEncoding.for_kind k = ok .Fixed64) ∨
      (bald_wasm_patch.bald_wasm_reloc_field.RelocEncoding.for_kind k = ok .Leb32 ∧ _root_.bald_wasm_reloc_field.RelocEncoding.for_kind k = ok .Leb32) ∨
      (bald_wasm_patch.bald_wasm_reloc_field.RelocEncoding.for_kind k = ok .Leb64 ∧ _root_.bald_wasm_reloc_field.RelocEncoding.for_kind k = ok .Leb64) := by
    open WasmField in
    each_kind k known <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr (.inl ⟨rfl, rfl⟩) | exact .inr (.inr (.inl ⟨rfl, rfl⟩)) | exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  unfold bald_wasm_patch.bald_wasm_reloc_field.write _root_.bald_wasm_reloc_field.write
  rcases pair with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp only [Std.bind_ok] <;> rfl

/-- The bytes that `store` leaves in the field of `r`. -/
theorem written {r : bald_wasm_object.object.Reloc} {rule : WasmLink.Rule} {s s' : Slice Std.U8} {v : Std.U64} {n : Int}
    (known : WasmLink.rule r.kind.val = some rule) (len : s.val.length = rule.field.width) (low : Low v n)
    (small : r.kind.val = 6 → n % 2^32 < 2^31) {e} (run : bald_wasm_object.object.Reloc.store r s v = ok (e, s')) :
    WasmField.bytes s'.val = rule.field.encode n := by
  obtain ⟨out, done, same⟩ := WasmField.store_field n known len low small
  unfold bald_wasm_object.object.Reloc.store at run
  rw [store_same known, done] at run
  simp only [Std.bind_ok] at run
  obtain ⟨x, _, run⟩ := bind_ok_ex run
  have := ok_inj run
  rw [← (Prod.mk.inj this).2]
  exact same

abbrev Reloc := bald_wasm_object.object.Reloc

/-- A record of either width, as `decode` returns it. -/
def wide (c : bald_wasm_object.object.relocations.Compact) : Reloc :=
  ⟨c.kind, UScalar.cast .Usize c.offset, c.index, core.convert.num.FromI64I32.from c.addend⟩

/-- The relocations that are left. -/
def left : bald_wasm_object.object.relocations.Records → List Reloc
  | .Compact v => v.val.map wide
  | .Wide v => v.val

theorem split_ok {α : Type} {s : Slice α} {o} (h : core.slice.Slice.split_first s = ok o) :
    (o = none ∧ s.val = []) ∨ ∃ x rest, o = some (x, rest) ∧ s.val = x :: rest.val := by
  unfold core.slice.Slice.split_first at h
  split at h
  next e => exact .inl ⟨(ok_inj h).symm, e⟩
  next x xs e => exact .inr ⟨x, _, (ok_inj h).symm, by simpa using e⟩

theorem clone_ok (r : Reloc) : bald_wasm_object.object.Reloc.Insts.CoreCloneClone.clone r = ok r := by
  simp [bald_wasm_object.object.Reloc.Insts.CoreCloneClone.clone, lift]

theorem decode_ok (c) : bald_wasm_object.object.relocations.Compact.decode c = ok (wide c) := by
  simp [bald_wasm_object.object.relocations.Compact.decode, lift, wide]

theorem next_ok {it it' : bald_wasm_object.object.relocations.Records} {o : Option Reloc}
    (h : bald_wasm_object.object.relocations.Iter.Insts.CoreIterTraitsIteratorIteratorReloc.next it = ok (o, it')) :
    (o = none ∧ left it = []) ∨ ∃ r, o = some r ∧ left it = r :: left it' := by
  unfold bald_wasm_object.object.relocations.Iter.Insts.CoreIterTraitsIteratorIteratorReloc.next at h
  cases it with
  | Compact v =>
    obtain ⟨o', ho, h⟩ := bind_ok_ex h
    rcases split_ok ho with ⟨rfl, e⟩ | ⟨x, rest, rfl, e⟩
    · simp [core.option.Try.branch, core.option.FromResidual.from_residual] at h
      exact .inl ⟨h.1.symm, by simp [left, e]⟩
    · simp [core.option.Try.branch, decode_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨_, rfl, by simp [left, e]⟩
  | Wide v =>
    obtain ⟨o', ho, h⟩ := bind_ok_ex h
    rcases split_ok ho with ⟨rfl, e⟩ | ⟨x, rest, rfl, e⟩
    · simp [core.option.Try.branch, core.option.FromResidual.from_residual] at h
      exact .inl ⟨h.1.symm, by simp [left, e]⟩
    · simp [core.option.Try.branch, clone_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨_, rfl, by simp [left, e]⟩

/-- A slice of bytes after a write of the part from `a` to `b`. -/
theorem over {s sub : Slice Std.U8} {back : Slice Std.U8 → Slice Std.U8} {a b : Std.Usize}
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨a, b⟩ = ok (sub, back)) :
    a.val ≤ b.val ∧ b.val ≤ s.val.length ∧ sub.val.length = b.val-a.val ∧
      ∀ new : Slice Std.U8, new.val.length = b.val-a.val → WasmField.bytes (back new).val = put (WasmField.bytes s.val) a.val (WasmField.bytes new.val) := by
  have inside : a.val ≤ b.val ∧ b.val ≤ s.val.length := by
    by_contra out
    change core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨a, b⟩ s = _ at h
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at h
    split at h
    next x => simp only [UScalar.le_equiv] at x; exact out ⟨x.1, by simpa using x.2⟩
    · simp at h
  obtain ⟨⟨sub', back'⟩, run, len⟩ : ∃ x : Slice Std.U8 × (Slice Std.U8 → Slice Std.U8),
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨a, b⟩ s = ok x ∧ x.1.val.length = b.val-a.val ∧
        ∀ t, x.2 t = s.setSlice! a.val t.val := by
    obtain ⟨x, run, one, two, three⟩ := Straight.result
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ s (by scalar_tac) (by scalar_tac))
    exact ⟨x, run, by scalar_tac, three⟩
  change core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨a, b⟩ s = _ at h
  rw [run] at h
  have h := ok_inj h
  cases h
  refine ⟨inside.1, inside.2, len.1, fun new hn => ?_⟩
  rw [show back new = _ from len.2 new, Slice.setSlice!_val]
  unfold put WasmField.bytes List.setSlice!
  have fits : min new.val.length (s.val.length-a.val) = new.val.length := by omega
  simp only [fits, List.map_append, List.map_take, List.map_drop, List.length_map, List.take_length]

theorem unroll {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (body x >>= fun r => match r with | .cont y => loop body y | .done z => ok z) := by
  rw [loop.eq_def]
  exact congrArg (body x >>= ·) (funext fun r => by cases r <;> rfl)

theorem passes {α : Type} (e : anyhow.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame anyhow.Error) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]

/-- What `store` leaves in the slice around the field. -/
theorem stored_ok {r : Reloc} {rule : WasmLink.Rule} {s sub sub' : Slice Std.U8} {put_ : Slice Std.U8 → Slice Std.U8} {v : Std.U64} {n : Int} {w b : Std.Usize}
    (kr : WasmLink.rule r.kind.val = some rule) (low : Low v n) (small : r.kind.val = 6 → n % 2^32 < 2^31)
    (hw : bald_wasm_object.object.Reloc.width r = ok w) (hb : r.offset + w = ok b ∨ lift (Std.Usize.wrapping_add r.offset w) = ok b)
    (hi : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨r.offset, b⟩ = ok (sub, put_))
    {e} (hs : bald_wasm_object.object.Reloc.store r sub v = ok (e, sub')) :
    WasmField.bytes (put_ sub').val = put (WasmField.bytes s.val) r.offset.val (rule.field.encode n) := by
  obtain ⟨_, w', ke, kw, wide_⟩ := width_ok kr
  have : w = w' := by
    unfold bald_wasm_object.object.Reloc.width bald_wasm_object.object.Reloc.encoding at hw
    rw [ke] at hw
    simp only [Std.bind_ok] at hw
    rw [kw] at hw
    exact (ok_inj hw).symm
  subst this
  obtain ⟨le, inside, len, over_⟩ := over hi
  have wb : b.val = r.offset.val+w.val := by
    have ten : w.val ≤ 10 := by
      rw [wide_]; unfold WasmLink.Field.width; split <;> omega
    rcases hb with hb | hb
    · have := UScalar.add_equiv r.offset w
      rw [hb] at this
      simp only [Result.match.ok] at this
      exact this.2.1
    · have := lift_inj hb
      have value : b.val = (r.offset.val+w.val) % 2^UScalarTy.Usize.numBits := by
        rw [this]; exact BitVec.toNat_add _ _
      have := r.offset.hBounds
      have := w.hBounds
      rw [value] at le ⊢
      by_cases fits : r.offset.val+w.val < 2^UScalarTy.Usize.numBits
      · exact Nat.mod_eq_of_lt fits
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at le
        omega
  have new := written kr (by rw [len, wb, ← wide_]; omega) low small hs
  have size : sub'.val.length = b.val-r.offset.val := by
    have := congrArg List.length new
    rw [WasmLink.encode_length] at this
    simp only [WasmField.bytes, List.length_map] at this
    rw [this, wb, ← wide_]; omega
  rw [over_ sub' size, new]

/-- One round. -/
theorem round {oi : Std.Usize} {d : Option Std.Usize} {code} {back} {s : Slice Std.U8} {offs} {it} {x}
    (known : ∀ r ∈ left it, (field? r.kind.val).isSome = true)
    (h : Patcher.image_fields_loop.body p p.address_limit p.tls_base p.tls_debug p.weak_start p.weak_end oi code back d s offs it = ok x) :
    (left it = [] ∧ x = .done (.Ok (), s, back offs)) ∨ ∃ r it', left it = r :: left it' ∧
      ((∃ e y, x = .done (.Err e, y)) ∨ ∃ (v : Std.U64) (w b : Std.Usize) (sub sub' : Slice Std.U8) (put_ : Slice Std.U8 → Slice Std.U8),
        Patcher.value p oi r d = ok (.Ok v) ∧ bald_wasm_object.object.Reloc.width r = ok w ∧ (r.offset + w = ok b ∨ lift (Std.Usize.wrapping_add r.offset w) = ok b) ∧
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨r.offset, b⟩ = ok (sub, put_) ∧
        bald_wasm_object.object.Reloc.store r sub v = ok (.Ok (), sub') ∧ x = .cont (back, d, put_ sub', offs, it')) := by
  unfold Patcher.image_fields_loop.body at h
  obtain ⟨⟨o, it'⟩, hn, h1⟩ := bind_ok_ex h
  rcases next_ok hn with ⟨rfl, e⟩ | ⟨r, rfl, e⟩
  · exact .inl ⟨e, (ok_inj h1).symm⟩
  · refine .inr ⟨r, it', e, ?_⟩
    obtain ⟨g, hg, h2⟩ := bind_ok_ex h1
    have : g = decide (r.kind.val ∈ [8, 9, 22]) := by
      generalize r.kind = k at hg
      types hg
    subst this
    have plain : r.kind.val ∉ [8, 9, 22] := by
      have := known r (by rw [e]; exact List.mem_cons_self)
      intro mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with m | m | m <;> rw [m] at this <;> simp [field?] at this
    rw [decide_eq_false plain] at h2
    simp only [Bool.false_eq_true, ite_false] at h2
    obtain ⟨q, hq, h3⟩ := bind_ok_ex h2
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

/-- What the loop does if it ends without an error. -/
theorem loop_ok {oi : Std.Usize} {d : Option Std.Usize} {code} {back} {wide_ : Bool} (top : WasmField.Limit wide_ p.address_limit)
    (types : ∀ o n t, (records p object).type o n = some t → t < 2^31) (l : List Reloc)
    (known : ∀ r ∈ l, (field? r.kind.val).isSome = true) :
    ∀ {s out : Slice Std.U8} {offs offs'} {it}, left it = l →
      Patcher.image_fields_loop p back p.address_limit p.tls_base p.tls_debug p.weak_start p.weak_end oi d code s offs it =
        ok (.Ok (), out, offs') →
      offs' = back offs ∧ ∃ filled : List (WasmLink.Fixup × Int), filled.map (·.1) = l.map fixup ∧
        (∀ x ∈ filled, (records p object).field oi.val (d.map (·.val)) x.1 = some x.2) ∧
        WasmField.bytes out.val = putAll (WasmField.bytes s.val) filled := by
  unfold Patcher.image_fields_loop
  induction l with
  | nil =>
    intro s out offs offs' it items run
    rw [unroll] at run
    obtain ⟨x, hx, run⟩ := bind_ok_ex run
    rcases round (by rw [items]; exact known) hx with ⟨_, rfl⟩ | ⟨r, it', e, _⟩
    · have := ok_inj run
      cases this
      exact ⟨rfl, [], rfl, nofun, rfl⟩
    · rw [items] at e; cases e
  | cons r l ih =>
    intro s out offs offs' it items run
    rw [unroll] at run
    obtain ⟨x, hx, run⟩ := bind_ok_ex run
    rcases round (by rw [items]; exact known) hx with ⟨e, _⟩ | ⟨r', it', e, ⟨_, _, rfl⟩ | ⟨v, w, b, sub, sub', put_, hv, hw, hb, hi, hs, rfl⟩⟩
    · rw [items] at e; cases e
    · have := ok_inj run
      simp at this
    · rw [items] at e
      obtain ⟨rfl, rest⟩ := List.cons.inj e
      obtain ⟨offs_, filled, names, values, done⟩ := ih (fun x hx => known x (List.mem_cons_of_mem _ hx)) rest.symm run
      obtain ⟨⟨f, role⟩, kf⟩ := Option.isSome_iff_exists.mp (known r List.mem_cons_self)
      obtain ⟨rule, kr⟩ : ∃ rule, WasmLink.rule r.kind.val = some rule := by
        generalize r.kind.val = m at kf
        unfold field? at kf
        split at kf <;> cases kf <;> exact ⟨_, rfl⟩
      obtain ⟨n, field, low⟩ := value_ok (object := object) kf top hv
      have small : r.kind.val = 6 → n % 2^32 < 2^31 := by
        intro six
        unfold Records.field at field
        rw [show (fixup r).kind = r.kind.val from rfl, kf] at field
        simp only [Option.bind_some] at field
        rw [show (fixup r).target = .type r.index.val by simp [fixup, six]] at field
        simp only [] at field
        split at field
        · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp field
          have := types _ _ _ ht
          show (t : Int) % 2^32 < 2^31
          omega
        · cases field
      have new := stored_ok kr low small hw hb hi hs
      refine ⟨offs_, (fixup r, n) :: filled, by simp [names], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact field
        · exact values x hx
      · rw [done, new]
        simp [putAll, fixup, kr]

/-- What a relocation list means: the fields in order, as the Lean linker reads them. -/
def fields (o : bald_wasm_object.object.Object) (c : bald_wasm_object.object.Chunk) : Option (List Reloc) :=
  (look (bald_wasm_object.object.Object.relocs o c)).map left

/-- **Fields of code and data.** If Bald fills in a chunk without an error, it has written the number of each field over it. -/
theorem fields_ok {oi : Std.Usize} {c : bald_wasm_object.object.Chunk} {d : Option Std.Usize} {code} {s out : Slice Std.U8} {offs offs'} {wide_ : Bool}
    {o : bald_wasm_object.object.Object} {l : List Reloc} (at_ : p.inputs.objects.val[oi.val]? = some o) (list : fields o c = some l)
    (top : WasmField.Limit wide_ p.address_limit) (types : ∀ o n t, (records p object).type o n = some t → t < 2^31)
    (known : ∀ r ∈ l, (field? r.kind.val).isSome = true)
    (run : Patcher.image_fields p oi c d code s offs = ok (.Ok (), out, offs')) :
    offs' = offs ∧ ∃ filled : List (WasmLink.Fixup × Int), filled.map (·.1) = l.map fixup ∧
      (∀ x ∈ filled, (records p object).field oi.val (d.map (·.val)) x.1 = some x.2) ∧
      WasmField.bytes out.val = putAll (WasmField.bytes s.val) filled := by
  unfold Patcher.image_fields at run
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
  exact loop_ok top types l known items h4

#print axioms fields_ok

end WasmPatch
