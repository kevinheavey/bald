import WasmPlaceRun
import WasmPlacing

/-! An output segment with merged strings. The first segment of a pool places all of it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_memory_layout PartialLoop
namespace WasmPlace
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
abbrev Strings := bald_wasm_strings.strings.Strings (σ := σ)

/-- The pool of a segment, and where the segment starts in it. -/
def hit (s : bald_wasm_strings.strings.Strings (σ := σ)) (k : Key) : Option (Nat × Nat) :=
  match (bald_wasm_strings.strings.PieceIndex.get s.index k).match with
  | .ok (some i) => (s.pieces.val[i.val]?).bind fun p => (p.offsets.val[0]?).map fun x => (p.pool.val, x.2.val)
  | _ => none

def poolSize (s : bald_wasm_strings.strings.Strings (σ := σ)) (j : Nat) : Nat := ((s.pools.val[j]?).map (·.bytes.val.length)).getD 0
def based (s : bald_wasm_strings.strings.Strings (σ := σ)) (j : Nat) : Option Nat := (s.pools.val[j]?).bind fun p => p.base.map (·.val)

/-- The strings are the same, but for the addresses of the pools. -/
structure Alike (s t : bald_wasm_strings.strings.Strings (σ := σ)) : Prop where
  index : t.index = s.index
  pieces : t.pieces = s.pieces
  size : ∀ j, poolSize t j = poolSize s j

theorem Alike.rfl' {s : bald_wasm_strings.strings.Strings (σ := σ)} : Alike s s := ⟨rfl, rfl, fun _ => rfl⟩
theorem Alike.trans {s t u : bald_wasm_strings.strings.Strings (σ := σ)} (h : Alike s t) (g : Alike t u) : Alike s u :=
  ⟨g.index.trans h.index, g.pieces.trans h.pieces, fun j => (g.size j).trans (h.size j)⟩
theorem Alike.hit {s t : bald_wasm_strings.strings.Strings (σ := σ)} (h : Alike s t) (k : Key) : WasmPlace.hit t k = WasmPlace.hit s k := by
  simp only [WasmPlace.hit, h.index, h.pieces]

/-- What holds of the strings before and after each step. A segment starts within its pool. -/
structure Sound (s : bald_wasm_strings.strings.Strings (σ := σ)) : Prop where
  within : ∀ k j off, hit s k = some (j, off) → off ≤ poolSize s j
  room : ∀ j b, based s j = some b → b+poolSize s j < 2^64

theorem set_base {s : bald_wasm_strings.strings.Strings (σ := σ)} {j : Nat} {pool : bald_wasm_strings.strings.Pool} {pools}
    (here : s.pools.val[j]? = some pool) (b : Option Std.U64) (set : pools.val = s.pools.val.set j {pool with base := b}) :
    Alike s {s with pools} ∧ ∀ i, based {s with pools} i = if i = j then b.map (·.val) else based s i := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp here
  refine ⟨⟨rfl, rfl, fun i => ?_⟩, fun i => ?_⟩
  · simp only [poolSize, set, List.getElem?_set]
    split
    next e => subst e; rw [here]; rfl
    · rfl
  · simp only [based, set, List.getElem?_set]
    by_cases e : j = i
    · subst e; simp [lt]
    · simp [e, Ne.symm e]

/-- What `place` did for segment `k` at address `n`. -/
def Stepped (s t : bald_wasm_strings.strings.Strings (σ := σ)) (k : Key) (n : Nat) (p : bald_wasm_strings.strings.Placement) : Prop :=
  ∃ j off, hit s k = some (j, off) ∧
    ((based s j = none ∧ p.address.val = n+off ∧ p.«end».val = n+poolSize s j ∧ based t = update (based s) j n) ∨
      ∃ b, based s j = some b ∧ p.address.val = b+off ∧ p.«end».val = n ∧ based t = based s)

theorem place_ok {s : bald_wasm_strings.strings.Strings (σ := σ)} (sound : Sound s) (k : Key) (n : Std.U64) :
    Gives (bald_wasm_strings.strings.Strings.place s k n) fun r => ∀ o, r.1 = .Ok o → Alike s r.2 ∧ Sound r.2 ∧
      (o = none → hit s k = none ∧ based r.2 = based s) ∧ ∀ p, o = some p → Stepped s r.2 k n.val p := by
  unfold bald_wasm_strings.strings.Strings.place
  refine Gives.step fun o found => ?_
  cases o with
  | none =>
    refine Gives.ret fun o e => ?_
    cases e
    exact ⟨.rfl', sound, fun _ => ⟨by simp [hit, found], rfl⟩, by nofun⟩
  | some i =>
    refine Gives.step fun pieces hp => ?_
    have hp := got _ hp
    refine Gives.step fun ⟨pool, back⟩ hm => ?_
    obtain ⟨here, back_⟩ := got_mut _ hm
    have off_ : ∀ {x : Std.U64 × Std.U64}, pieces.offsets.val[0]? = some x → hit s k = some (pieces.pool.val, x.2.val) := by
      intro x hx
      simp [hit, found, hp, hx]
    have size_ : poolSize s pieces.pool.val = pool.bytes.val.length := by simp only [poolSize, here, Option.map_some, Option.getD_some]
    obtain ⟨label, bytes, base⟩ := pool
    cases base with
    | none =>
      have free : based s pieces.pool.val = none := by simp [based, here]
      have wide : (UScalar.cast .U64 (alloc.vec.Vec.len bytes)).val = bytes.val.length := cast_size ⟨by simp, bytes.property⟩
      refine Gives.step fun i1 h1 => Gives.step fun o1 h2 => Gives.step fun r h3 => Gives.step fun cf h4 => ?_
      cases (ok_inj h1)
      cases (ok_inj h2)
      rcases Wasm.Room.sum n (UScalar.cast .U64 (alloc.vec.Vec.len bytes)) with ⟨over, _⟩ | ⟨z, some_, sum⟩
      · have h3 : core.result.Result.Err () = r := ok_inj (by simpa [core.option.Option.Insts.AnyhowContextTNever.context, over] using h3)
        subst h3
        have h4 : core.ops.control_flow.ControlFlow.Break (core.result.Result.Err ()) = cf := ok_inj h4
        subst h4
        refine Gives.step fun r back => Gives.ret fun o e => ?_
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at back
        rw [← back] at e
        cases e
      · have h3 : core.result.Result.Ok z = r := ok_inj (by simpa [core.option.Option.Insts.AnyhowContextTNever.context, some_] using h3)
        subst h3
        have h4 : core.ops.control_flow.ControlFlow.Continue z = cf := ok_inj h4
        subst h4
        refine Gives.step fun ⟨x0, x1⟩ hx => ?_
        have hx := off_ (got _ hx)
        have le := sound.within _ _ _ hx
        have small : z.val < 2^64 := z.bv.isLt
        obtain ⟨a, one, two, sum'⟩ := Straight.plus64 n x1 (by simp only at le; scalar_tac)
        refine Gives.step fun a' ha => ?_
        have : a' = a := by first | exact ok_inj (ha.symm.trans one) | exact (ok_inj ha).symm.trans two
        subst this
        refine Gives.ret fun o e => ?_
        cases e
        obtain ⟨alike, bases⟩ := set_base (pools := back ⟨label, bytes, some n⟩) here (some n) (back_ _)
        have bases : based {s with pools := back ⟨label, bytes, some n⟩} = update (based s) pieces.pool.val n.val :=
          funext fun i => by rw [bases i]; rfl
        refine ⟨alike, ⟨fun k j off h => ?_, fun j b h => ?_⟩, by nofun, fun p e => ?_⟩
        · rw [alike.size]; exact sound.within k j off (alike.hit k ▸ h)
        · rw [alike.size]
          rw [bases] at h
          unfold update at h
          split at h
          next e => cases h; subst e; rw [size_]; rw [sum, wide] at small; exact small
          · exact sound.room j b h
        · cases e
          exact ⟨_, _, hx, .inl ⟨free, sum', by rw [size_, sum, wide], bases⟩⟩
    | some b =>
      have there : based s pieces.pool.val = some b.val := by simp [based, here]
      dsimp only
      refine Gives.step fun ⟨x0, x1⟩ hx => ?_
      have hx := off_ (got _ hx)
      have le := sound.within _ _ _ hx
      have room := sound.room _ _ there
      obtain ⟨a, one, two, sum'⟩ := Straight.plus64 b x1 (by simp only at le; scalar_tac)
      refine Gives.step fun a' ha => ?_
      have : a' = a := by first | exact ok_inj (ha.symm.trans one) | exact (ok_inj ha).symm.trans two
      subst this
      refine Gives.ret fun o e => ?_
      cases e
      obtain ⟨alike, bases⟩ := set_base (pools := back ⟨label, bytes, some b⟩) here (some b) (back_ _)
      have bases : based {s with pools := back ⟨label, bytes, some b⟩} = based s := funext fun i => by
        rw [bases i]
        split
        next e => subst e; exact there.symm
        · rfl
      refine ⟨alike, ⟨fun k j off h => ?_, fun j b h => ?_⟩, by nofun, fun p e => ?_⟩
      · rw [alike.size]; exact sound.within k j off (alike.hit k ▸ h)
      · rw [alike.size]; exact sound.room j b (bases ▸ h)
      · cases e
        exact ⟨_, _, hx, .inr ⟨_, there, sum', rfl, bases⟩⟩

#print axioms place_ok


/-- What placement goes by. -/
def rules (objects : Slice (bald_wasm_object.object.Object (σ := σ))) (s : bald_wasm_strings.strings.Strings (σ := σ)) : Rules Key where
  align := align objects
  size := size objects
  pool? k := if ((objects.val[k.1.val]?).bind (·.data_strings.val[k.2.val]?)).getD false = true then hit s k else none
  length := poolSize s

theorem Alike.rules {objects : Slice (bald_wasm_object.object.Object (σ := σ))} {s t : bald_wasm_strings.strings.Strings (σ := σ)}
    (h : Alike s t) : rules objects t = rules objects s := by
  simp only [WasmPlace.rules, h.hit, funext h.size]

/-- The step for a segment without merged strings, which `pooled` has twice. -/
def alone (iter1 : core.slice.iter.Iter Key) (strings : bald_wasm_strings.strings.Strings (σ := σ)) (addresses : Table) («end» : Std.U64)
    (oi di : Std.Usize) (c : bald_wasm_object.object.Chunk) :
    Result (ControlFlow (core.slice.iter.Iter Key × bald_wasm_strings.strings.Strings (σ := σ) × Table × Std.U64)
      (core.result.Result Std.U64 anyhow.Error × bald_wasm_strings.strings.Strings (σ := σ) × Table)) := do
  let i ← bald_wasm_object.object.Chunk.alignment c
  let r ← AlignmentPower.align i «end»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s, index_mut_back) ←
      bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut
        addresses oi
    let (_, index_mut_back1) ← Slice.index_mut_usize s di
    let i1 := Slice.len c.bytes
    let r1 ← U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let o2 ← lift (U64.checked_add val val1)
      let r2 ←
        core.option.Option.Insts.AnyhowContextTNever.context
          (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) o2 (toStr
          "linear memory overflow")
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s1 := index_mut_back1 (some val)
        let rt := index_mut_back s1
        ok (cont (iter1, strings, rt, val2))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Std.U64 (core.convert.FromSame anyhow.Error) residual
        let s1 := index_mut_back1 (some val)
        let addresses1 := index_mut_back s1
        ok (done (r3, strings, addresses1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Std.U64 (anyhow.Error.Insts.CoreConvertFrom
          core.num.error.TryFromIntError.Insts.CoreErrorError) residual
      let s1 := index_mut_back1 (some val)
      let addresses1 := index_mut_back s1
      ok (done (r2, strings, addresses1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Std.U64 (core.convert.FromSame anyhow.Error) residual
    ok (done (r1, strings, addresses))

theorem next_same {α β : Type} {m : Result α} {f g : α → Result β} (h : ∀ x, f x = g x) : (m >>= f) = (m >>= g) := by
  rw [show f = g from funext h]

theorem given {α : Type} {m m' : Result α} {post : α → Prop} (same : m = m') (h : Gives m' post) : Gives m post := same ▸ h

/-- The code of `alone`, wherever it stands: each `match` in the translation is a function of its own to Lean. -/
macro "same_as_alone" : tactic => `(tactic| (
  unfold alone
  refine next_same fun _ => next_same fun _ => next_same fun cf => ?_
  cases cf with
  | Break => exact next_same fun _ => rfl
  | Continue _ =>
    refine next_same fun ⟨_, _⟩ => next_same fun ⟨_, _⟩ => next_same fun _ => next_same fun cf => ?_
    cases cf with
    | Break => exact next_same fun _ => rfl
    | Continue _ =>
      refine next_same fun _ => next_same fun _ => next_same fun cf => ?_
      cases cf with
      | Break => exact next_same fun _ => rfl
      | Continue _ => rfl))

theorem alone_ok (it : core.slice.iter.Iter Key) (s : bald_wasm_strings.strings.Strings (σ := σ)) (t : Table) (n : Std.U64) (oi di : Std.Usize)
    (c : bald_wasm_object.object.Chunk) :
    Gives (alone it s t n oi di c) fun r => match r with
      | .cont y => ∃ a t', Least n.val (2^power c) a ∧ Put t (oi, di) a t' ∧ y.1 = it ∧ y.2.1 = s ∧ y.2.2.1 = t' ∧ y.2.2.2.val = a+c.bytes.val.length
      | .done y => ∀ e, y.1 ≠ .Ok e := by
  unfold alone
  obtain ⟨p, hp, same⟩ := alignment_ok c
  refine Gives.step fun p' hp' => ?_
  have : p' = p := ok_inj (hp'.symm.trans hp)
  subst this
  refine Gives.step fun r hr => ?_
  have up := align_ok _ _ _ hr
  cases r with
  | Err e =>
    refine Gives.step fun cf hcf => ?_
    have hcf : core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e) = cf := ok_inj hcf
    subst hcf
    refine Gives.step fun r back => Gives.ret fun e' h => ?_
    obtain ⟨_, bad⟩ := failed (r := .Ok e') back (congrArg some h)
    cases bad
  | Ok a =>
    refine Gives.step fun cf hcf => ?_
    have hcf : core.ops.control_flow.ControlFlow.Continue a = cf := ok_inj hcf
    subst hcf
    obtain ⟨_, up⟩ := up a rfl
    refine Gives.step fun ⟨row, back⟩ one => Gives.step fun ⟨old, back1⟩ two => Gives.step fun r2 h2 => Gives.step fun cf2 h3 => ?_
    have h2 : core.result.Result.Ok (UScalar.cast .U64 (Slice.len c.bytes)) = r2 := ok_inj h2
    subst h2
    have h3 : core.ops.control_flow.ControlFlow.Continue (UScalar.cast .U64 (Slice.len c.bytes)) = cf2 := ok_inj h3
    subst h3
    have wide : (UScalar.cast .U64 (Slice.len c.bytes)).val = c.bytes.val.length := cast_size ⟨by simp, c.bytes.property⟩
    refine Gives.step fun o h4 => Gives.step fun r3 h5 => Gives.step fun cf3 h6 => ?_
    cases (ok_inj h4)
    rcases Wasm.Room.sum a (UScalar.cast .U64 (Slice.len c.bytes)) with ⟨over, _⟩ | ⟨z, some_, sum⟩
    · have h5 : core.result.Result.Err () = r3 := ok_inj (by simpa [core.option.Option.Insts.AnyhowContextTNever.context, over] using h5)
      subst h5
      have h6 : core.ops.control_flow.ControlFlow.Break (core.result.Result.Err ()) = cf3 := ok_inj h6
      subst h6
      refine Gives.step fun r back => Gives.ret fun e' h => ?_
      obtain ⟨_, bad⟩ := failed (r := .Ok e') back (congrArg some h)
      cases bad
    · have h5 : core.result.Result.Ok z = r3 := ok_inj (by simpa [core.option.Option.Insts.AnyhowContextTNever.context, some_] using h5)
      subst h5
      have h6 : core.ops.control_flow.ControlFlow.Continue z = cf3 := ok_inj h6
      subst h6
      have stored : Slice.update row di (some a) = ok (back1 (some a)) := by
        unfold Slice.index_mut_usize at two
        obtain ⟨x, hx, two⟩ := bound two
        have two := ok_inj two
        cases two
        unfold Slice.index_usize at hx
        unfold Slice.update
        split at hx
        · simp at hx
        next y hy =>
          have hy : row.val[di.val]? = some y := by simpa using hy
          rw [hy]
          exact congrArg ok (Slice.eq_iff _ _ |>.mpr (by simp))
      exact Gives.ret ⟨a.val, _, same ▸ up, put_ok (k := (oi, di)) one stored, rfl, rfl, rfl, sum.trans (by rw [wide])⟩

/-- **`pooled`.** Each segment is placed as `Placing` says, and its address is in the table. -/
theorem pooled_ok {objects : Slice (bald_wasm_object.object.Object (σ := σ))} {segment : Slice Key} {s : bald_wasm_strings.strings.Strings (σ := σ)}
    (known : Known objects segment.val) (sound : Sound s) (start : Std.U64) (t : Table) :
    Gives (place.pooled objects segment s start t) fun r => ∀ e, r.1 = .Ok e → Alike s r.2.1 ∧ Sound r.2.1 ∧
      ∃ xs rows, Placing (rules objects s) start.val (based s) segment.val xs e.val (based r.2.1) rows ∧ Puts t segment.val xs r.2.2 := by
  unfold place.pooled
  refine Gives.step fun it hit_ => ?_
  have begins : it = ⟨segment, 0⟩ := (ok_inj hit_).symm
  subst begins
  unfold place.pooled_loop
  refine Gives.loops
    (post := fun r : core.result.Result Std.U64 anyhow.Error × bald_wasm_strings.strings.Strings (σ := σ) × Table =>
      ∀ e, r.1 = .Ok e → Alike s r.2.1 ∧ Sound r.2.1 ∧
      ∃ xs rows, Placing (rules objects s) start.val (based s) segment.val xs e.val (based r.2.1) rows ∧ Puts t segment.val xs r.2.2)
    (inv := fun x : core.slice.iter.Iter Key × bald_wasm_strings.strings.Strings (σ := σ) × Table × Std.U64 =>
      x.1.slice = segment ∧ Alike s x.2.1 ∧ Sound x.2.1 ∧ ∀ xs e base rows t',
      Placing (rules objects s) x.2.2.2.val (based x.2.1) (segment.val.drop x.1.i) xs e base rows → Puts x.2.2.1 (segment.val.drop x.1.i) xs t' →
        ∃ xs' rows', Placing (rules objects s) start.val (based s) segment.val xs' e base rows' ∧ Puts t segment.val xs' t') ?_
    ⟨rfl, .rfl', sound, fun xs e base rows t' h g => ⟨xs, rows, by simpa using h, by simpa using g⟩⟩
  rintro ⟨it, s1, t1, n⟩ ⟨same, alike, sound1, later⟩
  simp only at same alike sound1 later
  unfold place.pooled_loop.body
  refine Gives.step fun ⟨o, it'⟩ next => ?_
  obtain ⟨slice, ends, more⟩ := next_element _ next
  cases o with
  | none =>
    refine Gives.ret fun e h => ?_
    cases h
    have over : segment.val.drop it.i = [] := List.drop_eq_nil_of_le (same ▸ (ends rfl).1)
    exact ⟨alike, sound1, later [] _ _ _ _ (by rw [over]; exact .nil) (by rw [over]; exact .nil)⟩
  | some k =>
    obtain ⟨here, moved⟩ := more _ rfl
    obtain ⟨oi, di⟩ := k
    have split_ : segment.val.drop it.i = (oi, di) :: segment.val.drop it'.i := by
      rw [moved, ← same]
      obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp here
      rw [← eq, List.drop_eq_getElem_cons lt]
    obtain ⟨c, hc, small⟩ := known (oi, di) (by rw [← same]; exact List.mem_of_getElem? here)
    obtain ⟨o, ho, hc'⟩ := Option.bind_eq_some_iff.mp hc
    refine Gives.step fun o' h1 => ?_
    have : o' = o := ok_inj (h1.symm.trans (got_slice ho))
    subst this
    refine Gives.step fun c' h2 => ?_
    have : c' = c := ok_inj (h2.symm.trans (got_vec hc'))
    subst this
    refine Gives.step fun b h3 => ?_
    have flag := got _ h3
    -- A segment that is placed alone, by either way.
    have single : ∀ s2, Alike s1 s2 → Sound s2 → based s2 = based s1 → (rules objects s).pool? (oi, di) = none →
        Gives (alone it' s2 t1 n oi di c') fun r => match r with
          | .cont y => y.1.slice = segment ∧ Alike s y.2.1 ∧ Sound y.2.1 ∧ ∀ xs e base rows t',
              Placing (rules objects s) y.2.2.2.val (based y.2.1) (segment.val.drop y.1.i) xs e base rows → Puts y.2.2.1 (segment.val.drop y.1.i) xs t' →
                ∃ xs' rows', Placing (rules objects s) start.val (based s) segment.val xs' e base rows' ∧ Puts t segment.val xs' t'
          | .done r => ∀ e, r.1 = .Ok e → Alike s r.2.1 ∧ Sound r.2.1 ∧
              ∃ xs rows, Placing (rules objects s) start.val (based s) segment.val xs e.val (based r.2.1) rows ∧ Puts t segment.val xs r.2.2 := by
      intro s2 like2 sound2 bases free
      refine (alone_ok it' s2 t1 n oi di c').imp fun r h => ?_
      cases r with
      | done y => exact fun e bad => absurd bad (h e)
      | cont y =>
        obtain ⟨a, t', least, put, e1, e2, e3, e4⟩ := h
        obtain ⟨y1, y2, y3, y4⟩ := y
        simp only at e1 e2 e3 e4
        subst e1 e2 e3
        refine ⟨slice.trans same, alike.trans like2, sound2, fun xs e base rows t'' h g => ?_⟩
        simp only at h g
        have al : (rules objects s).align (oi, di) = power c' := by simp [rules, align, hc]
        have sz : (rules objects s).size (oi, di) = c'.bytes.val.length := by simp [rules, size, hc]
        exact later (a :: xs) e base ((.own (oi, di), a, _) :: rows) t''
          (by rw [split_]; exact .own free (al ▸ least) (by rw [sz, ← e4, ← bases]; exact h))
          (by rw [split_]; exact .cons put g)
    have flagged : ((objects.val[(oi, di).1.val]?).bind (·.data_strings.val[(oi, di).2.val]?)).getD false = b := by simp [ho, flag]
    cases b with
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      have free : (rules objects s).pool? (oi, di) = none := by simp only [rules, flagged]; rfl
      refine given (m' := alone it' s1 t1 n oi di c') ?_ ((single s1 .rfl' sound1 rfl free).imp fun r h => by cases r <;> exact h)
      same_as_alone
    | true =>
      have pool_ : (rules objects s).pool? (oi, di) = hit s (oi, di) := by simp only [rules, flagged]; rfl
      rw [ite_eq_left rfl]
      refine Gives.step fun ⟨r, s2⟩ placed => ?_
      have placed := place_ok sound1 _ _ _ placed
      cases r with
      | Err e =>
        refine Gives.step fun cf hcf => ?_
        have hcf : core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e) = cf := ok_inj hcf
        subst hcf
        refine Gives.step fun r back => Gives.ret fun e' h => ?_
        obtain ⟨_, bad⟩ := failed (r := .Ok e') back (congrArg some h)
        cases bad
      | Ok o =>
        refine Gives.step fun cf hcf => ?_
        have hcf : core.ops.control_flow.ControlFlow.Continue o = cf := ok_inj hcf
        subst hcf
        obtain ⟨like2, sound2, none_, some_⟩ := placed o rfl
        cases o with
        | none =>
          refine given (m' := alone it' s2 t1 n oi di c') ?_
            ((single s2 like2 sound2 (none_ rfl).2 (by rw [pool_, ← alike.hit]; exact (none_ rfl).1)).imp fun r h => by cases r <;> exact h)
          same_as_alone
        | some p =>
          refine Gives.step fun ⟨row, back⟩ one => Gives.step fun row' two => Gives.ret ?_
          have put := put_ok (k := (oi, di)) one two
          refine ⟨slice.trans same, alike.trans like2, sound2, fun xs e base rows t' h g => ?_⟩
          simp only at h g
          obtain ⟨j, off, inside, step⟩ := some_ p rfl
          have inside : (rules objects s).pool? (oi, di) = some (j, off) := by rw [pool_, ← alike.hit]; exact inside
          have len : (rules objects s).length j = poolSize s1 j := (alike.size j).symm
          rcases step with ⟨free, at_, end_, bases⟩ | ⟨b, there, at_, end_, bases⟩
          · exact later (_ :: xs) e base ((.pool j, n.val, _) :: rows) t'
              (by rw [split_]; exact .first inside free (by rw [len, ← end_, ← bases]; exact h))
              (by rw [split_]; exact .cons (at_ ▸ put) g)
          · exact later (_ :: xs) e base rows t'
              (by rw [split_]; exact .again inside there (by rw [← end_, ← bases]; exact h))
              (by rw [split_]; exact .cons (at_ ▸ put) g)

#print axioms pooled_ok
end WasmPlace
