import WasmReachDrain

/-! What a live file keeps without a reference: its constructors, `used` symbols that only it sees, and segments that are retained. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
namespace WasmReach
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a difference.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
theorem next_slice {T : Type} {it it' : core.slice.iter.Iter T} {o} (h : core.slice.iter.IteratorSliceIter.next it = ok (o, it')) :
    it.slice.val[it.i]? = o ∧ (o ≠ none → it' = ⟨it.slice, it.i+1⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  next lt =>
    cases ok_inj h
    exact ⟨List.getElem?_eq_getElem _, fun _ => rfl⟩
  next ge =>
    cases ok_inj h
    exact ⟨List.getElem?_eq_none (by simpa using ge), fun h => (h rfl).elim⟩

omit [Foreign σ] [Calls σ] in
/-- The next element with its number. -/
theorem next_counted {T : Type} {it it' : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)} {o}
    (count : it.count.val = it.iter.i)
    (h : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) it = ok (o, it')) :
    (o = none ∧ it.iter.slice.val.length ≤ it.iter.i) ∨ ∃ y, o = some (it.count, y) ∧ it.iter.slice.val[it.iter.i]? = some y ∧
      it'.iter = ⟨it.iter.slice, it.iter.i+1⟩ ∧ it'.count.val = it.iter.i+1 := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at h
  obtain ⟨⟨o1, it1⟩, h1, h⟩ := bound h
  obtain ⟨at_, next⟩ := next_slice h1
  cases o1 with
  | none =>
    cases ok_inj h
    exact .inl ⟨rfl, List.getElem?_eq_none_iff.mp at_⟩
  | some y =>
    obtain ⟨c, hc, h⟩ := bound h
    cases ok_inj h
    have room := (List.getElem?_eq_some_iff.mp at_).1
    have most := it.iter.slice.property
    obtain ⟨z, one, _, val⟩ := Straight.plusSize it.count 1#usize (by rw [count]; change _+1 ≤ _; omega)
    cases ok_inj (hc.symm.trans one)
    exact .inr ⟨y, rfl, at_, next (by simp), by rw [val, count]; rfl⟩

/-- A COMDAT group that another file supplies holds the definition of `s`. The linker drops it here. -/
def Dropped (o : Object) (s : Symbol) : Prop := o.comdats.val ≠ [] ∧ ¬Undefined s ∧ match s.kind.val with
  | 0 => ¬Loose s ∧ ∃ (n : Nat) (c : Chunk), o.imports.val.length+n = s.index.val ∧ o.code.val[n]? = some c ∧ c.discarded = true
  | 1 => ¬Loose s ∧ ∃ c : Chunk, o.data.val[s.index.val]? = some c ∧ c.discarded = true
  | 2 => ¬Loose s ∧ ∃ (n : Nat) (c : Chunk), o.globals.val.length+n = s.index.val ∧ o.defined_globals.val[n]? = some c ∧ c.discarded = true
  | 4 => ∃ n : Nat, o.tag_imports.val.length+n = s.index.val ∧ o.discarded_tags.val[n]? = some true
  | _ => False

/-- The object exports function `i` under a name of its own, as `export_name` asks. -/
def Renamed (o : Object) (i : Std.U32) : Prop := ∃ n, bald_wasm_object.object.Object.export_name o i = ok (some n)

/-- A symbol that only its file sees and that is `used`, so that it stays as long as the file is live. If it has an `export_name`, the export
keeps it. 3 is the kind of sections. -/
def Used (o : Object) (s : Symbol) : Prop :=
  s.kind.val ≠ 3 ∧ s.flags.val &&& 3 = 2 ∧ s.flags.val &&& 0x80 ≠ 0 ∧ ¬(s.kind.val = 0 ∧ Renamed o s.index)

theorem local_ok {s : Symbol} {b} (h : bald_wasm_object.object.Symbol.local s = ok b) : b = true ↔ s.flags.val &&& 3 = 2 := by
  unfold bald_wasm_object.object.Symbol.local at h
  simp only [lift, bind_ok] at h
  rw [← ok_inj h, decide_eq_true_iff, UScalar.eq_equiv, UScalar.val_and]; rfl

theorem local_no_strip_ok {o : Object} {s : Symbol} {b} (h : reach.local_no_strip o s = ok b) : b = true ↔ Used o s := by
  unfold reach.local_no_strip at h
  unfold Used
  split at h
  swap
  next k =>
    have k : s.kind.val = 3 := by simpa using k
    rw [← ok_inj h]; simp [k]
  next k =>
  have k : s.kind.val ≠ 3 := by simpa using k
  obtain ⟨b1, h1, h⟩ := bound h
  have h1 := local_ok h1
  split at h
  swap
  next l =>
    rw [← ok_inj h]
    exact ⟨nofun, fun u => (l (h1.mpr u.2.1)).elim⟩
  next l =>
  have l := h1.mp l
  simp only [lift, bind_ok] at h
  have flag : (s.flags &&& 128#u32 != 0#u32) = true ↔ s.flags.val &&& 0x80 ≠ 0 := by
    rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, UScalar.val_and]; rfl
  split at h
  swap
  next f =>
    rw [← ok_inj h]
    exact ⟨nofun, fun u => (f (flag.mpr u.2.2.1)).elim⟩
  next f =>
  have f := flag.mp f
  obtain ⟨b2, h2, h⟩ := bound h
  suffices b2 = true ↔ s.kind.val = 0 ∧ Renamed o s.index by
    rw [← ok_inj h]
    cases b2 <;> simp_all
  split at h2
  next z =>
    have z : s.kind.val = 0 := by rw [z]; rfl
    obtain ⟨r, h3, h2⟩ := bound h2
    rw [← ok_inj h2]
    unfold Renamed
    rw [h3]
    cases r <;> simp [core.option.Option.is_some, z]
  next z =>
    have z : s.kind.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq (by rw [e]; rfl))
    rw [← ok_inj h2]; simp [z]

/-- The number of a definition without the object's imports, as Bald computes it. -/
theorem own_index {imports : List α} {n : Std.Usize} {i : Std.U32} {a c : Std.Usize} (count : n.val = imports.length)
    (le : imports.length ≤ i.val) (cast : lift (UScalar.cast .Usize i) = ok a)
    (h : a - n = ok c ∨ lift (Std.Usize.wrapping_sub a n) = ok c) : imports.length+c.val = i.val := by
  have a_ : a.val = i.val := by rw [← ok_inj cast]; exact size_ok _
  have : c.val = a.val-n.val := h.elim (minus_ok (by omega)) (wrap_ok (by omega))
  omega

omit [Calls σ] in
theorem groupable_ok {o : Object} {s : Symbol} {r} (numbered : Numbered o) (mem : s ∈ o.symbols.val)
    (h : bald_wasm_object.object.Object.groupable o s = ok r) : (∃ c, r = some c ∧ c.discarded = true) ↔ s.kind.val ≠ 4 ∧ Dropped o s := by
  have numbers := numbered s mem
  unfold bald_wasm_object.object.Object.groupable at h
  unfold Dropped
  obtain ⟨b, hb, h⟩ := bound h
  have hb : b = true ↔ o.comdats.val = [] := by
    rw [← ok_inj hb]; simp
  split at h
  next e => rw [← ok_inj h]; simp [hb.mp e]
  next e =>
  have e := mt hb.mpr e
  obtain ⟨b1, h1, h⟩ := bound h
  split at h
  next u => rw [← ok_inj h]; simp [(undefined_ok h1).mp u]
  next u =>
  have u := mt (undefined_ok h1).mpr u
  obtain ⟨b2, h2, h⟩ := bound h
  have shut : Loose s → r = none → ((∃ c, r = some c ∧ c.discarded = true) ↔ s.kind.val ≠ 4 ∧ o.comdats.val ≠ [] ∧ ¬Undefined s ∧
      match s.kind.val with
      | 0 => ¬Loose s ∧ ∃ (n : Nat) (c : Chunk), o.imports.val.length+n = s.index.val ∧ o.code.val[n]? = some c ∧ c.discarded = true
      | 1 => ¬Loose s ∧ ∃ c : Chunk, o.data.val[s.index.val]? = some c ∧ c.discarded = true
      | 2 => ¬Loose s ∧ ∃ (n : Nat) (c : Chunk), o.globals.val.length+n = s.index.val ∧ o.defined_globals.val[n]? = some c ∧ c.discarded = true
      | 4 => ∃ n : Nat, o.tag_imports.val.length+n = s.index.val ∧ o.discarded_tags.val[n]? = some true
      | _ => False) := by
    rintro l rfl
    refine ⟨fun h => by simp at h, fun h => ?_⟩
    obtain ⟨four, _, _, h⟩ := h
    split at h
    · exact (h.1 l).elim
    · exact (h.1 l).elim
    · exact (h.1 l).elim
    · rename_i k; exact (four k).elim
    · exact h.elim
  split at h
  next c => exact shut (.inl ((common_ok h2).mp c)) (ok_inj h).symm
  next c2 =>
  obtain ⟨b3, h3, h⟩ := bound h
  split at h
  next c => exact shut (.inr ((absolute_ok h3).mp c)) (ok_inj h).symm
  next c3 =>
  have tight : ¬Loose s := by
    rintro (l | l)
    · exact c2 ((common_ok h2).mpr l)
    · exact c3 ((absolute_ok h3).mpr l)
  have numbers := (numbers u).2 tight
  -- The definition behind an index is one.
  have single : ∀ {l : List Chunk} {base : Nat} {ci : Std.Usize} {c : Chunk}, base+ci.val = s.index.val → l[ci.val]? = some c →
      ((∃ c', some c = some c' ∧ c'.discarded = true) ↔ ∃ (n : Nat) (c : Chunk), base+n = s.index.val ∧ l[n]? = some c ∧ c.discarded = true) := by
    intro l base ci c place hc
    constructor
    · rintro ⟨_, e, d⟩
      cases e
      exact ⟨ci.val, c, place, hc, d⟩
    · rintro ⟨n, c', place', hc', d⟩
      have : n = ci.val := by omega
      subst this
      cases Option.some.inj (hc'.symm.trans hc)
      exact ⟨_, rfl, d⟩
  split at h
  next k =>
    have k : s.kind.val = 0 := by rw [k]; rfl
    obtain ⟨i, hi, h⟩ := bound h
    obtain ⟨ci, hc, h⟩ := bound h
    obtain ⟨c, hx, h⟩ := bound h
    have place := own_index (imports := o.imports.val) (n := alloc.vec.Vec.len o.imports) (by simp) (numbers.1 k) hi
      (by first | exact .inl hc | exact .inr hc)
    rw [← ok_inj h, single place (vec_ok hx), k]
    simp [e, u, tight]
  next k =>
    have k : s.kind.val = 1 := by rw [k]; rfl
    obtain ⟨i, hi, h⟩ := bound h
    obtain ⟨c, hx, h⟩ := bound h
    have hx := vec_ok hx
    rw [show i.val = s.index.val by rw [← ok_inj hi]; exact size_ok _] at hx
    rw [← ok_inj h, k]
    simp [e, u, tight, hx]
  next k =>
    have k : s.kind.val = 2 := by rw [k]; rfl
    obtain ⟨i, hi, h⟩ := bound h
    obtain ⟨ci, hc, h⟩ := bound h
    obtain ⟨c, hx, h⟩ := bound h
    have place := own_index (imports := o.globals.val) (n := alloc.vec.Vec.len o.globals) (by simp) (numbers.2 k) hi
      (by first | exact .inl hc | exact .inr hc)
    rw [← ok_inj h, single place (vec_ok hx), k]
    simp [e, u, tight]
  next k0 k1 k2 =>
    have k0 : s.kind.val ≠ 0 := fun e => k0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have k1 : s.kind.val ≠ 1 := fun e => k1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have k2 : s.kind.val ≠ 2 := fun e => k2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    rw [← ok_inj h]
    refine ⟨fun h => by simp at h, fun h => ?_⟩
    obtain ⟨four, _, _, h⟩ := h
    split at h
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · exact h.elim

omit [Calls σ] in
theorem discarded_ok {o : Object} {s : Symbol} {b} (numbered : Numbered o) (mem : s ∈ o.symbols.val)
    (h : bald_wasm_object.object.Object.discarded o s = ok b) : b = true ↔ Dropped o s := by
  have given : ∀ {r : Option Chunk} {b}, core.option.Option.is_some_and
      bald_wasm_object.object.Object.discarded.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ChunkBool r () = ok b →
      (b = true ↔ ∃ c, r = some c ∧ c.discarded = true) := by
    intro r b h
    cases r with
    | none => simp [core.option.Option.is_some_and] at h; simp [h]
    | some c =>
      simp [core.option.Option.is_some_and, bald_wasm_object.object.Object.discarded.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ChunkBool.call_once] at h
      simp [h]
  -- A tag that is imported, or is in no group.
  have quiet : ∀ {r b}, s.kind.val = 4 → ¬Dropped o s → bald_wasm_object.object.Object.groupable o s = ok r →
      core.option.Option.is_some_and
        bald_wasm_object.object.Object.discarded.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ChunkBool r () = ok b → (b = true ↔ Dropped o s) := by
    intro r b k no h1 h2
    rw [given h2, groupable_ok numbered mem h1]
    exact ⟨fun h => (h.1 k).elim, fun h => (no h).elim⟩
  unfold bald_wasm_object.object.Object.discarded at h
  split at h
  next k =>
    have k : s.kind.val = 4 := by rw [k]; rfl
    obtain ⟨b1, h1, h⟩ := bound h
    have h1 : b1 = true ↔ o.comdats.val = [] := by rw [← ok_inj h1]; simp
    split at h
    next e =>
      obtain ⟨r, h2, h⟩ := bound h
      exact quiet k (fun d => d.1 (h1.mp e)) h2 h
    next e =>
    obtain ⟨b2, h2, h⟩ := bound h
    split at h
    next u =>
      obtain ⟨r, h3, h⟩ := bound h
      exact quiet k (fun d => d.2.1 ((undefined_ok h2).mp u)) h3 h
    next u =>
    have u := mt (undefined_ok h2).mpr u
    obtain ⟨i, hi, h⟩ := bound h
    obtain ⟨ci, hc, h⟩ := bound h
    have h := vec_ok h
    have place := own_index (imports := o.tag_imports.val) (n := alloc.vec.Vec.len o.tag_imports) (by simp) ((numbered s mem u).1 k) hi
      (by first | exact .inl hc | exact .inr hc)
    unfold Dropped
    rw [k]
    refine ⟨fun e' => ⟨mt h1.mpr e, u, ci.val, place, by rw [h, e']⟩, ?_⟩
    rintro ⟨_, _, n, place', on⟩
    have : n = ci.val := by omega
    subst this
    exact Option.some.inj (h.symm.trans on)
  next k =>
    have k : s.kind.val ≠ 4 := fun e => k (UScalar.eq_of_val_eq (by rw [e]; rfl))
    obtain ⟨r, h1, h⟩ := bound h
    rw [given h, groupable_ok numbered mem h1]
    exact and_iff_right k

/-- A constructor is queued, or the copy of it that is kept in place of a discarded one. -/
def CtorQueued (o : Object) (oi : Std.Usize) (kept : Str → Option Ref) (p : Ref → Prop) (si : Std.Usize) : Prop :=
  ∀ s, o.symbols.val[si.val]? = some s →
    (¬Dropped o s → p (oi, si)) ∧
    (Dropped o s → s.flags.val &&& 3 ≠ 2 → ∀ r, kept s.name = some r → p r)

/-- **A live file has its roots.** `p` says which symbols are marked or queued. -/
structure Rooted (o : Object) (oi : Std.Usize) (kept : Str → Option Ref) (p : Ref → Prop) (data : Reachable) : Prop where
  constructors : ∀ c ∈ o.constructors.val, CtorQueued o oi kept p c.2
  used : ∀ (si : Std.Usize) s, o.symbols.val[si.val]? = some s → Used o s →
    ¬Dropped o s → p (oi, si)
  retained : ∀ (di : Std.Usize) d, o.data.val[di.val]? = some d → d.retain = true → d.discarded = false → held data (oi, di)

/-- What `root_file` does besides. -/
structure Seeded (o : Object) (oi : Std.Usize) (q q' : List Ref) (d d' : Reachable) : Prop where
  good : Good d'
  queue : ∀ r ∈ q, r ∈ q'
  data : ∀ r, held d r → held d' r
  new : ∀ r, held d' r → held d r ∨ r.1 = oi ∧ ∃ c, o.data.val[r.2.val]? = some c ∧ ∀ n ∈ named (relocsOf o c), (oi, n) ∈ q'

variable {o : Object} {T : Type} {inst : core.ops.function.Fn T Str (Option Ref)} {kept : T} {find : Str → Option Ref}

omit [Calls σ] in
theorem constructors_ok (numbered : Numbered o) (finds : ∀ n r, inst.call kept n = ok r → r = find n) {q q' : Queue} {oi : Std.Usize} {it}
    (from_ : alloc.vec.IntoIteratorSharedVec.into_iter o.constructors = ok it)
    (run : reach.root_file_loop0 inst o it q o.lazy o.shared_weak o.suspensions o.import_constraints o.lazy_offers o.weak_offers
      o.redirected_imports o.relocations o.direct_calls o.initializer_symbols o.name o.origins o.memory64 o.type_info o.imports o.globals
      o.tables o.table_types o.defined_globals o.global_types o.global_refs o.tag_imports o.tags o.discarded_tags o.functions o.code
      o.code_ref_funcs o.custom_type_relocs o.data o.data_passive o.runtime_data_segments o.code_data_refs o.elements
      o.runtime_element_segments o.code_element_refs o.data_names o.data_strings o.symbols o.symbol_ranks o.symbol_end_rank o.constructors
      o.comdats o.rejected_comdats o.features o.exports o.export_names o.custom o.producers o.debug_names oi kept = ok q') :
    (∀ r ∈ q.val, r ∈ q'.val) ∧ ∀ p ∈ o.constructors.val, CtorQueued o oi find (· ∈ q'.val) p.2 := by
  cases ok_inj from_
  unfold reach.root_file_loop0 at run
  have more : ∀ {a b : Ref → Prop} {si}, (∀ r, a r → b r) → CtorQueued o oi find a si → CtorQueued o oi find b si := fun up h s hs =>
    ⟨fun d => up _ ((h s hs).1 d), fun d l r e => up _ ((h s hs).2 d l r e)⟩
  refine PartialLoop.returns (fun x : core.slice.iter.Iter (Std.U32 × Std.Usize) × Queue => x.1.slice.val = o.constructors.val ∧
      (∀ r ∈ q.val, r ∈ x.2.val) ∧ ∀ j p, j < x.1.i → o.constructors.val[j]? = some p → CtorQueued o oi find (· ∈ x.2.val) p.2)
    (fun y => (∀ r ∈ q.val, r ∈ y.val) ∧ ∀ p ∈ o.constructors.val, CtorQueued o oi find (· ∈ y.val) p.2) ?_
    ⟨by simp [alloc.vec.Vec.deref], fun _ h => h, fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩ run
  rintro ⟨it, q1⟩ x ⟨same, grows, past⟩ step
  dsimp only at same grows past step
  unfold reach.root_file_loop0.body at step
  obtain ⟨⟨o4, it1⟩, hn, step⟩ := bound step
  obtain ⟨at_, next⟩ := next_slice hn
  rw [same] at at_
  cases o4 with
  | none =>
    cases ok_inj step
    refine ⟨grows, fun p mem => ?_⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
    exact past j p (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 (List.getElem?_eq_none_iff.mp at_)) hj
  | some p =>
    obtain ⟨prio, si⟩ := p
    cases next (by simp)
    simp only [uncurry] at step
    obtain ⟨s1, hs, step⟩ := bound step
    have hs := vec_ok hs
    obtain ⟨b5, hd, step⟩ := bound step
    have hd := discarded_ok (o := o) numbered (List.mem_of_getElem? hs) hd
    -- Each way through the round leaves a queue that has the root.
    have finish : ∀ q2 : Queue, (∀ r ∈ q1.val, r ∈ q2.val) → CtorQueued o oi find (· ∈ q2.val) si →
        (⟨it.slice, it.i+1⟩ : core.slice.iter.Iter (Std.U32 × Std.Usize)).slice.val = o.constructors.val ∧ (∀ r ∈ q.val, r ∈ q2.val) ∧
          ∀ j p, j < it.i+1 → o.constructors.val[j]? = some p → CtorQueued o oi find (· ∈ q2.val) p.2 := by
      intro q2 up now
      refine ⟨same, fun r h => up r (grows r h), fun j p lt hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact more up (past j p lt hj)
      · cases Option.some.inj (hj.symm.trans at_); exact now
    have unique : ∀ {s}, o.symbols.val[si.val]? = some s → s = s1 := fun h => Option.some.inj (h.symm.trans hs)
    split at step
    next dropped =>
      subst dropped
      obtain ⟨b6, hl, step⟩ := bound step
      split at step
      next own =>
        cases ok_inj step
        refine finish _ (fun _ h => h) fun s h => ?_
        cases unique h
        exact ⟨fun e => (e (hd.mp rfl)).elim, fun _ l => (l ((local_ok hl).mp own)).elim⟩
      next =>
        obtain ⟨o5, hk, step⟩ := bound step
        have hk := finds _ _ hk
        cases o5 with
        | none =>
          cases ok_inj step
          refine finish _ (fun _ h => h) fun s h => ?_
          cases unique h
          exact ⟨fun e => (e (hd.mp rfl)).elim, fun _ _ r e => by rw [← hk] at e; cases e⟩
        | some r1 =>
          obtain ⟨q2, hq, step⟩ := bound step
          have hq := push_ok hq
          cases ok_inj step
          refine finish _ (fun r h => by rw [hq]; exact List.mem_append_left _ h) fun s h => ?_
          cases unique h
          refine ⟨fun e => (e (hd.mp rfl)).elim, fun _ _ r e => ?_⟩
          rw [← hk] at e
          cases e
          rw [hq]; simp
    next live =>
      obtain ⟨q2, hq, step⟩ := bound step
      have hq := push_ok hq
      cases ok_inj step
      refine finish _ (fun r h => by rw [hq]; exact List.mem_append_left _ h) fun s h => ?_
      cases unique h
      exact ⟨fun _ => by rw [hq]; simp, fun e => (live (hd.mpr e)).elim⟩

theorem used_ok {q q' : Queue} {o : Object} {oi : Std.Usize} {it} (numbered : Numbered o) (from_ : it.iter.slice.val = o.symbols.val) (zero : it.iter.i = 0)
    (count : it.count.val = 0)
    (run : reach.root_file_loop1 o it q o.lazy o.shared_weak o.suspensions o.import_constraints o.lazy_offers o.weak_offers
      o.redirected_imports o.relocations o.direct_calls o.initializer_symbols o.name o.origins o.memory64 o.type_info o.imports o.globals
      o.tables o.table_types o.defined_globals o.global_types o.global_refs o.tag_imports o.tags o.discarded_tags o.functions o.code
      o.code_ref_funcs o.custom_type_relocs o.data o.data_passive o.runtime_data_segments o.code_data_refs o.elements
      o.runtime_element_segments o.code_element_refs o.data_names o.data_strings o.symbols o.symbol_ranks o.symbol_end_rank o.constructors
      o.comdats o.rejected_comdats o.features o.exports o.export_names o.custom o.producers o.debug_names oi = ok q') :
    (∀ r ∈ q.val, r ∈ q'.val) ∧ ∀ (si : Std.Usize) s, o.symbols.val[si.val]? = some s → Used o s →
      ¬Dropped o s → (oi, si) ∈ q'.val := by
  unfold reach.root_file_loop1 at run
  refine PartialLoop.returns (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Symbol) × Queue =>
      x.1.iter.slice.val = o.symbols.val ∧ x.1.count.val = x.1.iter.i ∧ (∀ r ∈ q.val, r ∈ x.2.val) ∧
      ∀ (si : Std.Usize) s, si.val < x.1.iter.i → o.symbols.val[si.val]? = some s → Used o s →
        ¬Dropped o s → (oi, si) ∈ x.2.val)
    (fun y => (∀ r ∈ q.val, r ∈ y.val) ∧ ∀ (si : Std.Usize) s, o.symbols.val[si.val]? = some s → Used o s →
      ¬Dropped o s → (oi, si) ∈ y.val) ?_
    ⟨from_, by rw [count, zero], fun _ h => h, fun si _ lt => by dsimp only at lt; omega⟩ run
  rintro ⟨it, q1⟩ x ⟨same, count, grows, past⟩ step
  dsimp only at same count grows past step
  unfold reach.root_file_loop1.body at step
  obtain ⟨⟨o4, it1⟩, hn, step⟩ := bound step
  rcases next_counted count hn with ⟨rfl, out⟩ | ⟨s1, rfl, at_, next, count1⟩
  · cases ok_inj step
    rw [same] at out
    exact ⟨grows, fun si s hs => past si s (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hs).1 out) hs⟩
  rw [same] at at_
  simp only [uncurry] at step
  obtain ⟨b5, hu, step⟩ := bound step
  have hu := local_no_strip_ok (o := o) hu
  have finish : ∀ q2 : Queue, (∀ r ∈ q1.val, r ∈ q2.val) →
      (Used o s1 → ¬Dropped o s1 → (oi, it.count) ∈ q2.val) →
      it1.iter.slice.val = o.symbols.val ∧ it1.count.val = it1.iter.i ∧ (∀ r ∈ q.val, r ∈ q2.val) ∧
        ∀ (si : Std.Usize) s, si.val < it1.iter.i → o.symbols.val[si.val]? = some s → Used o s →
          ¬Dropped o s → (oi, si) ∈ q2.val := by
    intro q2 up now
    refine ⟨by rw [next]; exact same, by rw [count1, next], fun r h => up r (grows r h), fun si s lt hs one two => ?_⟩
    rw [next] at lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | e
    · exact up _ (past si s lt hs one two)
    · have : si = it.count := UScalar.eq_of_val_eq (by rw [e, count])
      subst this
      rw [e] at hs
      cases Option.some.inj (hs.symm.trans at_)
      exact now one two
  split at step
  next =>
    obtain ⟨b6, hd, step⟩ := bound step
    have hd := discarded_ok (o := o) numbered (List.mem_of_getElem? at_) hd
    split at step
    next dropped =>
      cases ok_inj step
      exact finish _ (fun _ h => h) fun _ e => (e (hd.mp dropped)).elim
    next =>
      obtain ⟨q2, hq, step⟩ := bound step
      have hq := push_ok hq
      cases ok_inj step
      exact finish _ (fun r h => by rw [hq]; exact List.mem_append_left _ h) fun _ _ => by rw [hq]; simp
  next no =>
    cases ok_inj step
    exact finish _ (fun _ h => h) fun e => (no (hu.mpr e)).elim

omit [Calls σ] in
theorem retained_ok {q q' : Queue} {d d' : Reachable} {o : Object} {oi : Std.Usize} {it} (good : Good d) (from_ : it.iter.slice.val = o.data.val)
    (zero : it.iter.i = 0) (count : it.count.val = 0)
    (run : reach.root_file_loop2 o it q d o.lazy o.shared_weak o.suspensions o.import_constraints o.lazy_offers o.weak_offers
      o.redirected_imports o.relocations o.direct_calls o.initializer_symbols o.name o.origins o.memory64 o.type_info o.imports o.globals
      o.tables o.table_types o.defined_globals o.global_types o.global_refs o.tag_imports o.tags o.discarded_tags o.functions o.code
      o.code_ref_funcs o.custom_type_relocs o.data o.data_passive o.runtime_data_segments o.code_data_refs o.elements
      o.runtime_element_segments o.code_element_refs o.data_names o.data_strings o.symbols o.symbol_ranks o.symbol_end_rank o.constructors
      o.comdats o.rejected_comdats o.features o.exports o.export_names o.custom o.producers o.debug_names oi = ok (q', d')) :
    Seeded o oi q.val q'.val d d' ∧
      ∀ (di : Std.Usize) c, o.data.val[di.val]? = some c → c.retain = true → c.discarded = false → held d' (oi, di) := by
  unfold reach.root_file_loop2 at run
  refine PartialLoop.returns (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Chunk) × Queue × Reachable =>
      x.1.iter.slice.val = o.data.val ∧ x.1.count.val = x.1.iter.i ∧ Seeded o oi q.val x.2.1.val d x.2.2 ∧
      ∀ (di : Std.Usize) c, di.val < x.1.iter.i → o.data.val[di.val]? = some c → c.retain = true → c.discarded = false → held x.2.2 (oi, di))
    (fun y => Seeded o oi q.val y.1.val d y.2 ∧
      ∀ (di : Std.Usize) c, o.data.val[di.val]? = some c → c.retain = true → c.discarded = false → held y.2 (oi, di)) ?_
    ⟨from_, by rw [count, zero], ⟨good, fun _ h => h, fun _ h => h, fun _ h => .inl h⟩, fun di _ lt => by dsimp only at lt; omega⟩ run
  rintro ⟨it, q1, d1⟩ x ⟨same, count, seeded, past⟩ step
  dsimp only at same count seeded past step
  unfold reach.root_file_loop2.body at step
  obtain ⟨⟨o4, it1⟩, hn, step⟩ := bound step
  rcases next_counted count hn with ⟨rfl, out⟩ | ⟨c, rfl, at_, next, count1⟩
  · cases ok_inj step
    rw [same] at out
    exact ⟨seeded, fun di s hs => past di s (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hs).1 out) hs⟩
  rw [same] at at_
  simp only [uncurry] at step
  have finish : ∀ (q2 : Queue) (d2 : Reachable), Seeded o oi q.val q2.val d d2 → (∀ r, held d1 r → held d2 r) →
      (c.retain = true → c.discarded = false → held d2 (oi, it.count)) →
      it1.iter.slice.val = o.data.val ∧ it1.count.val = it1.iter.i ∧ Seeded o oi q.val q2.val d d2 ∧
        ∀ (di : Std.Usize) c, di.val < it1.iter.i → o.data.val[di.val]? = some c → c.retain = true → c.discarded = false → held d2 (oi, di) := by
    intro q2 d2 seeded up now
    refine ⟨by rw [next]; exact same, by rw [count1, next], seeded, fun di c' lt hs one two => ?_⟩
    rw [next] at lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | e
    · exact up _ (past di c' lt hs one two)
    · have : di = it.count := UScalar.eq_of_val_eq (by rw [e, count])
      subst this
      rw [e] at hs
      cases Option.some.inj (hs.symm.trans at_)
      exact now one two
  split at step
  swap
  next no => cases ok_inj step; exact finish _ _ seeded (fun _ h => h) fun e => (no e).elim
  split at step
  next dropped => cases ok_inj step; exact finish _ _ seeded (fun _ h => h) fun _ e => by rw [dropped] at e; cases e
  obtain ⟨⟨b5, d2⟩, hi, step⟩ := bound step
  obtain ⟨good2, exact_, old⟩ := insert_exact seeded.good hi
  have up : ∀ r, held d1 r → held d2 r := fun r h => (exact_ r).mpr (.inr h)
  have now : held d2 (oi, it.count) := (exact_ _).mpr (.inl rfl)
  simp only [uncurry] at step
  split at step
  next =>
    obtain ⟨q2, hq, step⟩ := bound step
    have hq : reach.push_relocs q1 o oi c = ok q2 := hq
    have hq := relocs_exact hq
    cases ok_inj step
    have more : ∀ r ∈ q1.val, r ∈ q2.val := fun r h => by rw [hq]; exact List.mem_append_left _ h
    refine finish _ _ ⟨good2, fun r h => more r (seeded.queue r h), fun r h => up r (seeded.data r h), fun r h => ?_⟩ up fun _ _ => now
    rcases (exact_ _).mp h with rfl | h
    · refine .inr ⟨rfl, c, by rw [count]; exact at_, fun n mem => ?_⟩
      rw [hq]; exact List.mem_append_right _ (List.mem_map_of_mem mem)
    · exact (seeded.new r h).imp id fun ⟨e, c, hc, all⟩ => ⟨e, c, hc, fun n mem => more _ (all n mem)⟩
  next known =>
    cases ok_inj step
    refine finish _ _ ⟨good2, seeded.queue, fun r h => up r (seeded.data r h), fun r h => ?_⟩ up fun _ _ => now
    rcases (exact_ _).mp h with rfl | h
    · exact seeded.new _ (old (by simpa using known))
    · exact seeded.new r h

/-- **`root_file` queues what a live file keeps.** -/
theorem root_file_exact (finds : ∀ n r, inst.call kept n = ok r → r = find n) {q q' : Queue} {d d' : Reachable} {oi : Std.Usize} (numbered : Numbered o)
    (good : Good d) (run : reach.root_file inst q d o oi kept = ok (q', d')) :
    Seeded o oi q.val q'.val d d' ∧ Rooted o oi find (· ∈ q'.val) d' := by
  unfold reach.root_file at run
  obtain ⟨it, h1, run⟩ := bound run
  obtain ⟨q1, h2, run⟩ := bound run
  obtain ⟨it1, h3, run⟩ := bound run
  obtain ⟨it2, h4, run⟩ := bound run
  obtain ⟨q2, h5, run⟩ := bound run
  obtain ⟨it3, h6, run⟩ := bound run
  obtain ⟨it4, h7, run⟩ := bound run
  obtain ⟨grow1, constructors⟩ := constructors_ok numbered finds h1 h2
  cases ok_inj h3
  cases ok_inj h4
  cases ok_inj h6
  cases ok_inj h7
  obtain ⟨grow2, used⟩ := used_ok numbered (by simp [alloc.vec.Vec.deref]) rfl rfl h5
  obtain ⟨seeded, retained⟩ := retained_ok good (by simp [alloc.vec.Vec.deref]) rfl rfl run
  refine ⟨⟨seeded.good, fun r h => seeded.queue r (grow2 r (grow1 r h)), seeded.data, seeded.new⟩, fun p mem s hs => ?_, fun si s hs one two => ?_, retained⟩
  · have up : ∀ r ∈ q1.val, r ∈ q'.val := fun r h => seeded.queue r (grow2 r h)
    exact ⟨fun d => up _ ((constructors p mem s hs).1 d), fun d l r e => up _ ((constructors p mem s hs).2 d l r e)⟩
  · exact seeded.queue _ (used si s hs one two)

#print axioms discarded_ok
#print axioms root_file_exact
end WasmReach
