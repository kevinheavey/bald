import PeComdat
import PartialLoop
import Straight

/-! What a COMDAT definition without a leader makes of its section (`bald_pe_comdat::led`). Assemblers write such definitions for the unwind
information of a function: the group has the name of the section, so that the suffix of the name can say what function it goes with.
`PeWalkRoles.Read.unled` assumes this for the walk, whose entry leaves `led` open. -/
open Aeneas Aeneas.Std Result bald_pe_comdat
open PartialLoop (bound got)
namespace PeLed
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a difference.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Definition := bald_coff_index.comdats.ComdatDefinition

theorem ok_injective {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

/-! ## The key of a group -/

omit [Foreign σ] [Calls σ] in
/-- The top bit of a number below 2^31 can be set and cleared again. -/
theorem top_bit (b : BitVec 32) (low : b.toNat < 2^31) : (b ||| 0x80000000#32) &&& 0x80000000#32 ≠ 0#32 ∧ (b ||| 0x80000000#32) &&& ~~~0x80000000#32 = b := by
  have one : ∀ i < 32, (0x80000000#32).getLsbD i = decide (i = 31) := by decide
  have zero : b.getLsbD 31 = false := Nat.testBit_lt_two_pow low
  constructor
  · intro h
    have := congrArg (·.getLsbD 31) h
    simp [one] at this
  · apply BitVec.eq_of_getLsbD_eq
    intro i lt
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, one i lt]
    by_cases e : i = 31
    · subst e; rw [zero]; rfl
    · simp only [e, lt, decide_false, decide_true, Bool.or_false, Bool.not_false, Bool.and_true]

/-- A group with the key of a section has the name of that section. -/
theorem key_name {o : bald_coff.CoffObject (σ := σ)} {si : Std.Usize} {k} (run : Key.section si = ok k) (small : si.val < 2^31) :
    Key.name k o = bald_coff.CoffObject.section_name_at o si := by
  obtain ⟨top, htop, is⟩ : ∃ t : Std.U32, Key.SECTION = ok t ∧ t.bv = 0x80000000#32 := ⟨_, by unfold Key.SECTION; rfl, by decide⟩
  unfold Key.section at run
  rw [htop] at run
  simp only [bind_ok, bind_tc_ok, lift] at run
  obtain ⟨_, _, run⟩ := bound run
  have run := ok_injective run
  have wide : 2^32 ≤ 2^System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> rw [e] ; decide
  have low : (UScalar.cast .U32 si : Std.U32).bv.toNat = si.val := by
    show (UScalar.cast .U32 si : Std.U32).val = _
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (by omega)
  generalize hx : (UScalar.cast .U32 si : Std.U32) = x at run low
  have bits := top_bit x.bv (by rw [low]; exact small)
  unfold Key.name
  rw [htop]
  simp only [bind_ok, bind_tc_ok, lift]
  have set : (k &&& top != 0#u32) = true := by
    rw [← run]
    simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv_bv_eq, UScalar.bv_and, UScalar.bv_or, is]
    exact bits.1
  rw [ite_eq_left set]
  congr 1
  apply UScalar.eq_of_val_eq
  have clear : (k &&& ~~~top).bv = x.bv := by
    rw [← run]
    simp only [UScalar.bv_and, UScalar.bv_or, UScalar.bv_not, is]
    exact bits.2
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  have : (k &&& ~~~top).val = si.val := by show (k &&& ~~~top).bv.toNat = _; rw [clear, low]
  rw [this]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## The table of leaders -/

/-- **None of the object's symbols leads section `k`**, counted from zero: in it are only static symbols with an auxiliary record at its start,
which are definitions, and symbols of other classes. `Q` is of the states of the iterator over the symbols. -/
def Alone (o : bald_coff.CoffObject (σ := σ)) (k : Nat) : Prop :=
  ∀ m, bald_coff_index.symbols.Symbols.iter o.symbols = ok m → ∃ Q : bald_coff_index.symbols.Symbols.iter.closure (σ := σ) → Prop, Q m.f ∧
    ∀ f i y f', Q f → bald_coff_index.symbols.Symbols.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeSymbol.call_mut f i = ok (y, f') → Q f' ∧
      (y.section_number.val = k+1 → y.storage_class.val ≠ 2 ∧ (y.storage_class.val = 3 ∨ y.storage_class.val = 6 → y.aux_count.val ≠ 0 ∧ y.value.val = 0))

/-- The table has no leader for such a section. -/
def Bare (index : alloc.vec.Vec (Std.U32 × Bool)) (k : Nat) : Prop := ∀ e, index.val[k]? = some e → e = (core.num.U32.MAX, false)

omit [Foreign σ] [Calls σ] in
theorem set_nothing {α : Type} : ∀ (l : List α) i, l.set_opt i none = l
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i+1 => congrArg (a :: ·) (set_nothing l i)

omit [Foreign σ] [Calls σ] in
theorem set_one {α : Type} : ∀ (l : List α) i x, l.set_opt i (some x) = l.set i x
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | a :: l, i+1, x => congrArg (a :: ·) (set_one l i x)

omit [Foreign σ] [Calls σ] in
theorem got_entry {s : Slice (Std.U32 × Bool)} {i : Std.Usize} {r}
    (run : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) s i = ok r) :
    r.1 = s.val[i.val]? ∧ (r.2 none).val = s.val ∧ ∀ y, (r.2 (some y)).val = s.val.set i.val y := by
  cases ok_injective (show ok (s[i]?, s.set_opt i) = ok r from run)
  have is (z) : (s.set_opt i z).val = s.val.set_opt i.val z := by simp
  exact ⟨by simp, (is _).trans (set_nothing _ _), fun y => (is _).trans (set_one _ _ _)⟩

theorem table_exact {T : Type} {inst : core.ops.function.FnMut T (Std.Usize × Std.Usize) Unit} {o : bald_coff.CoffObject (σ := σ)} {index} {k : Nat} (alone : Alone o k)
    (run : led.closure_1.Insts.CoreOpsFunctionFnOnceTupleVecPairU32Bool.call_once inst o () = ok index) : Bare index k := by
  unfold led.closure_1.Insts.CoreOpsFunctionFnOnceTupleVecPairU32Bool.call_once at run
  obtain ⟨s, _, run⟩ := bound run
  obtain ⟨new, hnew, run⟩ := bound run
  obtain ⟨m, hm, run⟩ := bound run
  obtain ⟨it, hit, run⟩ := bound run
  cases ok_injective hit
  obtain ⟨Q, start, gives⟩ := alone m hm
  have fresh : Bare new k := by
    obtain ⟨new', run', val, _⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneTuple2 core.clone.CloneU32 core.clone.CloneBool)
      (core.num.U32.MAX, false) (Slice.len s) (by simp [core.clone.CloneTuple2, core.clone.CloneTuple2.clone, core.clone.CloneU32, core.clone.CloneBool]))
    cases ok_injective (hnew.symm.trans run')
    intro e h
    rw [val] at h
    exact List.eq_of_mem_replicate (List.mem_of_getElem? h)
  unfold led.closure_1.Insts.CoreOpsFunctionFnOnceTupleVecPairU32Bool.call_once_loop at run
  refine PartialLoop.returns (fun x : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.map.Map (core.ops.range.Range Std.Usize)
    (bald_coff_index.symbols.Symbols.iter.closure (σ := σ))) × alloc.vec.Vec (Std.U32 × Bool) => Q x.1.iter.f ∧ Bare x.2 k) (fun v => Bare v k) ?_ ⟨start, fresh⟩ run
  rintro ⟨it, v⟩ r ⟨q, bare⟩ step
  dsimp only at q bare step
  let Next (r : ControlFlow (core.iter.adapters.enumerate.Enumerate (core.iter.adapters.map.Map (core.ops.range.Range Std.Usize)
      (bald_coff_index.symbols.Symbols.iter.closure (σ := σ))) × alloc.vec.Vec (Std.U32 × Bool)) (alloc.vec.Vec (Std.U32 × Bool))) : Prop :=
    match r with
    | .cont x => Q x.1.iter.f ∧ Bare x.2 k
    | .done v => Bare v k
  suffices Next r by cases r <;> exact this
  unfold led.closure_1.Insts.CoreOpsFunctionFnOnceTupleVecPairU32Bool.call_once_loop.body at step
  obtain ⟨⟨x, it'⟩, next, step⟩ := bound step
  have next : Q it'.iter.f ∧ ∀ n y, x = some (n, y) → y.section_number.val = k+1 → y.storage_class.val ≠ 2 ∧
      (y.storage_class.val = 3 ∨ y.storage_class.val = 6 → y.aux_count.val ≠ 0 ∧ y.value.val = 0) := by
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next at next
    obtain ⟨⟨a, m'⟩, inner, next⟩ := bound next
    have inner : core.iter.adapters.map.Map.next _ _ it.iter = ok (a, m') := inner
    unfold core.iter.adapters.map.Map.next at inner
    obtain ⟨⟨i, r'⟩, _, inner⟩ := bound inner
    cases i with
    | none =>
      cases ok_injective inner
      cases ok_injective next
      exact ⟨q, fun _ _ h => by cases h⟩
    | some i =>
      obtain ⟨⟨y, f'⟩, call, inner⟩ := bound inner
      cases ok_injective inner
      obtain ⟨_, _, next⟩ := bound next
      cases ok_injective next
      obtain ⟨q', plain⟩ := gives _ _ _ _ q call
      exact ⟨q', fun n y' h => by cases h; exact plain⟩
  obtain ⟨q', plain⟩ := next
  cases x with
  | none => cases ok_injective step; exact bare
  | some x =>
    obtain ⟨n, y⟩ := x
    have plain := plain n y rfl
    dsimp only at step
    simp only [uncurry] at step
    split at step
    · cases ok_injective step; exact ⟨q', bare⟩
    rename_i pos
    have pos : 0 < y.section_number.val := by
      have : ¬ y.section_number.val ≤ (0#i32).val := pos
      simpa using this
    obtain ⟨_, h, step⟩ := bound step
    cases ok_injective h
    obtain ⟨_, h, step⟩ := bound step
    cases ok_injective h
    obtain ⟨i1, hi1, step⟩ := bound step
    obtain ⟨⟨old, back⟩, get, step⟩ := bound step
    obtain ⟨here, keep, put⟩ := got_entry get
    dsimp only [alloc.vec.Vec.deref_mut] at here keep put
    simp only [uncurry, alloc.vec.Vec.deref_mut] at step
    -- The entry of section `k` changes only if the symbol is in that section.
    have number : i1.val = k → y.section_number.val = k+1 := by
      intro e
      have wide : 2^32 ≤ 2^System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> rw [e] ; decide
      have cast : ((IScalar.hcast .Usize y.section_number : Std.Usize).val : Int) = y.section_number.val := by
        have top := y.section_number.hBounds
        obtain ⟨z, hz, is⟩ := Straight.result (IScalar.hcast_inBounds_spec .Usize y.section_number ⟨by omega, by
          have : (UScalar.max .Usize : Int) = 2^System.Platform.numBits - 1 := by simp [UScalar.max]
          have wide : (2^32 : Int) ≤ 2^System.Platform.numBits := by exact_mod_cast wide
          simp at top
          omega⟩)
        cases ok_injective hz
        exact is
      obtain ⟨z, h1, h2, zv⟩ := Straight.minusSize (IScalar.hcast .Usize y.section_number) 1#usize (by show 1 ≤ _; omega)
      have : i1 = z := by
        first
          | exact ok_injective (hi1.symm.trans h1)
          | exact (ok_injective hi1).symm.trans h2
      subst this
      have zv : i1.val = (IScalar.hcast .Usize y.section_number : Std.Usize).val - 1 := by simpa using zv
      omega
    have same : Bare ⟨back old⟩ k := by
      cases old with
      | none => intro e h; rw [show (⟨back none⟩ : alloc.vec.Vec (Std.U32 × Bool)).val = v.val from keep] at h; exact bare e h
      | some x =>
        intro e h
        rw [show (⟨back (some x)⟩ : alloc.vec.Vec (Std.U32 × Bool)).val = v.val.set i1.val x from put x] at h
        rw [List.getElem?_set] at h
        split at h
        · rename_i eq
          split at h
          · cases h
            exact bare _ (by rw [← eq]; exact here.symm)
          · cases h
        · exact bare e h
    have other (x) (ne : i1.val ≠ k) : Bare ⟨back (some x)⟩ k := by
      intro e h
      rw [show (⟨back (some x)⟩ : alloc.vec.Vec (Std.U32 × Bool)).val = v.val.set i1.val x from put x, List.getElem?_set_ne ne] at h
      exact bare e h
    have quiet {b : Bool} (class_ : (match y.storage_class with
        | 3#uscalar => ok true
        | 6#uscalar => ok true
        | _ => ok false : Result Bool) = ok b) (yes : b = true) : y.storage_class.val = 3 ∨ y.storage_class.val = 6 := by
      subst yes
      split at class_
      · rename_i e; exact .inl (by rw [e]; rfl)
      · rename_i e; exact .inr (by rw [e]; rfl)
      · cases ok_injective class_
    cases old with
    | none => cases ok_injective step; exact ⟨q', same⟩
    | some x =>
      obtain ⟨external, local_⟩ := x
      -- What follows for a symbol that is no external one, or not the first.
      have rest (step : (do
          let b ← (match y.storage_class with
            | 3#uscalar => ok true
            | 6#uscalar => ok true
            | _ => ok false : Result Bool)
          if b then
            if y.aux_count = 0#u8 then ok (ControlFlow.cont (it', (⟨back (some (external, true))⟩ : alloc.vec.Vec (Std.U32 × Bool))))
            else if y.value != 0#u32 then ok (ControlFlow.cont (it', ⟨back (some (external, true))⟩))
            else ok (ControlFlow.cont (it', ⟨back (some (external, local_))⟩))
          else ok (ControlFlow.cont (it', ⟨back (some (external, local_))⟩))) = ok r) : Next r := by
        obtain ⟨b, hb, step⟩ := bound step
        split at step
        · rename_i yes
          have class_ := quiet hb yes
          split at step
          · rename_i zero
            cases ok_injective step
            exact ⟨q', other _ fun e => ((plain (number e)).2 class_).1 (by rw [zero]; rfl)⟩
          · split at step
            · rename_i moved
              cases ok_injective step
              exact ⟨q', other _ fun e => (bne_iff_ne.mp moved) (UScalar.eq_of_val_eq ((plain (number e)).2 class_).2)⟩
            · cases ok_injective step; exact ⟨q', same⟩
        · cases ok_injective step; exact ⟨q', same⟩
      change (if y.storage_class = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL then (if external = core.num.U32.MAX then _ else _) else _) = ok r at step
      split at step
      · rename_i two
        split at step
        · obtain ⟨_, _, step⟩ := bound step
          obtain ⟨z, _, step⟩ := bound step
          cases ok_injective step
          exact ⟨q', other _ fun e => (plain (number e)).1 (by rw [two]; simp [bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL])⟩
        · exact rest step
      · exact rest step

/-! ## `led` -/

/-- What `led` keeps from one definition of an object to the next: nothing at first, and then what it returned. As in `PeWalkRoles`. -/
inductive Held (o : bald_coff.CoffObject (σ := σ)) : Fallback → Prop
  | start : Held o none
  | next {T : Type} {inst : core.ops.function.FnMut T (Std.Usize × Std.Usize) Unit} {fallback fallback' : Fallback} {note note' : T} {d : Definition} {r}
      (before : Held o fallback) (run : led inst o d fallback note = ok (r, fallback', note')) : Held o fallback'

/-- It is the table of leaders, once there is one. -/
def Table (o : bald_coff.CoffObject (σ := σ)) (f : Fallback) : Prop := ∀ index, f = some index → ∃ (T : Type) (inst : core.ops.function.FnMut T (Std.Usize × Std.Usize) Unit),
  led.closure_1.Insts.CoreOpsFunctionFnOnceTupleVecPairU32Bool.call_once inst o () = ok index

omit [Foreign σ] [Calls σ] in
theorem contains (s : Slice Std.U8) (b : Std.U8) : core.slice.Slice.contains core.cmp.PartialEqU8 s b = ok (decide (b ∈ s.val)) := by
  unfold core.slice.Slice.contains
  induction s.val with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : b = c <;> simp [List.anyM, h, ih]
    rfl

omit [Foreign σ] [Calls σ] in
theorem begins {x y : Slice Std.U8} : ((y.val.map UScalar.val).isPrefixOf (x.val.map UScalar.val)) = true ↔ y.val <+: x.val := by
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨a, r, e, one, _⟩ := List.map_eq_append_iff.mp h.symm
    exact ⟨r, by rw [e, List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) one]⟩
  · rintro ⟨p, h⟩
    exact ⟨p.map UScalar.val, by rw [← h, List.map_append]⟩

/-- `.text$` -/
def text : List Std.U8 := [46#u8, 116#u8, 101#u8, 120#u8, 116#u8, 36#u8]

omit [Foreign σ] [Calls σ] in
theorem apart : bald_coff_index.comdats.Leader.Insts.CoreCmpPartialEqLeader.eq .Elsewhere .External = ok false ∧
    bald_coff_index.comdats.Leader.Insts.CoreCmpPartialEqLeader.eq .Elsewhere .Local = ok false := by
  constructor <;> simp [bald_coff_index.comdats.Leader.Insts.CoreCmpPartialEqLeader.eq, Aeneas.Std.Discriminant.read_discriminant, bald_coff_index.comdats.Leader.read_discriminant]

/-- Whatever else the code does, it returns the table that it has. -/
macro "passes" run:ident : tactic => `(tactic| repeat' first
  | (cases ok_injective $run; assumption)
  | (obtain ⟨_, _, $run⟩ := bound $run)
  | split at $run:ident
  | simp only [uncurry] at $run:ident)

/-- **What `led` returns:** the table stays what it was, or is made once. A definition whose leader is elsewhere, in a section that no symbol
leads, gives the section a group with its own name if that has a suffix and is not code. -/
theorem led_exact {T : Type} {inst : core.ops.function.FnMut T (Std.Usize × Std.Usize) Unit} {o : bald_coff.CoffObject (σ := σ)} {d : Definition} {f f' : Fallback} {note note' : T} {r}
    (table : Table o f) (run : led inst o d f note = ok (r, f', note')) : Table o f' ∧
      ∀ c, r = .Ok c → d.leader = .Elsewhere → Alone o d.section.val → d.section.val < 2^31 → ∀ (si : Std.Usize) t, si.val = d.section.val →
        bald_coff.CoffObject.section_name_at o si = ok t → 36#u8 ∈ t.val → ¬ text <+: t.val → follows_suffix o t (some c) = ok true := by
  unfold led at run
  simp only [lift, bind_ok, bind_tc_ok, core.option.Option.as_ref] at run
  obtain ⟨m, _, run⟩ := bound run
  cases m with
  | none =>
    refine ⟨?_, fun c e => ?_⟩
    all_goals
      dsimp only at run
      repeat obtain ⟨_, _, run⟩ := bound run
      cases ok_injective run
    · exact table
    · cases e
  | some m =>
    obtain ⟨⟨ls, b⟩, _, run⟩ := bound run
    obtain ⟨a, _, run⟩ := bound run
    obtain ⟨b1, hb1, run⟩ := bound run
    obtain ⟨immediate, himm, run⟩ := bound run
    obtain ⟨b2, hb2, run⟩ := bound run
    -- The table, for a definition that has to ask it.
    have asked {x : Fallback × Option (Std.Usize × bald_coff_types.Symbol)} {i : Std.Usize}
        (h : (do
          let (leaders, back) ← core.option.Option.get_or_insert_with (led.closure_1.Insts.CoreOpsFunctionFnOnceTupleVecPairU32Bool inst) f o
          let (at_, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) leaders i
          let leader ← core.bool.Bool.then (led.closure_2.Insts.CoreOpsFunctionFnOnceTuplePairUsizeSymbol inst) (at_ != core.num.U32.MAX) (at_, o)
          ok (back leaders, leader)) = ok x) : Table o x.1 ∧ ∃ index, x.1 = some index ∧ (Bare index i.val → x.2 = none ∧ index.val[i.val]? = some (core.num.U32.MAX, false)) := by
      obtain ⟨⟨leaders, back⟩, made, h⟩ := bound h
      obtain ⟨⟨at_, l⟩, hat, h⟩ := bound h
      obtain ⟨leader, hl, h⟩ := bound h
      cases ok_injective h
      have : Table o (some leaders) ∧ back leaders = some leaders := by
        unfold core.option.Option.get_or_insert_with at made
        cases f with
        | some old => cases ok_injective made; exact ⟨table, rfl⟩
        | none =>
          obtain ⟨new, hnew, made⟩ := bound made
          cases ok_injective made
          exact ⟨fun _ e => by cases e; exact ⟨T, inst, hnew⟩, rfl⟩
      refine ⟨by rw [this.2]; exact this.1, leaders, this.2, fun bare => ?_⟩
      have there := got _ hat
      cases bare _ there
      refine ⟨?_, there⟩
      simp [core.bool.Bool.then] at hl
      exact hl.symm
    refine ⟨?_, fun c e elsewhere alone small si t at_ called suffix data => ?_⟩
    · -- Everything after the table passes it on.
      have tab {x : Fallback × Option (Std.Usize × bald_coff_types.Symbol)} {i : Std.Usize} (h : (match (generalizing := false) immediate with
          | none => (do
            let (leaders, back) ← core.option.Option.get_or_insert_with (led.closure_1.Insts.CoreOpsFunctionFnOnceTupleVecPairU32Bool inst) f o
            let (at_, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) leaders (UScalar.cast .Usize d.section)
            let leader ← core.bool.Bool.then (led.closure_2.Insts.CoreOpsFunctionFnOnceTuplePairUsizeSymbol inst) (at_ != core.num.U32.MAX) (at_, o)
            ok (back leaders, leader))
          | some leader => ok (f, some (i, leader))) = ok x) : Table o x.1 := by
        cases immediate with
        | none => exact (asked h).1
        | some _ => cases ok_injective h; exact table
      split at run
      · split at run
        · cases ok_injective run; exact table
        · obtain ⟨⟨x, leader⟩, hx, run⟩ := bound run
          have := tab hx
          clear hx tab asked
          dsimp only at this
          passes run
      · obtain ⟨⟨x, leader⟩, hx, run⟩ := bound run
        have := tab hx
        clear hx tab asked
        dsimp only at this
        passes run
    · have cast : (UScalar.cast .Usize d.section : Std.Usize) = si := by
        apply UScalar.eq_of_val_eq
        rw [at_]
        simp only [UScalar.cast_val_eq, UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le d.section.bv.isLt (Nat.pow_le_pow_right (by decide)
          (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
      subst e
      rw [elsewhere] at hb1 hb2
      cases ok_injective (apart.1.symm.trans hb1)
      cases ok_injective (apart.2.symm.trans hb2)
      cases ok_injective (show ok none = ok immediate from himm)
      simp only [cast, core.option.Option.is_none, Option.isNone_none, ite_true, Bool.false_eq_true, ite_false] at run
      obtain ⟨⟨x, leader⟩, hx, run⟩ := bound run
      obtain ⟨tab, index, is, none_⟩ := asked hx
      dsimp only at is none_ run
      subst is
      obtain ⟨T', inst', made⟩ := tab index rfl
      obtain ⟨rfl, there⟩ := none_ (by rw [at_]; exact table_exact alone made)
      -- So the section's own name decides.
      obtain ⟨b3, hb3, run⟩ := bound run
      have : b3 = false := by
        have hb3 : (do let (_, b) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) index si; ok b) = ok b3 := hb3
        obtain ⟨⟨_, b⟩, h, hb3⟩ := bound hb3
        cases ok_injective hb3
        cases there.symm.trans (got _ h)
        rfl
      subst this
      simp only [Bool.false_eq_true, ite_false, called, bind_ok, bind_tc_ok] at run
      obtain ⟨b4, _, run⟩ := bound run
      obtain ⟨b5, hb5, run⟩ := bound run
      have : b5 = true := by
        cases b4 with
        | true => exact (ok_injective hb5).symm
        | false =>
          simp only [Bool.false_eq_true, ite_false, contains, suffix, decide_true, bind_ok, bind_tc_ok, ite_true] at hb5
          obtain ⟨b7, hb7, hb5⟩ := bound hb5
          rw [core.slice.Slice.starts_with_u8] at hb7
          have : b7 = false := by
            rw [← ok_injective hb7, Bool.eq_false_iff, ne_eq, begins]
            intro pre
            exact data (by simpa [text, Array.make] using pre)
          subst this
          exact (ok_injective hb5).symm
      subst this
      obtain ⟨key, hkey, run⟩ := bound run
      cases ok_injective run
      unfold follows_suffix
      simp only [key_name hkey (by rw [at_]; exact small), called, bind_ok, bind_tc_ok]
      rw [core.slice.cmp.PartialEqSlice.eq_u8]
      simp

theorem held_table {o : bald_coff.CoffObject (σ := σ)} {f} (h : Held o f) : Table o f := by
  induction h with
  | start => intro _ h; cases h
  | next _ run ih => exact (led_exact ih run).1

/-- **A definition without a leader names its group after the section**, as `PeWalkRoles.Read.unled` has it. -/
theorem unled_follows {T : Type} {inst : core.ops.function.FnMut T (Std.Usize × Std.Usize) Unit} {o : bald_coff.CoffObject (σ := σ)} {d : Definition} {f f' : Fallback} {note note' : T} {c}
    (held : Held o f) (run : led inst o d f note = ok (.Ok c, f', note')) (elsewhere : d.leader = .Elsewhere) (alone : Alone o d.section.val) (small : d.section.val < 2^31)
    {si : Std.Usize} {t} (at_ : si.val = d.section.val) (called : bald_coff.CoffObject.section_name_at o si = ok t) (suffix : 36#u8 ∈ t.val) (data : ¬ text <+: t.val) :
    follows_suffix o t (some c) = ok true :=
  (led_exact (held_table held) run).2 c rfl elsewhere alone small si t at_ called suffix data

#print axioms table_exact
#print axioms unled_follows
end PeLed
