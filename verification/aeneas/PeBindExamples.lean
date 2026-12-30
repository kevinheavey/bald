import PeBindRows
import PeWalkCases

/-! Small tables of names, for which the assumptions of `PeBindRows` and `PeBindSearch` hold. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc
open PeWalkCases (ref vec slice byte pointer links records one object number led7)
open PeBindRows
open PeNameChains (Map Leads)
open bald_pe_comdat (Comdat Key)
namespace PeBindExamples
set_option linter.unusedSimpArgs false

/-- One more round of a loop. -/
theorem turn {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} {r : Result β} (now : body x = ok (.cont y)) (rest : loop body y = r) : loop body x = r := by
  rw [loop, now]; simpa using rest

/-- The last round. -/
theorem halt {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (now : body x = ok (.done y)) : loop body x = ok y := by
  rw [loop, now]; simp

/-- A loop over an iterator returns if each of its rounds does. `Fine` is of what is left and what the loop has so far. -/
theorem returns {I X A B : Type} {it : core.iter.traits.iterator.Iterator I X} {i : I} {xs : List X} (yields : it.Yields i xs) (Fine : List X → A → Prop)
    {body : I × A → Result (ControlFlow (I × A) B)} (last : ∀ i j a, it.next i = ok (none, j) → ∃ b, body (i, a) = ok (.done b))
    (step : ∀ i j a x rest, Fine (x :: rest) a → x ∈ xs → it.next i = ok (some x, j) →
      (∃ b, body (i, a) = ok (.done b)) ∨ ∃ a', body (i, a) = ok (.cont (j, a')) ∧ Fine rest a') (a : A) (fine : Fine xs a) :
    ∃ b, loop body (i, a) = ok b := by
  induction yields generalizing a with
  | nil next =>
    obtain ⟨b, h⟩ := last _ _ a next
    exact ⟨b, by rw [loop, h]; simp⟩
  | cons next _ ih =>
    rcases step _ _ a _ _ fine (by simp) next with ⟨b, h⟩ | ⟨a', h, fine⟩
    · exact ⟨b, by rw [loop, h]; simp⟩
    · obtain ⟨b, h'⟩ := ih (fun i j a x rest fine mem => step i j a x rest fine (by simp [mem])) a' fine
      exact ⟨b, by rw [loop, h]; simpa using h'⟩

/-- A definition without a section comes before two sections. The first of those counts. -/
theorem first : (firstSection [.Absolute 7#u64, .Section (ref 1 5) 0#u32, .Section (ref 1 5) 4#u32]).map PeBindSearch.place = some (1, 5) :=
  first_right ⟨ref 1 5, 0#u32, by simp⟩ fun m v h => by simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

def known : alloc.vec.Vec (alloc.vec.Vec Definition) := vec [vec [.Absolute 7#u64, .Section (ref 1 6) 0#u32]]

theorem known_val : known.val = [vec [.Absolute 7#u64, .Section (ref 1 6) 0#u32]] := rfl

/-- A second definition of a name, beside one that has a history. -/
theorem added : ∃ d' all', bald_pe_gc_definitions.Definition.add (.Section (ref 1 5) 0#u32) (.Section (ref 1 7) 0#u32) known = ok (d', all') ∧
    history all' d' = [.Section (ref 1 5) 0#u32, .Section (ref 1 7) 0#u32] ∧ history all' (.Alternatives 0#usize) = [.Absolute 7#u64, .Section (ref 1 6) 0#u32] := by
  obtain ⟨d', all', run⟩ : ∃ d' all', bald_pe_gc_definitions.Definition.add (.Section (ref 1 5) 0#u32) (.Section (ref 1 7) 0#u32) known = ok (d', all') := by
    unfold bald_pe_gc_definitions.Definition.add
    simp only [lift, bind_ok]
    obtain ⟨all', run, _⟩ := Straight.result (alloc.vec.Vec.push_spec known (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 2#usize
      [(.Section (ref 1 5) 0#u32 : Definition), .Section (ref 1 7) 0#u32]))) (by show known.val.length < _; rw [known_val]; simp; scalar_tac))
    rw [run]
    exact ⟨_, _, bind_ok _ _⟩
  obtain ⟨h, _, others⟩ := add_exact (fun i h => by cases h) run
  refine ⟨d', all', run, h, (others _ fun i h => ?_).trans rfl⟩
  cases h
  exact ⟨by rw [known_val]; decide, by simp⟩

/-- What `section` asks of one definition. -/
theorem closure (a : Unit) (d : Definition) : bald_pe_gc_definitions.Definitions.section.closure.Insts.CoreOpsFunctionFnMutTupleShared2DefinitionOptionInputSectionRef.call_mut a d =
    ok (match d with | .Section r _ => some r | _ => none, ()) := by
  cases d <;> simp [bald_pe_gc_definitions.Definitions.section.closure.Insts.CoreOpsFunctionFnMutTupleShared2DefinitionOptionInputSectionRef.call_mut,
    bald_pe_gc_definitions.Definition.section]

/-- `section` returns for each definition whose history is there. -/
theorem sections {defs : bald_pe_gc_definitions.Definitions (σ := Unit)} {d : Definition} (there : ∀ i, d = .Alternatives i → i.val < defs.alternatives.val.length) :
    ∃ r, bald_pe_gc_definitions.Definitions.section defs d = ok r := by
  obtain ⟨s, hs⟩ : ∃ s, bald_pe_gc_definitions.Definitions.candidates defs d = ok s := by
    cases d with
    | Alternatives i =>
      have at_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Definition)) defs.alternatives i = ok (defs.alternatives.val[i.val]'(there i rfl)) := by
        rw [alloc.vec.Vec.index_slice_index]
        simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem (there i rfl)]
      exact ⟨_, by unfold bald_pe_gc_definitions.Definitions.candidates; simp only [at_, bind_ok]; rfl⟩
    | _ => exact ⟨_, rfl⟩
  obtain ⟨⟨o, it⟩, h⟩ : ∃ b, core.slice.iter.IteratorSliceIter.find_map
      bald_pe_gc_definitions.Definitions.section.closure.Insts.CoreOpsFunctionFnMutTupleShared2DefinitionOptionInputSectionRef ⟨s, 0⟩ () = ok b := by
    unfold core.slice.iter.IteratorSliceIter.find_map core.iter.traits.iterator.Iterator.find_map.default
    refine returns (core.iter.traits.iterator.Iterator.Yields.ofSlice s 0) (fun _ _ => True) (fun i j a h => ⟨(none, j), ?_⟩) (fun i j a x _ _ _ h => ?_) () trivial
    · change core.slice.iter.IteratorSliceIter.next i = _ at h
      dsimp only; rw [h]; simp
    · change core.slice.iter.IteratorSliceIter.next i = _ at h
      dsimp only; rw [h]
      cases x with
      | Section r v => exact .inl ⟨(some r, j), by simp [closure]⟩
      | _ => exact .inr ⟨(), by simp [closure], trivial⟩
  refine ⟨o, ?_⟩
  unfold bald_pe_gc_definitions.Definitions.section
  rw [hs, bind_ok, show core.slice.Slice.iter s = ok ⟨s, 0⟩ from rfl, bind_ok, h, bind_ok]
  rfl

/-- No history has another one in it. -/
theorem histories : ∀ l ∈ links.definitions.alternatives.val, ∀ e ∈ l.val, ∀ i, e ≠ .Alternatives i := by
  have all : links.definitions.alternatives.val = [vec [(.Absolute 7#u64 : Definition), .Section (ref 1 6) 0#u32]] := rfl
  intro l hl e he i
  rw [all] at hl
  rw [List.mem_singleton.mp hl] at he
  have he : e ∈ [(.Absolute 7#u64 : Definition), .Section (ref 1 6) 0#u32] := he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp

/-- The section of a name whose first definition has none. -/
theorem chosen : bald_pe_gc_definitions.Definitions.section links.definitions (.Alternatives 0#usize) = ok (some (ref 1 6)) := by
  have all : links.definitions.alternatives.val = [vec [(.Absolute 7#u64 : Definition), .Section (ref 1 6) 0#u32]] := rfl
  obtain ⟨r, run⟩ := sections (defs := links.definitions) (d := .Alternatives 0#usize) fun i h => by cases h; rw [all]; decide
  rw [run, section_exact histories run]
  rfl

theorem yields {α : Type} {it : core.iter.traits.iterator.Iterator (List α) α} (next : ∀ l, it.next l = ok (l.head?, l.tail)) : ∀ l : List α, it.Yields l l
  | [] => .nil (t := []) (next [])
  | x :: l => .cons (t := l) (next (x :: l)) (yields next l)

/-- Name 1 is code in one of two records, and name 2 is data. -/
theorem imports : ∃ m, bald_pe_gc_bindings.imported records [(byte 1, false), (byte 2, false), (byte 1, true)] = ok m ∧
    look m (byte 1) = some true ∧ look m (byte 2) = some false ∧ look m (byte 3) = none := by
  have all := yields (it := records) (fun _ => rfl) [(byte 1, false), (byte 2, false), (byte 1, true)]
  obtain ⟨m, run⟩ := returns all (fun _ _ => True) (body := fun (iter1, imports1) => bald_pe_gc_bindings.imported_loop.body records iter1 imports1)
    (fun i j a h => ⟨a, by dsimp only; unfold bald_pe_gc_bindings.imported_loop.body; rw [h]; simp⟩) (fun i j a x _ _ _ h => .inr (by
      obtain ⟨k, code⟩ := x
      obtain ⟨e, put, entry, insert, _⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec (Slice.Insts.CoreCmpEq core.cmp.EqU8) a k false (compares k)
      refine ⟨⟨(put ((look a k).getD false || code)).entries⟩, ?_, trivial⟩
      dsimp only
      unfold bald_pe_gc_bindings.imported_loop.body
      rw [h]
      simp only [bind_ok, uncurry_apply_pair]
      rw [show std.collections.hash.map.HashMap.entry (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) a k = _ from entry]
      simp only [bind_ok, uncurry_apply_pair]
      rw [show std.collections.hash.map.Entry.or_insert e false = ok ((look a k).getD false, put) from insert]
      simp only [bind_ok, uncurry_apply_pair])) ⟨[]⟩ trivial
  have run : bald_pe_gc_bindings.imported records [(byte 1, false), (byte 2, false), (byte 1, true)] = ok m := by
    unfold bald_pe_gc_bindings.imported
    rw [show std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (Slice Std.U8) Bool rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok ⟨[]⟩ from rfl, bind_ok]
    exact run
  have is := imported_exact all run
  refine ⟨m, run, ?_, ?_, ?_⟩ <;> rw [is] <;> decide

/-- The number of a symbol's section, counted from zero. -/
theorem numbered (e : bald_coff_index.External) (n : Nat) (is : e.section_number.val = n + 1) : ∃ si, bald_coff_index.External.section e = ok (some si) ∧ si.val = n := by
  obtain ⟨o, run⟩ : ∃ o, bald_coff_index.External.section e = ok o := by
    unfold bald_coff_index.External.section Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from
    rw [dite_eq_left (by omega : 0 ≤ e.section_number.val)]
    simp only [bind_ok, core.result.Result.ok, core.option.Try.branch]
    exact ⟨_, rfl⟩
  obtain ⟨si, rfl, val⟩ := (external_section run n).mpr is
  exact ⟨si, run, val⟩

theorem index {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (at_ : s.val[i.val]? = some x) : Slice.index_usize s i = ok x := by
  unfold Slice.index_usize
  rw [show s[i]? = some x from at_]

theorem reference (o t : Std.Usize) (ho : o.val < 2^32) (ht : t.val < 2^32) : ∃ m, bald_pe_write_types.InputSectionRef.from_indices_unchecked o t = ok m := by
  have ho' : o.val ≤ U32.rMax := by simp [U32.rMax]; omega
  have ht' : t.val ≤ U32.rMax := by simp [U32.rMax]; omega
  exact ⟨_, by simp [bald_pe_write_types.InputSectionRef.from_indices_unchecked, bald_pe_write_types.ObjectId.from_usize_unchecked,
    bald_pe_write_types.InputSectionId.from_usize_unchecked, bald_pe_write_types.InputSectionRef.new, lift, massert, ho', ht']; rfl⟩

def kept : Slice Bool := slice [true, false, true]
def roles : Slice (Option bald_pe_comdat.Comdat) := slice [none, none, some (.LocalOnly (number 7))]

/-- Symbol 1 of `object` is in its first section, which was kept and has no role. Symbol 7 leads the last one, a copy that was replaced. -/
theorem defined : (∃ m v, bald_pe_gc_definitions.scan.define 0#usize object ⟨number 1, 0#u32, ⟨BitVec.ofNat 32 1⟩, 0#u16⟩ kept roles (slice []) = ok (.Ok (some (.Section m v))) ∧
      PeBindSearch.place m = (0, 0)) ∧
    ∃ o, bald_pe_gc_definitions.scan.define 0#usize object ⟨number 7, 0#u32, ⟨BitVec.ofNat 32 3⟩, 0#u16⟩ kept roles (slice []) = ok (.Ok o) ∧ ∀ m v, o ≠ some (.Section m v) := by
  have k : kept.val = [true, false, true] := rfl
  have r : roles.val = [none, none, some (.LocalOnly (number 7))] := rfl
  constructor
  · obtain ⟨si, at_, val⟩ := numbered ⟨number 1, 0#u32, ⟨BitVec.ofNat 32 1⟩, 0#u16⟩ 0 (by decide)
    obtain ⟨o, run⟩ : ∃ o, bald_pe_gc_definitions.scan.define 0#usize object ⟨number 1, 0#u32, ⟨BitVec.ofNat 32 1⟩, 0#u16⟩ kept roles (slice []) = ok (.Ok o) := by
      cases UScalar.eq_of_val_eq (show si.val = (0#usize).val from val)
      unfold bald_pe_gc_definitions.scan.define
      have inside : ¬ (0#usize ≥ Slice.len kept) := by show ¬ (Slice.len kept).val ≤ _; simp [k]
      obtain ⟨m, hm⟩ := reference 0#usize 0#usize (by decide) (by decide)
      simp only [lift, bind_ok, at_, inside, ite_false, index (s := kept) (i := 0#usize) (x := true) (by rw [k]; rfl), ite_true,
        index (s := roles) (i := 0#usize) (x := none) (by rw [r]; rfl), hm]
      exact ⟨_, rfl⟩
    obtain ⟨m, v, rfl, is⟩ := (define_exact (by decide) (by rw [k]; decide) run (0, 0)).mpr ⟨rfl, by decide, by rw [k]; rfl, none, by rw [r]; rfl, fun c h => by cases h⟩
    exact ⟨m, v, run, is⟩
  · obtain ⟨si, at_, val⟩ := numbered ⟨number 7, 0#u32, ⟨BitVec.ofNat 32 3⟩, 0#u16⟩ 2 (by decide)
    cases UScalar.eq_of_val_eq (show si.val = (2#usize).val from val)
    have gone : bald_pe_comdat.Comdat.replaces (.LocalOnly (number 7)) object (UScalar.cast .Usize (number 7)) = ok true := by
      have same : (UScalar.cast .Usize (number 7) : Std.Usize) = 7#usize := by
        apply UScalar.eq_of_val_eq
        simp only [UScalar.cast_val_eq, UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : (number 7).val < 2^32) (Nat.pow_le_pow_right (by decide)
          (by have := System.Platform.numBits_eq; omega)))
      obtain ⟨top, htop, is⟩ : ∃ t : Std.U32, Key.SECTION = ok t ∧ t.val = 2^31 := ⟨_, by unfold Key.SECTION; rfl, by decide⟩
      have key : Key.symbol 7#usize = ok (number 7) := by
        unfold Key.symbol
        have seven : (UScalar.cast .U32 7#usize : Std.U32) = number 7 := by
          apply UScalar.eq_of_val_eq
          simp only [UScalar.cast_val_eq, UScalarTy.numBits]
          rfl
        simp [htop, lift, massert, is, seven]
      unfold bald_pe_comdat.Comdat.replaces
      simp [same, key, Key.Insts.CoreCmpPartialEqKey.eq]
    obtain ⟨o, run⟩ : ∃ o, bald_pe_gc_definitions.scan.define 0#usize object ⟨number 7, 0#u32, ⟨BitVec.ofNat 32 3⟩, 0#u16⟩ kept roles (slice []) = ok (.Ok o) := by
      unfold bald_pe_gc_definitions.scan.define
      have inside : ¬ (2#usize ≥ Slice.len kept) := by show ¬ (Slice.len kept).val ≤ _; simp [k]
      simp only [lift, bind_ok, at_, inside, ite_false, index (s := kept) (i := 2#usize) (x := true) (by rw [k]; rfl), ite_true,
        index (s := roles) (i := 2#usize) (x := some (.LocalOnly (number 7))) (by rw [r]; rfl), gone]
      exact ⟨_, rfl⟩
    refine ⟨o, run, fun m v e => ?_⟩
    obtain ⟨_, h, _, role, is, no⟩ := (define_exact (by decide) (by rw [k]; decide) run (PeBindSearch.place m)).mp ⟨m, v, e, rfl⟩
    have h : (3 : Int) = (PeBindSearch.place m).2 + 1 := h
    rw [r, show (PeBindSearch.place m).2 = 2 by omega] at is
    cases is
    exact absurd (gone.symm.trans (no _ rfl)) (by simp)
/-! ## Pointers -/

abbrev eq := Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)

/-- `insert` always returns. -/
theorem inserts {V S H : Type} {hash : core.hash.Hash (Slice Std.U8)} {hasher : core.hash.BuildHasher S H} (m : Map (Slice Std.U8) V) (k : Slice Std.U8) (v : V) :
    ∃ old m', std.collections.hash.map.HashMap.insert eq hash hasher m k v = ok (old, m') := by
  have found := std.collections.hash.map.HashMap.get.spec (core.borrow.Borrow.Blanket (Slice Std.U8)) eq m k id (fun _ _ => rfl) (compares k)
  have rest : ∀ l : List (Slice Std.U8 × V), ∃ es, l.foldrM (fun (e : Slice Std.U8 × V) (es : List (Slice Std.U8 × V)) => do
      let b ← eq.partialEqInst.eq k e.1; ok (if b then es else e :: es)) [] = ok es := by
    intro l
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons e l ih =>
      obtain ⟨es, h⟩ := ih
      rw [List.foldrM_cons, h]
      simp only [bind_ok, bind_tc_ok]
      rw [show core.cmp.impls.PartialEqShared.eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) k e.1 = _ from compares k e.1]
      exact ⟨_, bind_ok _ _⟩
  obtain ⟨es, h⟩ := rest m.entries
  unfold std.collections.hash.map.HashMap.insert
  rw [show std.collections.hash.map.search (core.borrow.Borrow.Blanket (Slice Std.U8)) eq k m.entries = _ from found, bind_ok, h, bind_ok]
  exact ⟨_, _, rfl⟩

/-- So does `extend`. -/
theorem extended {V S H J : Type} {hash : core.hash.Hash (Slice Std.U8)} {hasher : core.hash.BuildHasher S H} {it : core.iter.traits.iterator.Iterator J (Slice Std.U8 × V)}
    {i : J} {xs} (all : it.Yields i xs) (m : Map (Slice Std.U8) V) :
    ∃ m', std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectExtendPair.extend eq hash hasher (core.iter.traits.collect.IntoIterator.Blanket it) m i = ok m' := by
  unfold std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectExtendPair.extend
  rw [show (core.iter.traits.collect.IntoIterator.Blanket it).into_iter i = ok i from rfl, bind_ok]
  refine returns all (fun _ _ => True) (fun i j a h => ⟨a, ?_⟩) (fun i j a x _ _ _ h => .inr ?_) m trivial
  · change it.next i = _ at h
    dsimp only; rw [show (core.iter.traits.collect.IntoIterator.Blanket it).iteratorInst.next i = _ from h]; simp
  · obtain ⟨old, m', put⟩ := inserts (hash := hash) (hasher := hasher) a x.1 x.2
    refine ⟨m', ?_, trivial⟩
    dsimp only; rw [show (core.iter.traits.collect.IntoIterator.Blanket it).iteratorInst.next i = _ from h]
    simp [put]

abbrev Step := Slice Std.U8 → Result (core.result.Result (Slice Std.U8) Bool)

/-- `end` returns if the chain ends. -/
theorem follows {T : Type} {copy copy' hash} {inst : core.ops.function.Fn T (Slice Std.U8) (core.result.Result (Slice Std.U8) Bool)} {step : T} {i : Nat} {k : Slice Std.U8}
    {e : Bool} (leads : Leads (inst.call step) i k e) (short : i < 100) (ends : Map (Slice Std.U8) Bool) :
    ∃ r, bald_pe_names.chains.end copy eq hash copy' inst ends k false step = ok r := by
  have loops : ∀ (path : alloc.vec.Vec (Slice Std.U8)) (ends : Map (Slice Std.U8) Bool), path.val.length + i < 100 →
      ∃ r, bald_pe_names.chains.end_loop eq hash inst k ends false step path = ok r := by
    clear short ends
    have get : ∀ (ends : Map (Slice Std.U8) Bool) k, std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket (Slice Std.U8)) eq ends k = ok (look ends k) := fun ends k =>
      std.collections.hash.map.HashMap.get.spec (core.borrow.Borrow.Blanket (Slice Std.U8)) eq ends k id (fun _ _ => rfl) (compares k)
    have round : ∀ (path : alloc.vec.Vec (Slice Std.U8)) (ends : Map (Slice Std.U8) Bool) k r, path.val.length < 100 → inst.call step k = ok r →
        (∃ y, bald_pe_names.chains.end_loop.body eq hash inst false step k ends path = ok (.done y)) ∨
          ∃ next m path', r = .Ok next ∧ path'.val.length = path.val.length + 1 ∧
            bald_pe_names.chains.end_loop.body eq hash inst false step k ends path = ok (.cont (next, m, path')) := by
      intro path ends k r room now
      unfold bald_pe_names.chains.end_loop.body
      rw [get, bind_ok]
      cases look ends k with
      | some e => exact .inl ⟨_, rfl⟩
      | none =>
        obtain ⟨old, m, put⟩ := inserts (hash := hash) (hasher := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher) ends k false
        obtain ⟨path', push, val⟩ := Straight.result (alloc.vec.Vec.push_spec path k (by scalar_tac))
        simp only [put, push, now, bind_ok, uncurry_apply_pair]
        cases r with
        | Ok next => exact .inr ⟨next, m, path', rfl, by rw [val]; simp, rfl⟩
        | Err e => exact .inl ⟨_, rfl⟩
    unfold bald_pe_names.chains.end_loop
    induction leads with
    | stop last =>
      intro path ends room
      rcases round path ends _ _ (by omega) last with ⟨y, h⟩ | ⟨_, _, _, h, _⟩
      · exact ⟨y, halt h⟩
      · cases h
    | go next rest ih =>
      intro path ends room
      rcases round path ends _ _ (by omega) next with ⟨y, h⟩ | ⟨_, m, path', same, len, h⟩
      · exact ⟨y, halt h⟩
      · cases same
        obtain ⟨r, h'⟩ := ih path' m (by omega)
        exact ⟨r, turn h h'⟩
  obtain ⟨⟨ends1, path, e1⟩, first⟩ := loops (alloc.vec.Vec.new _) ends (by simpa using short)
  unfold bald_pe_names.chains.end
  rw [first, bind_ok]
  obtain ⟨ends2, h⟩ := extended (hash := hash) (hasher := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher)
    (core.iter.traits.iterator.Iterator.Yields.map (bald_pe_names.chains.end.closure.Insts.CoreOpsFunctionFnMutTupleKPair copy eq hash copy' inst) e1 (fun x => (x, e1))
      (core.iter.traits.iterator.Iterator.Yields.ofVec path) fun _ _ => rfl) ends1
  refine ⟨(e1, ends2), ?_⟩
  simp only [uncurry_apply_pair]
  refine (Straight.pass (x := path) rfl _).trans ?_
  refine (Straight.pass (x := (⟨path, e1⟩ : core.iter.adapters.map.Map _ _)) rfl _).trans ?_
  exact (Straight.pass h _).trans rfl

/-- Name 1 is defined. One pointer leads there through name 5, another to name 6, which nothing defines. -/
def pointers : Map (Slice Std.U8) (Slice Std.U8) := ⟨[(pointer 3, byte 5), (pointer 4, byte 6), (byte 5, byte 1)]⟩

theorem steps (k : Slice Std.U8) : step one () pointers k = ok (if k.val = [1#u8] then .Err true else match look pointers k with | some m => .Ok m | none => .Err false) := by
  unfold step bald_pe_gc_bindings.drop_dead_pointers.closure.Insts.CoreOpsFunctionFnTupleShared1SliceU8ResultShared2SliceU8Bool.call
  simp only [uncurry_apply_pair]
  rw [show one.call () k = ok (k.val == [1#u8]) from rfl]
  simp only [bind_ok]
  by_cases h : k.val = [1#u8]
  · simp [h]
  · rw [show std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) pointers k = ok (look pointers k) from
      std.collections.hash.map.HashMap.get.spec _ _ pointers k id (fun _ _ => rfl) (compares k)]
    cases look pointers k <;> simp [h, core.option.Option.copied, core.option.Option.ok_or]

theorem led : Leads (step one () pointers) 0 (byte 1) true ∧ Leads (step one () pointers) 1 (byte 5) true ∧ Leads (step one () pointers) 0 (byte 6) false := by
  have last : step one () pointers (byte 1) = ok (.Err true) := by
    rw [steps, ite_eq_left (by decide)]
  have five : look pointers (byte 5) = some (byte 1) := by decide
  have six : look pointers (byte 6) = none := by decide
  exact ⟨.stop last, .go (by rw [steps, ite_eq_right (by decide), five]) (.stop last), .stop (by rw [steps, ite_eq_right (by decide), six])⟩

/-- `remove` always returns. -/
theorem removes {S H : Type} {hash hash'} {hasher : core.hash.BuildHasher S H} (m : Map (Slice Std.U8) (Slice Std.U8)) (k : Slice Std.U8) :
    ∃ old m', std.collections.hash.map.HashMap.remove eq hash hasher (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) hash' (Slice.Insts.CoreCmpEq core.cmp.EqU8) m k = ok (old, m') := by
  have found := std.collections.hash.map.HashMap.get.spec (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) m k id (fun _ _ => rfl) (compares k)
  have rest : ∀ l : List (Slice Std.U8 × Slice Std.U8), ∃ es, l.foldrM (fun (e : Slice Std.U8 × Slice Std.U8) (es : List (Slice Std.U8 × Slice Std.U8)) => do
      let q ← (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)).borrow e.1
      let b ← (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq k q; ok (if b then es else e :: es)) [] = ok es := by
    intro l
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons e l ih =>
      obtain ⟨es, h⟩ := ih
      rw [List.foldrM_cons, h]
      refine ⟨_, (Straight.pass (x := es) rfl _).trans ((Straight.pass (x := e.1) rfl _).trans ((Straight.pass (compares k e.1) _).trans rfl))⟩
  obtain ⟨es, h⟩ := rest m.entries
  unfold std.collections.hash.map.HashMap.remove
  refine ⟨_, _, (Straight.pass (show std.collections.hash.map.search _ _ k m.entries = _ from found) _).trans ((Straight.pass h _).trans rfl)⟩

def ordered : core.iter.traits.iterator.Iterator (List (Slice Std.U8 × Slice Std.U8)) (Slice Std.U8 × Slice Std.U8) where
  next l := ok (l.head?, l.tail)

/-- `drop_dead_pointers` returns for a few names, if the chain of each ends. -/
theorem drops_few {T : Type} {inst : core.ops.function.Fn T (Slice Std.U8) Bool} {known : T} {pointers : Map (Slice Std.U8) (Slice Std.U8)} (few : pointers.entries.length ≤ 3)
    (led : ∀ p ∈ pointers.entries, ∃ i e, Leads (step inst known pointers) i p.2 e ∧ i < 100) : ∃ out, bald_pe_gc_bindings.drop_dead_pointers inst pointers known = ok out := by
  have order := (core.slice.Slice.ties pointers.entries).property
  have next : ∀ l : List (Slice Std.U8 × Slice Std.U8),
      std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next l = ok (l.head?, l.tail) := fun _ => rfl
  obtain ⟨dead, h⟩ : ∃ dead, bald_pe_gc_bindings.drop_dead_pointers_loop0 inst (core.slice.Slice.ties pointers.entries).val pointers known ⟨[]⟩ (alloc.vec.Vec.new _) = ok dead := by
    unfold bald_pe_gc_bindings.drop_dead_pointers_loop0
    refine returns (yields (it := ordered) (fun _ => rfl) _)
      (fun rest (a : Map (Slice Std.U8) Bool × alloc.vec.Vec (Slice Std.U8)) => a.2.val.length + rest.length ≤ 3) ?_ ?_ _ (by simpa [order.length_eq] using few)
    · intro i j a h
      cases i with
      | nil => exact ⟨a.2, by dsimp only; unfold bald_pe_gc_bindings.drop_dead_pointers_loop0.body; rw [next]; simp⟩
      | cons => cases ok_injective (show ok _ = ok (none, j) from h)
    · rintro i j ⟨ends, dead⟩ ⟨n, t⟩ rest room mem h
      dsimp only at room
      have mem : (n, t) ∈ pointers.entries := order.mem_iff.mp mem
      refine .inr ?_
      dsimp only
      unfold bald_pe_gc_bindings.drop_dead_pointers_loop0.body
      rw [show std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next i = _ from h, bind_ok]
      simp only [uncurry_apply_pair, lift, bind_ok, core.slice.Slice.starts_with_u8]
      split
      · -- Each pointer has an end.
        obtain ⟨i, e, leads, short⟩ := led _ mem
        obtain ⟨⟨b, ends'⟩, run⟩ := follows (copy := Shared0T.Insts.CoreMarkerCopy (Slice Std.U8)) (copy' := core.marker.CopyBool)
          (hash := Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash))
          (inst := bald_pe_gc_bindings.drop_dead_pointers.closure.Insts.CoreOpsFunctionFnTupleShared1SliceU8ResultShared2SliceU8Bool inst) (step := (known, pointers)) leads short ends
        rw [run, bind_ok]
        simp only [uncurry_apply_pair]
        cases b with
        | true => exact ⟨(ends', dead), rfl, by simp at room; dsimp only; omega⟩
        | false =>
          obtain ⟨dead', push, val⟩ := Straight.result (alloc.vec.Vec.push_spec dead n (by scalar_tac))
          simp only [push, bind_ok]
          exact ⟨(ends', dead'), rfl, by dsimp only; rw [val]; simp at room ⊢; omega⟩
      · exact ⟨(ends, dead), rfl, by simp at room; dsimp only; omega⟩
  obtain ⟨out, h'⟩ : ∃ out, bald_pe_gc_bindings.drop_dead_pointers_loop1 dead pointers = ok out := by
    unfold bald_pe_gc_bindings.drop_dead_pointers_loop1
    refine returns (core.iter.traits.iterator.Iterator.Yields.ofVec dead) (fun _ _ => True) ?_ ?_ _ trivial
    · intro i j a h
      change alloc.vec.into_iter.IteratorIntoIter.next i = _ at h
      exact ⟨a, by dsimp only; unfold bald_pe_gc_bindings.drop_dead_pointers_loop1.body; rw [h]; simp⟩
    · intro i j a x _ _ _ h
      change alloc.vec.into_iter.IteratorIntoIter.next i = _ at h
      obtain ⟨old, m, gone⟩ := removes (hash := Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash))
        (hash' := Slice.Insts.CoreHashHash U8.Insts.CoreHashHash) (hasher := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher) a x
      exact .inr ⟨m, by dsimp only; unfold bald_pe_gc_bindings.drop_dead_pointers_loop1.body; rw [h]; simp [gone], trivial⟩
  refine ⟨out, ?_⟩
  unfold bald_pe_gc_bindings.drop_dead_pointers
  refine (Straight.pass (x := (⟨[]⟩ : Map (Slice Std.U8) Bool)) rfl _).trans ?_
  refine (Straight.pass (x := (core.slice.Slice.ties pointers.entries).val) rfl _).trans ?_
  refine (Straight.pass h _).trans ?_
  exact (Straight.pass (x := dead) rfl _).trans h'

theorem drops : ∃ out, bald_pe_gc_bindings.drop_dead_pointers one pointers () = ok out := by
  refine drops_few (by decide) fun p mem => ?_
  simp only [show pointers.entries = [(pointer 3, byte 5), (pointer 4, byte 6), (byte 5, byte 1)] from rfl, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨_, _, led.2.1, by decide⟩
  · exact ⟨_, _, led.2.2, by decide⟩
  · exact ⟨_, _, led.1, by decide⟩

/-- **The pointer to what nothing defines is dropped.** The other stays, and so does the name that is no pointer. -/
theorem dropped : ∃ out, bald_pe_gc_bindings.drop_dead_pointers one pointers () = ok out ∧ (pointer 3, byte 5) ∈ out.entries ∧ (byte 5, byte 1) ∈ out.entries ∧
    (pointer 4, byte 6) ∉ out.entries := by
  obtain ⟨out, run⟩ := drops
  have is := drop_exact (inst := one) (known := ()) (alternate := pointers) (by decide) run
  have all : pointers.entries = [(pointer 3, byte 5), (pointer 4, byte 6), (byte 5, byte 1)] := rfl
  refine ⟨out, run, (is _).mpr ⟨by rw [all]; simp, fun _ => ⟨1, led.2.1⟩⟩, (is _).mpr ⟨by rw [all]; simp, fun ⟨p, h⟩ => ?_⟩, fun h => ?_⟩
  · exact absurd (show some 5#u8 = some 95#u8 from congrArg List.head? h) (by decide)
  · obtain ⟨i, h⟩ := ((is _).mp h).2 ⟨[4#u8], by decide⟩
    exact absurd (h.unique led.2.2).2 (by decide)

/-! ## A search -/

open PeParts (spelled)
open PeLink.Meaning (Lookup)

/-- The row of a name that is spelled so. -/
def row {V : Type} (m : Map (Slice Std.U8) V) (s : String) : Option V := (m.entries.find? fun e => decide (s = spelled e.1.val)).map Prod.snd

theorem row_look {V : Type} (m : Map (Slice Std.U8) V) (n : Slice Std.U8) : row m (spelled n.val) = look m n := by
  unfold row look
  congr 2
  funext e
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => by rw [h]⟩
  exact (Slice.eq_iff _ _).mpr (SpelledOrder.spelled_inj h)

/-- The tables of the claim that `links` has. -/
def tables : Lookup where
  definition s := (links.definitions.names (s.toList.map Char.toNat)).map fun d => (firstSection (history links.definitions.alternatives d)).map PeBindSearch.place
  weak s := (row links.weak s).map (spelled ·.val)
  alternate s := (row links.alternate s).map (spelled ·.val)
  imported s := (links.imports.entries.find? fun e => decide (s = "__imp_" ++ spelled e.1.val)).isSome || (!s.toList.take 6 == "__imp_".toList) && row links.imports s == some true

theorem inNames {V : Type} (m : Map (Slice Std.U8) V) (n : Slice Std.U8) : PeBindSearch.inNames m n = ok (look m n) :=
  std.collections.hash.map.HashMap.get.spec _ _ m n id (fun _ _ => rfl) (compares n)

theorem codes (l : List Std.U8) : (spelled l).toList.map Char.toNat = l.map (·.val) := by
  simp only [spelled, String.toList_ofList, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  have : b.val < 256 := b.hmax
  simp only [Function.comp]
  rw [Char.toNat_ofNat, ite_eq_left (by simp only [Nat.isValidChar]; omega)]

theorem same : PeBindSearch.Tables links tables where
  definition n o h := by
    have h : links.definitions.names (n.val.map (·.val)) = o := ok_injective h
    subst h
    cases d : links.definitions.names (n.val.map (·.val)) with
    | none => simp [tables, codes, d]
    | some d' =>
      intro r run
      have is := section_exact (defs := links.definitions) (fun l hl e he i => ?_) run
      · simp [tables, codes, d, is]
      · exact histories l hl e he i
  weak n o h := by
    rw [inNames] at h
    cases ok_injective h
    simp [tables, row_look]
  alternate n o h := by
    rw [inNames] at h
    cases ok_injective h
    simp [tables, row_look]
  pointer p n o e h := by
    rw [inNames] at h
    cases ok_injective h
    have is := PeBindSearch.spelled_imp e
    have first : (links.imports.entries.find? fun e => decide (spelled n.val = "__imp_" ++ spelled e.1.val)).isSome = (look links.imports p).isSome := by
      unfold look
      rw [Option.isSome_map]
      congr 2
      funext q
      rw [is]
      refine decide_eq_decide.mpr ⟨fun h => (Slice.eq_iff _ _).mpr (SpelledOrder.spelled_inj (String.append_right_inj _ |>.mp h)), fun h => by rw [h]⟩
    have second : (spelled n.val).toList.take 6 = "__imp_".toList := by rw [is]; simp
    simp only [tables, first, second]
    simp
  code n o no h := by
    rw [inNames] at h
    cases ok_injective h
    have never : ∀ x, spelled n.val ≠ "__imp_" ++ x := fun x h => by
      obtain ⟨p, h⟩ := PeBindSearch.imp_spelled h
      exact no p h
    have first : (links.imports.entries.find? fun e => decide (spelled n.val = "__imp_" ++ spelled e.1.val)) = none := by
      rw [List.find?_eq_none]
      intro e _ h
      exact never _ (by simpa using h)
    have second : ((spelled n.val).toList.take 6 == "__imp_".toList) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      refine never (String.ofList ((spelled n.val).toList.drop 6)) (String.ext ?_)
      have cut := List.take_append_drop 6 (spelled n.val).toList
      rw [h] at cut
      rw [String.toList_append]
      exact cut.symm.trans (congrArg (_ ++ ·) String.toList_ofList.symm)
    simp only [tables, first, second, row_look]
    simp

/-- Closures that say the name. -/
def saying : core.ops.function.Fn (Slice Std.U8) Unit (Slice Std.U8) where
  FnMutInst := { FnOnceInst := ⟨fun n _ => ok n⟩, call_mut := fun n _ => ok (n, n) }
  call n _ := ok n

/-- **A name is found by its ID**, 9, in section 5 of object 1. -/
theorem by_id : bald_pe_gc_bindings.Bindings.resolve_at saying links (some 9#usize) (byte 1) = ok (some (ref 1 5)) ∧
    tables.Finds (spelled (byte 1).val) (some (1, 5)) := by
  have found : core.option.Option.and_then (bald_pe_gc_bindings.Bindings.resolve_at.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared3Definition saying) (some 9#usize)
      links = ok (some (.Section (ref 1 5) 0#u32)) := by
    show bald_pe_names.names.NameMap.get_at _ _ links.definitions.names (some 9#usize) () = _
    refine congrArg ok ?_
    rw [Option.bind_some, ite_eq_left (by decide)]
    rfl
  have run : bald_pe_gc_bindings.Bindings.resolve_at saying links (some 9#usize) (byte 1) = ok (some (ref 1 5)) := by
    obtain ⟨r, h⟩ := sections (defs := links.definitions) (d := .Section (ref 1 5) 0#u32) fun i h => by cases h
    have is := section_exact (defs := links.definitions) (fun l hl e he i => ?_) h
    · unfold bald_pe_gc_bindings.Bindings.resolve_at
      rw [found, bind_ok]
      dsimp only
      rw [h, is]; rfl
    · exact histories l hl e he i
  refine ⟨run, PeBindSearch.resolve_at_finds same (n := byte 1) (fun m h => (ok_injective h).symm) (fun d h => ?_) run⟩
  cases ok_injective (found.symm.trans h)
  rfl

#print axioms first
#print axioms added
#print axioms chosen
#print axioms imports
#print axioms defined
#print axioms dropped
#print axioms by_id
end PeBindExamples
