import WasmAsksFound
import WasmAsksCases

/-! A function and a data segment, whose relocations pass the checks. So the assumptions of the proofs about them hold together. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_asks
namespace WasmAsksExample
set_option linter.unusedSimpArgs false
open WasmAsksCases WasmAsksFound WasmRun

/-- The function calls symbol 0 and reads the address of symbol 2 from a global. The data has that address too, and a pointer that counts from its
own place to symbol 0. -/
def rows := vec [row 0#u8 0#u32, row 7#u8 2#u32, row 5#u8 2#u32, row 23#u8 0#u32]

/-- One step of a program. -/
theorem take {α β : Type} {m : Result α} {k : α → Result β} {x : α} {r : Result β} (h : m = ok x) (rest : k x = r) : (m >>= k) = r := by
  rw [h, bind_tc_ok]; exact rest

theorem rows_val : rows.val = [row 0#u8 0#u32, row 7#u8 2#u32, row 5#u8 2#u32, row 23#u8 0#u32] := Slice.from_val _ _

theorem relocs_ok (o : bald_wasm_object.object.Object) (is : o.relocations = .Wide rows) (c : bald_wasm_object.object.Chunk) (a b : Std.Usize)
    (at_ : c.relocs = ⟨a, b⟩) (le : a.val ≤ b.val) (lt : b.val ≤ 4) :
    ∃ s, bald_wasm_object.object.Object.relocs o c = ok (.Wide s) ∧ s.val = rows.val.slice a.val b.val := by
  obtain ⟨s, run, is_, -⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ rows.slice (by simpa using le) (by
    show b.val ≤ rows.val.length
    rw [rows_val]; exact lt))
  refine ⟨s, ?_, is_⟩
  unfold bald_wasm_object.object.Object.relocs
  rw [at_, is]
  have same_ : core.ops.range.CloneRange.clone core.clone.CloneUsize ⟨a, b⟩ = ok ⟨a, b⟩ := by simp [core.ops.range.CloneRange.clone]
  refine take same_ (take ?_ rfl)
  show (do
    let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice bald_wasm_object.object.Reloc) rows ⟨a, b⟩
    ok (bald_wasm_object.object.relocations.Records.Wide s)) = _
  exact take run rfl

theorem next_wide {s : Slice Reloc} {x : Reloc} {xs : List Reloc} (is : s.val = x :: xs) : ∃ s' : Slice Reloc, s'.val = xs ∧
    bald_wasm_object.object.relocations.Iter.Insts.CoreIterTraitsIteratorIteratorReloc.next (.Wide s) = ok (some x, .Wide s') := by
  unfold bald_wasm_object.object.relocations.Iter.Insts.CoreIterTraitsIteratorIteratorReloc.next
  have : ∃ s' : Slice Reloc, s'.val = xs ∧ core.slice.Slice.split_first s = ok (some (x, s')) := by
    unfold core.slice.Slice.split_first
    split
    · next e => rw [is] at e; cases e
    · next y ys e => rw [is] at e; cases e; exact ⟨_, Slice.from_val _ _, rfl⟩
  obtain ⟨s', e, run⟩ := this
  refine ⟨s', e, ?_⟩
  simp [run, core.option.Try.branch, bald_wasm_object.object.Reloc.Insts.CoreCloneClone.clone, lift]

theorem next_none {s : Slice Reloc} (is : s.val = []) : ∃ it,
    bald_wasm_object.object.relocations.Iter.Insts.CoreIterTraitsIteratorIteratorReloc.next (.Wide s) = ok (none, it) := by
  unfold bald_wasm_object.object.relocations.Iter.Insts.CoreIterTraitsIteratorIteratorReloc.next
  have : core.slice.Slice.split_first s = ok none := by
    unfold core.slice.Slice.split_first
    split
    · rfl
    · next e => rw [is] at e; cases e
  simp [this, core.option.Try.branch, core.option.FromResidual.from_residual]

/-- Relocations with other types pass `unknown_addresses` in PIC output. -/
theorem unknown_passes {found} : ∀ (rs : List Reloc) {s : Slice Reloc}, s.val = rs → (∀ r ∈ rs, r ∈ rows.val) →
    unknown_in_loop imported true () found 0#usize (.Wide s) = ok found := by
  intro rs
  induction rs with
  | nil =>
    intro s is _
    obtain ⟨it, run⟩ := next_none is
    unfold unknown_in_loop
    rw [unroll]
    simp [unknown_in_loop.body, run]
  | cons r rs ih =>
    intro s is all
    obtain ⟨s', is', run⟩ := next_wide is
    unfold unknown_in_loop
    rw [unroll]
    have : unknown_in_loop.body imported true () 0#usize found (.Wide s) = ok (cont (found, .Wide s')) := by
      have mem := all r (.head _)
      rw [rows_val] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> (exact take run (take (x := false) rfl (take (x := false) rfl rfl)))
    refine take this ?_
    exact ih is' fun r m => all r (.tail _ m)

/-- No code has a word. -/
theorem word_passes : ∀ (rs : List Reloc) {s : Slice Reloc}, s.val = rs → (∀ r ∈ rs, r = row 0#u8 0#u32 ∨ r = row 7#u8 2#u32) →
    has_word_loop (.Wide s) = ok false := by
  intro rs
  induction rs with
  | nil =>
    intro s is _
    obtain ⟨it, run⟩ := next_none is
    unfold has_word_loop
    rw [unroll]
    simp [has_word_loop.body, run]
  | cons r rs ih =>
    intro s is all
    obtain ⟨s', is', run⟩ := next_wide is
    unfold has_word_loop
    rw [unroll]
    have : has_word_loop.body (.Wide s) = ok (cont (.Wide s')) := by
      rcases all r (.head _) with rfl | rfl <;> (exact take run (take (x := false) rfl rfl))
    refine take this ?_
    exact ih is' fun r m => all r (.tail _ m)

deriving instance DecidableEq for Reach

theorem equal_run (x y : Reach) : Reach.Insts.CoreCmpPartialEqReach.eq x y = ok (decide (x = y)) := by
  cases x <;> cases y <;> simp [Reach.Insts.CoreCmpPartialEqReach.eq, Discriminant.read_discriminant, Reach.read_discriminant]

theorem unequal_run (x y : Reach) : core.cmp.PartialEq.ne.trait_default Reach.Insts.CoreCmpPartialEqReach x y = ok (!decide (x = y)) := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  exact take (equal_run x y) rfl

theorem insert_run (s : List Row) (t : Row) (x : Bool) (old : s.foldr (fun k rest => do
      let same ← (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize).partialEqInst.eq t k
      if same = true then ok true else rest) (ok false) = ok x) :
    hashbrown_1.set.HashSet.insert (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize) (Pair.Insts.CoreHashHash
        Usize.Insts.CoreHashHash Usize.Insts.CoreHashHash) foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
        allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator s t = ok (!x, if x then s else t :: s) :=
  take old rfl

theorem named (r : Reloc) (kind : (r.kind.val == 6) = false) : bald_wasm_object.object.Reloc.symbol_index r = ok (some r.index) := by
  unfold bald_wasm_object.object.Reloc.symbol_index bald_wasm_object.object.Reloc.target
  have : ¬ r.kind = 6#u8 := fun e => by rw [e] at kind; cases kind
  simp only [this, ite_false]
  exact take rfl rfl

theorem cast_run {a : Std.U32} {b : Std.Usize} (h : a.val = b.val) : lift (UScalar.cast .Usize a) = ok b := by
  have : UScalar.cast .Usize a = b := UScalar.eq_of_val_eq (by rw [← h]; exact Std.U32.cast_Usize_val_eq a)
  rw [this]; rfl

/-- One round with each relocation. Symbol 2 is found once. -/
theorem loaded_passes : ∀ (rs : List Reloc) {s : Slice Reloc} (l : Loaded), s.val = rs → (∀ r ∈ rs, r ∈ rows.val) →
    ((l.seen : List Row) = [] ∧ l.found.val = [] ∨ (l.seen : List Row) = [(0#usize, 2#usize)] ∧ l.found.val = [(0#usize, 2#usize)]) →
    ∃ l', from_loader_in_loop same reaches () () l 0#usize (.Wide s) = ok (none, l') ∧
      ((l'.seen : List Row) = [] ∧ l'.found.val = [] ∨ (l'.seen : List Row) = [(0#usize, 2#usize)] ∧ l'.found.val = [(0#usize, 2#usize)]) := by
  have two : lift (UScalar.cast .Usize 2#u32) = ok 2#usize := cast_run rfl
  have loader : ∀ (l : Loaded) {it : bald_wasm_object.object.relocations.Records}, ((l.seen : List Row) = [] ∧ l.found.val = [] ∨ (l.seen : List Row) = [(0#usize, 2#usize)] ∧ l.found.val = [(0#usize, 2#usize)]) →
      ∃ l1, (do
        let b ← Reach.Insts.CoreCmpPartialEqReach.eq Reach.Preempted Reach.Preempted
        if b = true then do
          let (b2, hs) ← hashbrown_1.set.HashSet.insert (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize) (Pair.Insts.CoreHashHash
            Usize.Insts.CoreHashHash Usize.Insts.CoreHashHash) foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
            allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator l.seen (0#usize, 2#usize)
          if b2 = true then do
            let v ← alloc.vec.Vec.push l.found (0#usize, 2#usize)
            ok (cont ({ found := v, seen := hs }, it))
          else ok (cont ({ l with seen := hs }, it))
        else ok (cont (l, it)) : Result Next) = ok (cont (l1, it)) ∧
      ((l1.seen : List Row) = [] ∧ l1.found.val = [] ∨ (l1.seen : List Row) = [(0#usize, 2#usize)] ∧ l1.found.val = [(0#usize, 2#usize)]) := by
    intro l it inv
    obtain ⟨found, seen⟩ := l
    dsimp only at inv
    have none_ : ((0#usize, 2#usize) : Row) ∉ ([] : List Row) := List.not_mem_nil
    rcases inv with ⟨a, b⟩ | ⟨a, b⟩
    · subst a
      have room : found.val.length < Std.Usize.max := by rw [b]; simp; scalar_tac
      obtain ⟨v, push, grown⟩ := Straight.result (alloc.vec.Vec.push_spec found (0#usize, 2#usize) room)
      refine ⟨⟨v, [(0#usize, 2#usize)]⟩, take (equal_run _ _) (take (insert_run [] _ false rfl) (take push rfl)), .inr ⟨rfl, ?_⟩⟩
      show v.val = _
      rw [grown, b]; rfl
    · subst a
      refine ⟨⟨found, [(0#usize, 2#usize)]⟩, take (equal_run _ _) (take (insert_run [(0#usize, 2#usize)] _ true ?_) rfl), .inr ⟨rfl, b⟩⟩
      simp only [List.foldr_cons, List.foldr_nil]
      refine take (x := true) ?_ rfl
      simp [Pair.Insts.CoreCmpEq, Pair.Insts.CoreCmpPartialEqPair, core.tuple.PartialEqPair.eq, core.cmp.EqUsize, core.cmp.PartialEqUsize]
  intro rs
  induction rs with
  | nil =>
    intro s l is _ inv
    obtain ⟨it, run⟩ := next_none is
    refine ⟨l, ?_, inv⟩
    unfold from_loader_in_loop
    rw [unroll]
    simp [from_loader_in_loop.body, run]
  | cons r rs ih =>
    intro s l is all inv
    obtain ⟨s', is', run⟩ := next_wide is
    unfold from_loader_in_loop
    rw [unroll]
    have : ∃ l1, from_loader_in_loop.body same reaches () () 0#usize l (.Wide s) = ok (cont (l1, .Wide s')) ∧
        ((l1.seen : List Row) = [] ∧ l1.found.val = [] ∨ (l1.seen : List Row) = [(0#usize, 2#usize)] ∧ l1.found.val = [(0#usize, 2#usize)]) := by
      have mem := all r (.head _)
      rw [rows_val] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact ⟨l, take run (take (x := false) rfl (take (x := false) rfl rfl)), inv⟩
      · obtain ⟨l1, there, inv1⟩ := loader l inv
        exact ⟨l1, take run (take (x := false) rfl (take (x := true) rfl (take (named _ rfl) (take (x := 2#usize) two (take (x := (0#usize, 2#usize)) rfl
          (take (x := .Preempted) rfl (by rw [ite_eq_right (by decide)]; exact there))))))), inv1⟩
      · obtain ⟨l1, there, inv1⟩ := loader l inv
        exact ⟨l1, take run (take (x := false) rfl (take (x := true) rfl (take (named _ rfl) (take (x := 2#usize) two (take (x := (0#usize, 2#usize)) rfl
          (take (x := .Preempted) rfl (by rw [ite_eq_right (by decide)]; exact there))))))), inv1⟩
      · exact ⟨l, take run (take (x := true) rfl (take (named _ rfl) (take (x := 0#usize) (cast_run rfl) (take (x := (0#usize, 0#usize)) rfl (take (x := .Here) rfl (take (unequal_run _ _) (take (equal_run _ _) rfl))))))), inv⟩
    obtain ⟨l1, step_, inv1⟩ := this
    obtain ⟨l', rest, inv'⟩ := ih l1 is' (fun r m => all r (.tail _ m)) inv1
    exact ⟨l', take step_ rest, inv'⟩

/-- The output is PIC, and only symbol 0 is part of it. -/
def output : Slice bald_wasm_object.object.Object := file rows
def live : Slice (Std.Usize × bald_wasm_object.object.Chunk) := chunks 2#usize 4#usize
def code : Slice (Std.Usize × bald_wasm_object.object.Chunk) := slice [(0#usize, { chunk with relocs := ⟨0#usize, 2#usize⟩ })]

theorem output_at : ∃ o, Slice.index_usize output 0#usize = ok o ∧ o.relocations = .Wide rows := by
  have is : output.val = [{ object with relocations := .Wide rows }] := Slice.from_val _ _
  obtain ⟨o, run, at_⟩ := Straight.result (Slice.index_usize_spec output 0#usize (by show 0 < output.val.length; rw [is]; exact Nat.zero_lt_one))
  refine ⟨o, run, ?_⟩
  simp only [is] at at_
  rw [at_]; rfl

/-- A chunk with these relocations. -/
def part (a b : Std.Usize) : bald_wasm_object.object.Chunk := { chunk with relocs := ⟨a, b⟩ }
theorem live_val : live.val = [(0#usize, part 0#usize 2#usize), (0#usize, part 2#usize 4#usize)] := Slice.from_val _ _
theorem code_val : code.val = [(0#usize, part 0#usize 2#usize)] := Slice.from_val _ _

theorem live_at {p : Std.Usize × bald_wasm_object.object.Chunk} (mem : p ∈ live.val) : ∃ o s, Slice.index_usize output p.1 = ok o ∧ p.1 = 0#usize ∧
    bald_wasm_object.object.Object.relocs o p.2 = ok (.Wide s) ∧ ∀ r ∈ s.val, r ∈ rows.val := by
  obtain ⟨o, at_, is⟩ := output_at
  rw [live_val] at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · obtain ⟨s, run, is_⟩ := relocs_ok o is (part 0#usize 2#usize) _ _ rfl (by decide) (by decide)
    exact ⟨o, s, at_, rfl, run, fun r m => List.mem_of_mem_drop (List.mem_of_mem_take (by rw [is_] at m; exact m))⟩
  · cases List.mem_singleton.mp mem
    obtain ⟨s, run, is_⟩ := relocs_ok o is (part 2#usize 4#usize) _ _ rfl (by decide) (by decide)
    exact ⟨o, s, at_, rfl, run, fun r m => List.mem_of_mem_drop (List.mem_of_mem_take (by rw [is_] at m; exact m))⟩

theorem unknown_all {found} : ∀ (ps : List (Std.Usize × bald_wasm_object.object.Chunk)) {iter},
    (core.iter.traits.iterator.IteratorSliceIter _).Yields iter ps → (∀ p ∈ ps, p ∈ live.val) →
    unknown_addresses_loop imported iter output true () found = ok found := by
  intro ps
  induction ps with
  | nil =>
    intro iter yields _
    cases yields with | nil stop =>
    unfold unknown_addresses_loop
    rw [unroll]
    exact take (x := done found) (take stop rfl) rfl
  | cons p ps ih =>
    intro iter yields all
    cases yields with | cons next_ yields =>
    obtain ⟨o, s, at_, zero, run, inside⟩ := live_at (all p (.head _))
    unfold unknown_addresses_loop
    rw [unroll]
    have one : unknown_in imported output p true () found = ok found := by
      obtain ⟨p1, p2⟩ := p
      cases zero
      exact take at_ (take run (take rfl (unknown_passes _ rfl inside)))
    exact take (x := cont (_, found)) (take next_ (take one rfl)) (ih yields fun p m => all p (.tail _ m))

theorem loaded_all : ∀ (ps : List (Std.Usize × bald_wasm_object.object.Chunk)) {iter} (l : Loaded),
    (core.iter.traits.iterator.IteratorSliceIter _).Yields iter ps → (∀ p ∈ ps, p ∈ live.val) →
    ((l.seen : List Row) = [] ∧ l.found.val = [] ∨ (l.seen : List Row) = [(0#usize, 2#usize)] ∧ l.found.val = [(0#usize, 2#usize)]) →
    ∃ v, from_loader_loop same reaches iter output () () l = ok (.Ok v) := by
  intro ps
  induction ps with
  | nil =>
    intro iter l yields _ _
    cases yields with | nil stop =>
    unfold from_loader_loop
    rw [unroll]
    exact ⟨_, take (x := done (.Ok l.found)) (take stop rfl) rfl⟩
  | cons p ps ih =>
    intro iter l yields all inv
    cases yields with | cons next_ yields =>
    obtain ⟨o, s, at_, zero, run, inside⟩ := live_at (all p (.head _))
    unfold from_loader_loop
    rw [unroll]
    obtain ⟨p1, p2⟩ := p
    cases zero
    obtain ⟨l1, one, inv1⟩ := loaded_passes _ l rfl inside inv
    have one : from_loader_in same reaches output (0#usize, p2) () () l = ok (none, l1) := take at_ (take run (take rfl one))
    obtain ⟨v, rest⟩ := ih l1 yields (fun p m => all p (.tail _ m)) inv1
    exact ⟨v, take (x := cont (_, l1)) (take next_ (take one rfl)) rest⟩

theorem words_run : words_in_code output code = ok false := by
  obtain ⟨o, at_, is⟩ := output_at
  obtain ⟨s, run, is_⟩ := relocs_ok o is (part 0#usize 2#usize) _ _ rfl (by decide) (by decide)
  have yields := slice_yields code
  rw [code_val] at yields
  cases yields with | cons next_ yields =>
  cases yields with | nil stop =>
  have one : has_word output (0#usize, part 0#usize 2#usize) = ok false := by
    refine take at_ (take run (take rfl (word_passes _ rfl fun r m => ?_)))
    rw [is_, rows_val] at m
    simpa [List.slice] using m
  refine take (x := ⟨code, 0⟩) rfl ?_
  unfold words_in_code_loop
  rw [unroll]
  refine take (x := cont _) (take next_ (take one rfl)) ?_
  show words_in_code_loop _ _ = _
  unfold words_in_code_loop
  rw [unroll]
  exact take (x := done false) (take stop rfl) rfl

/-- **An output that passes all checks**, with what the theorems say of its relocations. -/
theorem passes : (∀ p ∈ live.val, ∃ rs, Has output p rs ∧ ∀ r ∈ rs, Known imported () true p.1 r) ∧
    (∀ p ∈ code.val, ∃ rs, Has output p rs ∧ ∀ r ∈ rs, r.kind.val ∉ [2, 5, 16, 19]) ∧
    ∃ v, from_loader same reaches output live () () = ok (.Ok v) ∧ ∀ p ∈ live.val, ∃ rs, Has output p rs ∧ ∀ r ∈ rs, Placed same reaches () () v.val p.1 r := by
  have run : unknown_addresses imported output live true () = ok (alloc.vec.Vec.new Refused) := take rfl (unknown_all _ (slice_yields live) fun _ m => m)
  obtain ⟨v, loads⟩ := loaded_all _ ⟨alloc.vec.Vec.new Row, []⟩ (slice_yields live) (fun _ m => m) (.inl ⟨rfl, by simp⟩)
  have loads : from_loader same reaches output live () () = ok (.Ok v) := take rfl (take rfl loads)
  exact ⟨unknown_ok run (by simp), words_ok words_run, v, loads, loaded_ok loads⟩

#print axioms passes

end WasmAsksExample
