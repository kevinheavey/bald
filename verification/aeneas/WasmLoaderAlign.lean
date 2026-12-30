import IterEnds
import WasmPrefix

/-! The alignment that a module asks its loader for, in `dylink.0`. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_prefix PartialLoop
open core.iter.traits.iterator
open bald_wasm_object.numbering (FinalInputs)
open bald_wasm_object.object (Symbol.common Chunk.alignment)
namespace WasmLoaderAlign
variable {σ : Type} [Foreign σ] [Calls σ]

theorem max_ends {I : Type} {it : Iterator I Std.U32} {i : I} {o : Option Std.U32} (run : Iterator.max.default it core.cmp.OrdU32 i = ok o) :
    IterEnds.Ends it (fun x => x.val ≤ (o.getD 0#u32).val) i := by
  unfold Iterator.max.default at run
  refine (IterEnds.fold (step := Iterator.max.default.step core.cmp.OrdU32) (fun _ _ => rfl) (le := fun a b => (a.getD 0#u32).val ≤ (b.getD 0#u32).val) (fun _ => Nat.le_refl _)
    (below := fun x o => x.val ≤ (o.getD 0#u32).val) (fun b x a r step low => ?_) run).1
  cases b with
  | none => cases IterEnds.same step; exact ⟨Nat.zero_le _, low⟩
  | some y =>
    have is : a = some (if compare y.val x.val = .gt then y else x) := by
      simpa [Iterator.max.default.step, core.cmp.impls.OrdU32.cmp, eq_comm] using step
    subst is
    simp only [Option.getD_some] at low ⊢
    split at low
    · next h => have := Nat.compare_eq_gt.mp h; omega
    · next h => have := Nat.le_of_not_gt (mt Nat.compare_eq_gt.mpr h); omega

theorem index_exact {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  cases e : v.slice[i]? <;> simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize, e] at h
  · simp at h
  · cases IterEnds.same h; exact e

/-- The alignment (log2) of a data segment is in the low seven bits. -/
theorem segment_alignment (c : bald_wasm_object.object.Chunk) : ∃ n, Chunk.alignment c = ok n ∧ n.val = c.alignment_and_flags.val % 128 := by
  refine ⟨core.convert.num.FromU32U8.from (c.alignment_and_flags &&& 127#u8), ParseRun.bind_ok.mpr ⟨_, rfl, rfl⟩, ?_⟩
  have := Nat.and_two_pow_sub_one_eq_mod c.alignment_and_flags.val 7
  simpa using this

theorem common_symbol (s : bald_wasm_object.object.Symbol) : Symbol.common s = ok (decide (s.flags.val % 4 = 3)) := by
  have low : (s.flags &&& 3#u32).val = s.flags.val % 4 := by
    have := Nat.and_two_pow_sub_one_eq_mod s.flags.val 2
    simpa using this
  have : (s.flags &&& 3#u32) = 3#u32 ↔ s.flags.val % 4 = 3 := by rw [← low]; exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  unfold Symbol.common
  exact ParseRun.bind_ok.mpr ⟨_, rfl, by simp only [this]⟩

/-- **`dylink.0` asks for enough alignment**: that of each live data segment and of each common symbol of an object in the link, and that of the word that
marks shared memory as filled. -/
theorem alignment_enough {x : Prefix} {a : Std.U32} (run : dylink.alignment x = ok a) :
    ∃ objects active, FinalInputs.objects x.inputs = ok objects ∧ FinalInputs.active x.inputs = ok active ∧
      (∀ r ∈ x.data.val, ∃ o c, objects.val[r.1.val]? = some o ∧ o.data.val[r.2.val]? = some c ∧ c.alignment_and_flags.val % 128 ≤ a.val) ∧
      (∀ (i : Std.Usize) o, objects.val[i.val]? = some o → active.val[i.val]? = some true → ∀ s ∈ o.symbols.val, s.flags.val % 4 = 3 → s.alignment.val ≤ a.val) ∧
      (bald_wasm_options.Options.pic x.opts = ok true → bald_wasm_options.Options.shared_memory x.opts = ok true → x.function_layout.initializer.isSome = true → 2 ≤ a.val) := by
  unfold dylink.alignment at run
  obtain ⟨objects, hobjects, run⟩ := bound run
  obtain ⟨active, hactive, run⟩ := bound run
  refine ⟨objects, active, hobjects, hactive, ?_⟩
  iterate 5
    obtain ⟨_, e, run⟩ := bound run
    cases IterEnds.same e
  obtain ⟨pic, hpic, run⟩ := bound run
  obtain ⟨flag, hflag, run⟩ := bound run
  iterate 2
    obtain ⟨_, e, run⟩ := bound run
    cases IterEnds.same e
  obtain ⟨_, e, run⟩ := bound run
  obtain ⟨_, b, e⟩ := bound e
  cases IterEnds.same b
  cases IterEnds.same e
  obtain ⟨_, e, run⟩ := bound run
  cases IterEnds.same e
  obtain ⟨_, e, run⟩ := bound run
  obtain ⟨_, b, e⟩ := bound e
  cases IterEnds.same b
  cases IterEnds.same e
  obtain ⟨m, most, run⟩ := bound run
  have is : (m.getD 0#u32) = a := by cases m <;> exact IterEnds.same run
  have all := max_ends most
  rw [is] at all
  obtain ⟨both, marked⟩ := IterEnds.chain all
  obtain ⟨live, commons⟩ := IterEnds.chain both
  refine ⟨?_, ?_, fun p q r => ?_⟩
  · intro r mem
    obtain ⟨n, called, low⟩ := IterEnds.slice (IterEnds.map (fun _ _ run => by
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases IterEnds.same run
      rfl) live) r mem
    obtain ⟨o, object, called⟩ := bound called
    obtain ⟨c, segment, called⟩ := bound called
    obtain ⟨n', aligned, called⟩ := bound called
    cases IterEnds.same called
    obtain ⟨k, known, is⟩ := segment_alignment c
    cases IterEnds.same (known.symm.trans aligned)
    exact ⟨o, c, index_exact object, index_exact segment, is ▸ low⟩
  · intro i o object used s mem common
    have files := IterEnds.numbered (IterEnds.filter (fun _ _ run => by
        obtain ⟨_, _, run⟩ := bound run
        cases IterEnds.same run
        rfl) (IterEnds.flat_map (fun _ _ run => by obtain ⟨_, _, run⟩ := bound run; cases IterEnds.same run; rfl) (IterEnds.filter_map (fun _ _ run => by
          obtain ⟨_, _, run⟩ := bound run
          obtain ⟨_, _, run⟩ := bound run
          cases IterEnds.same run
          rfl) commons))) i o (by simpa [alloc.vec.Vec.deref] using object) (ParseRun.bind_ok.mpr ⟨true, by
        have : active[i]? = some true := used
        simp only [Slice.index_usize, this], rfl⟩)
    obtain ⟨v, j, called, made, rest⟩ := files
    obtain ⟨_, all_, called⟩ := bound called
    cases IterEnds.same all_
    cases IterEnds.same called
    cases IterEnds.same made
    refine IterEnds.slice rest s (by simpa [alloc.vec.Vec.deref] using mem) _ ?_
    refine ParseRun.bind_ok.mpr ⟨_, common_symbol s, ?_⟩
    rw [decide_eq_true common]
    exact ParseRun.bind_ok.mpr ⟨_, rfl, rfl⟩
  · have : flag = true := by
      cases IterEnds.same (hpic.symm.trans p)
      obtain ⟨_, shared, hflag⟩ := bound hflag
      cases IterEnds.same (shared.symm.trans q)
      exact (IterEnds.same hflag).symm.trans r
    subst this
    exact IterEnds.option marked _ rfl

#print axioms alignment_enough
end WasmLoaderAlign
