import ContentsRefuse
import ReturnsRelocations
import ReturnsCopies
import StreamReturns
import ReturnsSmall

/-! `parse_for_link` returns. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns
namespace bald_input_parse
open bald_elf_abi (Shdr)
open bald_input_decompress (Stream compressed_stream)
open bald_input_decompress.sections (Overrides Rewriter Contents)
variable {σ : Type} [Foreign σ] [Calls σ]
-- Only one overflow mode needs some of the tactics and hypotheses.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-- The parts of the decompression that are not translated return: the decoder, the parallel path, the table of new contents
and the settings of the link. -/
class QuietContents (σ : Type) [Foreign σ] [Calls σ] : Prop where
  decode : ∀ s par, Returns (Stream.decode_eager (σ := σ) s par)
  groups : ∀ {r : Rewriter (σ := σ)} {par gs o}, Collected r o → bald_input_decompress.sections.stream_groups r.inputs.headers = ok gs →
    Returns (Rewriter.rewrite_groups r par gs o)
  listed : ∀ o, Returns (Overrides.deferred_sections (σ := σ) o)
  stored : ∀ o i, Returns (Overrides.bytes (σ := σ) o i)
  workers : Returns (bald_input_decompress.sections.workers (σ := σ))
  overlap : ∀ s, Returns (bald_input_storage.LinkStorage.overlap_debug (σ := σ) s)
  defer_ : ∀ s, Returns (bald_input_storage.LinkStorage.defer_debug (σ := σ) s)
  keep : ∀ s, Returns (Contents.deferred (σ := σ) s)
  empty : Returns (Overrides.Insts.CoreDefaultDefault.default (σ := σ))
  is_empty : ∀ o, Returns (Overrides.is_empty (σ := σ) o)
  retain : ∀ o s, Returns (Overrides.retain (σ := σ) o s)
  set : ∀ o p, Returns (Overrides.set (σ := σ) o p)

attribute [returns ↓] QuietContents.listed QuietContents.stored QuietContents.decode QuietContents.workers QuietContents.overlap QuietContents.defer_ QuietContents.keep
  QuietContents.empty QuietContents.is_empty QuietContents.retain QuietContents.set

/-- The search for large streams returns. There are fewer groups than headers. -/
theorem split_returns {l : Slice Shdr} : Returns (bald_input_decompress.sections.stream_groups l) := by
  refine Yields.returns (P := fun _ => True) ?_
  unfold bald_input_decompress.sections.stream_groups
  known
  known
  unfold bald_input_decompress.sections.stream_groups_loop
  have most := l.property
  have two : Returns (256#u64 * 1024#u64) := specified (UScalar.mul_spec (by scalar_tac))
  refine (Yields.next (Q := fun r => r.1.val.length < Std.Usize.max)
    (counted_loop (l := l) (Inv := fun k (s : alloc.vec.Vec (core.ops.range.Range Std.Usize) × Std.Usize × Bool) =>
      if s.2.2 then s.1.val.length = 0 else s.1.val.length + 1 ≤ k) ?_ ⟨rfl,rfl⟩ rfl) fun r _ few => ?_)
  · rintro k it ⟨groups,start,first⟩ le at_ size
    dsimp only at size ⊢
    unfold bald_input_decompress.sections.stream_groups_loop.body
    refine Yields.next (numbered_yields at_) fun r _ is => ?_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨i,x,rfl,pos,here,at'⟩ := is
    · refine Yields.value ?_
      cases first <;> simp at size ⊢ <;> scalar_tac
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have kept : if first = true then groups.val.length = 0 else groups.val.length + 1 ≤ k + 1 := by
      cases first <;> simp at size ⊢ <;> omega
    refine Yields.step compressed_returns fun _ _ => Yields.step value fun _ _ => Yields.either (fun _ => Yields.value ⟨at',lt,kept⟩) fun _ => ?_
    refine Yields.step two fun _ _ => Yields.either (fun _ => Yields.value ⟨at',lt,kept⟩) fun _ => ?_
    refine Yields.either (fun yes => Yields.value ⟨at',lt,by rw [ite_eq_left yes] at size; simp; omega⟩) fun no => ?_
    rw [ite_eq_right no] at size
    refine Yields.next (push_yields (by omega)) fun w _ is => Yields.value ⟨at',lt,?_⟩
    simp
    omega
  · obtain ⟨groups,start⟩ := r
    exact Yields.either (fun _ => (push_yields few).imp fun _ h => ⟨h.1,trivial⟩) fun _ => Yields.value trivial

attribute [returns ↓] split_returns

theorem size_returns {s : Stream} : Returns (Stream.check_size s) := by
  unfold Stream.check_size
  refine either (fun _ => ?_) fun _ => either (fun _ => ?_) fun _ => ?_
  · unfold bald_input_decompress.check_size; through
  · unfold bald_input_decompress.check_zlib_size; through
  · unfold bald_input_decompress.check_size; through

theorem overlap_returns {s : Stream} : Returns (Stream.can_overlap_layout s) := by
  unfold Stream.can_overlap_layout
  through

theorem kept_returns {f} : Returns (bald_input_decompress.sections.kept f) := by
  unfold bald_input_decompress.sections.kept
  through

theorem twenty {i : Std.U32} (h : lift (IScalar.hcast UScalarTy.U32 20#i32) = ok i) : i < 64#u32 := by
  cases same h
  decide

theorem shift_returns {i : Std.U32} {b : Bool} (h : lift (IScalar.hcast UScalarTy.U32 20#i32) = ok i) :
    Returns (massert ((decide ¬b = true || decide (i < 64#u32)) = true)) := by
  unfold massert
  rw [ite_eq_left (by rw [Bool.or_eq_true]; exact .inr (decide_eq_true (twenty h)))]
  exact value

theorem shifted_returns {i : Std.U32} (h : lift (IScalar.hcast UScalarTy.U32 20#i32) = ok i) : Returns (massert (i < 64#u32)) := by
  unfold massert
  rw [ite_eq_left (twenty h)]
  exact value

theorem within_returns {r : core.ops.range.RangeInclusive Std.U64} {x} :
    Returns (core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 r x) := by
  unfold core.ops.range.RangeInclusive.contains
  through

theorem default_returns {o : Option (Slice Std.U8)} :
    Returns (core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault Std.U8) o) := by
  cases o <;> exact value

theorem worded_returns {α C F : Type} {i1 : anyhow.context.ext.StdError anyhow.Error} {i2 : core.fmt.Display C} {i3 : core.ops.function.FnOnce F Unit C}
    {r : core.result.Result α anyhow.Error} {f : F} : Returns (core.result.Result.Insts.AnyhowContext.with_context i1 i2 i3 r f) := by
  unfold core.result.Result.Insts.AnyhowContext.with_context
  cases r <;> exact value

macro_rules | `(tactic| called) => `(tactic| exact kept_returns)
macro_rules | `(tactic| called) => `(tactic| exact shift_returns ‹_›)
macro_rules | `(tactic| called) => `(tactic| exact shifted_returns ‹_›)
macro_rules | `(tactic| called) => `(tactic| exact within_returns)
macro_rules | `(tactic| called) => `(tactic| exact default_returns)

theorem restore_returns [Quiet σ] [QuietContents σ] {r : Rewriter (σ := σ)} {par raw x tail legacy}
    (form : (x.sh_flags &&& 0x800#u64 != 0#u64) = true ∨ legacy = true) : Returns (Rewriter.restore r par raw x tail legacy) := by
  unfold Rewriter.restore
  refine step (stream_returns form) fun o _ => step branch fun cf _ => ?_
  rcases cf with ⟨s,a⟩ | _
  case Break => dsimp only; called
  case Continue =>
    show Returns (Bind.bind _ _)
    have checked : Returns (Stream.check_size s) := size_returns
    have fits : Returns (Stream.can_overlap_layout s) := overlap_returns
    through

theorem data_returns {d : Slice Std.U8} {l : Slice Shdr} {i : Std.Usize} {nm} (inside : i.val < l.val.length) :
    Returns (bald_input_decompress.section_data d l i nm) := by
  unfold bald_input_decompress.section_data
  dsimp only
  refine either (fun _ => by through) fun _ => step (slot_there inside) fun _ _ => either (fun _ => by through) fun _ => step slice64_returns fun o _ => ?_
  cases o <;> exact value

theorem flagged_restores [Quiet σ] [QuietContents σ] {r : Rewriter (σ := σ)} {par raw tail legacy} {x : Shdr} {m y : Std.U64}
    (mask : bald_elf_types.SHF_COMPRESSED = ok m) (cut : lift (x.sh_flags &&& m) = ok y) (set_ : (y != 0#u64) = true) :
    Returns (Rewriter.restore r par raw x tail legacy) := by
  cases same (compressed_flag.symm.trans mask)
  cases same cut
  exact restore_returns (.inl set_)

theorem rewrite_returns [Quiet σ] [QuietContents σ] {r : Rewriter (σ := σ)} {par i} (inside : i.val < r.inputs.headers.val.length) :
    Returns (Rewriter.rewrite r par i) := by
  have data := data_returns (d := r.inputs.data) (nm := r.name) inside
  unfold Rewriter.rewrite
  refine step (slot_there inside) fun x _ => ?_
  through
  all_goals first
    | exact flagged_restores ‹_› ‹_› ‹_›
    | exact restore_returns (.inr ‹_›)
    | exact worded_returns

@[returns ↓] theorem later_returns [QuietContents σ] {r : Rewriter (σ := σ)} {o} : Returns (Rewriter.check_deferred r o) := by
  unfold Rewriter.check_deferred
  refine step (by called) fun v _ => step ⟨_,rfl⟩ fun it _ => ?_
  unfold Rewriter.check_deferred_loop
  have next {it : alloc.vec.into_iter.IntoIter Std.U32} : Returns (alloc.vec.into_iter.IteratorIntoIter.next it) := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split <;> exact value
  refine looped (fun _ => True) (fun it => it.val.length) (fun it _ => ?_) (fun it y _ step => ⟨trivial,?_⟩) _ trivial
  · unfold Rewriter.check_deferred_loop.body
    refine step next fun n _ => ?_
    through
  · unfold Rewriter.check_deferred_loop.body at step
    peel step with n went
    obtain ⟨o,it'⟩ := n
    obtain rfl | ⟨i,rfl,cut⟩ := vec_next went
    · cases same step
    have shorter : it'.val.length < it.val.length := by rw [cut]; simp
    peel step with b read
    cases b with
    | none => cases same step; exact shorter
    | some b =>
      peel step with c named
      peel step with cf went
      cases cf with
      | Continue _ => cases same step; exact shorter
      | Break _ => peel step with _r _e; cases same step

/-- What the loop returns for one section. -/
theorem accept_returns [Quiet σ] [QuietContents σ] {r : Rewriter (σ := σ)} {o one} (had : Collected r o) : Returns (Rewriter.accept r o one) := by
  have failed_ : Returns (core.result.Result.is_err one) := by cases one <;> exact value
  unfold Rewriter.accept
  through

theorem two_thousand : Returns (2#usize * 1024#usize) := specified (UScalar.mul_spec (by scalar_tac))

theorem two_million {x : Std.Usize} (h : 2#usize * 1024#usize = ok x) : Returns (x * 1024#usize) :=
  specified (UScalar.mul_spec (by have := times h; simp at this; scalar_tac))

theorem whole_returns [Quiet σ] [QuietContents σ] {r : Rewriter (σ := σ)} {par o} (had : Collected r o) : Returns (Rewriter.rewrite_all r par o) := by
  unfold Rewriter.rewrite_all
  dsimp only
  have loop_ {n : Std.Usize} (is : n = r.inputs.headers.len) : Returns (Rewriter.rewrite_all_loop { start := 0#usize, «end» := n } r.storage r.name
      r.inputs.data r.inputs.headers r.inputs.names r.inputs.elf32 r.inputs.lld r.inputs.has_rewrites r.defer_debug r.overlap par o) := by
    unfold Rewriter.rewrite_all_loop
    refine looped (fun q => Collected r q.2 ∧ q.1.end.val ≤ r.inputs.headers.val.length) (fun q => q.1.end.val - q.1.start.val) ?_ ?_ _
      ⟨had,by rw [is]; exact Nat.le_refl _⟩
    · rintro ⟨it,o⟩ ⟨had,few⟩
      dsimp only at had few ⊢
      unfold Rewriter.rewrite_all_loop.body
      refine step range_next_returns fun p took => ?_
      obtain ⟨i,it'⟩ := p
      dsimp only [Std.uncurry]
      obtain ⟨rfl,_⟩ | ⟨rfl,lt,stop,next⟩ := ParseRun.range_ok took
      · exact value
      dsimp only
      refine step (rewrite_returns (r := r) (by omega)) fun one made => step (accept_returns (r := r) had) fun p _ => ?_
      through
    · rintro ⟨it,o⟩ y ⟨had,few⟩ step
      dsimp only at had few step ⊢
      unfold Rewriter.rewrite_all_loop.body at step
      peel step with p took
      obtain ⟨i,it'⟩ := p
      dsimp only [Std.uncurry] at step
      obtain ⟨rfl,_⟩ | ⟨rfl,lt,stop,next⟩ := ParseRun.range_ok took
      · cases same step
      dsimp only at step
      peel step with one made
      peel step with p kept
      obtain ⟨r1,o'⟩ := p
      dsimp only [Std.uncurry] at step
      peel step with cf go
      obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      · cases same step
        exact ⟨⟨accept_keeps (r := r) had made _ kept _ rfl,by dsimp only; rw [stop]; exact few⟩,by dsimp only; rw [stop,next]; omega⟩
      · peel step with r2 back
        cases same step
  refine step (by first | exact value | exact two_thousand) fun i1 one => step (by first | exact value | exact two_million one) fun i2 _ => ?_
  refine step (by through) fun gs made => step ⟨_,rfl⟩ fun b empty => either (fun _ => loop_ rfl) fun no => QuietContents.groups had ?_
  have fresh (e : ok (alloc.vec.Vec.new (core.ops.range.Range Std.Usize)) = ok gs) : False := by
    cases same e
    exact no (by rw [← same empty]; simp)
  obtain ⟨_,made⟩ | ⟨_,made⟩ := tested made
  · peel made with n _n
    obtain ⟨_,made⟩ | ⟨_,made⟩ := tested made
    · exact made
    · exact (fresh made).elim
  · exact (fresh made).elim

theorem contents_returns [Quiet σ] [QuietContents σ] {par storage nm inputs expansion} :
    Returns (bald_input_decompress.sections.parse_for_link (σ := σ) par storage nm inputs expansion) := by
  unfold bald_input_decompress.sections.parse_for_link
  refine either (fun _ => ?_) fun _ => value
  refine step (by
    through
    all_goals exact absurd (show (20#i32).toNat < UScalarTy.Usize.numBits by rcases System.Platform.numBits_eq with h | h <;> simp [h]) ‹¬_›) fun overlap _ => step (by called) fun defer _ => step (by called) fun o made => ?_
  refine step (whole_returns (.none made)) fun p _ => ?_
  through

#print axioms contents_returns

end bald_input_parse
