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

/-- The parts of the decompression that are not translated return: the decoders for streams that a compressor has divided, the list of the
streams that are kept for later, the text of an error, the settings of the link and the arena. -/
class QuietContents (σ : Type) [Foreign σ] [Calls σ] : Prop where
  zlib : ∀ par n s, Returns (bald_input_decompress_shards.sharded_zlib (σ := σ) par n s)
  zstd : ∀ par n s, Returns (bald_input_decompress_shards.sharded_zstd (σ := σ) par n s)
  listed : ∀ o, Returns (Overrides.deferred_sections (σ := σ) o)
  text : ∀ {T : Type} (inst : core.fmt.Display T) x, Returns (alloc.string.ToString.Blanket.to_string (σ := σ) inst x)
  workers : Returns (bald_input_decompress.sections.workers (σ := σ))
  overlap : ∀ s, Returns (bald_input_storage.LinkStorage.overlap_debug (σ := σ) s)
  defer_ : ∀ s, Returns (bald_input_storage.LinkStorage.defer_debug (σ := σ) s)
  retain : ∀ o s, Returns (Overrides.retain (σ := σ) o s)

attribute [returns ↓] QuietContents.zlib QuietContents.zstd QuietContents.listed QuietContents.text QuietContents.workers QuietContents.overlap
  QuietContents.defer_ QuietContents.retain

@[returns ↓] theorem keep_returns {s} : Returns (Contents.deferred s) := by
  unfold Contents.deferred
  exact step ⟨_,rfl⟩ fun _ _ => step ⟨_,rfl⟩ fun _ _ => value
@[returns ↓] theorem empty_returns : Returns Overrides.Insts.CoreDefaultDefault.default := by
  unfold Overrides.Insts.CoreDefaultDefault.default
  exact step ⟨_,rfl⟩ fun _ _ => value
@[returns ↓] theorem is_empty_returns {o} : Returns (Overrides.is_empty o) := ⟨_,rfl⟩

theorem search_returns {V : Type} {q : Std.U32} : ∀ {l : List (Std.U32 × V)},
    Returns (std.collections.hash.map.search (core.borrow.Borrow.Blanket Std.U32) core.cmp.EqU32 q l)
  | [] => value
  | _ :: _ => by
    unfold std.collections.hash.map.search
    exact step value fun _ _ => step value fun _ _ => either (fun _ => value) fun _ => search_returns

@[returns ↓] theorem set_returns {o p} : Returns (Overrides.set o p) := by
  unfold Overrides.set
  refine step ?_ fun _ _ => value
  unfold std.collections.hash.map.HashMap.insert
  exact step search_returns fun _ _ => value

@[returns ↓] theorem stored_returns [Quiet σ] [QuietContents σ] {o i} : Returns (Overrides.bytes (σ := σ) o i) := by
  unfold Overrides.bytes
  refine step search_returns fun v _ => ?_
  cases v with
  | none => exact step ⟨_,rfl⟩ fun cf went => by cases same went; exact value
  | some p =>
    refine step ⟨_,rfl⟩ fun cf went => ?_
    cases same went
    obtain ⟨c,a⟩ := p
    cases c with
    | Ready _ => exact value
    | Deferred d =>
      refine step ⟨_,rfl⟩ fun _ _ => step ?_ fun _ _ => ?_
      · unfold bald_par.Once.get_or_init
        split
        · exact value
        · show Returns (Overrides.bytes.closure.Insts.CoreOpsFunctionFnOnceTupleResultVecU8String.call_once (σ := σ) d ())
          unfold Overrides.bytes.closure.Insts.CoreOpsFunctionFnOnceTupleResultVecU8String.call_once
          refine step ⟨_,rfl⟩ fun _ _ => step (Quiet.stream _) fun z _ => ?_
          cases z with
          | Ok _ => exact value
          | Err e =>
            refine step ?_ fun _ _ => value
            show Returns (Overrides.bytes.closure.closure.Insts.CoreOpsFunctionFnOnceTupleErrorString.call_once (σ := σ) () e)
            unfold Overrides.bytes.closure.closure.Insts.CoreOpsFunctionFnOnceTupleErrorString.call_once
            called
      · refine step ?_ fun r1 _ => step ?_ fun _ _ => value
        · rename_i r _
          unfold core.result.Result.as_deref
          cases r with
          | Ok _ => exact step value fun _ _ => value
          | Err _ => exact value
        · cases r1 with
          | Ok _ => exact value
          | Err e =>
            refine step ?_ fun _ _ => value
            show Returns (Overrides.bytes.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1StringError.call_once () e)
            unfold Overrides.bytes.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1StringError.call_once
            through

@[returns ↓] theorem decoder_returns [Quiet σ] [QuietContents σ] {s : Stream} {par} : Returns (Stream.decode_eager (σ := σ) s par) := by
  unfold Stream.decode_eager
  refine step (by split <;> called) fun o _ => ?_
  cases o with
  | none => exact Quiet.stream _
  | some _ => exact value

theorem pushed_yields {T : Type} {v : alloc.vec.Vec T} {x} (h : v.val.length < Std.Usize.max) :
    Yields (alloc.vec.Vec.push v x) fun w => w.val = v.val ++ [x] := by
  obtain ⟨w,run,_⟩ := push_yields (x := x) h
  exact ⟨w,run,push_is run⟩

/-- The search for large streams returns groups of headers that are there. There are fewer groups than headers. -/
theorem split_yields {l : Slice Shdr} : Yields (bald_input_decompress.sections.stream_groups l) fun gs => ∀ g ∈ gs.val, g.end.val ≤ l.val.length := by
  unfold bald_input_decompress.sections.stream_groups
  known
  known
  unfold bald_input_decompress.sections.stream_groups_loop
  have most := l.property
  have two : Returns (256#u64 * 1024#u64) := specified (UScalar.mul_spec (by scalar_tac))
  have grown {groups w : alloc.vec.Vec (core.ops.range.Range Std.Usize)} {g : core.ops.range.Range Std.Usize}
      (is : w.val = groups.val ++ [g]) (all : ∀ g ∈ groups.val, g.end.val ≤ l.val.length) (here : g.end.val ≤ l.val.length) :
      ∀ g ∈ w.val, g.end.val ≤ l.val.length := by
    rw [is]
    intro x at_
    obtain at_ | at_ := List.mem_append.mp at_
    · exact all x at_
    · cases List.mem_singleton.mp at_; exact here
  refine (Yields.next (Q := fun r => r.1.val.length < Std.Usize.max ∧ ∀ g ∈ r.1.val, g.end.val ≤ l.val.length)
    (counted_loop (l := l) (Inv := fun k (s : alloc.vec.Vec (core.ops.range.Range Std.Usize) × Std.Usize × Bool) =>
      (if s.2.2 then s.1.val.length = 0 else s.1.val.length + 1 ≤ k) ∧ ∀ g ∈ s.1.val, g.end.val ≤ l.val.length) ?_ ⟨rfl,rfl⟩ ⟨rfl,by simp⟩)
    fun r _ few => ?_)
  · rintro k it ⟨groups,start,first⟩ le at_ ⟨size,all⟩
    dsimp only at size all ⊢
    unfold bald_input_decompress.sections.stream_groups_loop.body
    refine Yields.next (numbered_yields at_) fun r _ is => ?_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨i,x,rfl,pos,here,at'⟩ := is
    · refine Yields.value ⟨?_,all⟩
      cases first <;> simp at size ⊢ <;> scalar_tac
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have kept : if first = true then groups.val.length = 0 else groups.val.length + 1 ≤ k + 1 := by
      cases first <;> simp at size ⊢ <;> omega
    refine Yields.step compressed_returns fun _ _ => Yields.step value fun _ _ => Yields.either (fun _ => Yields.value ⟨at',lt,kept,all⟩) fun _ => ?_
    refine Yields.step two fun _ _ => Yields.either (fun _ => Yields.value ⟨at',lt,kept,all⟩) fun _ => ?_
    refine Yields.either (fun yes => Yields.value ⟨at',lt,by rw [ite_eq_left yes] at size; simp; omega,all⟩) fun no => ?_
    rw [ite_eq_right no] at size
    refine Yields.next (pushed_yields (by omega)) fun w _ is => Yields.value ⟨at',lt,?_,grown is all (by dsimp only; omega)⟩
    rw [is]
    simp
    omega
  · obtain ⟨groups,start⟩ := r
    exact Yields.either (fun _ => (pushed_yields few.1).imp fun _ h => ⟨h.1,grown h.2 few.2 (by simp)⟩) fun _ => Yields.value few.2

@[returns ↓] theorem split_returns {l : Slice Shdr} : Returns (bald_input_decompress.sections.stream_groups l) := split_yields.returns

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

@[returns ↓] theorem later_returns [Quiet σ] [QuietContents σ] {r : Rewriter (σ := σ)} {o} : Returns (Rewriter.check_deferred r o) := by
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

/-- One group returns. -/
theorem group_returns [Quiet σ] [QuietContents σ] {r : Rewriter (σ := σ)} {par g} (inside : g.end.val ≤ r.inputs.headers.val.length) :
    Returns (Rewriter.rewrite_group r par g) := by
  unfold Rewriter.rewrite_group Rewriter.rewrite_group_loop
  refine Yields.returns (P := fun _ => True) (Yields.loops (fun q => q.1.end.val ≤ r.inputs.headers.val.length ∧ q.2.val.length ≤ q.1.start.val)
    (fun q => q.1.end.val - q.1.start.val) ?_ _ ⟨inside,by simp⟩)
  rintro ⟨it,v⟩ ⟨few,size⟩
  dsimp only at few size ⊢
  unfold Rewriter.rewrite_group_loop.body
  refine Yields.step range_next_returns fun p took => ?_
  obtain ⟨i,it'⟩ := p
  obtain ⟨rfl,_⟩ | ⟨rfl,lt,stop,next⟩ := ParseRun.range_ok took
  · exact Yields.value trivial
  refine Yields.step (rewrite_returns (r := r) (by omega)) fun one made => ?_
  have most := it.end.hBounds
  have shorter : it'.end.val - it'.start.val < it.end.val - it.start.val := by rw [stop,next]; omega
  have ends {it'' : core.ops.range.Range Std.Usize}
      {w : alloc.vec.Vec (core.result.Result (Option (Std.U32 × (Contents × Std.U64))) anyhow.Error)} {b : Bool} (is : it'' = it') (size : w.val.length ≤ v.val.length + 1) :
      Yields (if b = true then ok (ControlFlow.cont (it'',w)) else ok (ControlFlow.cont (it'',w)) : Result (ControlFlow _
        (alloc.vec.Vec (core.result.Result (Option (Std.U32 × (Contents × Std.U64))) anyhow.Error)))) fun
      | .cont y => (y.1.end.val ≤ r.inputs.headers.val.length ∧ y.2.val.length ≤ y.1.start.val) ∧
        y.1.end.val - y.1.start.val < it.end.val - it.start.val
      | .done _ => True := by
    subst is
    have holds : (it''.end.val ≤ r.inputs.headers.val.length ∧ w.val.length ≤ it''.start.val) ∧
      it''.end.val - it''.start.val < it.end.val - it.start.val := ⟨⟨by rw [stop]; exact few,by rw [next]; omega⟩,shorter⟩
    exact Yields.either (fun _ => Yields.value holds) fun _ => Yields.value holds
  rcases one with (_ | p) | e
  · refine Yields.next (Q := fun w => w = (it',.Ok none,true)) (Yields.next (Q := fun w => w = (none,true)) (Yields.value rfl) fun w _ is => ?_)
      fun w _ is => ?_ <;> subst is
    · exact Yields.value rfl
    · exact Yields.next (Q := fun w => w = v) (Yields.value rfl) fun w _ is => (ends (w := w) (b := true) rfl (by rw [is]; omega)).imp fun x h => ⟨h.1,by cases x <;> exact h.2⟩
  · refine Yields.next (Q := fun w => w = (it',.Ok (some p),false)) (Yields.next (Q := fun w => w = (some p,false)) (Yields.value rfl) fun w _ is => ?_)
      fun w _ is => ?_ <;> subst is
    · exact Yields.value rfl
    · exact Yields.next (push_yields (by scalar_tac)) fun w _ size => (ends (w := w) (b := false) rfl (by omega)).imp fun x h => ⟨h.1,by cases x <;> exact h.2⟩
  · refine Yields.next (Q := fun w => w = (it',.Err e,false)) (Yields.value rfl) fun w _ is => ?_
    subst is
    exact Yields.next (push_yields (by scalar_tac)) fun w _ size => (ends (w := w) (b := false) rfl (by omega)).imp fun x h => ⟨h.1,by cases x <;> exact h.2⟩

/-- The parallel path returns, however its work is divided. -/
theorem groups_returns [Quiet σ] [QuietContents σ] {r : Rewriter (σ := σ)} {par gs o} (had : Collected r o)
    (inside : ∀ g ∈ gs.val, g.end.val ≤ r.inputs.headers.val.length) : Returns (Rewriter.rewrite_groups r par gs o) := by
  have next {T : Type} {it : alloc.vec.into_iter.IntoIter T} : Returns (alloc.vec.into_iter.IteratorIntoIter.next it) := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split <;> exact value
  have inner (it : alloc.vec.into_iter.IntoIter _) (o : Overrides) (all : ∀ one ∈ it.val, Rewrote r one) (had : Collected r o) :
      Yields (Rewriter.rewrite_groups_loop0_loop0 it r.storage r.name r.inputs.data r.inputs.headers r.inputs.names r.inputs.elf32 r.inputs.lld
        r.inputs.has_rewrites r.defer_debug r.overlap o) fun p => p.2 = none → Collected r p.1 := by
    unfold Rewriter.rewrite_groups_loop0_loop0
    refine Yields.loops (fun q => (∀ one ∈ q.1.val, Rewrote r one) ∧ Collected r q.2) (fun q => q.1.val.length) ?_ _ ⟨all,had⟩
    rintro ⟨it,o⟩ ⟨all,had⟩
    unfold Rewriter.rewrite_groups_loop0_loop0.body
    refine Yields.step next fun n went => ?_
    obtain ⟨x,it'⟩ := n
    obtain rfl | ⟨one,rfl,cut⟩ := vec_next went
    · exact Yields.value fun _ => had
    dsimp only at all had cut ⊢
    obtain ⟨_,_,made⟩ := all one (by rw [cut]; simp)
    refine Yields.step (accept_returns (r := r) had) fun p kept => ?_
    obtain ⟨r1,o'⟩ := p
    refine Yields.step branch fun cf go => ?_
    obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · exact Yields.value ⟨⟨fun x at_ => all x (by rw [cut]; simp [at_]),accept_keeps (r := r) had made _ kept _ rfl⟩,by rw [cut]; simp⟩
    · exact Yields.step (by called) fun _ _ => Yields.value nofun
  unfold Rewriter.rewrite_groups
  refine step ⟨_,rfl⟩ fun i1 a => step ⟨_,rfl⟩ fun i2 b => step ⟨_,rfl⟩ fun i3 c => ?_
  cases same (show ok _ = ok i1 from a)
  cases same (show ok _ = ok i2 from b)
  cases same (show ok _ = ok i3 from c)
  obtain ⟨ys,gives,calls⟩ := ParLaws.gives_map_par (inst := rayon.iter.len.MaxLen.Insts.RayonIterParallelIterator
    (rayon.vec.IntoIter.Insts.RayonIterIndexedParallelIterator _)) (xs := gs.val) (ParLaws.gives_vec par gs)
    ⟨Rewriter.rewrite_groups.closure.Insts.CoreOpsFunctionFnPairShared7ParRangeUsizeVecResultOptionPairU32PairContentsU64Error⟩ r
    (fun _ v => ∀ one ∈ v.val, Rewrote r one) fun par g at_ => by
      obtain ⟨v,run⟩ := group_returns (r := r) (par := par) (inside g at_)
      exact ⟨v,run,group_makes _ run⟩
  obtain ⟨rows,ran,is⟩ := ParLaws.collect_ok gives (by rw [← calls.length_eq]; exact gs.property)
  refine step ⟨rows,ran⟩ fun rows' ran' => step ⟨_,rfl⟩ fun it turn => ?_
  cases same (ran.symm.trans ran')
  cases same turn
  have made : ∀ v ∈ rows.val, ∀ one ∈ v.val, Rewrote r one := by
    rw [is]
    intro v at_
    obtain ⟨n,lt,rfl⟩ := List.getElem_of_mem at_
    exact (List.forall₂_iff_get.mp calls).2 n (by rw [calls.length_eq]; exact lt) lt
  unfold Rewriter.rewrite_groups_loop0
  refine step (Yields.returns (P := fun _ => True) (Yields.loops (fun q => (∀ v ∈ q.1.val, ∀ one ∈ v.val, Rewrote r one) ∧ Collected r q.2)
    (fun q => q.1.val.length) ?_ _ ⟨made,had⟩)) fun p _ => by obtain ⟨_,_⟩ := p; exact value
  rintro ⟨it,o⟩ ⟨all,had⟩
  unfold Rewriter.rewrite_groups_loop0.body
  refine Yields.step next fun n went => ?_
  obtain ⟨x,it'⟩ := n
  obtain rfl | ⟨v,rfl,cut⟩ := vec_next went
  · exact Yields.value trivial
  dsimp only at all had cut ⊢
  refine Yields.step ⟨_,rfl⟩ fun it'' turn => ?_
  cases same turn
  refine Yields.next (inner _ _ (all v (by rw [cut]; simp)) had) fun p _ tells => ?_
  obtain ⟨o',x⟩ := p
  cases x with
  | none => exact Yields.value ⟨⟨fun x at_ => all x (by rw [cut]; simp [at_]),tells rfl⟩,by rw [cut]; simp⟩
  | some x => exact Yields.value trivial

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
  refine step (by through) fun gs made => step ⟨_,rfl⟩ fun b empty => either (fun _ => step (loop_ rfl) fun p _ => by obtain ⟨_,_⟩ := p; exact value) fun no => groups_returns had ?_
  have fresh (e : ok (alloc.vec.Vec.new (core.ops.range.Range Std.Usize)) = ok gs) : False := by
    cases same e
    exact no (by rw [← same empty]; simp)
  obtain ⟨_,made⟩ | ⟨_,made⟩ := tested made
  · peel made with n _n
    obtain ⟨_,made⟩ | ⟨_,made⟩ := tested made
    · obtain ⟨_,run,all⟩ := split_yields (l := r.inputs.headers)
      cases same (run.symm.trans made)
      exact all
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

#print axioms split_yields
#print axioms group_returns
#print axioms contents_returns

end bald_input_parse
