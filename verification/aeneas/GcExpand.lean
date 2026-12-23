import LiveMark
import LoopRounds

/-! What the GC drain does with one section: it asks for a mark of every section that the edges
of this one lead to, and hands on those that it was the first to mark. -/
open Aeneas Aeneas.Std Result bald_gc_closure bald_gc_state
open bald_input_types (InputSectionId)
open LiveMark (place Valid Views)
namespace GcExpand
set_option linter.unusedSimpArgs false

/-! ## The first mark of a section -/

/-- If the link records what marked a section first, the table has a word for this one. -/
def Tracks (live : Live) (s : InputSectionId) : Prop :=
  live.parents.val = [] ∨ (place live s < live.parents.val.length ∧ place live s < 2^31 - 2)

private theorem index_exact {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  obtain ⟨_,run,rfl⟩ := Straight.result (alloc.vec.Vec.index_usize_spec v i h)
  exact run

private theorem index_slice {T : Type} (v : Slice T) (i : Std.Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨_,run,rfl⟩ := Straight.result (Slice.index_usize_spec v i h)
  exact run

private theorem get_exact {T : Type} (v : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val]? := by simp [core.slice.Slice.get]

private theorem wide (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp

private theorem flat_exact (live : Live) (s : InputSectionId) (h : Valid live s) :
    ∃ (b n : Std.U32), alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) live.base (UScalar.cast .Usize s.file) = ok b ∧
      b + s.section = ok n ∧ Std.U32.wrapping_add b s.section = n ∧ n.val = place live s := by
  have at_file : s.file.val < live.base.val.length := by have := h.file; omega
  have own := h.own
  rw [getElem!_pos live.base.val (s.file.val + 1) h.file] at own
  have first := index_exact live.base (UScalar.cast .Usize s.file) (by rw [wide]; exact at_file)
  simp only [wide] at first
  unfold place at own ⊢
  rw [getElem!_pos live.base.val s.file.val at_file] at own ⊢
  obtain ⟨n,sum,wraps,is⟩ := Straight.plus32 (live.base.val[s.file.val]'at_file) s.section (by
    have := (live.base.val[s.file.val + 1]'h.file).hBounds; scalar_tac)
  exact ⟨_,n,first,sum,wraps,is⟩

private theorem parent_word (n : Std.U32) (h : n.val < 2^31 - 2) : ∃ w, bald_gc_edges.parent.ParentWord.section n = ok w := by
  have top : (1#u32 <<< 31#i32 : Result Std.U32) = ok 2147483648#u32 := by
    rw [Straight.shl _ _ (by decide)]; rfl
  have fits : bald_gc_edges.parent.ParentWord.fits n = ok true := by
    obtain ⟨z,run,wraps,is⟩ := Straight.minus32 2147483648#u32 2#u32 (by decide)
    have less : (decide (n < z)) = true := decide_eq_true (by have : z.val = 2147483646 := is; scalar_tac)
    simp only [bald_gc_edges.parent.ParentWord.fits,bald_gc_edges.parent.ParentWord.FILE,bald_gc_edges.parent.ParentWord.SECTION,
      top,run,wraps,less,lift,bind_ok]
  obtain ⟨z,run,wraps,_⟩ := Straight.plus32 2#u32 n (by scalar_tac)
  refine ⟨z,?_⟩
  simp [bald_gc_edges.parent.ParentWord.section,bald_gc_edges.parent.ParentWord.SECTION,fits,massert,run,wraps,lift]

/-- A call wins exactly if no call before it marked the section, also if it records who called. -/
theorem mark_from_wins (live : Live) (s source : InputSectionId) (h : Valid live s) (hs : Valid live source)
    (t : Tracks live s) (ts : Tracks live source) (seen now : Set Nat) (v : Views live seen now) (later : seen ⊆ now) :
    ∃ b, Live.mark_from live s source = ok b ∧ (b = true ↔ place live s ∉ now) := by
  obtain ⟨b,run,wins⟩ := LiveMark.mark_wins live s h seen now v later
  refine ⟨b,?_,wins⟩
  unfold Live.mark_from
  rw [run]
  cases b with
  | false => simp
  | true =>
    suffices noted : Live.note Live.mark_from.closure.Insts.CoreOpsFunctionFnOnceTupleParentWord live s (live,source) = ok () by
      simp only [bind_ok,ite_true,noted]
    unfold Live.note
    rcases t with none | ⟨inside,_⟩
    · have empty : alloc.vec.Vec.is_empty live.parents = ok true := by simp [alloc.vec.Vec.is_empty,none]
      simp [empty]
    · have some_ : live.parents.val ≠ [] := fun e => by simp [e] at inside
      have empty : alloc.vec.Vec.is_empty live.parents = ok false := by simp [alloc.vec.Vec.is_empty,some_]
      obtain ⟨fits,_⟩ := (ts.resolve_left some_).symm
      obtain ⟨b1,n1,first1,sum1,wraps1,is1⟩ := flat_exact live s h
      obtain ⟨b2,n2,first2,sum2,wraps2,is2⟩ := flat_exact live source hs
      have small : n1.val < live.parents.val.length := by rw [is1]; exact inside
      have store := index_exact live.parents (UScalar.cast .Usize n1) (by rw [wide]; exact small)
      obtain ⟨w,word⟩ := parent_word n2 (by rw [is2]; exact fits)
      have parent : Live.mark_from.closure.Insts.CoreOpsFunctionFnOnceTupleParentWord.call_once (live,source) () = ok w := by
        unfold Live.mark_from.closure.Insts.CoreOpsFunctionFnOnceTupleParentWord.call_once
        simp only [bald_input_types.InputSectionId.impl.file,bald_input_types.InputSectionId.impl.section,
          bald_input_types.FileId.index,bald_input_types.SectionId.get,bind_ok,lift]
        refine (Straight.pass first2 _).trans ?_
        simp only [bind_ok,sum2,wraps2,word]
      simp only [empty,bind_ok,Bool.false_eq_true,ite_false,bald_input_types.InputSectionId.impl.file,
        bald_input_types.InputSectionId.impl.section,bald_input_types.FileId.index,bald_input_types.SectionId.get,first1,sum1,
        wraps1,lift,store,Live.mark_from.closure.Insts.CoreOpsFunctionFnOnceTupleParentWord,parent,
        bald_gc_edges.parent.ParentWord.raw,core.sync.atomic.AtomicU32Align4U32.store]

/-! ## Where the edges lead -/

/-- A target word holds a section plus one, and zero stands for a name without a section. -/
def sectionOf (w : GcTarget) : Option InputSectionId :=
  let w : Std.U64 := w
  if w.val = 0 then none else some ⟨⟨BitVec.ofNat 32 ((w.val - 1) / 2^32)⟩,⟨BitVec.ofNat 32 (w.val - 1)⟩⟩

theorem section_exact (w : GcTarget) : GcTarget.section w = ok (sectionOf w) := by
  change Std.U64 at w
  unfold GcTarget.section sectionOf
  have spec := U64.checked_sub_bv_spec w 1#u64
  have one : (1#u64).val = 1 := rfl
  cases found : U64.checked_sub w 1#u64 with
  | none =>
    rw [found] at spec
    have zero : w.val = 0 := by simp only [one] at spec; omega
    simp [lift,found,zero,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some x =>
    rw [found] at spec
    obtain ⟨low,is,_⟩ := spec
    rw [one] at is low
    have some_ : w.val ≠ 0 := by omega
    have shifted := Straight.shr x 32#i32 (by decide)
    have size := x.hBounds
    have high : (⟨x.bv >>> 32⟩ : Std.U64).val = x.val / 2^32 := by
      change (x.bv >>> 32).toNat = _
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
    have cut (y : Std.U64) : UScalar.cast .U32 y = (⟨BitVec.ofNat 32 y.val⟩ : Std.U32) := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq]
      rfl
    have run : (x >>> 32#i32 : Result Std.U64) = ok ⟨x.bv >>> 32⟩ := shifted
    have wraps : Std.U64.wrapping_shr x (IScalar.hcast .U32 32#i32) = ⟨x.bv >>> 32⟩ := Straight.shrU64 x 32#i32 (by decide)
    simp only [lift,found,bind_ok,core.option.Try.branch,run,wraps,cut,high,is,some_,ite_false,
      bald_input_types.InputSectionId.from_u32,bald_input_types.FileId.from_u32,bald_input_types.SectionId.from_u32,
      bald_input_types.InputSectionId.new]

/-- The word for a section leads back to it. The largest pair of numbers has none. -/
theorem resolved_section (s : InputSectionId) (h : s.file.val < 2^32 - 1) :
    ∃ w, GcTarget.resolved s = ok w ∧ sectionOf w = some s := by
  obtain ⟨f,i⟩ := s
  change Std.U32 at f i
  dsimp only at h
  have up : (UScalar.cast .U64 f <<< 32#i32 : Result Std.U64) = ok ⟨(UScalar.cast .U64 f).bv <<< 32⟩ := Straight.shl _ _ (by decide)
  have up_wraps : Std.U64.wrapping_shl (UScalar.cast .U64 f) (IScalar.hcast .U32 32#i32) = ⟨(UScalar.cast .U64 f).bv <<< 32⟩ :=
    Straight.shlU64 _ _ (by decide)
  have fb : f.bv.toNat < 2^32 - 1 := h
  have ib := i.bv.isLt
  change i.bv.toNat < 2^32 at ib
  have packed : ((⟨(UScalar.cast .U64 f).bv <<< 32⟩ : Std.U64) ||| UScalar.cast .U64 i).val = f.val * 2^32 + i.val := by
    change ((f.bv.setWidth 64) <<< 32 ||| i.bv.setWidth 64).toNat = f.bv.toNat * 2^32 + i.bv.toNat
    rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : f.bv.toNat < 2^64),Nat.mod_eq_of_lt (by omega : i.bv.toNat < 2^64),
      Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),Nat.mul_comm,Nat.two_pow_add_eq_or_of_lt ib]
  obtain ⟨w,sum,wraps,is⟩ := Straight.plus64 ((⟨(UScalar.cast .U64 f).bv <<< 32⟩ : Std.U64) ||| UScalar.cast .U64 i) 1#u64 (by
    rw [packed]; change f.bv.toNat * 2^32 + i.bv.toNat + 1 ≤ _; scalar_tac)
  rw [packed] at is
  refine ⟨w,?_,?_⟩
  · simp only [GcTarget.resolved,bald_input_types.InputSectionId.impl.file,bald_input_types.InputSectionId.impl.section,
      bald_input_types.FileId.get,bald_input_types.SectionId.get,bind_ok,lift,core.convert.num.FromU64U32.from]
    have cast (x : Std.U32) : (⟨BitVec.setWidth UScalarTy.U64.numBits x.bv⟩ : Std.U64) = UScalar.cast .U64 x := rfl
    simp only [cast,up,up_wraps,bind_ok,sum,wraps]
  · have is : w.val = f.bv.toNat * 2^32 + i.bv.toNat + 1 := is
    have back (x : Std.U32) (n : Nat) (e : n % 2^32 = x.bv.toNat) : (⟨BitVec.ofNat 32 n⟩ : Std.U32) = x :=
      UScalar.eq_of_val_eq e
    unfold sectionOf
    rw [ite_eq_right (by rw [is]; omega : ¬ w.val = 0)]
    rw [back f _ (by rw [is]; omega),back i _ (by rw [is]; omega)]

/-- An edge word names a symbol of the file's own table, or a section of the file. -/
def Edge.global (e : bald_gc_edges.GcEdge) : Option Nat :=
  let e : Std.U32 := e
  if 2^31 ≤ e.val then some (e.val - 2^31) else none

/-- The section that an edge leads to. A symbol without a section leads nowhere. -/
def goal (file : bald_input_types.FileId) (targets : Slice GcTarget) (e : bald_gc_edges.GcEdge) : Option InputSectionId :=
  match Edge.global e with
  | some i => targets.val[i]?.bind sectionOf
  | none => some ⟨file,e⟩

theorem target_exact (e : bald_gc_edges.GcEdge) : ∃ t, bald_gc_edges.GcEdge.target e = ok t ∧
    match Edge.global e with
    | some i => ∃ n : Std.Usize, n.val = i ∧ t = .Global n
    | none => t = .Local e := by
  change Std.U32 at e
  have top : (1#u32 <<< 31#i32 : Result Std.U32) = ok 2147483648#u32 := by
    rw [Straight.shl _ _ (by decide)]; rfl
  have bound := e.bv.isLt
  change e.bv.toNat < 2^32 at bound
  have bit : e.bv.getLsbD 31 = decide (2^31 ≤ e.val) := by
    change e.bv.toNat.testBit 31 = decide (2^31 ≤ e.bv.toNat)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    congr 1
    apply propext
    omega
  have tagged : (e &&& 2147483648#u32 != 0#u32) = decide (2^31 ≤ e.val) := by
    have clear : e &&& 2147483648#u32 = 0#u32 ↔ e.bv.getLsbD 31 = false := by
      refine (UScalar.eq_equiv_bv_eq _ _).trans ?_
      change e.bv &&& BitVec.twoPow 32 31 = 0#32 ↔ _
      rw [BitVec.and_twoPow]
      cases e.bv.getLsbD 31 <;> decide
    rw [← bit]
    cases h : e.bv.getLsbD 31 with
    | false => simpa using clear.mpr h
    | true =>
      have : e &&& 2147483648#u32 ≠ 0#u32 := fun z => by rw [h] at clear; cases clear.mp z
      simpa using this
  have rest : (e &&& ~~~2147483648#u32).val = e.val % 2^31 := by
    change (e.bv &&& ~~~(2147483648#32)).toNat = _
    rw [show ~~~(2147483648#32) = 2147483647#32 by decide,BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 31
  unfold bald_gc_edges.GcEdge.target bald_gc_edges.GcEdge.global_index Edge.global
  simp only [bald_gc_edges.GcEdge.GLOBAL_BIT,top,bind_ok,lift,tagged]
  by_cases high : 2^31 ≤ e.val
  · refine ⟨.Global (UScalar.cast .Usize (e &&& ~~~2147483648#u32)),?_,?_⟩
    · simp only [high,decide_true,core.bool.Bool.then_some,ite_true,bind_ok]
    · simp only [high,ite_true]
      refine ⟨_,?_,rfl⟩
      rw [wide,rest]
      change e.bv.toNat % 2^31 = e.bv.toNat - 2^31
      change 2^31 ≤ e.bv.toNat at high
      omega
  · refine ⟨.Local e,?_,?_⟩
    · simp only [high,decide_false,core.bool.Bool.then_some,Bool.false_eq_true,ite_false,bind_ok,bald_input_types.SectionId.from_u32]
    · simp only [high,ite_false]

/-! ## One section -/

/-- The edges of a section, as the offsets of its file cut them out. -/
def edgesOf (graph : GcGraphView) (s : InputSectionId) : List bald_gc_edges.GcEdge :=
  match graph.files.val[s.file.val]? with
  | none => []
  | some g => g.edges.val.slice (g.offsets.val[s.section.val]!).val (g.offsets.val[s.section.val + 1]!).val

def targetsOf (graph : GcGraphView) (s : InputSectionId) : Slice GcTarget :=
  (graph.targets.val[s.file.val]?).getD (Slice.new _)

/-- The next member of the section's COMDAT group. -/
def sibling (graph : GcGraphView) (s : InputSectionId) : Option InputSectionId :=
  ((graph.rings.val[s.file.val]?).bind fun r => (show alloc.vec.Vec Std.U32 from r).val[s.section.val]?).bind
    fun n => if n = core.num.U32.MAX then none else some ⟨s.file,n⟩

/-- Every section that a live section keeps through its ordinary edges, in the order of the marks. -/
def leads (graph : GcGraphView) (s : InputSectionId) : List InputSectionId :=
  (edgesOf graph s).filterMap (goal s.file (targetsOf graph s)) ++ (sibling graph s).toList

/-- The tables have a row for the section, and its edges lie in the table of its file. -/
structure Listed (graph : GcGraphView) (s : InputSectionId) : Prop where
  file : s.file.val < graph.files.val.length
  targets : s.file.val < graph.targets.val.length
  row : s.section.val + 1 < (graph.files.val[s.file.val]).offsets.val.length
  order : ((graph.files.val[s.file.val]).offsets.val[s.section.val]!).val ≤
    ((graph.files.val[s.file.val]).offsets.val[s.section.val + 1]!).val
  edges : ((graph.files.val[s.file.val]).offsets.val[s.section.val + 1]!).val ≤ (graph.files.val[s.file.val]).edges.val.length

/-- The bit set knows the section. -/
structure Known (live : Live) (s : InputSectionId) : Prop where
  valid : Valid live s
  tracks : Tracks live s

open Classical in
/-- The sections among these that a call newly marks if `now` holds the marks before it. -/
noncomputable def fresh (live : Live) (now : Set Nat) (ts : List InputSectionId) : List InputSectionId :=
  ts.filter fun t => decide (place live t ∉ now)

private theorem claim (live : Live) (source t : InputSectionId) (k : Known live t) (ks : Known live source)
    {seen now : Set Nat} (v : Views live seen now) (later : seen ⊆ now) (out : alloc.vec.Vec InputSectionId)
    (cap : out.val.length < Std.Usize.max) :
    ∃ b out', Live.mark_from live t source = ok b ∧ out'.val = out.val ++ fresh live now [t] ∧
      (if b then alloc.vec.Vec.push out t else ok out) = ok out' := by
  obtain ⟨b,run,wins⟩ := mark_from_wins live t source k.valid ks.valid k.tracks ks.tracks seen now v later
  cases b with
  | true =>
    obtain ⟨out',push,is⟩ := Straight.result (alloc.vec.Vec.push_spec out t (by scalar_tac))
    exact ⟨true,out',run,by simp [is,fresh,wins.mp rfl],push⟩
  | false =>
    have old : place live t ∈ now := by by_contra h; simpa using wins.mpr h
    exact ⟨false,out,run,by simp [fresh,old],rfl⟩

/-- One edge, whatever other threads have marked by then. The worker keeps the target
exactly if no thread marked it before. -/
theorem turn (live : Live) (source : InputSectionId) (targets : Slice GcTarget) (edges : Slice bald_gc_edges.GcEdge)
    (i : Nat) (e : bald_gc_edges.GcEdge) (rest : List bald_gc_edges.GcEdge) (at_ : edges.val.drop i = e :: rest)
    (known : ∀ t ∈ goal source.file targets e, Known live t) (ks : Known live source) (seen now : Set Nat)
    (v : Views live seen now) (later : seen ⊆ now) (out : alloc.vec.Vec InputSectionId)
    (cap : out.val.length + (goal source.file targets e).toList.length ≤ Std.Usize.max) :
    ∃ out', expand_pre_loop.body live source source.file targets ⟨edges,i⟩ out = ok (.cont (⟨edges,i+1⟩,out')) ∧
      out'.val = out.val ++ fresh live now (goal source.file targets e).toList := by
  obtain ⟨next,-,-⟩ := LoopRounds.item edges i e rest at_
  obtain ⟨t,decoded,is⟩ := target_exact e
  unfold goal at *
  cases tag : Edge.global e with
  | none =>
    simp only [tag] at is known
    subst is
    obtain ⟨b,out',run,val,push⟩ := claim live source ⟨source.file,e⟩ (known _ rfl) ks v later out (by simp [tag] at cap; omega)
    refine ⟨out',?_,by simpa using val⟩
    unfold expand_pre_loop.body
    simp only [next,decoded,bind_ok,bald_input_types.InputSectionId.new]
    cases b <;> simp_all
  | some j =>
    simp only [tag] at is known
    obtain ⟨n,rfl,rfl⟩ := is
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice GcTarget) targets n = ok targets.val[n.val]? := by
      simp [core.slice.Slice.get]
    have step (r : Option InputSectionId) (led : targets.val[n.val]?.bind sectionOf = r) (out') :
        (match r with
          | none => ok (.cont (⟨edges,i+1⟩,out))
          | some t => do
            let b ← Live.mark_from live t source
            if b then do
              let out1 ← alloc.vec.Vec.push out t
              ok (.cont (⟨edges,i+1⟩,out1))
            else ok (.cont (⟨edges,i+1⟩,out))) = out' → expand_pre_loop.body live source source.file targets ⟨edges,i⟩ out = out' := by
      intro run
      rw [← run]
      unfold expand_pre_loop.body
      simp only [next,bind_ok]
      refine (Straight.pass decoded _).trans ?_
      have both : core.option.Option.and_then expand_pre.closure.Insts.CoreOpsFunctionFnOnceTupleShared4GcTargetOptionInputSectionId
          targets.val[n.val]? () = ok r := by
        rw [← led]
        cases targets.val[n.val]? with
        | none => rfl
        | some w => exact section_exact w
      simp only [get,bind_ok,both]
      cases r <;> rfl
    cases led : targets.val[n.val]?.bind sectionOf with
    | none => exact ⟨out,step _ led _ rfl,by simp [fresh,led]⟩
    | some t =>
      obtain ⟨b,out',run,val,push⟩ := claim live source t (known t (by simp [led])) ks v later out (by simp [tag,led] at cap; omega)
      refine ⟨out',step _ led _ ?_,by simpa [led] using val⟩
      simp only [run,bind_ok]
      cases b <;> simp_all

private theorem edges_exact (live : Live) (source : InputSectionId) (targets : Slice GcTarget) (edges : Slice bald_gc_edges.GcEdge)
    (ks : Known live source) (seen now : Set Nat) (v : Views live seen now) (later : seen ⊆ now) :
    ∀ (rest : List bald_gc_edges.GcEdge) (i : Nat) (out : alloc.vec.Vec InputSectionId), edges.val.drop i = rest →
      (∀ t ∈ rest.filterMap (goal source.file targets), Known live t) →
      out.val.length + (rest.filterMap (goal source.file targets)).length ≤ Std.Usize.max →
      ∃ out', expand_pre_loop ⟨edges,i⟩ live source out source.file targets = ok out' ∧
        out'.val = out.val ++ fresh live now (rest.filterMap (goal source.file targets)) := by
  intro rest
  induction rest with
  | nil =>
    intro i out at_ _ _
    refine ⟨out,LoopRounds.last ?_,by simp [fresh]⟩
    simp [expand_pre_loop.body,LoopRounds.noItem edges i at_]
  | cons e rest ih =>
    intro i out at_ known cap
    have next := (LoopRounds.item edges i e rest at_).2.1
    cases led : goal source.file targets e with
    | none =>
      have skip : (e :: rest).filterMap (goal source.file targets) = rest.filterMap (goal source.file targets) := by simp [led]
      rw [skip] at known cap ⊢
      obtain ⟨out1,one,is⟩ := turn live source targets edges i e rest at_ (by simp [led]) ks seen now v later out (by simp only [led,Option.toList_none,List.length_nil]; omega)
      have same : out1.val = out.val := by simpa [led,fresh] using is
      obtain ⟨out',run,all⟩ := ih (i+1) out1 next known (by rw [same]; exact cap)
      exact ⟨out',(LoopRounds.more one).trans run,by rw [all,same]⟩
    | some t =>
      have keep : (e :: rest).filterMap (goal source.file targets) = t :: rest.filterMap (goal source.file targets) := by simp [led]
      rw [keep] at known cap ⊢
      simp only [List.length_cons] at cap
      obtain ⟨out1,one,is⟩ := turn live source targets edges i e rest at_ (by simp [led]; exact known t (by simp)) ks seen now v later out (by simp [led]; omega)
      rw [led,Option.toList_some] at is
      have few : (fresh live now [t]).length ≤ 1 := List.length_filter_le ..
      obtain ⟨out',run,all⟩ := ih (i+1) out1 next (fun u hu => known u (by simp [hu]))
        (by rw [is,List.length_append]; omega)
      refine ⟨out',(LoopRounds.more one).trans run,?_⟩
      rw [all,is,List.append_assoc]
      exact congrArg (out.val ++ ·) (List.filter_append (l₁ := [t]) ..).symm

/-- What the drain asks for a section. The worker takes the marks to be one memory here,
while `turn` allows them to change between any two edges. -/
theorem expand_exact (graph : GcGraphView) (live : Live) (s : InputSectionId) (l : Listed graph s) (ks : Known live s)
    (known : ∀ t ∈ leads graph s, Known live t) (seen now : Set Nat) (v : Views live seen now) (later : seen ⊆ now)
    (out : alloc.vec.Vec InputSectionId) (cap : out.val.length + (leads graph s).length ≤ Std.Usize.max) :
    ∃ out', expand_pre graph live s out = ok out' ∧ out'.val = out.val ++ fresh live now (leads graph s) := by
  obtain ⟨file,targets,row,order,inside⟩ := l
  have files : graph.files.val[s.file.val]? = some graph.files.val[s.file.val] := List.getElem?_eq_getElem file
  have tables : graph.targets.val[s.file.val]? = some graph.targets.val[s.file.val] := List.getElem?_eq_getElem targets
  have at_file := index_slice graph.files (UScalar.cast .Usize s.file) (by rw [wide]; exact file)
  have at_targets := index_slice graph.targets (UScalar.cast .Usize s.file) (by rw [wide]; exact targets)
  simp only [wide] at at_file at_targets
  generalize graph.files.val[s.file.val] = g at *
  have first := index_slice g.offsets (UScalar.cast .Usize s.section) (by rw [wide]; omega)
  obtain ⟨next,next_ok,next_wraps,next_is⟩ := Straight.plusSize (UScalar.cast .Usize s.section) 1#usize
    (by have := g.offsets.property; rw [wide]; simp; omega)
  have next_is : next.val = s.section.val + 1 := by rw [next_is,wide]; rfl
  have second := index_slice g.offsets next (by rw [next_is]; exact row)
  simp only [wide,next_is] at first second
  rw [getElem!_pos g.offsets.val s.section.val (by omega)] at order
  rw [getElem!_pos g.offsets.val (s.section.val + 1) row] at order inside
  have sized : (g.edges.val.slice (g.offsets.val[s.section.val]).val (g.offsets.val[s.section.val + 1]).val).length ≤ Std.Usize.max := by
    have := g.edges.property
    simp only [List.slice,List.length_take,List.length_drop]
    omega
  have edges : edgesOf graph s = g.edges.val.slice (g.offsets.val[s.section.val]).val (g.offsets.val[s.section.val + 1]).val := by
    simp only [edgesOf,files]
    rw [getElem!_pos g.offsets.val s.section.val (by omega),getElem!_pos g.offsets.val (s.section.val + 1) row]
  have rowed : targetsOf graph s = graph.targets.val[s.file.val] := by simp only [targetsOf,tables,Option.getD_some]
  have cut : GcGraphView.section graph s = ok (.from (edgesOf graph s) (by rw [edges]; exact sized),targetsOf graph s) := by
    have ordered : (UScalar.cast .Usize g.offsets.val[s.section.val] : Std.Usize) ≤ UScalar.cast .Usize g.offsets.val[s.section.val + 1] ∧
        (UScalar.cast .Usize g.offsets.val[s.section.val + 1] : Std.Usize).val ≤ g.edges.length := by
      constructor
      · change (UScalar.cast .Usize g.offsets.val[s.section.val] : Std.Usize).val ≤ (UScalar.cast .Usize g.offsets.val[s.section.val + 1] : Std.Usize).val
        rw [wide,wide]; exact order
      · rw [wide]; exact inside
    unfold GcGraphView.section
    simp only [bald_input_types.InputSectionId.impl.file,bald_input_types.InputSectionId.impl.section,
      bald_input_types.FileId.index,bald_input_types.SectionId.index,bind_ok,at_file,at_targets,
      bald_gc_edges.GcFileEdges.impl.offsets,bald_gc_edges.GcFileEdges.impl.edges,first,second,next_ok,next_wraps,lift,
      Slice.index_SliceIndexRangeUsizeSliceInst,core.slice.index.SliceIndexRangeUsizeSlice.index,ordered,and_self,ite_true]
    simp only [edges,rowed,wide]
  unfold leads at known cap ⊢
  obtain ⟨out1,walked,one⟩ := edges_exact live s (targetsOf graph s) (.from (edgesOf graph s) (by rw [edges]; exact sized)) ks
    seen now v later (edgesOf graph s) 0 out (by simp) (fun t ht => known t (List.mem_append_left _ ht))
    (by rw [List.length_append] at cap; omega)
  have ring : core.option.Option.and_then expand_pre.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4GroupRingOptionSectionId
      graph.rings.val[s.file.val]? s = ok ((sibling graph s).map (·.section)) := by
    unfold sibling
    cases graph.rings.val[s.file.val]? with
    | none => rfl
    | some r =>
      change alloc.vec.Vec Std.U32 at r
      simp only [core.option.Option.and_then,expand_pre.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4GroupRingOptionSectionId,
        expand_pre.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4GroupRingOptionSectionId.call_once,
        bald_input_types.InputSectionId.impl.section,bind_ok]
      have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) (alloc.vec.Vec.deref r) (UScalar.cast .Usize s.section) =
          ok r.val[s.section.val]? := by
        simp [core.slice.Slice.get,alloc.vec.Vec.deref]
      unfold GroupRing.next
      simp only [bald_input_types.SectionId.index,bind_ok,get,Option.bind_some]
      cases r.val[s.section.val]? with
      | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual]
      | some n =>
        by_cases last : n = core.num.U32.MAX
        · have no : (n != core.num.U32.MAX) = false := by simp [last]
          simp only [core.option.Try.branch,bind_ok,no,core.bool.Bool.then,Bool.false_eq_true,ite_false,Option.bind_some,last,ite_true,
            Option.map_none,bne_self_eq_false]
        · have yes : (n != core.num.U32.MAX) = true := by simpa using last
          simp only [core.option.Try.branch,bind_ok,yes,core.bool.Bool.then,ite_true,Option.bind_some,last,ite_false,Option.map_some,
            GroupRing.next.closure.Insts.CoreOpsFunctionFnOnceTupleSectionId,
            GroupRing.next.closure.Insts.CoreOpsFunctionFnOnceTupleSectionId.call_once,bald_input_types.SectionId.from_u32]
          simp
  have rings : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice GroupRing) graph.rings (UScalar.cast .Usize s.file) =
      ok graph.rings.val[s.file.val]? := by simp [core.slice.Slice.get]
  have whole : expand_pre graph live s out = (match (sibling graph s).map (·.section) with
      | none => ok out1
      | some n => do
        let b ← Live.mark_from live ⟨s.file,n⟩ s
        if b then alloc.vec.Vec.push out1 ⟨s.file,n⟩ else ok out1) := by
    unfold expand_pre
    simp only [bald_input_types.InputSectionId.impl.file,bind_ok]
    refine (Straight.pass cut _).trans ?_
    refine (Straight.pass (r := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter _) rfl _).trans ?_
    refine (Straight.pass walked _).trans ?_
    simp only [bald_input_types.FileId.index,bind_ok,rings,ring]
    cases (sibling graph s).map (·.section) <;> simp [bald_input_types.InputSectionId.new]
  rw [whole]
  have same : ∀ t, sibling graph s = some t → t.file = s.file := by
    intro t h
    unfold sibling at h
    obtain ⟨n,-,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> cases h
    rfl
  cases next_ : sibling graph s with
  | none =>
    simp only [Option.map_none]
    exact ⟨out1,rfl,by simpa using one⟩
  | some t =>
    rw [next_] at known cap
    obtain ⟨file_,sec⟩ := t
    cases same _ next_
    have len : (fresh live now ((edgesOf graph s).filterMap (goal s.file (targetsOf graph s)))).length ≤ _ := List.length_filter_le ..
    obtain ⟨b,out',run,val,push⟩ := claim live s ⟨s.file,sec⟩ (known _ (by simp)) ks v later out1 (by
      rw [one,List.length_append]
      simp only [List.length_append,Option.toList_some,List.length_cons,List.length_nil] at cap
      omega)
    refine ⟨out',?_,?_⟩
    · simp only [Option.map_some,bind_ok,run]
      exact push
    · rw [val,one,List.append_assoc]
      exact congrArg (out.val ++ ·) (List.filter_append ..).symm

/-! ## A batch -/

/-- A hint for the processor changes nothing, and never fails. -/
private theorem hint_offsets (graph : GcGraphView) (s : InputSectionId) (small : s.section.val < Std.Usize.max) :
    GcGraphView.prefetch_offsets graph s = ok () := by
  obtain ⟨n,sum,wraps,-⟩ := Straight.plusSize (UScalar.cast .Usize s.section) 1#usize (by rw [wide]; simp; omega)
  unfold GcGraphView.prefetch_offsets
  simp only [bald_input_types.InputSectionId.impl.file,bald_input_types.InputSectionId.impl.section,
    bald_input_types.FileId.index,bald_input_types.SectionId.index,bald_gc_edges.GcFileEdges.impl.offsets,bind_ok,sum,wraps,lift,
    get_exact,bald_parallel_write.prefetch_read]
  repeat' split
  all_goals rfl

private theorem hint_edges (graph : GcGraphView) (s : InputSectionId) (small : s.section.val < Std.Usize.max) :
    GcGraphView.prefetch_edges graph s = ok () := by
  obtain ⟨n,sum,wraps,-⟩ := Straight.plusSize (UScalar.cast .Usize s.section) 1#usize (by rw [wide]; simp; omega)
  have range (es : Slice bald_gc_edges.GcEdge) (r : core.ops.range.Range Std.Usize) :
      ∃ x, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice bald_gc_edges.GcEdge) es r = ok x := by
    change ∃ x, core.slice.index.SliceIndexRangeUsizeSlice.get r es = ok x
    unfold core.slice.index.SliceIndexRangeUsizeSlice.get
    split <;> exact ⟨_,rfl⟩
  unfold GcGraphView.prefetch_edges
  simp only [bald_input_types.InputSectionId.impl.file,bald_input_types.InputSectionId.impl.section,
    bald_input_types.FileId.index,bald_input_types.SectionId.index,bald_gc_edges.GcFileEdges.impl.offsets,
    bald_gc_edges.GcFileEdges.impl.edges,bind_ok,sum,wraps,lift,get_exact,bald_parallel_write.prefetch_read]
  cases graph.files.val[(UScalar.cast .Usize s.file : Std.Usize).val]? with
  | none => rfl
  | some g =>
    dsimp only
    cases g.offsets.val[(UScalar.cast .Usize s.section : Std.Usize).val]? with
    | none => rfl
    | some lo =>
      cases g.offsets.val[n.val]? with
      | none => rfl
      | some hi =>
        obtain ⟨x,run⟩ := range g.edges ⟨UScalar.cast .Usize lo,UScalar.cast .Usize hi⟩
        simp only [run,bind_ok,core.slice.Slice.first]
        repeat' split
        all_goals rfl

/-- What a batch needs from the tables and the bit set. -/
structure Ready (graph : GcGraphView) (live : Live) (s : InputSectionId) : Prop where
  listed : Listed graph s
  known : Known live s
  leads : ∀ t ∈ leads graph s, Known live t

private theorem small (graph : GcGraphView) (live : Live) (s : InputSectionId) (r : Ready graph live s) : s.section.val < Std.Usize.max := by
  have := r.listed.row
  have := (graph.files.val[s.file.val]'r.listed.file).offsets.property
  omega

/-- A batch asks for the marks of its sections, one section after another. -/
theorem batch_exact (graph : GcGraphView) (live : Live) (batch : Slice InputSectionId) (each : ∀ s ∈ batch.val, Ready graph live s)
    (seen now : Set Nat) (v : Views live seen now) (later : seen ⊆ now) (found : alloc.vec.Vec InputSectionId)
    (room : batch.val.length + 8 ≤ Std.Usize.max) (cap : found.val.length + (batch.val.flatMap (leads graph)).length ≤ Std.Usize.max) :
    ∃ found', expand_batch graph live batch found = ok found' ∧
      found'.val = found.val ++ fresh live now (batch.val.flatMap (leads graph)) := by
  suffices goal : ∀ (rest : List InputSectionId) (i : Std.Usize) (found : alloc.vec.Vec InputSectionId), batch.val.drop i.val = rest →
      i.val ≤ batch.val.length → found.val.length + (rest.flatMap (leads graph)).length ≤ Std.Usize.max →
      ∃ found', expand_batch_loop ⟨⟨batch,i.val⟩,i⟩ graph.files graph.targets graph.rings live batch found = ok found' ∧
        found'.val = found.val ++ fresh live now (rest.flatMap (leads graph)) by
    obtain ⟨found',run,is⟩ := goal batch.val 0#usize found (by simp) (by simp) cap
    refine ⟨found',?_,is⟩
    rw [← run]
    simp [expand_batch,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
  intro rest
  induction rest with
  | nil =>
    intro i found at_ _ _
    refine ⟨found,LoopRounds.last ?_,by simp [fresh]⟩
    have none_ : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter InputSectionId)
        ⟨⟨batch,i.val⟩,i⟩ = ok (none,⟨⟨batch,i.val⟩,i⟩) := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      exact (Straight.pass (LoopRounds.noItem batch i.val at_) _).trans rfl
    simp [expand_batch_loop.body,none_]
  | cons s rest ih =>
    intro i found start _ cap
    obtain ⟨item,at_,mem⟩ := LoopRounds.item batch i.val s rest start
    have inside : i.val < batch.val.length := by
      by_contra out
      rw [List.drop_eq_nil_of_le (by omega)] at start
      cases start
    have r := each s mem
    obtain ⟨n,sum,-,is⟩ := Straight.plusSize i 1#usize (by simp; omega)
    have is : n.val = i.val + 1 := by rw [is]; rfl
    obtain ⟨p,sum8,wraps8,-⟩ := Straight.plusSize i 8#usize (by simp; omega)
    obtain ⟨q,sum4,wraps4,-⟩ := Straight.plusSize i 4#usize (by simp; omega)
    simp only [List.flatMap_cons,List.length_append] at cap
    obtain ⟨found1,one,val⟩ := expand_exact graph live s r.listed r.known r.leads seen now v later found (by omega)
    have len : (fresh live now (leads graph s)).length ≤ _ := List.length_filter_le ..
    have next_ : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter InputSectionId)
        ⟨⟨batch,i.val⟩,i⟩ = ok (some (i,s),⟨⟨batch,n.val⟩,n⟩) := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      refine (Straight.pass item _).trans ?_
      simp only [sum,bind_ok,is]
      rfl
    obtain ⟨found',run,all⟩ := ih n found1 (by rw [is]; exact at_) (by omega) (by rw [val,List.length_append]; omega)
    have ahead (a : InputSectionId) (j : Nat) (h : batch.val[j]? = some a) :
        GcGraphView.prefetch_offsets graph a = ok () ∧ GcGraphView.prefetch_edges graph a = ok () :=
      have low := small graph live a (each a (List.mem_of_getElem? h))
      ⟨hint_offsets graph a low,hint_edges graph a low⟩
    refine ⟨found',?_,?_⟩
    · unfold expand_batch_loop at run ⊢
      refine (LoopRounds.more ?_).trans run
      unfold expand_batch_loop.body
      refine (Straight.pass next_ _).trans ?_
      simp only [uncurry,sum8,wraps8,sum4,wraps4,lift,bind_ok,get_exact]
      cases far : batch.val[p.val]? with
      | none =>
        cases near : batch.val[q.val]? with
        | none => simp only [bind_ok,one]
        | some b => simp only [bind_ok,(ahead b _ near).2,one]
      | some a =>
        cases near : batch.val[q.val]? with
        | none => simp only [bind_ok,(ahead a _ far).1,one]
        | some b => simp only [bind_ok,(ahead a _ far).1,(ahead b _ near).2,one]
    · rw [all,val,List.append_assoc,List.flatMap_cons]
      exact congrArg (found.val ++ ·) (List.filter_append ..).symm

#print axioms mark_from_wins
#print axioms resolved_section
#print axioms turn
#print axioms expand_exact
#print axioms batch_exact
end GcExpand
