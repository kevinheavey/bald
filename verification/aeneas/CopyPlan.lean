import ElfReplaceElf
import Straight

/-! Copies that an incremental link makes within one file. Each copy takes its bytes from the old image, even if an
earlier copy has already written there or the file has become shorter. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_elf_replace_elf.copies
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- `bytes` over the image from `at_` on. -/
def blit {α} (image : List α) (at_ : Nat) (bytes : List α) : List α :=
  image.take at_ ++ bytes ++ image.drop (at_ + bytes.length)

/-- The bytes from `a` up to `b`. -/
def span {α} (image : List α) (a b : Nat) : List α := (image.drop a).take (b - a)

theorem blit_length {α} {image : List α} {k : Nat} {bytes : List α} (fit : k + bytes.length ≤ image.length) :
    (blit image k bytes).length = image.length := by simp [blit]; omega

theorem blit_get {α} {image : List α} {k : Nat} {bytes : List α} (fit : k + bytes.length ≤ image.length) (i : Nat) :
    (blit image k bytes)[i]? = if k ≤ i ∧ i < k + bytes.length then bytes[i - k]? else image[i]? := by
  have t : (image.take k).length = k := by simp; omega
  unfold blit
  by_cases a : i < k
  · rw [List.append_assoc,List.getElem?_append_left (by omega),List.getElem?_take_of_lt a,ite_eq_right (by omega)]
  · by_cases b : i < k + bytes.length
    · rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by omega),t,ite_eq_left (by omega)]
    · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop,ite_eq_right (by omega)]
      congr 1; simp; omega

theorem span_get {α} (image : List α) (a b i : Nat) : (span image a b)[i]? = if i < b - a then image[a + i]? else none := by
  simp [span,List.getElem?_take]

theorem span_length {α} {image : List α} {a b : Nat} (h : b ≤ image.length) : (span image a b).length = b - a := by
  simp [span]; omega

/-- Equal bytes under a range give equal spans. -/
theorem span_eq {α} {x y : List α} {a b : Nat} (h : ∀ i, a ≤ i → i < b → x[i]? = y[i]?) : span x a b = span y a b := by
  apply List.ext_getElem?
  intro i
  rw [span_get,span_get]
  split
  · exact h _ (by omega) (by omega)
  · rfl

/-- Writing back what is there changes nothing. -/
theorem blit_self {α} {x y : List α} {a b : Nat} (le : a ≤ b) (fit : b ≤ x.length) (fy : b ≤ y.length)
    (h : ∀ i, a ≤ i → i < b → x[i]? = y[i]?) : blit x a (span y a b) = x := by
  have l := span_length (a := a) fy
  apply List.ext_getElem?
  intro i
  rw [blit_get (by omega),l]
  split
  · rw [span_get,ite_eq_left (by omega),← h _ (by omega) (by omega)]; congr 1; omega
  · rfl

/-- A planned write: bytes that were saved, or a range to read from the file itself. -/
inductive Step (α : Type) where
  | read (a b k : Nat)
  | saved (bytes : List α) (k : Nat)

def Step.run {α} (file : List α) : Step α → List α
  | .read a b k => blit file k (span file a b)
  | .saved bytes k => blit file k bytes

def Step.over {α} : Step α → Nat × Nat
  | .read a b k => (k,k + (b - a))
  | .saved bytes k => (k,k + bytes.length)

/-- A copy of `size` bytes from `a` to `k`. -/
structure Move where
  a : Nat
  k : Nat
  size : Nat

/-- What a copy means: its bytes come from the untouched old image. -/
def Move.run {α} (old file : List α) (m : Move) : List α := blit file m.k (span old m.a (m.a + m.size))

/-- Every byte that the file still holds as it was. -/
structure Kept {α} (old file : List α) (spans : List (Nat × Nat)) : Prop where
  same : ∀ i, i < file.length → i < old.length → (∀ s ∈ spans, ¬ (s.1 ≤ i ∧ i < s.2)) → file[i]? = old[i]?

/-- The source survives and no earlier write touched it. -/
def Free (spans : List (Nat × Nat)) (length : Nat) (m : Move) : Prop :=
  m.a + m.size ≤ length ∧ ∀ s ∈ spans, ¬ (m.a < s.2 ∧ s.1 < m.a + m.size)

theorem Kept.source {α} {old file : List α} {spans m} (kept : Kept old file spans) (free : Free spans file.length m)
    (fit : m.a + m.size ≤ old.length) : ∀ i, m.a ≤ i → i < m.a + m.size → file[i]? = old[i]? := by
  intro i lo hi
  refine kept.same i (by have := free.1; omega) (by omega) fun s mem h => free.2 s mem ⟨by omega,by omega⟩

theorem Kept.write {α} {old file : List α} {spans k bytes} (kept : Kept old file spans) (fit : k + bytes.length ≤ file.length) :
    Kept old (blit file k bytes) (spans ++ [(k,k + bytes.length)]) := by
  refine ⟨fun i lt lo apart => ?_⟩
  rw [blit_length fit] at lt
  rw [blit_get fit,ite_eq_right (apart (k,k + bytes.length) (by simp))]
  exact kept.same i lt lo fun s mem => apart s (by simp [mem])

instance (spans : List (Nat × Nat)) (length : Nat) (m : Move) : Decidable (Free spans length m) := by
  unfold Free; infer_instance

/-- The write planned for a move, or nothing if its bytes are already in place. -/
def choose {α} (old : List α) (length : Nat) (spans : List (Nat × Nat)) (m : Move) : Option (Step α) :=
  if Free spans length m then if m.a = m.k then none else some (.read m.a (m.a + m.size) m.k)
  else some (.saved (span old m.a (m.a + m.size)) m.k)

def plan {α} (old : List α) (length : Nat) : List (Nat × Nat) → List Move → List (Step α)
  | _,[] => []
  | spans,m :: ms => match choose old length spans m with
    | none => plan old length spans ms
    | some s => s :: plan old length (spans ++ [s.over]) ms

theorem plan_run {α} (old : List α) (ms : List Move) : ∀ (spans : List (Nat × Nat)) (file : List α),
    Kept old file spans → (∀ m ∈ ms, m.a + m.size ≤ old.length ∧ m.k + m.size ≤ file.length) →
    (plan old file.length spans ms).foldl Step.run file = ms.foldl (Move.run old) file := by
  induction ms with
  | nil => intros; rfl
  | cons m ms ih =>
    intro spans file kept fits
    obtain ⟨src,dst⟩ := fits m (by simp)
    have size : (span old m.a (m.a + m.size)).length = m.size := by rw [span_length src]; omega
    have room : m.k + (span old m.a (m.a + m.size)).length ≤ file.length := by omega
    have go := ih (spans ++ [(m.k,m.k + m.size)]) (Move.run old file m) (by
      have := kept.write room; rwa [size] at this) (fun x mem => by
      rw [Move.run,blit_length room]; exact fits x (by simp [mem]))
    rw [Move.run,blit_length room] at go
    rw [List.foldl_cons,plan]
    by_cases free : Free spans file.length m
    · have same := kept.source free src
      by_cases id_ : m.a = m.k
      · have stay : Move.run old file m = file := by
          rw [Move.run,← id_]; exact blit_self (by omega) free.1 src same
        simp only [choose,free,id_,ite_true]
        rw [stay]
        exact ih spans file kept fun x mem => fits x (by simp [mem])
      · simp only [choose,free,id_,ite_true,ite_false,List.foldl_cons]
        have e : Step.run file (.read m.a (m.a + m.size) m.k) = blit file m.k (span old m.a (m.a + m.size)) := by
          rw [Step.run,span_eq same]
        rw [e,Move.run,← go,Step.over,Nat.add_sub_cancel_left]
    · simp only [choose,free,ite_false,List.foldl_cons]
      rw [Step.run,Move.run,← go,Step.over,size]

/-! ## The translated planner -/

abbrev Rng := core.ops.range.Range Std.Usize

theorem within_exact (a s : Std.U64) (limit : Std.Usize) : ∃ o, within a s limit = ok o ∧
    (o.isSome ↔ a.val + s.val ≤ limit.val) ∧ ∀ r ∈ o, r.start.val = a.val ∧ r.end.val = a.val + s.val := by
  have host : limit.val ≤ Std.Usize.max := by scalar_tac
  have wide : Std.Usize.max ≤ Std.U64.max := by
    rw [Std.Usize.max,Std.U64.max]
    rcases System.Platform.numBits_eq with h | h <;> norm_num [Usize.numBits,U64.numBits,UScalarTy.numBits,h]
  have spec := Std.U64.checked_add_bv_spec a s
  cases h : U64.checked_add a s with
  | none =>
    rw [h] at spec
    refine ⟨none,?_,?_,by simp⟩
    · simp only [within,lift,h,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
    · simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
      have : Std.U64.max < a.val + s.val := spec
      omega
  | some e =>
    rw [h] at spec
    have ev : e.val = a.val + s.val := spec.2.1
    have cast := core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec e
    cases c : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from e with
    | vis _ _ => rw [c] at cast; simp at cast
    | div => rw [c] at cast; simp at cast
    | ret r =>
      rw [c] at cast
      simp only [WP.spec_ok] at cast
      cases r with
      | Err x =>
        refine ⟨none,?_,?_,by simp⟩
        · simp only [within,lift,h,c,core.option.Try.branch,core.option.FromResidual.from_residual,core.result.Result.ok,bind_ok,bind_tc_ok]
        · simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
          intro le
          obtain ⟨x,e,_⟩ := cast.1 (by omega)
          cases e
      | Ok n =>
        have nv : n.val = a.val + s.val := by
          by_cases le : e.val ≤ Std.Usize.max
          · obtain ⟨x,q,v⟩ := cast.1 le
            cases q; omega
          · have := cast.2 (by omega); cases this
        refine ⟨if n ≤ limit then some ⟨UScalar.cast .Usize a,n⟩ else none,?_,?_,?_⟩
        · simp only [within,lift,h,c,core.option.Try.branch,core.result.Result.ok,core.bool.Bool.then_some,bind_ok,bind_tc_ok,decide_eq_true_eq]
        · rw [← nv]
          by_cases le : n ≤ limit
          · simp only [le,ite_true,Option.isSome_some,true_iff]; exact le
          · simp only [le,ite_false,Option.isSome_none,Bool.false_eq_true,false_iff]; exact le
        · intro r mem
          split at mem
          · cases mem
            refine ⟨?_,nv⟩
            exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
          · cases mem

/-- What a planned write does, from the translated plan. -/
def step (m : Source × Rng) : Step Std.U8 :=
  match m.1 with
  | .Mapped src => .read src.start.val src.end.val m.2.start.val
  | .Saved bytes => .saved bytes.val m.2.start.val

/-- The source of a write is as long as its destination. -/
def Even (m : Source × Rng) : Prop := (step m).over = (m.2.start.val,m.2.end.val)

theorem needs_exact (src : Rng) (length first last : Std.Usize) (moves : Slice (Source × Rng)) (le : src.start.val ≤ src.end.val)
    (cover : ∀ m ∈ moves.val, first.val ≤ m.2.start.val ∧ m.2.end.val ≤ last.val) :
    needs_original src length first last moves = ok (decide (¬ Free (moves.val.map fun m => (m.2.start.val,m.2.end.val)) length.val
      ⟨src.start.val,0,src.end.val - src.start.val⟩)) := by
  have whole : src.start.val + (src.end.val - src.start.val) = src.end.val := by omega
  simp only [needs_original,Free,whole,UScalar.lt_equiv,gt_iff_lt]
  by_cases a : length.val < src.end.val
  · have : ¬ src.end.val ≤ length.val := by omega
    simp [a,this]
  have fits : src.end.val ≤ length.val := by omega
  simp only [a,ite_false,fits,true_and]
  have apart (h : ¬ (src.start.val < last.val ∧ first.val < src.end.val)) :
      ∀ s ∈ moves.val.map (fun m => (m.2.start.val,m.2.end.val)), ¬ (src.start.val < s.2 ∧ s.1 < src.end.val) := by
    intro s mem
    obtain ⟨m,inside,rfl⟩ := List.mem_map.mp mem
    have := cover m inside
    dsimp only
    omega
  by_cases b : src.start.val < last.val
  swap
  · simp only [b,ite_false]; exact congrArg ok (by symm; rw [decide_eq_false_iff_not,not_not]; exact apart (by omega))
  by_cases c : first.val < src.end.val
  swap
  · simp only [b,c,ite_true,ite_false]; exact congrArg ok (by symm; rw [decide_eq_false_iff_not,not_not]; exact apart (by omega))
  simp only [b,c,ite_true]
  have iter : core.slice.Slice.iter moves = ok ⟨moves,0⟩ := rfl
  rw [iter,bind_ok,core.slice.iter.IteratorSliceIter.any_eq _ src
    (fun m => decide (src.start.val < m.2.end.val) && decide (m.2.start.val < src.end.val)) (by
      intro m
      simp only [needs_original.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairSourceRangeUsizeBool.call_mut,UScalar.lt_equiv]
      rcases m with ⟨_,prior⟩
      by_cases q : src.start.val < prior.end.val <;> simp [q]) moves 0]
  simp only [bind_ok,bind_tc_ok,List.drop_zero]
  refine congrArg ok (Bool.eq_iff_iff.mpr ?_)
  simp [List.any_eq_true]

/-- The copies that `plan` is given. -/
def moveOf (c : ImageCopy) : Move := ⟨c.from.val,c.to.val,c.length.val⟩

/-- Both ranges of a copy exist. -/
def Fits (old length : Nat) (m : Move) : Prop := m.a + m.size ≤ old ∧ m.k + m.size ≤ length

private theorem unroll (original : Slice Std.U8) (length : Std.Usize) (iter : core.slice.iter.Iter ImageCopy)
    (moves : alloc.vec.Vec (Source × Rng)) (first last : Std.Usize) :
    Copies.plan_loop iter original length moves first last = (do
      let r ← Copies.plan_loop.body original length iter moves first last
      match r with
      | cont x => Copies.plan_loop x.1 original length x.2.1 x.2.2.1 x.2.2.2
      | done r => ok r) := by
  unfold Copies.plan_loop
  rw [loop.eq_def]
  refine congrArg (Copies.plan_loop.body original length iter moves first last >>= ·) (funext fun r => ?_)
  cases r <;> rfl

private theorem next_some {α : Type} (s : Slice α) (i : Nat) (x : α) (xs : List α) (h : s.val.drop i = x :: xs) :
    core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some x,⟨s,i + 1⟩) ∧ s.val.drop (i + 1) = xs := by
  have lt : i < s.val.length := by by_contra k; rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
  rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at h
  refine ⟨?_,h.2⟩
  simp [core.slice.iter.IteratorSliceIter.next,lt]
  exact h.1

private theorem next_none {α : Type} (s : Slice α) (i : Nat) (h : s.val.drop i = []) :
    core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (none,⟨s,i⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next,Nat.not_lt.mpr (List.drop_eq_nil_iff.mp h)]

private theorem smaller (a b : Std.Usize) : (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  rw [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac

private theorem larger (a b : Std.Usize) : (core.cmp.impls.OrdUsize.max a b).val = max a.val b.val := by
  rw [core.cmp.impls.OrdUsize.max]; split <;> scalar_tac

private theorem planned (original : Slice Std.U8) (length : Std.Usize) (copies : Slice ImageCopy) (rest : List ImageCopy) :
    ∀ (i : Nat) (moves : alloc.vec.Vec (Source × Rng)) (first last : Std.Usize), copies.val.drop i = rest →
      moves.val.length ≤ i → (∀ m ∈ moves.val, first.val ≤ m.2.start.val ∧ m.2.end.val ≤ last.val) → (∀ m ∈ moves.val, Even m) →
      ∃ r, Copies.plan_loop ⟨copies,i⟩ original length moves first last = ok r ∧ match r with
        | .Ok p => (∀ c ∈ rest, Fits original.val.length length.val (moveOf c)) ∧ p.length = length ∧ (∀ m ∈ p.moves.val, Even m) ∧
            p.moves.val.map step = moves.val.map step ++
              plan original.val length.val (moves.val.map fun m => (m.2.start.val,m.2.end.val)) (rest.map moveOf)
        | .Err _ => ∃ c ∈ rest, ¬ Fits original.val.length length.val (moveOf c) := by
  induction rest with
  | nil =>
    intro i moves first last here room cover even
    rw [unroll]
    simp only [Copies.plan_loop.body,next_none copies i here,uncurry,bind_ok,bind_tc_ok]
    exact ⟨_,rfl,by simp,rfl,even,by simp [plan]⟩
  | cons c rest ih =>
    intro i moves first last here room cover even
    obtain ⟨go,tail⟩ := next_some copies i c rest here
    have lt : i < copies.val.length := by by_contra k; rw [List.drop_eq_nil_of_le (by omega)] at here; cases here
    have mx := copies.property
    obtain ⟨srcs,srcRun,srcFits,srcVal⟩ := within_exact c.from c.length original.len
    obtain ⟨dsts,dstRun,dstFits,dstVal⟩ := within_exact c.to c.length length
    have size : original.len.val = original.val.length := by simp
    rw [size] at srcFits
    rw [unroll]
    simp only [Copies.plan_loop.body,go,srcRun,uncurry,bind_ok,bind_tc_ok]
    cases srcs with
    | none =>
      simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      refine ⟨_,rfl,c,by simp,fun f => ?_⟩
      have := srcFits.mpr f.1; simp at this
    | some src =>
    obtain ⟨srcStart,srcEnd⟩ := srcVal src rfl
    have srcIn := srcFits.mp rfl
    simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,dstRun,bind_ok,bind_tc_ok]
    cases dsts with
    | none =>
      simp only [bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      refine ⟨_,rfl,c,by simp,fun f => ?_⟩
      have := dstFits.mpr f.2; simp at this
    | some dst =>
    obtain ⟨dstStart,dstEnd⟩ := dstVal dst rfl
    have dstIn := dstFits.mp rfl
    have fits : Fits original.val.length length.val (moveOf c) := ⟨srcIn,dstIn⟩
    have same : src.end.val - c.from.val = c.length.val := by omega
    have view : (alloc.vec.Vec.deref moves).val = moves.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
    have need : needs_original src length first last (alloc.vec.Vec.deref moves) =
        ok (decide (¬ Free (moves.val.map fun m => (m.2.start.val,m.2.end.val)) length.val (moveOf c))) := by
      refine (needs_exact src length first last _ (by omega) (by rw [view]; exact cover)).trans ?_
      refine congrArg ok (decide_eq_decide.mpr (not_congr ?_))
      rw [view]
      simp only [Free,moveOf,srcStart,same]
    -- What later moves see of this one.
    have wider (m : Source × Rng) (at_ : m.2 = dst) : ∀ x ∈ moves.val ++ [m],
        (core.cmp.impls.OrdUsize.min first dst.start).val ≤ x.2.start.val ∧
          x.2.end.val ≤ (core.cmp.impls.OrdUsize.max last dst.end).val := by
      intro x mem
      rw [smaller,larger]
      rcases List.mem_append.mp mem with old | new
      · have := cover x old; omega
      · rw [List.mem_singleton.mp new,at_]; omega
    have go_on (m : Source × Rng) (at_ : m.2 = dst) (even_ : Even m) (moves' : alloc.vec.Vec (Source × Rng))
        (added : moves'.val = moves.val ++ [m])
        (chosen : choose original.val length.val (moves.val.map fun m => (m.2.start.val,m.2.end.val)) (moveOf c) = some (step m)) :
        ∃ r, Copies.plan_loop ⟨copies,i + 1⟩ original length moves' (core.cmp.impls.OrdUsize.min first dst.start)
          (core.cmp.impls.OrdUsize.max last dst.end) = ok r ∧ match r with
          | .Ok p => (∀ x ∈ c :: rest, Fits original.val.length length.val (moveOf x)) ∧ p.length = length ∧ (∀ m ∈ p.moves.val, Even m) ∧
              p.moves.val.map step = moves.val.map step ++
                plan original.val length.val (moves.val.map fun m => (m.2.start.val,m.2.end.val)) ((c :: rest).map moveOf)
          | .Err _ => ∃ x ∈ c :: rest, ¬ Fits original.val.length length.val (moveOf x) := by
      obtain ⟨r,run,post⟩ := ih (i + 1) moves' _ _ tail (by rw [added]; simp; omega) (by rw [added]; exact wider m at_) (by
        rw [added]; intro x mem
        rcases List.mem_append.mp mem with old | new
        · exact even x old
        · rw [List.mem_singleton.mp new]; exact even_)
      refine ⟨r,run,?_⟩
      cases r with
      | Err _ => obtain ⟨x,mem,bad⟩ := post; exact ⟨x,by simp [mem],bad⟩
      | Ok p =>
        obtain ⟨all,len,evens,steps⟩ := post
        refine ⟨fun x mem => ?_,len,evens,?_⟩
        · rcases List.mem_cons.mp mem with rfl | mem
          · exact fits
          · exact all x mem
        · rw [steps,added,List.map_cons,plan,chosen]
          have : (step m).over = (dst.start.val,dst.end.val) := by rw [even_,at_]
          simp [this,at_]
    simp only [need,bind_ok,bind_tc_ok]
    by_cases free : Free (moves.val.map fun m => (m.2.start.val,m.2.end.val)) length.val (moveOf c)
    · simp only [free,not_true,decide_false,Bool.false_eq_true,ite_false]
      by_cases stay : c.from = c.to
      · simp only [stay,ite_true,bind_ok,bind_tc_ok]
        obtain ⟨r,run,post⟩ := ih (i + 1) moves first last tail (by omega) cover even
        refine ⟨r,run,?_⟩
        cases r with
        | Err _ => obtain ⟨x,mem,bad⟩ := post; exact ⟨x,by simp [mem],bad⟩
        | Ok p =>
          obtain ⟨all,len,evens,steps⟩ := post
          refine ⟨fun x mem => ?_,len,evens,?_⟩
          · rcases List.mem_cons.mp mem with rfl | mem
            · exact fits
            · exact all x mem
          · rw [steps,List.map_cons,plan]
            have : (moveOf c).a = (moveOf c).k := congrArg UScalar.val stay
            simp only [choose,free,this,ite_true]
      · obtain ⟨moves',push,added⟩ := Straight.result (alloc.vec.Vec.push_spec moves (Source.Mapped src,dst) (by scalar_tac))
        simp only [stay,ite_false,lift,push,bind_ok,bind_tc_ok]
        have apart : (moveOf c).a ≠ (moveOf c).k := fun e => stay (UScalar.eq_of_val_eq e)
        refine go_on (.Mapped src,dst) rfl ?_ moves' added ?_
        · simp only [Even,step,Step.over]; exact Prod.ext rfl (by dsimp only; omega)
        · simp only [choose,free,apart,ite_true,ite_false]
          simp only [step,moveOf,srcStart,srcEnd,dstStart]
    · have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) original src =
          ok (.from (original.val.slice src.start.val src.end.val) (by have := original.property; simp [List.slice]; omega)) := by
        have : src.start ≤ src.end ∧ src.end ≤ original.length := ⟨by scalar_tac,by change src.end.val ≤ original.val.length; omega⟩
        simp only [Slice.index_SliceIndexRangeUsizeSliceInst,core.slice.index.SliceIndexRangeUsizeSlice.index,this,and_self,ite_true]
      obtain ⟨v,copy,val⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8
        (.from (original.val.slice src.start.val src.end.val) (by have := original.property; simp [List.slice]; omega)) (fun _ _ => rfl))
      have bytes : v.val = span original.val (moveOf c).a ((moveOf c).a + (moveOf c).size) := by
        change v.slice.val = _
        rw [← val]
        simp [List.slice,span,moveOf,srcStart,srcEnd]
      obtain ⟨moves',push,added⟩ := Straight.result (alloc.vec.Vec.push_spec moves (Source.Saved v,dst) (by scalar_tac))
      simp only [free,not_false_eq_true,decide_true,ite_true,cut,copy,lift,push,bind_ok,bind_tc_ok]
      refine go_on (.Saved v,dst) rfl ?_ moves' added ?_
      · have len : v.val.length = c.length.val := by rw [bytes,span_length (by exact srcIn)]; simp [moveOf]
        simp only [Even,step,Step.over,len]; exact Prod.ext rfl (by dsimp only; omega)
      · simp only [choose,free,ite_false]
        simp only [step,bytes,moveOf,dstStart]

/-! ## The translated writer -/

private theorem unrollStore (iter : alloc.vec.into_iter.IntoIter (Source × Rng)) (file : Slice Std.U8) (dirty : alloc.vec.Vec Rng) :
    Copies.store_loop iter file dirty = (do
      let r ← Copies.store_loop.body iter file dirty
      match r with
      | cont x => Copies.store_loop x.1 x.2.1 x.2.2
      | done r => ok r) := by
  unfold Copies.store_loop
  rw [loop.eq_def]
  refine congrArg (Copies.store_loop.body iter file dirty >>= ·) (funext fun r => ?_)
  cases r <;> rfl

/-- The write stays inside the file and reads inside it. -/
def Inside (length : Nat) (m : Source × Rng) : Prop := Even m ∧ m.2.end.val ≤ length ∧ match m.1 with
  | .Mapped src => src.start.val ≤ src.end.val ∧ src.end.val ≤ length
  | .Saved _ => True

private theorem over_set (file : Slice Std.U8) (k : Nat) (bytes : List Std.U8) (fit : k + bytes.length ≤ file.val.length) :
    file.val.setSlice! k bytes = blit file.val k bytes := by
  have : min bytes.length (file.val.length - k) = bytes.length := by omega
  simp only [List.setSlice!,this,List.take_length,blit]

private theorem moved (file : Slice Std.U8) (src : Rng) (k : Std.Usize) (le : src.start.val ≤ src.end.val)
    (fit : src.end.val ≤ file.val.length) (room : k.val + (src.end.val - src.start.val) ≤ file.val.length) :
    ∃ f : Slice Std.U8, core.slice.Slice.copy_within (core.ops.range.BoundsRange Std.Usize) core.marker.CopyU8 file src k = ok f ∧
      f.val = blit file.val k.val (span file.val src.start.val src.end.val) := by
  have ok_ : src.start ≤ src.end ∧ src.end ≤ file.len ∧ k.val + (src.end.val - src.start.val) ≤ file.len.val := by
    refine ⟨by scalar_tac,?_,by simpa using room⟩
    rw [UScalar.le_equiv]; simpa using fit
  refine ⟨_,by simp only [core.slice.Slice.copy_within,core.ops.range.BoundsRange,core.ops.range.BoundsRange.start_bound,
    core.ops.range.BoundsRange.end_bound,bind_ok,bind_tc_ok,ok_,and_self,ite_true]; rfl,?_⟩
  have len := span_length (a := src.start.val) fit
  rw [Slice.from_val]
  exact over_set file k.val (span file.val src.start.val src.end.val) (by omega)

private theorem restored (file : Slice Std.U8) (dst : Rng) (bytes : alloc.vec.Vec Std.U8)
    (size : dst.end.val = dst.start.val + bytes.val.length) (fit : dst.end.val ≤ file.val.length) :
    core.ops.range.CloneRange.clone core.clone.CloneUsize dst = ok dst ∧ ∃ s back,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) file dst = ok (s,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s (alloc.vec.Vec.deref bytes) = ok (alloc.vec.Vec.deref bytes) ∧
      (back (alloc.vec.Vec.deref bytes)).val = blit file.val dst.start.val bytes.val := by
  have in_ : dst.start ≤ dst.end ∧ dst.end ≤ file.length := ⟨by scalar_tac,fit⟩
  have twin : core.ops.range.CloneRange.clone core.clone.CloneUsize dst = ok dst := by simp [core.ops.range.CloneRange.clone]
  have view : (alloc.vec.Vec.deref bytes).val = bytes.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  obtain ⟨⟨s,back⟩,run,cut,put⟩ : ∃ p, core.slice.index.SliceIndexRangeUsizeSlice.index_mut dst file = ok p ∧
      p.1.val = file.val.slice dst.start.val dst.end.val ∧ ∀ x : Slice Std.U8, (p.2 x).val = file.val.setSlice! dst.start.val x.val := by
    refine ⟨_,by simp only [core.slice.index.SliceIndexRangeUsizeSlice.index_mut,in_,and_self,ite_true]; rfl,?_,?_⟩
    · simp
    · intro x; simp
  have same : s.len = (alloc.vec.Vec.deref bytes).len := by
    apply UScalar.eq_of_val_eq
    have a : s.val.length = bytes.val.length := by
      dsimp only at cut
      rw [cut,List.slice,List.length_take,List.length_drop]; omega
    simpa [view] using a
  refine ⟨twin,s,back,by rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst,run],?_,?_⟩
  · simp only [core.slice.Slice.copy_from_slice,same,ite_true]
  · dsimp only at put
    rw [put,view]
    exact over_set file dst.start.val bytes.val (by omega)

private theorem stored (moves : List (Source × Rng)) : ∀ (iter : alloc.vec.into_iter.IntoIter (Source × Rng)) (file : Slice Std.U8)
    (dirty : alloc.vec.Vec Rng), iter.val = moves → (∀ m ∈ moves, Inside file.val.length m) →
    dirty.val.length + moves.length ≤ Std.Usize.max →
    ∃ f d, Copies.store_loop iter file dirty = ok (f,d) ∧ f.val = (moves.map step).foldl Step.run file.val ∧
      d.val = dirty.val ++ moves.map (·.2) := by
  induction moves with
  | nil =>
    intro iter file dirty here _ _
    have go : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none,iter) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next; split
      · rfl
      · rename_i h; rw [here] at h; cases h
    rw [unrollStore]
    simp only [Copies.store_loop.body,go,uncurry,bind_ok,bind_tc_ok]
    exact ⟨_,_,rfl,rfl,by simp⟩
  | cons m rest ih =>
    intro iter file dirty here inside room
    obtain ⟨tail,go,left⟩ : ∃ t, alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some m,t) ∧ t.val = rest := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next; split
      · rename_i h; rw [here] at h; cases h
      · rename_i h; rw [here] at h; cases h
        exact ⟨_,rfl,by simp⟩
    obtain ⟨even,fit,reads⟩ := inside m (by simp)
    simp only [List.length_cons] at room
    obtain ⟨dirty',push,added⟩ := Straight.result (alloc.vec.Vec.push_spec dirty m.2 (by omega))
    have next (f : Slice Std.U8) (val : f.val = (step m).run file.val) (len : f.val.length = file.val.length) :
        ∃ g d, Copies.store_loop tail f dirty' = ok (g,d) ∧ g.val = ((m :: rest).map step).foldl Step.run file.val ∧
          d.val = dirty.val ++ (m :: rest).map (·.2) := by
      obtain ⟨g,d,run,a,b⟩ := ih tail f dirty' left (fun x mem => by rw [len]; exact inside x (by simp [mem])) (by rw [added]; simp; omega)
      exact ⟨g,d,run,by rw [a,val]; rfl,by rw [b,added]; simp⟩
    rw [unrollStore]
    simp only [Copies.store_loop.body,go,uncurry,bind_ok,bind_tc_ok]
    rcases m with ⟨source,dst⟩
    cases source with
    | Mapped src =>
      dsimp only at reads fit push ⊢
      have size : dst.end.val = dst.start.val + (src.end.val - src.start.val) := (Prod.mk.inj even).2.symm
      obtain ⟨f,run,val⟩ := moved file src dst.start reads.1 reads.2 (by omega)
      simp only [run,bind_ok,bind_tc_ok]
      simp only [uncurry,push,bind_ok,bind_tc_ok]
      refine next f val ?_
      rw [val]; exact blit_length (by rw [span_length reads.2]; omega)
    | Saved bytes =>
      dsimp only at fit push ⊢
      have size : dst.end.val = dst.start.val + bytes.val.length := (Prod.mk.inj even).2.symm
      obtain ⟨twin,s,back,run,copy,val⟩ := restored file dst bytes size fit
      simp only [twin,run,bind_ok,bind_tc_ok]
      simp only [uncurry,copy,push,bind_ok,bind_tc_ok]
      refine next _ val ?_
      rw [val]; exact blit_length (by omega)

/-! ## Both together -/

/-- A write reads only what the file has. -/
def Step.Sound {α} (length : Nat) : Step α → Prop
  | .read a b _ => a ≤ b ∧ b ≤ length
  | .saved _ _ => True

/-- A planned write that comes from a copy which fits stays inside the file. -/
private theorem planned_inside {old : List Std.U8} {length : Nat} (ms : List Move) (fits : ∀ m ∈ ms, Fits old.length length m) :
    ∀ (spans : List (Nat × Nat)), ∀ s ∈ plan old length spans ms, s.over.2 ≤ length ∧ s.Sound length := by
  induction ms with
  | nil => intro _ s mem; cases mem
  | cons m ms ih =>
    intro spans s mem
    obtain ⟨src,dst⟩ := fits m (by simp)
    have rest := ih fun x mem => fits x (by simp [mem])
    rw [plan] at mem
    by_cases free : Free spans length m
    · by_cases stay : m.a = m.k
      · simp only [choose,free,stay,ite_true] at mem
        exact rest _ s mem
      · simp only [choose,free,stay,ite_true,ite_false] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨by simp only [Step.over]; omega,by omega,free.1⟩
        · exact rest _ s mem
    · simp only [choose,free,ite_false] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨by simp only [Step.over]; rw [span_length src]; omega,trivial⟩
      · exact rest _ s mem

private theorem plan_length {α} (old : List α) (length : Nat) (ms : List Move) : ∀ spans, (plan old length spans ms).length ≤ ms.length := by
  induction ms with
  | nil => intro _; simp [plan]
  | cons m ms ih =>
    intro spans
    rw [plan]
    split
    · exact (ih _).trans (by simp)
    · simpa using ih _

/-- A byte outside every write stays. -/
private theorem untouched {α} (i : Nat) (steps : List (Step α)) : ∀ file : List α,
    (∀ s ∈ steps, s.over.2 ≤ file.length ∧ s.Sound file.length ∧ ¬ (s.over.1 ≤ i ∧ i < s.over.2)) → (steps.foldl Step.run file)[i]? = file[i]? := by
  induction steps with
  | nil => intros; rfl
  | cons s steps ih =>
    intro file apart
    obtain ⟨fit,sound,out⟩ := apart s (by simp)
    have one : (s.run file).length = file.length ∧ (s.run file)[i]? = file[i]? := by
      cases s with
      | saved bytes k =>
        exact ⟨blit_length fit,by rw [Step.run,blit_get fit,ite_eq_right (by exact out)]⟩
      | read a b k =>
        have len := span_length (a := a) sound.2
        have fit : k + (span file a b).length ≤ file.length := by rw [len]; exact fit
        exact ⟨blit_length fit,by rw [Step.run,blit_get fit,len,ite_eq_right (by exact out)]⟩
    rw [List.foldl_cons,ih _ fun x mem => by rw [one.1]; exact apart x (by simp [mem]),one.2]

/-- Copies are refused exactly if a range is outside its image. Otherwise the file ends up as if every copy had read the
old image. The file starts with the old bytes that fit, whatever a longer file has after them. -/
theorem copied (copies : Slice ImageCopy) (old file : Slice Std.U8) (dirty : alloc.vec.Vec Rng)
    (kept : ∀ i, i < file.val.length → i < old.val.length → file.val[i]? = old.val[i]?)
    (room : dirty.val.length + copies.val.length ≤ Std.Usize.max) :
    ∃ r, Copies.plan copies old file.len = ok r ∧ match r with
      | .Err _ => ∃ c ∈ copies.val, ¬ Fits old.val.length file.val.length (moveOf c)
      | .Ok p => (∀ c ∈ copies.val, Fits old.val.length file.val.length (moveOf c)) ∧
          ∃ (f : Slice Std.U8) (d : alloc.vec.Vec Rng), Copies.store p file dirty = ok (.Ok (),f,d) ∧
            f.val = (copies.val.map moveOf).foldl (Move.run old.val) file.val ∧
            ∀ i, f.val[i]? ≠ file.val[i]? → ∃ r ∈ d.val, r.start.val ≤ i ∧ i < r.end.val := by
  have mx := copies.property
  have fresh : (alloc.vec.Vec.with_capacity (Source × Rng) copies.len).val = [] := rfl
  obtain ⟨r,run,post⟩ := planned old file.len copies copies.val 0 (alloc.vec.Vec.with_capacity _ copies.len) core.num.Usize.MAX 0#usize
    rfl (by simp [fresh]) (by simp [fresh]) (by simp [fresh])
  have size : file.len.val = file.val.length := by simp
  have iter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter copies = ok ⟨copies,0⟩ := rfl
  refine ⟨r,by simp only [Copies.plan,iter,bind_ok,bind_tc_ok]; exact run,?_⟩
  cases r with
  | Err _ => rw [size] at post; exact post
  | Ok p =>
    obtain ⟨fits,len,even,steps⟩ := post
    rw [size] at fits steps
    rw [fresh] at steps
    simp only [List.map_nil,List.nil_append] at steps
    have fits' : ∀ m ∈ copies.val.map moveOf, Fits old.val.length file.val.length m := by
      intro m mem
      obtain ⟨c,inside,rfl⟩ := List.mem_map.mp mem
      exact fits c inside
    have inside : ∀ m ∈ p.moves.val, Inside file.val.length m := by
      intro m mem
      have := planned_inside _ fits' [] (step m) (by rw [← steps]; exact List.mem_map_of_mem mem)
      rw [even m mem] at this
      refine ⟨even m mem,this.1,?_⟩
      have reads := this.2
      rcases m with ⟨source,dst⟩
      cases source <;> exact reads
    have count : p.moves.val.length ≤ copies.val.length := by
      have := congrArg List.length steps
      rw [List.length_map] at this
      rw [this]
      exact (plan_length _ _ _ _).trans (by simp)
    obtain ⟨f,d,go,val,seen⟩ := stored p.moves.val p.moves file dirty rfl inside (by omega)
    refine ⟨fits,f,d,?_,?_,?_⟩
    · have : (file.len != p.length) = false := by simp [len]
      have start : alloc.vec.IntoIteratorVec.into_iter p.moves = ok p.moves := rfl
      simp only [Copies.store,this,Bool.false_eq_true,ite_false]
      exact (Straight.pass start _).trans ((Straight.pass go _).trans rfl)
    · rw [val,steps]
      exact plan_run old.val _ [] file.val ⟨fun i a b _ => kept i a b⟩ fits'
    · intro i changed
      rw [val] at changed
      rw [seen]
      by_contra none_
      apply changed
      refine untouched _ _ _ fun s mem => ?_
      obtain ⟨m,from_,rfl⟩ := List.mem_map.mp mem
      obtain ⟨_,fit,_⟩ := inside m from_
      have sound : (step m).Sound file.val.length := (planned_inside _ fits' [] (step m) (by rw [← steps]; exact mem)).2
      rw [even m from_]
      exact ⟨fit,sound,fun h => none_ ⟨m.2,List.mem_append.mpr (.inr (List.mem_map_of_mem from_)),h⟩⟩

/-- `Writes::copy` leaves out empty copies, and copies in place that come first. Neither would change the file. -/
theorem queued (w : bald_elf_replace_elf.Writes) (src dst size : Std.U64) (old file : List Std.U8)
    (kept : ∀ i, i < file.length → i < old.length → file[i]? = old[i]?) (fits : Fits old.length file.length ⟨src.val,dst.val,size.val⟩)
    (room : w.copies.val.length < Std.Usize.max) :
    ∃ v, bald_elf_replace_elf.Writes.copy w src dst size = ok v ∧ v.bytes = w.bytes ∧
      (v.copies.val.map moveOf).foldl (Move.run old) file =
        Move.run old ((w.copies.val.map moveOf).foldl (Move.run old) file) ⟨src.val,dst.val,size.val⟩ := by
  obtain ⟨q,push,added⟩ := Straight.result (alloc.vec.Vec.push_spec w.copies (⟨src,dst,size⟩ : ImageCopy) room)
  have more : (q.val.map moveOf).foldl (Move.run old) file =
      Move.run old ((w.copies.val.map moveOf).foldl (Move.run old) file) ⟨src.val,dst.val,size.val⟩ := by
    rw [added,List.map_append,List.foldl_append]; rfl
  unfold bald_elf_replace_elf.Writes.copy
  by_cases none_ : size = 0#u64
  · subst none_
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
    refine ⟨w,rfl,rfl,?_⟩
    simp [Move.run,span,blit]
  have some_ : (size != 0#u64) = true := by simp [none_]
  simp only [some_,ite_true]
  by_cases stay : src = dst
  swap
  · have apart : (src != dst) = true := by simp [stay]
    simp only [apart,ite_true,push,bind_ok,bind_tc_ok]
    exact ⟨_,rfl,rfl,more⟩
  subst stay
  simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
  by_cases first : w.copies.val = []
  · have : alloc.vec.Vec.is_empty w.copies = ok true := by simp [alloc.vec.Vec.is_empty,first]
    simp only [this,ite_true,bind_ok,bind_tc_ok]
    refine ⟨w,rfl,rfl,?_⟩
    rw [first]
    refine (blit_self (by omega) fits.2 fits.1 fun i lo hi => ?_).symm
    have a := fits.1; have b := fits.2
    exact kept i (by dsimp only at *; omega) (by dsimp only at *; omega)
  · have : alloc.vec.Vec.is_empty w.copies = ok false := by simp [alloc.vec.Vec.is_empty,first]
    simp only [this,Bool.false_eq_true,ite_false,push,bind_ok,bind_tc_ok]
    exact ⟨_,rfl,rfl,more⟩

#print axioms within_exact
#print axioms needs_exact
#print axioms copied
#print axioms queued
end bald_elf_replace_elf.copies
