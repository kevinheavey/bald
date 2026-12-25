import PlanParts
import IteratorIndex

/-! **Symbol sizes that a patch writes into the cache** (`secs_symsize_commits`): one for each symbol whose size changed, and no others. -/
open Aeneas Aeneas.Std Result bald_input_cache_patch_plan bald_input_cache_patch
open core.iter.traits.iterator
open PlanParts (Record)
namespace SymCommits

/-- Collecting into `Option<Vec>` what a callback makes of the elements of a finite run: if none is missing, the vector has one for each. -/
theorem collected {I T U F : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) (fn : core.ops.function.FnMut F T (Option U)) (f : F)
    (keeps : ∀ x r, fn.call_mut f x = ok r → r.2 = f) (acc : List U) {v} (run : core.option.collectVec (IteratorMap it fn) ⟨i,f⟩ acc = ok (some v)) :
    ∃ ys, v.val = acc.reverse ++ ys ∧ List.Forall₂ (fun x y => fn.call_mut f x = ok (some y,f)) xs ys := by
  induction h generalizing acc with
  | @nil s t stop =>
    rw [core.option.collectVec.eq_1] at run
    simp only [core.iter.adapters.map.Map.next,stop,bind_ok,uncurry] at run
    split at run
    · obtain rfl := Option.some.inj (ok_injective run)
      exact ⟨[],by simp [alloc.vec.Vec.from_val],.nil⟩
    · simp at run
  | @cons s t x xs step _ ih =>
    rw [core.option.collectVec.eq_1] at run
    simp only [core.iter.adapters.map.Map.next,step,bind_ok,uncurry] at run
    cases c : fn.call_mut f x with
    | ret r =>
      obtain ⟨y,f'⟩ := r
      obtain rfl := keeps x _ c
      cases y with
      | none => simp [c,uncurry] at run
      | some y =>
        simp only [c,bind_ok,uncurry] at run
        obtain ⟨ys,e,all⟩ := ih (y :: acc) run
        exact ⟨y :: ys,by rw [e]; simp,.cons c all⟩
    | vis e k => simp [c] at run
    | div => simp [c] at run

/-- Two lists that are related element by element. -/
theorem related {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B} (h : List.Forall₂ R xs ys) : (∀ x ∈ xs, ∃ y ∈ ys, R x y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    constructor <;> intro z m <;> rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,one⟩
    · obtain ⟨y,m,h⟩ := ih.1 z m; exact ⟨y,List.mem_cons_of_mem _ m,h⟩
    · exact ⟨_,List.mem_cons_self,one⟩
    · obtain ⟨y,m,h⟩ := ih.2 z m; exact ⟨y,List.mem_cons_of_mem _ m,h⟩

/-- The elements of a slice from place `n` on, each with its place. -/
theorem enumerated {T : Type} (s : Slice T) (n : Std.Usize) (all : List T) (rest : s.val.drop n.val = all) :
    ∃ xs, (IteratorEnumerate (IteratorSliceIter T)).Yields ⟨⟨s,n.val⟩,n⟩ xs ∧ (∀ p ∈ xs, s.val[p.1.val]? = some p.2) ∧
      ∀ k : Nat, ∀ x, n.val ≤ k → s.val[k]? = some x → ∃ p ∈ xs, p.1.val = k ∧ p.2 = x := by
  induction all generalizing n with
  | nil =>
    refine ⟨[],.nil (Relr.Dynamic.Extracted.stop s n rest),by simp,fun k x le at_ => ?_⟩
    have := List.drop_eq_nil_iff.mp rest
    have := (List.getElem?_eq_some_iff.mp at_).1
    omega
  | cons a all ih =>
    obtain ⟨j,_,next,step,tail,_⟩ := Relr.Dynamic.Extracted.stepEnum s n a all rest
    have here : s.val[n.val]? = some a := by rw [← List.head?_drop,rest]; rfl
    obtain ⟨xs,run,are,has⟩ := ih j tail
    refine ⟨(n,a) :: xs,.cons step run,fun p m => ?_,fun k x le at_ => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact here
      · exact are p m
    · by_cases first : k = n.val
      · subst first
        exact ⟨_,List.mem_cons_self,rfl,Option.some.inj (here.symm.trans at_)⟩
      · obtain ⟨p,m,e⟩ := has k x (by omega) at_
        exact ⟨p,List.mem_cons_of_mem _ m,e⟩

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The write that puts `size` where the cache, which starts at `blob`, has the size of symbol `k`. -/
def Puts (pb : Record) (blob : Std.Usize) (k : Std.Usize) (size : Std.U32) (c : SymbolSizeCommit) : Prop :=
  ∃ symbol field, bald_input_types.SymbolId.from_usize_unchecked k = ok symbol ∧
    bald_input_cache_fingerprint.PatchBlobView.symbol_size_field_offset pb symbol = ok (some field) ∧
    c.size = size ∧ c.cache_offset.val = (blob.val + field.val) % UScalar.size .Usize

/-- **Each symbol whose size changed gets its new size, and nothing else is written.** -/
theorem commits_sound {blob : Std.Usize} {pb : Record} {fp : bald_input_fingerprint.Fingerprint} {v} (run : secs_symsize_commits blob pb fp = ok (some v)) :
    (∀ (k : Nat) old new, pb.sym_sizes.val[k]? = some old → fp.sym_sizes.val[k]? = some new → old = new ∨ ∃ c ∈ v.val, ∃ i : Std.Usize, i.val = k ∧ Puts pb blob i new c) ∧
    ∀ c ∈ v.val, ∃ (i : Std.Usize) (old new : Std.U32), pb.sym_sizes.val[i.val]? = some old ∧ fp.sym_sizes.val[i.val]? = some new ∧ old ≠ new ∧ Puts pb blob i new c := by
  obtain ⟨xs,yields,are,has⟩ := enumerated (alloc.vec.Vec.deref fp.sym_sizes) 0#usize _ rfl
  rw [show (alloc.vec.Vec.deref fp.sym_sizes).val = fp.sym_sizes.val by simp [alloc.vec.Vec.deref]] at are has
  let key : Std.Usize × Std.U32 → Bool := fun p => (pb.sym_sizes.val[p.1.val]?).any (· != p.2)
  have test : ∀ p ∈ xs, secs_symsize_commits.closure.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeShared3U32Bool.call_mut pb p = ok (key p,pb) := by
    intro p _
    obtain ⟨k,size⟩ := p
    unfold secs_symsize_commits.closure.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeShared3U32Bool.call_mut
    cases e : pb.sym_sizes.val[k.val]? <;>
      simp [key,e,core.slice.Slice.get,core.option.Option.is_some_and,alloc.vec.Vec.deref,secs_symsize_commits.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared7U32Bool.call_once]
  have kept := yields.filter secs_symsize_commits.closure.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeShared3U32Bool pb key test
  unfold secs_symsize_commits at run
  simp only [core.slice.Slice.iter,Iterator.enumerate.trait_default,Iterator.enumerate.default,Iterator.filter.default,Iterator.map.default,Iterator.collect.default,
    core.option.FromIteratorOptionVec.from_iter,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok] at run
  have called : ∀ x r, secs_symsize_commits.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared3U32OptionSymbolSizeCommit.call_mut (blob,pb) x = ok r →
      r.2 = (blob,pb) ∧ ∀ c, r.1 = some c → Puts pb blob x.1 x.2 c := by
    rintro ⟨k,size⟩ r e
    unfold secs_symsize_commits.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared3U32OptionSymbolSizeCommit.call_mut at e
    obtain ⟨symbol,named,e⟩ := PlanParts.got e
    obtain ⟨field,placed,e⟩ := PlanParts.got e
    cases field with
    | none =>
      simp [core.option.Try.branch,core.option.FromResidual.from_residual] at e
      subst e; exact ⟨rfl,by simp⟩
    | some field =>
      simp only [core.option.Try.branch,bind_ok] at e
      obtain ⟨at_,added,e⟩ := PlanParts.got e
      obtain rfl := ok_injective e
      refine ⟨rfl,fun c is => ?_⟩
      obtain rfl := Option.some.inj is
      exact ⟨symbol,field,named,placed,rfl,PlanParts.sum added (by simp)⟩
  obtain ⟨ys,e,all⟩ := collected kept secs_symsize_commits.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared3U32OptionSymbolSizeCommit (blob,pb) (fun x r h => (called x r h).1) [] run
  simp only [List.reverse_nil,List.nil_append] at e
  rw [e]
  constructor
  · intro k old new was now
    by_cases same : old = new
    · exact .inl same
    · obtain ⟨p,m,rfl,rfl⟩ := has k new (Nat.zero_le _) now
      have m : p ∈ xs.filter key := List.mem_filter.mpr ⟨m,by simp [key,was,same]⟩
      obtain ⟨c,mc,made⟩ := (related all).1 p m
      exact .inr ⟨c,mc,p.1,rfl,(called _ _ made).2 c rfl⟩
  · intro c m
    obtain ⟨p,mp,made⟩ := (related all).2 c m
    obtain ⟨mp,changed⟩ := List.mem_filter.mp mp
    cases was : pb.sym_sizes.val[p.1.val]? with
    | none => simp [key,was] at changed
    | some old => exact ⟨p.1,old,p.2,was,are p mp,by simpa [key,was] using changed,(called _ _ made).2 c rfl⟩
#print axioms commits_sound
end SymCommits
