import ElfReplaceImageDynamic
import LeFields
import YieldLoop

/-! What a patch writes into `.dynamic`, and what is there afterwards. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_image_dynamic
open PartialLoop (Gives)
set_option linter.unusedSimpArgs false
namespace DynamicTold

abbrev Write := Std.U64 × alloc.vec.Vec Std.U8

/-- The 8-byte number at `k` in a file. -/
def word (file : List Std.U8) (k : Nat) : Nat := Stub.unsigned ((file.drop k).take 8)

/-- The entries from `k` on, at most `n` of them: their places, tags and values. An entry with tag 0 ends them. -/
def table (file : List Std.U8) (k : Nat) : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | n + 1 => if word file k = 0 then [] else (k,word file k,word file (k + 8)) :: table file (k + 16) n

/-! What a patch looks tags up with: the place and the value of an entry (`dynamicGet` in
`RelrLookup` proves this of the shipped `Dynamic::get`). -/
variable {F : Type} (get : core.ops.function.Fn F Std.U64 (Option (Std.U64 × Std.U64))) (f : F)

/-- The new values: those of `told` that are there. -/
def news (told : List (Std.I64 × Option Std.U64)) : List (Std.I64 × Std.U64) := told.filterMap fun t => t.2.map (t.1,·)

/-- `w` puts the value of `t` into the entry with its tag. -/
def Puts (t : Std.I64 × Std.U64) (w : Write) : Prop :=
  ∃ e, get.call f (IScalar.hcast .U64 t.1) = ok (some e) ∧ w.1.val = e.1.val + 8 ∧ w.2.val = (core.num.U64.to_le_bytes t.2).val

private theorem put_exact {w : bald_elf_replace_elf.Writes} {k : Std.U64} {v : alloc.vec.Vec Std.U8} (some_ : v.val ≠ []) :
    Gives (bald_elf_replace_elf.Writes.put w k v) fun r => r.copies = w.copies ∧ r.bytes.val = w.bytes.val ++ [(k,v)] := by
  unfold bald_elf_replace_elf.Writes.put
  have : alloc.vec.Vec.is_empty v = ok false := by simp [alloc.vec.Vec.is_empty,some_]
  simp only [this,bind_ok,Bool.false_eq_true,ite_false]
  refine Gives.step fun r h => Gives.ret ?_
  revert h; revert r
  exact Gives.step fun u push => Gives.ret ⟨rfl,PartialLoop.pushed _ push⟩

theorem tell_exact (writes : bald_elf_replace_elf.Writes) (told : Slice (Std.I64 × Option Std.U64))
    (low : ∀ tag e, get.call f tag = ok (some e) → e.1.val + 8 < 2^64) : Gives (bald_elf_replace_image_dynamic.tell get f writes told) fun r => r.1 = .Ok () →
      r.2.copies = writes.copies ∧ ∃ ws, r.2.bytes.val = writes.bytes.val ++ ws ∧ List.Forall₂ (Puts get f) (news told.val) ws := by
  unfold bald_elf_replace_image_dynamic.tell
  refine Gives.step fun it start => ?_
  obtain rfl : (⟨told,0⟩ : core.slice.iter.Iter (Std.I64 × Option Std.U64)) = it := by
    simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter] using start
  unfold tell_loop
  refine YieldLoop.along (core.iter.traits.iterator.Iterator.Yields.ofSlice told 0) (fun i (now : bald_elf_replace_elf.Writes) => (i,now))
    (fun before now => now.copies = writes.copies ∧
      ∃ ws, now.bytes.val = writes.bytes.val ++ ws ∧ List.Forall₂ (Puts get f) (news before) ws) ?_ ?_ ⟨rfl,[],by simp,.nil⟩
  · rintro i j ⟨tag,value⟩ now before next _ ⟨copies,ws,are,puts⟩
    unfold tell_loop.body
    refine Gives.step fun r got => ?_
    obtain rfl := YieldLoop.same_value (next.symm.trans got)
    cases value with
    | none => exact Gives.ret ⟨_,rfl,copies,ws,are,by simpa [news] using puts⟩
    | some value =>
      simp only [lift,bind_ok]
      refine Gives.step fun o found => ?_
      cases o with
      | none =>
        simp only [core.option.Option.map,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_ok]
        exact Gives.ret (by simp)
      | some e =>
        have room := low _ e found
        rcases e with ⟨k,v0⟩
        have room : k.val + 8 < 2^64 := room
        simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
        obtain ⟨z,add,sum,val⟩ := Straight.plus64 k 8#u64 (by scalar_tac)
        have val : z.val = k.val + 8 := val
        obtain ⟨v,copied,same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8
          (Array.to_slice (core.num.U64.to_le_bytes value)) (fun _ _ => rfl))
        have full : v.val = (core.num.U64.to_le_bytes value).val := by change v.slice.val = _; rw [← same]; simp [Array.to_slice]
        simp only [uncurry,add,sum,bind_ok,copied]
        refine Gives.step fun after put => Gives.ret ?_
        obtain ⟨c,b⟩ := put_exact (fun none_ => by have := congrArg List.length (full.symm.trans none_); simp at this) _ put
        refine ⟨_,rfl,c.trans copies,ws ++ [(z,v)],by rw [b,are,List.append_assoc],?_⟩
        rw [show news (before ++ [(tag,some value)]) = news before ++ [(tag,value)] by simp [news]]
        exact List.rel_append puts (.cons ⟨_,found,val,full⟩ .nil)
  · rintro i j now stop ⟨copies,ws,are,puts⟩
    unfold tell_loop.body
    refine Gives.step fun r got => ?_
    obtain rfl := YieldLoop.same_value (stop.symm.trans got)
    exact Gives.ret fun _ => ⟨copies,ws,are,by simpa using puts⟩

/-- `after` is the file `before` with the writes `ws`, which do not meet. -/
def Stored (before after : List Std.U8) (ws : List Write) : Prop :=
  (∀ w ∈ ws, (after.drop w.1.val).take w.2.val.length = w.2.val) ∧
  ∀ i, (∀ w ∈ ws, ¬ (w.1.val ≤ i ∧ i < w.1.val + w.2.val.length)) → after[i]? = before[i]?

/-- What the entry `r` says after the patch. -/
def new (told : List (Std.I64 × Std.U64)) (r : Nat × Nat × Nat) : Nat × Nat × Nat :=
  match told.find? fun t => (IScalar.hcast .U64 t.1 : Std.U64).val = r.2.1 with
  | some t => (r.1,r.2.1,t.2.val)
  | none => r

private theorem same_word {f g : List Std.U8} {k : Nat} (h : ∀ i, k ≤ i → i < k + 8 → g[i]? = f[i]?) : word g k = word f k := by
  unfold word; congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take,List.getElem?_drop]
  split
  · exact h _ (by omega) (by omega)
  · rfl

private theorem rows {f : List Std.U8} {k n : Nat} : ∀ r ∈ table f k n, (∃ j, r.1 = k + 16 * j) ∧ r.2.1 = word f r.1 ∧ r.2.2 = word f (r.1 + 8) := by
  induction n generalizing k with
  | zero => simp [table]
  | succ n ih =>
    unfold table; split
    · simp
    · intro r m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨⟨0,rfl⟩,rfl,rfl⟩
      · obtain ⟨⟨j,a⟩,b⟩ := ih r m; exact ⟨⟨j+1,by omega⟩,b⟩

private theorem revalued {f g : List Std.U8} {k n : Nat} (tags : ∀ j, word g (k + 16 * j) = word f (k + 16 * j)) :
    table g k n = (table f k n).map fun r => (r.1,r.2.1,word g (r.1 + 8)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have here := tags 0
    simp only [Nat.mul_zero,Nat.add_zero] at here
    unfold table; rw [here]; split
    · rfl
    · rw [ih fun j => by have := tags (j+1); rwa [show k + 16 * (j+1) = k + 16 + 16 * j by omega] at this]; rfl

/-- **`.dynamic` after a patch.** The file after the patch has what `tell` writes. Then its table has the same entries as before, and each
says its new value if there is one for its tag, and its old value if not. (`get` finds entries of the table, and no two have a tag that
gets a new value.) -/
theorem follows {before after : List Std.U8} {offset n : Nat} {told : List (Std.I64 × Std.U64)} {ws : List Write}
    (finds : ∀ tag e, get.call f tag = ok (some e) → (e.1.val,tag.val,e.2.val) ∈ table before offset n) (puts : List.Forall₂ (Puts get f) told ws)
    (stored : Stored before after ws)
    (one : ∀ t ∈ told, ∀ r ∈ table before offset n, ∀ q ∈ table before offset n,
      r.2.1 = (IScalar.hcast .U64 t.1 : Std.U64).val → q.2.1 = (IScalar.hcast .U64 t.1 : Std.U64).val → r = q) :
    table after offset n = (table before offset n).map (new told) := by
  have at_ : ∀ t w, (t,w) ∈ told.zip ws → Puts get f t w := fun t w m => (List.forall₂_iff_zip.mp puts).2 m
  have left : ∀ w ∈ ws, ∃ t, (t,w) ∈ told.zip ws := by
    intro w m
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp m
    have := puts.length_eq
    exact ⟨told[i],List.mem_iff_getElem.mpr ⟨i,by simp; omega,by simp⟩⟩
  -- Each write is the value of a row.
  have place : ∀ w ∈ ws, ∃ j, w.1.val = offset + 16 * j + 8 ∧ w.2.val.length = 8 := by
    intro w m
    obtain ⟨t,m⟩ := left w m
    obtain ⟨e,g,p,b⟩ := at_ t w m
    obtain ⟨⟨j,h⟩,_⟩ := rows _ (finds _ _ g)
    have h : e.1.val = offset + 16 * j := h
    exact ⟨j,by omega,by rw [b]; simp⟩
  rw [revalued (f := before) fun j => same_word fun i lo hi => stored.2 i fun w m c => by
    obtain ⟨j',p,l⟩ := place w m; omega]
  apply List.map_congr_left
  intro r m
  obtain ⟨⟨j,start⟩,tagged,value⟩ := rows r m
  unfold new
  split
  · rename_i t g
    have tm := List.mem_of_find?_eq_some g
    have tag := List.find?_some g
    have tag := of_decide_eq_true tag
    obtain ⟨w,wm⟩ : ∃ w, (t,w) ∈ told.zip ws := by
      obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp tm
      have := puts.length_eq
      exact ⟨ws[i],List.mem_iff_getElem.mpr ⟨i,by simp; omega,by simp⟩⟩
    obtain ⟨e,g',p,b⟩ := at_ t w wm
    have eq := one t tm r m _ (finds _ _ g') tag.symm rfl
    have here : r.1 = e.1.val := congrArg Prod.fst eq
    have bytes := stored.1 w (List.of_mem_zip wm).2
    rw [b,p,← here] at bytes
    congr 2
    unfold word
    rw [show (core.num.U64.to_le_bytes t.2).val.length = 8 by simp] at bytes
    rw [bytes]; exact LeFields.value64 _
  · rename_i no
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change word after (r.1 + 8) = _
    rw [value]
    refine same_word fun i lo hi => stored.2 i fun w wm c => ?_
    obtain ⟨t,m'⟩ := left w wm
    obtain ⟨e,g,p,b⟩ := at_ t w m'
    obtain ⟨⟨j',s'⟩,tag',_⟩ := rows _ (finds _ _ g)
    obtain ⟨_,_,l⟩ := place w wm
    have s' : e.1.val = offset + 16 * j' := s'
    have eq : e.1.val = r.1 := by omega
    have tag' : (IScalar.hcast .U64 t.1 : Std.U64).val = word before e.1.val := tag'
    exact List.find?_eq_none.mp no t (List.of_mem_zip m').1 (by rw [tag',eq,← tagged]; simp)

#print axioms tell_exact
#print axioms follows
end DynamicTold
