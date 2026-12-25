import ShardNames
import ParLaws

/-! The steps of `finish_merge_dedup` from the shards of every name to the finished rows: `place_shards` gives each name
the output section of its number, and `rebase_table` moves every row of a table. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open bald_layout_bin_merge_names bald_layout_merge_types

private theorem same {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- This is what `names_of_placed` and `finished_of_rebase` need of the names, the sections and the bases. -/
theorem place_shards_sound {shards : Std.Usize} (all : Slice bald_layout_bin_merge_dedup.ShardDedup) (osec : Slice OutputSectionId) (sections : Slice OutputSection)
    (behind : alloc.vec.Vec (OutputSectionId × Std.U64 × Std.U64)) (enough : shards.val ≤ all.val.length)
    (few : behind.val.length + sections.val.length < Std.Usize.max) (small : sections.val.length < 2^32) (short : osec.val.length < 2^32)
    (inside : ∀ o ∈ osec.val, o.val < sections.val.length)
    (apart : ∀ (i j : Nat) (a b : OutputSectionId), osec.val[i]? = some a → osec.val[j]? = some b → a.val = b.val → i = j)
    (wide : ∀ s ∈ all.val, s.sizes.val.length = osec.val.length ∧ s.aligns.val.length = osec.val.length)
    (pow : ∀ s ∈ all.val, ∀ a ∈ s.aligns.val, ∃ k, max a.val 1 = 2^k)
    (room : ∀ (i : Nat) (o : OutputSectionId) (sec : OutputSection) (regions : Array Region shards), osec.val[i]? = some o →
      sections.val[o.val]? = some sec → OfShards all.val i regions → sec.size.val + need regions.val 0 < 2^63) :
    Ends (place_shards shards all osec sections behind) fun r => ∀ places, r.1 = .Ok places →
      (∀ (i : Nat) (o : OutputSectionId), osec.val[i]? = some o → ∃ id : MergeNameId, id.val = i ∧ places.name_of_output.val[o.val]? = some (some id)) ∧
      ∀ (x : Nat) (id : MergeNameId) (sec : OutputSection), places.name_of_output.val[x]? = some (some id) → sections.val[x]? = some sec →
        PlacedName all.val id.val sec (r.2.1.val[x]?) (places.shard_base.val[id.val]?) := by
  have len : (Slice.len sections).val = sections.val.length := by simp
  unfold place_shards
  refine Ends.step (names_ends osec (Slice.len sections) short (by rw [len]; exact inside) apart) fun names ⟨count,named,back_⟩ => ?_
  rw [len] at count
  obtain ⟨bases,run,bases_,_⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneArray shards core.clone.CloneU64) (Array.repeat shards 0#u64) (Slice.len osec) (by
    obtain ⟨c,run,eq⟩ := Straight.result (core.array.CloneArray.clone_spec core.clone.CloneU64 (Array.repeat shards 0#u64) (by simp))
    show core.array.CloneArray.clone _ _ = _
    rw [run,← eq]))
  simp only [run,bind_ok,lift,alloc.vec.Vec.deref_mut,uncurry]
  have names_ : (alloc.vec.Vec.deref names).val = names.val := by simp [alloc.vec.Vec.deref]
  have bases_ : bases.slice.val.length = osec.val.length := by
    have : bases.slice.val = bases.val := rfl
    rw [this,bases_]; simp
  have at_ {x : Nat} {id : MergeNameId} (h : (alloc.vec.Vec.deref names).val[x]? = some (some id)) : ∃ o, osec.val[id.val]? = some o ∧ o.val = x := back_ x id (names_ ▸ h)
  refine Ends.step (place_names_ends all (alloc.vec.Vec.deref names) sections bases.slice behind enough (by rw [names_]; omega) (by rw [names_]; omega) (by rw [names_]; omega)
    (fun x id h => by
      obtain ⟨o,ho,_⟩ := at_ h
      have lt := (List.getElem?_eq_some_iff.mp ho).1
      exact ⟨by rw [bases_]; exact lt,fun s ms => ⟨by rw [(wide s ms).1]; exact lt,by rw [(wide s ms).2]; exact lt⟩⟩)
    (fun x y a b ha hb eq => by
      obtain ⟨o,ho,rfl⟩ := at_ ha
      obtain ⟨p,hp,rfl⟩ := at_ hb
      rw [eq,hp] at ho
      cases ho
      rfl) pow
    (fun x id sec regions h hs of_ => by
      obtain ⟨o,ho,rfl⟩ := at_ h
      exact room _ o sec regions ho hs of_)) fun r placed => ?_
  obtain ⟨o,sections1,bases1,behind1⟩ := r
  dsimp only at placed ⊢
  cases o with
  | some _ => exact Ends.ret fun _ no => by cases no
  | none =>
    refine Ends.ret fun places eq => ?_
    cases eq
    exact ⟨named,fun x id sec h hs => placed rfl x id sec (names_ ▸ h) hs⟩

theorem each_row {shards : Std.Usize} (bases : Array Std.U32 shards) : ∀ (rows : List MergeFrag),
    (∀ row ∈ rows, ∃ base : Std.U32, bases.val[row.shard.val]? = some base ∧ row.out_off.val + base.val < 2^32) →
    ∃ out : List MergeFrag, bald_par.each (fun row => rebase row bases) rows = ok out ∧ out.length = rows.length ∧ ∀ (k : Nat) (row : MergeFrag), rows[k]? = some row →
      ∃ new, out[k]? = some new ∧ rebase row bases = ok new
  | [], _ => ⟨[],rfl,rfl,fun k row no => by simp at no⟩
  | row :: rows, fits => by
    obtain ⟨out,run,len,all_⟩ := each_row bases rows fun r mr => fits r (List.mem_cons_of_mem _ mr)
    obtain ⟨base,at_,room⟩ := fits row (List.mem_cons_self ..)
    obtain ⟨new,ran,_⟩ := rebase_ends row bases base at_ room
    refine ⟨new :: out,by simp only [bald_par.each,ran,run,bind_ok],by simp [len],fun k r h => ?_⟩
    cases k with
    | zero => cases h; exact ⟨new,rfl,ran⟩
    | succ k => exact all_ k r (by simpa using h)

/-- However the rows are shared among threads, `rebase` moves each of them once. -/
theorem rebase_table_sound {shards : Std.Usize} (par : bald_par.Par) (frags : Slice MergeFrag) (bases : Array Std.U32 shards)
    (fits : ∀ row ∈ frags.val, ∃ base : Std.U32, bases.val[row.shard.val]? = some base ∧ row.out_off.val + base.val < 2^32) :
    Ends (rebase_table par frags bases) fun r => r.val.length = frags.val.length ∧ ∀ (k : Nat) (row : MergeFrag), frags.val[k]? = some row →
      ∃ new, r.val[k]? = some new ∧ rebase row bases = ok new := by
  obtain ⟨out,run,len,all_⟩ := each_row bases frags.val fits
  obtain ⟨after,put,slice_⟩ := ParLaws.lends_iter_mut par frags out len
  have items : ParLaws.Gives (rayon.iter.len.MinLen.Insts.RayonIterParallelIterator (rayon.slice.IterMut.Insts.RayonIterIndexedParallelIteratorMutT MergeFrag))
      (⟨⟨par,frags⟩⟩ : rayon.iter.len.MinLen (rayon.slice.IterMut MergeFrag)) frags.val := ParLaws.gives_iter_mut par frags
  have ran := ParLaws.for_each_ok (fn := rebase_table.closure.Insts.CoreOpsFunctionFnTupleMut3MergeFragTuple shards) (after := ⟨after⟩) bases items run (by
    show (do let base ← bald_par.Lends.put (⟨par,frags⟩ : rayon.slice.IterMut MergeFrag) out; ok (⟨base⟩ : rayon.iter.len.MinLen (rayon.slice.IterMut MergeFrag))) = _
    rw [put]; simp)
  unfold rebase_table
  refine Ends.step (mid := fun p => p = (⟨par,frags⟩,rayon.slice.IterMut.slice)) ⟨_,by
    simp only [bald_par.Par.iter_mut,rayon.iter.IntoParallelRefMutIterator.Blanket,MutDataSlice.Insts.RayonIterIntoParallelIteratorIterMutMutDataT,bind_ok]
    rfl,rfl⟩ fun _ eq => ?_
  subst eq
  dsimp only [uncurry]
  refine Ends.step (mid := fun _ => True) ⟨_,Straight.shl _ _ ⟨by decide,by
    have : (UScalarTy.Usize).numBits = System.Platform.numBits := rfl
    rcases System.Platform.numBits_eq with h | h <;> rw [this,h] <;> decide⟩,trivial⟩ fun _ _ => ?_
  refine Ends.step (mid := fun p => p = (⟨⟨par,frags⟩⟩,rayon.iter.len.MinLen.base)) ⟨_,rfl,rfl⟩ fun _ eq => ?_
  subst eq
  dsimp only [uncurry]
  refine Ends.step (mid := fun m => m = ⟨after⟩) ⟨_,ran,rfl⟩ fun _ eq => ?_
  subst eq
  refine Ends.ret ?_
  dsimp only
  rw [slice_]
  exact ⟨len,all_⟩

#print axioms place_shards_sound
#print axioms rebase_table_sound
end bald_layout_bin_merge_finish
