import PeWeakClaim
import PeWeakExample
import PeLinkChosenExample

/-! The two files of `PeWeakExample` as the Lean linker loads them for LINK. For the name `n` its table has the second file's weak definition, which stands for
`b`, and so does Bald's. -/
open Aeneas Aeneas.Std Result bald_pe_weak
open PeLink PeLink.Meaning
open PeWeakRust PeWeakExample
open PeLinkChosenExample.Twice
namespace PeWeakClaimExample

theorem spelled_n : PeParts.spelled n1.name.val = "n" := by rw [n1,bytes,Slice.from_val]; decide
theorem seen1 : seen n1 = some "a" := by simp [seen]
theorem seen2 : seen n2 = some "b" := by
  have ne : n2.fallback ≠ n1.fallback := fun e => by have := congrArg (fun s : Bytes => s.val) e; simp [n1,n2,bytes] at this
  simp [seen,ne]
theorem spelt_ : ∀ x, ∀ m, seen x = some m → PeParts.spelled x.fallback.val = m := by
  intro x m h
  unfold seen at h
  split at h
  · rename_i e; cases h; rw [e]; simp only [n1,bytes,Slice.from_val]; decide
  · split at h
    · rename_i e; cases h; rw [e]; simp only [n2,bytes,Slice.from_val]; decide
    · cases h

/-- Neither fallback is an absolute zero. -/
theorem no_zero (x : Alias) (at_ : Slice.index_usize objects x.object = ok object) : ¬Zero objects x := by
  rintro ⟨t,run,abs,_⟩
  simp [PeWeakRust.target,at_,bald_coff_types.SymbolId.index] at run
  subst run
  simp [symbol,bald_coff_types.IMAGE_SYM_ABSOLUTE] at abs

theorem silent {r : Resolved} (files : r.files = #[.object first,.object second]) (own : r.own = false) : r.Silent "n" := by
  refine ⟨fun g mem => ?_,fun h => by rw [own] at h; cases h⟩
  rw [files] at mem
  simp only [List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  all_goals
    intro k s hs _ _
    match k with
    | 0 | 1 => cases hs; exact .inl rfl
    | _+2 => simp [first,second] at hs

/-- The two aliases are the weak definitions of the files. -/
theorem told {r : Resolved} (files : r.files = #[.object first,.object second]) : List.Forall₂ (Tells objects seen) [n1,n2] (r.weaksOf "n") := by
  have list : r.weaksOf "n" = [(0,⟨"n",0,.fallback (some "a") false 4⟩),(1,⟨"n",0,.fallback (some "b") false 3⟩)] := by
    simp [Resolved.weaksOf,files,Loaded.weaksOf,ObjectFile.weaksOf,ObjectFile.weakAt,ObjectFile.stand,first,second,PeLinkChosenExample.Twice.n,PeLinkChosenExample.Twice.n',a,b,Symbol.isGlobal,
      List.range_succ,List.zipIdx_cons]
  rw [list]
  exact .cons (by simp [Tells,claimed,seen1,no_zero n1 (indexed (by decide))]; rfl) (.cons (by simp [Tells,claimed,seen2,no_zero n2 (indexed (by decide))]; rfl) .nil)

/-- **Bald's row for `n` is the one that counts in the link.** -/
theorem counts (par : bald_par.Par) : ∃ (r : Resolved) (s : bald_pe_weak.Selection), bald_pe_weak.Selection.insert_groups false start par objects groups false records = ok s ∧
    find s.names n1.name = some n2.fallback ∧ ∃ f k o y z w, Weakly r "n" "b" f k o y z w := by
  obtain ⟨r1,r,ran1,ran,files,own,lax,weaks,chosen⟩ := loaded
  obtain ⟨s,run,row⟩ := agreed par
  let T : Lookup := ⟨fun _ => none,fun m => if m = "n" then some "b" else none,fun _ => false,fun _ => none⟩
  have built : r.Built := .load (.load (.start false .alias) ran1) ran
  have rows := weak_table (r := r) (known := (· = "n")) (T := T) (seen := seen) rfl ⟨code_is,.inl rfl⟩ (empty_kept rfl rfl rfl rfl (by simp [start])) (thins par)
    (fun a _ o e => (ok_injective e).symm) run (by rw [weaks]; exact ⟨rfl,rfl,rfl⟩) spelt_ built lax
    (fun N m h => by
      simp only [T] at h
      split at h
      · next e => subst e; cases h; exact ⟨n1.name,n2.fallback,spelled_n,row,by simp only [n2,bytes,Slice.from_val]; decide⟩
      · cases h)
    (fun k v _ _ is => by
      have same : k = n1.name := (Slice.eq_iff _ _).mpr (SpelledOrder.spelled_inj (is.trans spelled_n.symm))
      subst same
      exact ⟨fun h => (by rw [weaks] at h; cases h),by rw [spelled_n]; exact silent files own,by rw [spelled_n,heard_n]; exact told files,_,"b",false,3,
        by rw [spelled_n]; exact chosen,rfl⟩)
  obtain ⟨f,k,o,y,z,w,h⟩ := rows "n" "b" rfl rfl rfl
  exact ⟨r,s,run,row,f,k,o,y,z,w,h⟩

#print axioms counts
end PeWeakClaimExample
