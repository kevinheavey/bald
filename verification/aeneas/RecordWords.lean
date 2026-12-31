import FrameRecord
import RecordGroups

/-! The words that the scan of .eh_frame notes, read back as records. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open ScanRows ScanFrames FrameRecord CieSymbols ArmedRecords RecordGroups
namespace RecordWords

/-- The function and dependencies of each FDE with a global PC or a dependency. The symbols of its CIE come last. -/
inductive Named (count firstGlobal : Nat) (rs : List bald_elf_abi.Rela) : Nat → Groups → List bald_eh_frame_read.Record → List (Nat × List Nat) → Prop
  | nil {c g} : Named count firstGlobal rs c g [] []
  | cie {c start c' g g' r records out} : r.id.val = 0 → Next rs c start (fields r) →
      Next rs start c' (r.offset.val + r.bytes.val.length) →
      (∀ m, find g' m = if m = r.offset.val then find g m ++ own count rs start c' else find g m) →
      Named count firstGlobal rs c' g' records out → Named count firstGlobal rs c g (r::records) out
  | bare {c start c' g r records out} : r.id.val ≠ 0 → Next rs c start (fields r) →
      Next rs start c' (r.offset.val + r.bytes.val.length) → start = c' → Named count firstGlobal rs c' g records out → Named count firstGlobal rs c g (r::records) out
  | localOnly {c start g r f records out} : r.id.val ≠ 0 → Next rs c start (fields r) →
      Next rs start (start+1) (r.offset.val + r.bytes.val.length) → rs[start]? = some f → symbolOf f < firstGlobal →
      ((owner r).map (find g)).getD [] = [] → Named count firstGlobal rs (start+1) g records out →
      Named count firstGlobal rs c g (r::records) out
  | fde {c start c' g r f records out} : r.id.val ≠ 0 → Next rs c start (fields r) →
      Next rs start c' (r.offset.val + r.bytes.val.length) → start < c' → rs[start]? = some f →
      (firstGlobal ≤ symbolOf f ∨ start+1 < c' ∨ ((owner r).map (find g)).getD [] ≠ []) →
      Named count firstGlobal rs c' g records out →
      Named count firstGlobal rs c g (r::records) ((symbolOf f,symbols rs (start+1) c' ++ ((owner r).map (find g)).getD []) :: out)

theorem read_back {count firstGlobal : Nat} {rs : List bald_elf_abi.Rela} {c last : Nat} {g : Groups} {records : List bald_eh_frame_read.Record}
    {ws : List Nat} (walk : Walk count firstGlobal rs c g records ws last) :
    ∀ words : List Std.U32, words.map (·.val) = ws →
      ∃ out, Named count firstGlobal rs c g records out ∧ (parse words).map (fun r => (r.1.val,r.2.map (·.val))) = out ∧ Whole words := by
  induction walk with
  | nil =>
    intro words same
    rw [List.map_eq_nil_iff.mp same]
    exact ⟨[],.nil,by simp [parse],.nil⟩
  | cie zero one two finds _ ih =>
    intro words same
    obtain ⟨out,named,is⟩ := ih words same
    exact ⟨out,.cie zero one two finds named,is⟩
  | @fde c start c' last g r records ws other one two _ ih =>
    intro words same
    obtain ⟨front,rest,rfl,front_,rest_⟩ := List.map_eq_append_iff.mp same
    obtain ⟨out,named,is⟩ := ih rest rest_
    by_cases some_ : start < c'
    · have inside := two.inside
      obtain ⟨f,there⟩ : ∃ f, rs[start]? = some f := ⟨_,List.getElem?_eq_getElem (by omega)⟩
      rw [words_,there] at front_
      simp only [some_,ite_true,List.cons_append] at front_
      split at front_
      · rename_i skip
        obtain ⟨rfl,empty,local_⟩ := skip
        obtain rfl := List.map_eq_nil_iff.mp front_
        exact ⟨out,.localOnly other one two there local_ (List.length_eq_zero_iff.mp empty) named,by simpa using is⟩
      rename_i keep
      have useful : firstGlobal ≤ symbolOf f ∨ start+1 < c' ∨ ((owner r).map (find g)).getD [] ≠ [] := by
        by_contra! h
        exact keep ⟨by omega,by rw [h.2.2]; rfl, h.1⟩
      obtain ⟨a,front,rfl,a_,front_⟩ := List.map_eq_cons_iff.mp front_
      obtain ⟨b,names,rfl,b_,names_⟩ := List.map_eq_cons_iff.mp front_
      have size : b.val = names.length := by
        rw [b_,← names.length_map (f := fun x : Std.U32 => x.val),names_,List.length_append]
        congr 1
        simp only [symbols,List.length_map,List.length_take,List.length_drop]
        omega
      refine ⟨_,.fde other one two some_ there useful named,?_,.cons size is.2⟩
      rw [List.cons_append,List.cons_append,parse_cons a b names rest size,List.map_cons,is.1,a_,names_]
    · have empty : front = [] := by
        rw [words_] at front_
        split at front_ <;> simpa [some_] using front_
      subst empty
      exact ⟨out,.bare other one two (by have := two.order; omega) named,by simpa using is⟩

#print axioms read_back
end RecordWords
