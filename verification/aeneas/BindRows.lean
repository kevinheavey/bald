import SymbolWinner
import LinkReferenceNameRows

/-! From the symbols that Bald walks over to the definitions that the reference reads. Bald takes its files in the order of
the command, the reference in the order of loading. File by file, both have the same definitions of a name. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open LinkResolve (Defn unmasked ordinaryDefs requests)
open LinkReference.Selector (rows)
variable {σ : Type} [Foreign σ]

/-- What both linkers know about one name. `visits` has the symbols of each file that Bald walks over, by the number that
the reference gives to the file, and `defs` what the reference reads there. `files` is the order of loading. -/
structure FileByFile (os : List (Visit σ)) (ds : List Defn) (k : Nat) (row : Visit σ → Defn) (slots files : List Nat)
    (visits : Nat → List (Visit σ)) (defs : Nat → List Defn) : Prop where
  bald : os = slots.flatMap visits
  reference : (ds.filter fun d => d.key == k) = files.flatMap defs
  /-- Bald does not have the object with the note for a build ID, which defines nothing. -/
  all : ∃ rest, files.Perm (slots ++ rest) ∧ ∀ n ∈ rest, visits n = []
  once : files.Nodup
  same : ∀ n ∈ files, defs n = ((visits n).filter fun o => o.live).map row
  /-- The reference marks COMMON symbols, and copies the fields of each symbol. -/
  common : ∀ o ∈ os, (row o).common.isSome = (o.sym.st_shndx.val == 0xfff2)
  size : ∀ o ∈ os, (row o).size = o.sym.st_size.val
  value : ∀ o ∈ os, (row o).value = o.sym.st_value.val
  binding : ∀ o ∈ os, (row o).weak = (o.sym.st_info.val / 16 == 2)

private theorem kind (o : Visit σ) : (o.weak || o.strong) = (o.live && !(o.sym.st_shndx.val == 0xfff2)) := by
  simp only [Visit.weak,Visit.strong,bne]
  cases o.live <;> cases (o.sym.st_shndx.val == 0xfff2) <;> cases (o.sym.st_info.val / 16 == 2) <;> rfl

variable {os : List (Visit σ)} {ds : List Defn} {k : Nat} {row : Visit σ → Defn} {slots files : List Nat}
  {visits : Nat → List (Visit σ)} {defs : Nat → List Defn}

private theorem known (h : FileByFile os ds k row slots files visits defs) {n o} (at_ : n ∈ files) (mem : o ∈ visits n) : o ∈ os := by
  obtain ⟨rest,perm,empty⟩ := h.all
  rcases List.mem_append.mp (perm.mem_iff.mp at_) with m | m
  · rw [h.bald]; exact List.mem_flatMap.mpr ⟨n,m,mem⟩
  · rw [empty n m] at mem; cases mem

/-- The symbols of a kind, in the order of loading. -/
private theorem sorted (h : FileByFile os ds k row slots files visits defs) (p : Visit σ → Bool) :
    ((files.flatMap visits).filter p).Perm (os.filter p) := by
  obtain ⟨rest,perm,empty⟩ := h.all
  refine List.Perm.filter _ ((perm.flatMap_right _).trans ?_)
  rw [List.flatMap_append,h.bald,List.flatMap_eq_nil_iff.mpr empty,List.append_nil]

private theorem kept (h : FileByFile os ds k row slots files visits defs) (q : Defn → Bool) (p : Visit σ → Bool)
    (alike : ∀ o ∈ os, (o.live && q (row o)) = p o) :
    (ds.filter fun d => d.key == k).filter q = ((files.flatMap visits).filter p).map row := by
  rw [h.reference,List.filter_flatMap,List.filter_flatMap,List.map_flatMap]
  refine List.flatMap_congr fun n m => ?_
  rw [h.same n m,List.filter_map,List.filter_filter]
  congr 1
  refine List.filter_congr fun o here => ?_
  rw [← alike o (known h m here),Bool.and_comm]; rfl

/-- So the lists agree as `winner_exact` needs it, if `turn` follows the order of loading. -/
theorem FileByFile.lists (h : FileByFile os ds k row slots files visits defs) {turn : Visit σ → Nat}
    (turns : (files.flatMap visits).Pairwise fun a b => turn a < turn b) : Lists turn row os ds k := by
  have commons : (requests ds k) = ((files.flatMap visits).filter (·.tentative)).map row := by
    rw [← kept h (fun d => d.common.isSome) _ fun o m => by rw [h.common o m]; rfl,requests,List.filter_filter]
  refine ⟨⟨(files.flatMap visits).filter fun o => o.weak || o.strong,sorted h _,turns.filter _,?_⟩,?_,?_,h.binding⟩
  · rw [← kept h (fun d => d.common.isNone) _ fun o m => by
      rw [kind,← h.common o m]; cases (row o).common <;> rfl]
    simp only [rows,ordinaryDefs,List.filter_filter,Bool.and_comm]
  · rw [commons,List.map_map]
    refine ((sorted h _).map _).trans (List.Perm.of_eq (List.map_congr_left fun o m => ?_))
    exact h.size o (List.mem_filter.mp m).1
  · rw [commons,List.map_map]
    refine ((sorted h _).map _).trans (List.Perm.of_eq (List.map_congr_left fun o m => ?_))
    exact h.value o (List.mem_filter.mp m).1

#print axioms FileByFile.lists
end bald_resolve_walk
