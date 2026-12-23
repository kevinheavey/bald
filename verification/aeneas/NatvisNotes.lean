import RelinkArgs
import IteratorStream
import Straight

/-! A `/natvis:` file goes without a note exactly when its contents went into the key of the command line. -/
open Aeneas Aeneas.Std Result bald_relink_args
namespace NatvisNotes
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local implicit_reducible] Str

abbrev bytes (s : Std.Str) : List Std.U8 := Slice.val s

def word : List Std.U8 := [110#u8,97#u8,116#u8,118#u8,105#u8,115#u8,58#u8]

/-- `/natvis:` or `-natvis:` in any case, and the file after it. -/
def Names (arg path : Std.Str) : Prop :=
  ∃ c stem, (c = 47#u8 ∨ c = 45#u8) ∧ stem.map core.str.lowerAscii = word.map core.str.lowerAscii ∧ bytes arg = c :: stem ++ bytes path

private theorem file_named (arg p path : Std.Str) (h : natvis_file arg = ok (some (p,path))) : Names arg path := by
  unfold natvis_file at h
  simp only [core.str.Str.split_at_checked,bind_ok] at h
  split at h
  swap
  · simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h
  simp only [core.option.Try.branch,bind_ok,uncurry,core.str.Str.as_bytes,core.slice.Slice.split_first] at h
  split at h <;> rename_i head
  · simp [core.option.FromResidual.from_residual] at h
  · rename_i c stem
    simp only [Slice.from_val,core.slice.ascii.SliceU8.eq_ignore_ascii_case,lift,bind_ok] at h
    have all : bytes arg = c :: stem ++ (bytes arg).drop 8 := by
      have : (bytes arg).take 8 = c :: stem := by simpa [bytes] using head
      rw [← this,List.take_append_drop]
    have goal (c_ : c = 47#u8 ∨ c = 45#u8) (h : (if decide (stem.map core.str.lowerAscii = word.map core.str.lowerAscii) = true
        then ok (some (Str.takeBytes arg 8,Str.dropBytes arg 8)) else ok none) = ok (some (p,path))) : Names arg path := by
      split at h
      · rename_i same
        simp only [ok.injEq,Option.some.injEq,Prod.mk.injEq] at h
        refine ⟨c,stem,c_,of_decide_eq_true same,?_⟩
        rw [← h.2]
        simpa [bytes,Str.dropBytes] using all
      · simp at h
    split at h
    · exact goal (.inl rfl) h
    · exact goal (.inr rfl) h
    · simp at h

variable {σ : Type} [Foreign σ]

/-- With a key the file is recorded, otherwise nothing is. A key needs an option that is no direct input, a file in
rustc's temporary directory, and its contents. -/
theorem key_records_file (arg : Std.Str) (direct : Bool) (hashed after : alloc.vec.Vec std.path.PathBuf) (key : Option String)
    (run : normalize_natvis arg direct hashed = ok (key,after)) :
    (key = none ∧ after = hashed) ∨
    ∃ path file stem content, key.isSome ∧ direct = false ∧ Names arg path ∧ temporary_name path = ok (some stem) ∧
      contents path = ok (some content) ∧ file_path path = ok file ∧ after.val = hashed.val ++ [file] := by
  have some_or {A : Type} (r : Result (Option A)) {B : Type} (f : Option A → Result B) (b : B) (h : (r >>= f) = ok b) : ∃ a, r = ok a ∧ f a = ok b := by
    cases r <;> simp at h; exact ⟨_,rfl,h⟩
  unfold normalize_natvis at run
  cases direct with
  | true => left; simpa [eq_comm] using run
  | false =>
    simp only [Bool.false_eq_true,ite_false] at run
    obtain ⟨o,file,run⟩ := some_or _ _ _ run
    rcases o with _ | ⟨p,path⟩
    · left; simpa [core.option.Try.branch,core.option.FromResidual.from_residual,eq_comm] using run
    simp only [core.option.Try.branch,bind_ok,uncurry] at run
    obtain ⟨o,temp,run⟩ := some_or _ _ _ run
    cases o with
    | none => left; simpa [core.option.FromResidual.from_residual,eq_comm] using run
    | some stem =>
      simp only [bind_ok] at run
      obtain ⟨o,read,run⟩ := some_or _ _ _ run
      cases o with
      | none => left; simpa [core.option.FromResidual.from_residual,eq_comm] using run
      | some content =>
        simp only [bind_ok] at run
        have peel {A B : Type} (r : Result A) (f : A → Result B) (b : B) (h : (r >>= f) = ok b) : ∃ a, r = ok a ∧ f a = ok b := by
          cases r <;> simp at h; exact ⟨_,rfl,h⟩
        obtain ⟨at_,place,run⟩ := peel _ _ _ run
        obtain ⟨grown,push,run⟩ := peel _ _ _ run
        obtain ⟨s,-,run⟩ := peel _ _ _ run
        obtain ⟨k,-,run⟩ := peel _ _ _ run
        simp only [ok.injEq,Prod.mk.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        right
        refine ⟨path,at_,stem,content,rfl,rfl,file_named arg p path file,temp,read,place,?_⟩
        unfold alloc.vec.Vec.push at push
        dsimp only at push
        split at push
        · simp only [ok.injEq] at push
          subst push
          simp
        · simp at push

private theorem hashed_exact (same : std.path.PathBuf → std.path.PathBuf → Bool)
    (eqs : ∀ a b, std.path.PathBuf.Insts.CoreCmpPartialEqPathBuf.eq a b = ok (same a b)) (hashed : Slice std.path.PathBuf) (path : std.path.PathBuf) :
    was_hashed hashed path = ok (hashed.val.any fun p => same p path) := by
  obtain ⟨j,found⟩ := IteratorStream.any (core.iter.traits.iterator.IteratorSliceIter std.path.PathBuf)
    was_hashed.closure.Insts.CoreOpsFunctionFnMutTupleShared2PathBufBool path (fun p => same p path)
    (fun p => by
      change was_hashed.closure.Insts.CoreOpsFunctionFnMutTupleShared2PathBufBool.call_mut path p = _
      simp only [was_hashed.closure.Insts.CoreOpsFunctionFnMutTupleShared2PathBufBool.call_mut,eqs,bind_ok]) (IteratorStream.slice hashed)
  simp only [was_hashed,core.slice.Slice.iter,bind_ok,core.slice.iter.IteratorSliceIter.any]
  rw [found]
  simp

/-- After one more argument, a file goes without its note exactly if it did before or this argument gave its key,
for any files recorded before and any comparison of paths. -/
theorem note_left_out (same : std.path.PathBuf → std.path.PathBuf → Bool)
    (eqs : ∀ a b, std.path.PathBuf.Insts.CoreCmpPartialEqPathBuf.eq a b = ok (same a b))
    (arg : Std.Str) (direct : Bool) (hashed after : alloc.vec.Vec std.path.PathBuf) (key : Option String)
    (run : normalize_natvis arg direct hashed = ok (key,after)) (path : std.path.PathBuf) :
    ∃ before now, was_hashed (alloc.vec.Vec.deref hashed) path = ok before ∧ was_hashed (alloc.vec.Vec.deref after) path = ok now ∧
      (now = true ↔ before = true ∨ key.isSome ∧ ∃ stem file, Names arg stem ∧ file_path stem = ok file ∧ same file path = true) := by
  refine ⟨_,_,hashed_exact same eqs _ path,hashed_exact same eqs _ path,?_⟩
  simp only [alloc.vec.Vec.deref,Slice.from_val]
  rcases key_records_file arg direct hashed after key run with ⟨rfl,rfl⟩ | ⟨stem,file,_,_,some_,-,names,-,-,place,av⟩
  · simp
  · rw [av,List.any_append,Bool.or_eq_true]
    refine or_congr_right ⟨fun h => ⟨some_,stem,file,names,place,by simpa using h⟩,?_⟩
    rintro ⟨-,stem',file',names',place',yes⟩
    have : stem' = stem := by
      obtain ⟨c,n,-,nl,a⟩ := names
      obtain ⟨c',n',-,nl',a'⟩ := names'
      have l := congrArg List.length nl
      have l' := congrArg List.length nl'
      simp only [List.length_map] at l l'
      rw [a] at a'
      have := (List.append_inj a' (by simp [l,l'])).2
      exact Slice.ext _ _ this.symm
    subst this
    rw [place] at place'
    have : file = file' := by simpa using place'
    subst this
    simpa using yes

end NatvisNotes

open NatvisNotes
#print axioms key_records_file
#print axioms note_left_out
