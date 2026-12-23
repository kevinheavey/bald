import LayoutBinChunks
import Straight

/-! The section type of a run of same-named input sections, and which run a section joins. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_chunks
open bald_layout_bin_names (FoldedSection)
namespace ChunkTypes

def progbits : Std.U32 := 1#u32
def note : Std.U32 := 7#u32
def nobits : Std.U32 := 8#u32

/-- The type of an output section of type `a` after a section of type `b`. LLD makes any mixture PROGBITS. GNU ld keeps the
first type that has contents. -/
def merged (lld : Bool) (a b : Std.U32) : Std.U32 := if a = b then a else if lld then progbits else if a = nobits then b else a

theorem merge_exact (look : lookup.ChunkLookup) (c : Chunk) (s : FoldedSection) :
    look.merge_type c s = ok { c with sh_type := merged look.lld c.sh_type s.sh_type } := by
  obtain ⟨n,t⟩ := s
  unfold lookup.ChunkLookup.merge_type merged
  simp only [FoldedSection.parts,bind_ok]
  by_cases e : c.sh_type = t
  · subst e; simp
  · cases look.lld <;> by_cases z : c.sh_type = nobits <;> simp_all [progbits,nobits,bald_elf_types.SHT_PROGBITS,bald_elf_types.SHT_NOBITS]

private theorem assoc (lld : Bool) (a b c : Std.U32) : merged lld (merged lld a b) c = merged lld a (merged lld b c) := by
  unfold merged
  cases lld <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> split_ifs <;> simp_all

/-- Sections can first be merged into a run of their own: the output gets the type that it gets from them one by one. -/
theorem grouping (lld : Bool) (first : Std.U32) (before : List Std.U32) (head : Std.U32) (run : List Std.U32) :
    (before ++ head :: run).foldl (merged lld) first = merged lld (before.foldl (merged lld) first) (run.foldl (merged lld) head) := by
  rw [List.foldl_append,List.foldl_cons]
  generalize before.foldl (merged lld) first = a
  induction run generalizing head with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,List.foldl_cons,assoc]; exact ih _

/-- With LLD, sections of one type give that type, and any others PROGBITS. -/
theorem uniform (first : Std.U32) (rest : List Std.U32) :
    rest.foldl (merged true) first = if ∀ t ∈ rest, t = first then first else progbits := by
  induction rest generalizing first with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    by_cases e : first = x
    · subst e; simp [merged]
    · have no : ¬ ∀ t ∈ x :: xs, t = first := fun all => e (all x (by simp)).symm
      simp only [no,ite_false,merged,e,ite_true]
      split <;> rfl

/-- Whether two sections of one name share an output section, by their flags and types. -/
def together (lld : Bool) (f : Std.U64) (t : Std.U32) (g : Std.U64) (u : Std.U32) : Bool :=
  if lld then decide (t = note ↔ u = note)
  else decide ((f ^^^ g) &&& 0x81000002#u64 = 0#u64 ∧ (t = note ↔ u = note) ∧ (t = nobits ↔ u = nobits))

private theorem prefixes (a b : Slice Std.U8) : ∃ r, bald_layout_bin_names.section_prefix a b = ok r := by
  unfold bald_layout_bin_names.section_prefix
  simp only [core.slice.cmp.PartialEqSlice.eq_u8,core.slice.Slice.starts_with_u8,bind_ok]
  split
  · exact ⟨_,rfl⟩
  · split
    · rename_i longer
      split
      · obtain ⟨x,run,_⟩ := Straight.result (Slice.index_usize_spec a (Slice.len b) longer)
        exact ⟨_,by simp only [run,bind_ok]; rfl⟩
      · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩

/-- The type that a folded section gets: a legacy constructor list becomes an array, which is neither a note nor empty. -/
theorem classified {I : Type} (input : core.ops.function.FnOnce I Unit (Slice Std.U8)) (i : I) (text : Slice Std.U8)
    (known : input.call_once i () = ok text) (key : Slice Std.U8) (t : Std.U32) (fold : Bool) :
    ∃ s, FoldedSection.classify input key i t fold = ok s ∧ s.name = key ∧
      (s.sh_type = t ∨ fold = true ∧ t = progbits ∧ (s.sh_type = 14#u32 ∨ s.sh_type = 15#u32)) := by
  have same : ∃ s : FoldedSection, ok (⟨key,t⟩ : FoldedSection) = ok s ∧ s.name = key ∧
      (s.sh_type = t ∨ fold = true ∧ t = progbits ∧ (s.sh_type = 14#u32 ∨ s.sh_type = 15#u32)) := ⟨_,rfl,rfl,.inl rfl⟩
  unfold FoldedSection.classify
  split
  · rename_i folds
    split
    · exact same
    · rename_i plain
      have plain : t = progbits := by
        by_contra other
        exact plain (by simpa [bald_elf_types.SHT_PROGBITS,progbits] using other)
      split
      · rename_i long
        have long : key.val.length = 11 := by simpa using congrArg UScalar.val long
        have fold_to (legacy : Slice Std.U8) (array : Std.U32) (is : array = 14#u32 ∨ array = 15#u32) :
            ∃ s : FoldedSection, (do
              let s ← input.call_once i ()
              let b ← bald_layout_bin_names.section_prefix s legacy
              if b then ok (⟨key, array⟩ : FoldedSection) else ok ⟨key, t⟩) = ok s ∧
              s.name = key ∧ (s.sh_type = t ∨ fold = true ∧ t = progbits ∧ (s.sh_type = 14#u32 ∨ s.sh_type = 15#u32)) := by
          obtain ⟨b,run⟩ := prefixes text legacy
          simp only [known,bind_ok,run]
          cases b
          · exact same
          · exact ⟨_,rfl,rfl,.inr ⟨folds,plain,is⟩⟩
        obtain ⟨m,first,_⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec key
          (Array.to_slice (Array.make 11#usize [46#u8,105#u8,110#u8,105#u8,116#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8]))
          11#usize (by simp [Slice.length,long]) (by simp))
        simp only [lift,bind_ok,first]
        split
        · exact fold_to _ _ (.inl (by simp [bald_elf_types.SHT_INIT_ARRAY]))
        · obtain ⟨m,second,_⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec key
            (Array.to_slice (Array.make 11#usize [46#u8,102#u8,105#u8,110#u8,105#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8]))
            11#usize (by simp [Slice.length,long]) (by simp))
          simp only [second,bind_ok]
          split
          · exact fold_to _ _ (.inr (by simp [bald_elf_types.SHT_FINI_ARRAY]))
          · exact same
      · exact same
  · exact same

open Classical in
theorem ranks (a b : bald_layout_bin_script.ContribRank) :
    bald_layout_bin_script.ContribRank.Insts.CoreCmpPartialEqContribRank.eq a b = ok (decide (a = b)) := by
  have inner (x y : core.num.nonzero.NonZero Std.U32 core.num.niche_types.NonZeroU32Inner) :
      (core.num.nonzero.ZeroablePrimitiveU32.fromInner x.inner = core.num.nonzero.ZeroablePrimitiveU32.fromInner y.inner) ↔ x = y := by
    obtain ⟨⟨x,hx⟩⟩ := x
    obtain ⟨⟨y,hy⟩⟩ := y
    simp
  unfold bald_layout_bin_script.ContribRank.Insts.CoreCmpPartialEqContribRank.eq
  cases a <;> cases b <;> simp [core.option.PartialEqOption.eq,core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq,inner]

private theorem compatible_exact (f : Std.U64) (t : Std.U32) (g : Std.U64) (u : Std.U32) :
    bald_layout_section_init.compatible f t g u = ok (together false f t g u) := by
  have mask : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
    simp only [bald_elf_types.SHF_ALLOC]
    rw [Straight.shl _ _ (by decide)]
    rfl
  have bits : (2#u64 ||| bald_elf_types.SHF_EXCLUDE) ||| 16777216#u64 = 0x81000002#u64 := by
    simp only [bald_elf_types.SHF_EXCLUDE]; rfl
  unfold bald_layout_section_init.compatible together
  simp only [lift,bind_ok,mask,bits]
  by_cases a : (f ^^^ g) &&& 0x81000002#u64 = 0#u64
  · by_cases b : t = u
    · subst b; simp [a]
    · by_cases c : (t = note) = (u = note) <;> simp_all [bald_elf_types.SHT_NOTE,bald_elf_types.SHT_NOBITS,note,nobits]
  · simp [a]

set_option linter.unusedSimpArgs false in
open Classical in
/-- A section joins the first run of its name, the script rule that placed it and a compatible type. -/
theorem found (look : lookup.ChunkLookup) (chunks : Slice Chunk) (key : Slice Std.U8) (t : Std.U32)
    (rank : bald_layout_bin_script.ContribRank) (flags : Std.U64) : ∃ r, look.first_match chunks key t rank flags = ok r ∧
      r.map (·.val) = chunks.val.findIdx? fun c =>
        decide (c.name = key) && !c.continued && decide (c.rank = rank) && together look.lld c.first_flags c.sh_type flags t := by
  let key_ : Chunk → Bool := fun c => decide (c.name = key) && !c.continued && decide (c.rank = rank) && together look.lld c.first_flags c.sh_type flags t
  let p : lookup.ChunkLookup.first_match.closure := (key,rank,look,t,flags)
  have flip (a b : Prop) [Decidable a] [Decidable b] [Decidable (a = b)] : decide (a = b) = decide (a ↔ b) := by
    by_cases a <;> by_cases b <;> simp_all
  have pure : ∀ c : Chunk, lookup.ChunkLookup.first_match.closure.Insts.CoreOpsFunctionFnMutTupleShared3ChunkBool.call_mut p c =
      ok (key_ c,p) := by
    intro c
    have opened : lookup.ChunkLookup.first_match.closure.Insts.CoreOpsFunctionFnMutTupleShared3ChunkBool.call_mut p c =
        (lookup.same_name c.name key >>= fun b => if b then if c.continued then ok (false,p) else
          bald_layout_bin_script.ContribRank.Insts.CoreCmpPartialEqContribRank.eq c.rank rank >>= fun b => if b then
            if look.lld then ok (decide ((c.sh_type = bald_elf_types.SHT_NOTE) = (t = bald_elf_types.SHT_NOTE)),p)
            else bald_layout_section_init.compatible c.first_flags c.sh_type flags t >>= fun b => ok (b,p)
          else ok (false,p)
        else ok (false,p)) := rfl
    rw [opened]
    simp only [lookup.same_name,ranks,compatible_exact,key_]
    by_cases a : c.name = key <;> cases n : c.continued <;> by_cases b : c.rank = rank <;> cases l : look.lld <;>
      simp only [a,b,l,n,Bool.not_true,Bool.not_false,Bool.and_true,together,note,bald_elf_types.SHT_NOTE,flip,decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true,
        bind_tc_ok,Bool.true_and,Bool.false_and,Bool.and_false]; congr!
  unfold lookup.ChunkLookup.first_match
  have run := core.slice.iter.IteratorSliceIter.position_eq
    lookup.ChunkLookup.first_match.closure.Insts.CoreOpsFunctionFnMutTupleShared3ChunkBool p key_ pure chunks
  simp only [core.slice.Slice.iter,bind_ok]
  rw [show core.slice.iter.IteratorSliceIter.position _ _ _ = _ from run]
  rw [show (fun c : Chunk => decide (c.name = key) && !c.continued && decide (c.rank = rank) && together look.lld c.first_flags c.sh_type flags t) = key_ from rfl]
  split
  · rename_i h
    refine ⟨_,by simp only [bind_ok]; rfl,?_⟩
    rw [List.findIdx?_eq_guard_findIdx_lt]
    simp [Option.guard,h]
  · rename_i h
    refine ⟨none,by simp only [bind_ok]; rfl,?_⟩
    rw [List.findIdx?_eq_guard_findIdx_lt]
    simp [Option.guard,h]

/-- Folding legacy lists into arrays changes no type class, so it never changes which run a section joins. -/
theorem folded_arrays_match {lld : Bool} {a a' b b' : Std.U32} (f g : Std.U64)
    (left : a' = a ∨ lld = true ∧ a = progbits ∧ (a' = 14#u32 ∨ a' = 15#u32))
    (right : b' = b ∨ lld = true ∧ b = progbits ∧ (b' = 14#u32 ∨ b' = 15#u32)) :
    together lld f a' g b' = together lld f a g b := by
  have notes {x x' : Std.U32} (h : x' = x ∨ lld = true ∧ x = progbits ∧ (x' = 14#u32 ∨ x' = 15#u32)) : (x' = note ↔ x = note) ∧
      (lld = false → x' = x) := by
    rcases h with rfl | ⟨l,rfl,rfl | rfl⟩ <;> simp_all [note,progbits]
  obtain ⟨na,ga⟩ := notes left
  obtain ⟨nb,gb⟩ := notes right
  cases lld with
  | true => simp only [together,ite_true,na,nb]
  | false => rw [ga rfl,gb rfl]

#print axioms merge_exact
#print axioms grouping
#print axioms uniform
#print axioms classified
#print axioms found
#print axioms folded_arrays_match
end ChunkTypes
