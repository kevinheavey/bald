import ReaderFlagsFile

/-! How excluded_modes recognizes a stack note in a suffix of shstrtab.
Only the two stack bits matter. The exclusion modes of a nonempty note
are intentionally left to the section policy. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_input_parse.ReaderFlags
open bald_section_class features
open bald_elf_abi (Shdr)
open SystemLink.ReaderFlags
set_option maxHeartbeats 250000
set_option maxRecDepth 4096

def bits (x : Std.U16) := (x.bv.getLsbD 8,x.bv.getLsbD 9)
def request (h : SystemLink.ReaderFlags.Header) :=
  if named h && eligible h then (true,executable h) else (false,false)
def entry (x : Shdr) (tail : Slice Std.U8) : SystemLink.ReaderFlags.Header :=
  ⟨text tail.val,x.sh_type.val,x.sh_flags.val⟩

private def needle : Std.Array Std.U8 15#usize := Std.Array.make 15#usize
  [46#u8,110#u8,111#u8,116#u8,101#u8,46#u8,71#u8,78#u8,85#u8,45#u8,115#u8,116#u8,97#u8,99#u8,107#u8]

private theorem begins {xs : List Std.U8} (h : text xs = CoreLink.letters ".note.GNU-stack") :
    xs.take 15 = needle.val := by
  have pre : needle.val.map (·.val) <+: xs.map (·.val) := by
    rw [show needle.val.map (·.val) = CoreLink.letters ".note.GNU-stack" by decide +kernel,← h]
    exact List.takeWhile_prefix _
  rw [List.prefix_iff_eq_take] at pre
  apply (List.map_injective_iff (f := fun x : Std.U8 => x.val)).mpr (fun _ _ h => UScalar.eq_of_val_eq h)
  rw [List.map_take]
  exact pre.symm

/-- A stack note can never skip name processing. Its second byte is
different from every ordinary name, including the .group prefix. -/
theorem ordinary_name {x : Shdr} {tail : Slice Std.U8}
    (h : bald_input_parse_tables.SectionScan.ordinary x tail = ok true) :
    named (entry x tail) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have matchName := begins (show text tail.val = CoreLink.letters ".note.GNU-stack" by
    simpa [named,entry] using yes)
  have second : tail.val[1]? = some 110#u8 := by
    have read := congrArg (fun l => l[1]?) matchName
    rw [List.getElem?_take_of_lt (by decide)] at read
    exact read
  unfold bald_input_parse_tables.SectionScan.ordinary at h
  iterate 3 peel h with _word _w
  need h with _flags
  iterate 2 peel h with _byte _b
  need h with _dot
  peel h with o get
  have got : o = tail.val[(1#usize).val]? := by
    simpa [core.slice.Slice.get,core.slice.index.Usize.get,eq_comm] using get
  rw [show o = some 110#u8 from got.trans second] at h
  peel h with common result
  have off : common = false := (same result).symm
  subst common
  obtain ⟨bad,_⟩ | ⟨_,h⟩ := tested h
  · cases bad
  peel h with group made
  cases same made
  unfold core.slice.Slice.starts_with at h
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  · rw [core.slice.cmp.PartialEqSlice.eq_u8] at h
    have e := same h
    rw [beq_iff_eq] at e
    have take := List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) e
    have short := congrArg (List.take 6) matchName
    rw [List.take_take] at short
    have bad : [46#u8,103#u8,114#u8,111#u8,117#u8,112#u8] = needle.val.take 6 := by
      refine take.trans ?_
      simpa using short
    revert bad
    decide +kernel
  · cases same h

private theorem ends {xs : List Std.U8} (h : xs.take 15 = needle.val) :
    text xs = CoreLink.letters ".note.GNU-stack" ↔ (xs.drop 15).head? = none ∨ (xs.drop 15).head? = some 0#u8 := by
  have eq : text xs = CoreLink.letters ".note.GNU-stack" ++ text (xs.drop 15) := by
    conv => lhs; rw [← List.take_append_drop 15 xs,h]
    rw [text,List.map_append,List.takeWhile_append_of_pos]
    · rfl
    · decide +kernel
  rw [eq]
  cases xs.drop 15 with
  | nil => simp [text]
  | cons a l =>
    by_cases z : a = 0#u8
    · subst a; simp [text]
    · have nz : a.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq e)
      simp [text,nz,z]

private theorem not_lto {tail : Slice Std.U8} {s : Slice Std.U8}
    (val : s.val = [46#u8,103#u8,110#u8,117#u8,46#u8,108#u8,116#u8,111#u8,95#u8])
    (starts : core.slice.Slice.starts_with core.cmp.PartialEqU8 tail s = ok true) :
    text tail.val ≠ CoreLink.letters ".note.GNU-stack" := by
  intro h
  unfold core.slice.Slice.starts_with at starts
  obtain ⟨_,starts⟩ | ⟨_,starts⟩ := tested starts
  · rw [core.slice.cmp.PartialEqSlice.eq_u8] at starts
    have e := same starts
    rw [beq_iff_eq] at e
    have take := List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) e
    have short := congrArg (List.take 9) (begins h)
    rw [List.take_take] at short
    have bad : s.val = needle.val.take 9 := by
      rw [take]
      simpa [val] using short
    rw [val] at bad
    revert bad; decide +kernel
  · cases same starts

private theorem class_named {x : Shdr} {c} (of_ : SectionClass.of x = ok c)
    (k : x.sh_type = 1#u32 ∨ x.sh_type = 7#u32) : SectionClass.named c = ok true := by
  unfold SectionClass.of at of_
  iterate 10 peel of_ with _v _run
  have named_bit {u : Std.U8} (bit : u.bv.getLsbD 2 = true) : SectionClass.named u = ok true := by
    have ne : u &&& 4#u8 ≠ 0#u8 := by
      intro eq
      have := congrArg (fun v : Std.U8 => v.bv.getLsbD 2) eq
      simp at bit this
      exact Bool.noConfusion (bit.symm.trans this)
    simp only [SectionClass.named,SectionClass.NAMED,lift,Aeneas.Std.bind_ok,Result.ok.injEq,bne_iff_ne]; exact ne
  rcases k with k | k
  · rw [k,ite_eq_left (by unfold bald_elf_types.SHT_PROGBITS; rfl)] at of_
    simp only [lift,Aeneas.Std.bind_ok,Result.ok.injEq] at of_
    subst c
    apply named_bit
    simp [SectionClass.NAMED]
  · rw [k,ite_eq_right (by unfold bald_elf_types.SHT_PROGBITS; decide)] at of_
    peel of_ with b meta_
    have eb : b = false := (same meta_).symm
    subst b
    peel of_ with b meta_
    have eb : b = false := (same meta_).symm
    subst b
    peel of_ with u _u
    peel of_ with v class_
    have ev : v = u ||| SectionClass.NAMED := (same class_).symm
    subst v
    rw [ite_eq_left (by unfold bald_elf_types.SHT_NOTE; rfl)] at of_
    iterate 3 peel of_ with _i _e
    split at of_ <;> simp only [lift,Aeneas.Std.bind_ok,Result.ok.injEq] at of_ <;>
      subst c <;> apply named_bit <;> simp [SectionClass.NAMED]

private theorem flag {f : Std.U64} {m : Std.U64} :
    (f &&& m != 0#u64) = (f.val &&& m.val != 0) := by
  rw [← UScalar.val_and]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  exact not_congr ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩

private theorem eligible_kind {x : Shdr} :
    (x.sh_type.val == 1 || x.sh_type.val == 7) = true ↔ x.sh_type = 1#u32 ∨ x.sh_type = 7#u32 := by
  simp only [Bool.or_eq_true,beq_iff_eq]
  exact or_congr ⟨fun e => UScalar.eq_of_val_eq e,fun e => by rw [e]; rfl⟩
    ⟨fun e => UScalar.eq_of_val_eq e,fun e => by rw [e]; rfl⟩

private theorem matching {x : Shdr} {tail : Slice Std.U8} :
    (named (entry x tail) && eligible (entry x tail)) = true ↔
      text tail.val = CoreLink.letters ".note.GNU-stack" ∧
      (x.sh_flags &&& 2#u64 != 0#u64) = false ∧ (x.sh_flags &&& 2147483648#u64 != 0#u64) = false ∧
      (x.sh_type = 1#u32 ∨ x.sh_type = 7#u32) := by
  simp only [named,eligible,entry,Bool.and_eq_true,beq_iff_eq,flag,bne_eq_false_iff_eq,eligible_kind]
  simp [and_assoc]


private theorem terminated (s : Slice Std.U8) {b : Bool}
    (run : core.option.Option.is_none_or
      excluded_modes.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U8Bool s.val.head? () = ok b) :
    b = true ↔ s.val.head? = none ∨ s.val.head? = some 0#u8 := by
  cases h : s.val.head? <;> rw [h] at run <;>
    simp [core.option.Option.is_none_or,
      excluded_modes.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U8Bool.call_once] at run ⊢ <;> simp [← run]

private theorem no_request {x : Shdr} {s : Slice Std.U8}
    (no : (named (entry x s) && eligible (entry x s)) ≠ true) : request (entry x s) = (false,false) := by
  rw [request,ite_eq_right no]

private theorem on_name {x : Shdr} {s : Slice Std.U8} (yes : text s.val = CoreLink.letters ".note.GNU-stack")
    (a : (x.sh_flags &&& 2#u64 != 0#u64) = false)
    (d : (x.sh_flags &&& 2147483648#u64 != 0#u64) = false) :
    request (entry x s) =
      if x.sh_type = 1#u32 ∨ x.sh_type = 7#u32 then (true,x.sh_flags &&& 4#u64 != 0#u64) else (false,false) := by
  simp only [request,matching,yes,a,d,true_and]
  rw [flag]; rfl

theorem excluded {x : Shdr} {s : Slice Std.U8} {v} (h : excluded_modes x s = ok v) :
    bits v = request (entry x s) := by
  unfold excluded_modes at h
  rw [show bald_elf_types.SHF_ALLOC = ok 2#u64 by unfold bald_elf_types.SHF_ALLOC; rfl] at h
  simp only [lift,Aeneas.Std.bind_ok,GNU,LLD,bald_elf_types.SHF_EXCLUDE] at h
  obtain ⟨alloc,h⟩ | ⟨a,h⟩ := tested h
  · rw [no_request (fun e => by exact Bool.noConfusion (alloc.symm.trans (matching.mp e).2.1))]
    split at h <;> cases same h <;> rfl
  have a := Bool.eq_false_iff.mpr a
  peel h with c of_
  peel h with b class_
  obtain ⟨_,h⟩ | ⟨no,h⟩ := tested h
  case inr =>
    cases same h
    rw [no_request (fun e => no (by rw [class_named of_ (matching.mp e).2.2.2] at class_; exact (same class_).symm))]
    rfl
  obtain ⟨exc,h⟩ | ⟨d,h⟩ := tested h
  · rw [no_request (fun e => by exact Bool.noConfusion (exc.symm.trans (matching.mp e).2.2.1))]
    peel h with _b _d
    split at h <;> cases same h <;> rfl
  have d := Bool.eq_false_iff.mpr d
  peel h with lto starts
  obtain ⟨eq,h⟩ | ⟨_,h⟩ := tested h
  · subst lto
    cases same h
    rw [no_request (fun e => not_lto rfl starts (matching.mp e).1)]
    rfl
  peel h with o strip
  rw [core.slice.Slice.strip_prefix_u8 _ _ _ (Std.Array.to_slice needle) rfl] at strip
  have strip : (if s.val.take 15 = needle.val then some (s.cutAt 15).2 else none) = o := same strip
  subst o
  by_cases pre : s.val.take 15 = needle.val
  · rw [ite_eq_left pre] at h
    dsimp only at h
    peel h with f fst
    cases same fst
    peel h with b check
    have found : b = true ↔ text s.val = CoreLink.letters ".note.GNU-stack" :=
      (terminated (s.cutAt 15).2 check).trans (by simpa [Slice.cutAt] using (ends pre).symm)
    obtain ⟨yes,h⟩ | ⟨no,h⟩ := tested h
    · rw [on_name (found.mp yes) a d]
      rw [show bald_elf_types.SHF_EXECINSTR = ok 4#u64 by unfold bald_elf_types.SHF_EXECINSTR; rfl,
        show STACK_NOTE = ok 256#u16 by unfold STACK_NOTE; rfl,
        show STACK_EXEC = ok 512#u16 by unfold STACK_EXEC; rfl] at h
      simp only [Aeneas.Std.bind_ok] at h
      cases e : (x.sh_flags &&& 4#u64 != 0#u64) <;> rw [e] at h <;>
        simp only [Bool.false_eq_true,↓reduceIte] at h
      all_goals
        split at h
        · rename_i eq
          split
          case isFalse => rename_i no; exact (no (Or.inl eq)).elim
          split at h <;> simp only [Aeneas.Std.bind_ok,Result.ok.injEq] at h <;> subst v <;> rfl
        · rename_i eq
          split
          case isFalse => rename_i no; exact (no (Or.inr eq)).elim
          split at h <;> simp only [Aeneas.Std.bind_ok,Result.ok.injEq] at h <;> subst v <;> rfl
        · rename_i n1 n7
          split
          case isTrue => rename_i yes; exact (yes.elim n1 n7).elim
          split at h <;> simp only [Aeneas.Std.bind_ok,Result.ok.injEq] at h <;> subst v <;> rfl
    · rw [no_request (fun e => no (found.mpr (matching.mp e).1))]
      peel h with _b _w
      split at h <;> cases same h <;> rfl
  · rw [ite_eq_right pre] at h
    rw [no_request (fun e => pre (begins (matching.mp e).1))]
    dsimp only at h
    peel h with _b _w
    split at h <;> cases same h <;> rfl

end bald_input_parse.ReaderFlags
