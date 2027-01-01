import DroppedSites
/-! `retain_by_symbol` returns if each site names a symbol and the test does. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn_inputs AllPaths
set_option linter.unusedSimpArgs false
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace DroppedSites
open bald_input_types (ObjectFile SectionRelocationId)
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- What `named` reads on its way. -/
theorem opened {o : ObjectFile (σ := σ)} {s : SectionRelocationId} {n : Std.Usize} (h : named o s = ok (some n)) : ∃ r row x,
    ObjectFile.relas_for o (UScalar.cast .Usize s.section) = ok (.Ok r) ∧ bald_reloc_records.Relocations.at r (UScalar.cast .Usize s.relocation) = ok row ∧ bald_elf_abi.Rela.sym row = ok x ∧
      n = UScalar.cast .Usize x := by
  simp only [named,SectionRelocationId.impl.section,SectionRelocationId.impl.relocation,bald_input_types.SectionId.index,bald_input_types.RelocationId.index,bind_ok] at h
  cases e1 : ObjectFile.relas_for o (UScalar.cast .Usize s.section) <;> rw [e1] at h <;> simp at h
  rename_i table
  cases table <;> simp at h
  rename_i r
  cases e2 : bald_reloc_records.Relocations.at r (UScalar.cast .Usize s.relocation) <;> rw [e2] at h <;> simp at h
  rename_i row
  cases e3 : bald_elf_abi.Rela.sym row <;> rw [e3] at h <;> simp at h
  exact ⟨r,row,_,rfl,e2,e3,h.symm⟩

theorem kept_returns {T : Type} (inst : core.ops.function.FnMut T Std.Usize Bool) (o : ObjectFile (σ := σ)) (sites : alloc.vec.Vec SectionRelocationId) (k : T)
    (each : ∀ s ∈ sites.val, ∃ n b, named o s = ok (some n) ∧ inst.call_mut k n = ok (b,k)) (small : ∀ s ∈ sites.val, UScalar.cast .Usize s.section ≠ core.num.Usize.MAX) :
    ∃ l, bald_reloc_recovery.excluded.retain_by_symbol inst o sites k = ok (.Ok (),l,k) := by
  have round : ∀ (left : Nat) (a : Std.Usize) (v : alloc.vec.Vec SectionRelocationId) (place : Std.Usize) (rows : Option bald_reloc_records.Relocations) (w : Std.Usize),
      a.val + left = sites.val.length → v.val.length = sites.val.length → w.val ≤ a.val → v.val.drop a.val = sites.val.drop a.val →
      (∀ r, rows = some r → ObjectFile.relas_for o place = ok (.Ok r)) → (rows = none → place = core.num.Usize.MAX) →
      ∃ l, rounds inst o ⟨a,alloc.vec.Vec.len sites⟩ v k place rows w = ok (.Ok (),l,k) := by
    intro left
    induction left with
    | zero =>
      intro a v place rows w here long before rest cache start
      obtain ⟨z,cut,_⟩ := Straight.result (alloc.vec.Vec.truncate_spec v w)
      refine ⟨z,LoopRounds.last ?_⟩
      simp only [bald_reloc_recovery.excluded.retain_by_symbol_loop.body,LoopRounds.noNumber a (alloc.vec.Vec.len sites) (by simp; omega),bind_ok,uncurry,cut]
    | succ left ih =>
      intro a v place rows w here long before rest cache start
      have at_ : a.val < sites.val.length := by omega
      obtain ⟨a',next_,step⟩ := LoopRounds.number a (alloc.vec.Vec.len sites) (by simpa using at_)
      have still : v.val[a.val]'(by omega) = sites.val[a.val] := by
        have := congrArg (·[0]?) rest
        simpa [List.getElem?_drop,List.getElem?_eq_getElem,at_,long] using this
      have moved : v.val.drop a'.val = sites.val.drop a'.val := by
        rw [next_,← List.drop_drop,← List.drop_drop,rest]
      have read_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice SectionRelocationId) v a = ok sites.val[a.val] := by
        rw [alloc.vec.Vec.index_slice_index]
        obtain ⟨x,run,is⟩ := Straight.result (alloc.vec.Vec.index_usize_spec v a (by show a.val < v.val.length; omega))
        rw [run,is]; simp [still]
      obtain ⟨n,b,name_,call⟩ := each _ (List.getElem_mem at_)
      have far := small _ (List.getElem_mem at_)
      generalize sites.val[a.val] = s at read_ still name_ far
      obtain ⟨r,row,x,e1,e2,e3,is⟩ := opened name_
      -- The end of the round, whichever way the relocations were found.
      obtain ⟨w1,plus1,plus2,wv⟩ := Straight.plusSize w 1#usize (by have := sites.property; scalar_tac)
      have wv : w1.val = w.val + 1 := by simpa using wv
      have end_ : ∀ (plus : Std.Usize → Result Std.Usize), plus w = ok w1 → ∀ place', place' = UScalar.cast .Usize s.section → ∃ v' w', last_ inst v k w s ⟨a',alloc.vec.Vec.len sites⟩ place' r plus = ok (cont (⟨a',alloc.vec.Vec.len sites⟩,v',k,place',some r,w')) ∧
          v'.val.length = sites.val.length ∧ w'.val ≤ a'.val ∧ v'.val.drop a'.val = sites.val.drop a'.val := by
        intro plus sum place' _
        have head : last_ inst v k w s ⟨a',alloc.vec.Vec.len sites⟩ place' r plus = (if b then do
              let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice SectionRelocationId) v w
              let written1 ← plus w
              ok (cont ((⟨a',alloc.vec.Vec.len sites⟩ : core.ops.range.Range Std.Usize), index_mut_back s, k, place', some r, written1))
            else ok (cont (⟨a',alloc.vec.Vec.len sites⟩, v, k, place', some r, w))) := by
          simp only [last_,SectionRelocationId.impl.relocation,bald_input_types.RelocationId.index,bind_ok,e2,e3,lift,← is,call,uncurry]
        rw [head]
        cases b with
        | false => exact ⟨v,w,by simp,long,by omega,moved⟩
        | true =>
          obtain ⟨e,put⟩ := written_ v w (by omega)
          refine ⟨v.set w s,w1,by simp only [ite_true,put,sum,bind_ok,uncurry],by simpa using long,by omega,?_⟩
          rw [← moved]; simp only [alloc.vec.Vec.set_val_eq]; exact List.drop_set_of_lt (by omega)
      have on : ∀ (plus : Std.Usize → Result Std.Usize), plus w = ok w1 → ∀ place', place' = UScalar.cast .Usize s.section →
          bald_reloc_recovery.excluded.retain_by_symbol_loop.body inst o o.cache_record o.e_machine o.elf32 o.big_endian o.e_flags o.origin o.name_flags o.section_features o.common_storage
            o.has_deplibs o.attributes_section o.first_global o.local_frames o.relas o.alloc_rela_count o.copied_bytes o.section_sizes o.merge_bytes o.versioned_globals o.symbol_features o.has_merge_symbol
            o.may_have_link_order o.unknown_alloc_type o.nonalloc_relocations o.decompressed ⟨a,alloc.vec.Vec.len sites⟩ v k place rows w = last_ inst v k w s ⟨a',alloc.vec.Vec.len sites⟩ place' r plus →
          ∃ l, rounds inst o ⟨a,alloc.vec.Vec.len sites⟩ v k place rows w = ok (.Ok (),l,k) := by
        intro plus sum place' is' run
        obtain ⟨v',w',e,l1,l2,l3⟩ := end_ plus sum place' is'
        obtain ⟨l,rest_⟩ := ih a' v' place' (some r) w' (by omega) l1 l2 l3 (by rintro _ ⟨⟩; rw [is']; exact e1) (by simp)
        exact ⟨l,(LoopRounds.more (run.trans e)).trans rest_⟩
      by_cases other : place = UScalar.cast .Usize s.section
      · cases rows with
        | none => exact absurd (other.symm.trans (start rfl)) far
        | some r' =>
          have : r' = r := by
            have := cache r' rfl
            rw [other,e1] at this
            simpa using this.symm
          subst this
          first
          | (refine on (fun w => w + 1#usize) plus1 place other ?_; simp only [bald_reloc_recovery.excluded.retain_by_symbol_loop.body,step,bind_ok,uncurry,read_,SectionRelocationId.impl.section,bald_input_types.SectionId.index]; rw [ite_eq_right (by simp [other])]; simp only [last_,bind_ok,core.option.Option.as_ref,core.option.Option.unwrap,ofOption,core.result.Result.Insts.CoreOpsTry.branch]; done)
          | (refine on (fun w => lift (Std.Usize.wrapping_add w 1#usize)) (by simp only [lift,plus2]) place other ?_; simp only [bald_reloc_recovery.excluded.retain_by_symbol_loop.body,step,bind_ok,uncurry,read_,SectionRelocationId.impl.section,bald_input_types.SectionId.index]; rw [ite_eq_right (by simp [other])]; simp only [last_,bind_ok,core.option.Option.as_ref,core.option.Option.unwrap,ofOption,core.result.Result.Insts.CoreOpsTry.branch]; done)
      · first
        | (refine on (fun w => w + 1#usize) plus1 _ rfl ?_; simp only [bald_reloc_recovery.excluded.retain_by_symbol_loop.body,step,bind_ok,uncurry,read_,SectionRelocationId.impl.section,bald_input_types.SectionId.index]; rw [ite_eq_left (by simpa using fun h => other (UScalar.eq_of_val_eq (by simpa using h)))]; rw [show ObjectFile.relas_for _ (UScalar.cast .Usize s.section) = ok (.Ok r) from e1]; simp only [last_,bind_ok,core.option.Option.as_ref,core.option.Option.unwrap,ofOption,core.result.Result.Insts.CoreOpsTry.branch]; done)
        | (refine on (fun w => lift (Std.Usize.wrapping_add w 1#usize)) (by simp only [lift,plus2]) _ rfl ?_; simp only [bald_reloc_recovery.excluded.retain_by_symbol_loop.body,step,bind_ok,uncurry,read_,SectionRelocationId.impl.section,bald_input_types.SectionId.index]; rw [ite_eq_left (by simpa using fun h => other (UScalar.eq_of_val_eq (by simpa using h)))]; rw [show ObjectFile.relas_for _ (UScalar.cast .Usize s.section) = ok (.Ok r) from e1]; simp only [last_,bind_ok,core.option.Option.as_ref,core.option.Option.unwrap,ofOption,core.result.Result.Insts.CoreOpsTry.branch]; done)
  obtain ⟨l,run⟩ := round sites.val.length 0#usize sites core.num.Usize.MAX none 0#usize (by simp) rfl (by simp) rfl (by simp) (by simp)
  exact ⟨l,run⟩
#print axioms kept_returns
end DroppedSites
