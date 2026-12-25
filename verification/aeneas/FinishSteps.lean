import NameSections

/-! The steps of `finish_merge_dedup` between the names of the sections and the places of the shards. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open _root_.bald_layout_bin_merge_dedup (next_range at_slice slice_mut to_words small_size)
open bald_layout_merge_types (OutputSectionId OutputSection)
open bald_layout_bin_merge_finish.bald_layout_bin_merge_names (MergeNameId)

variable {σ : Type} [Foreign σ] [Calls σ]

theorem returned {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

/-- Every input goes to the section of its name. -/
theorem input_sections_gives (files : Slice (bald_input_types.ObjectFile (σ := σ))) (inputs : Slice bald_input_types.InputSectionId) (name_of : Slice MergeNameId)
    (osec_of : Slice OutputSectionId) (sizes : Slice (Option (Std.U64 × Std.U64))) :
    Gives (input_sections files inputs name_of osec_of sizes) fun r => r.1.val.length = inputs.val.length ∧
      ∀ i < inputs.val.length, ∃ n o, name_of.val[i]? = some n ∧ osec_of.val[n.val]? = some o ∧ r.1.val[i]? = some o := by
  unfold input_sections input_sections_loop
  refine .step fun names cut => .step fun zero _ => .step fun made fresh => ?_
  have cut := to_words names cut
  have len : (Slice.len inputs).val = inputs.val.length := by simp
  rw [len] at cut
  obtain ⟨v,run,_,size⟩ := Straight.result (alloc.vec.from_elem_global_spec OutputSectionId.Insts.CoreCloneClone zero (Slice.len inputs) rfl)
  rw [run] at fresh
  obtain rfl : v = made := by simpa using fresh
  refine Gives.loops (fun x : core.ops.range.Range Std.Usize × Slice (Option (Std.U64 × Std.U64)) × alloc.vec.Vec OutputSectionId => ∃ k,
      k ≤ inputs.val.length ∧ x.1.start.val = k ∧ x.1.end.val = inputs.val.length ∧ x.2.2.val.length = inputs.val.length ∧
      ∀ i < k, ∃ n o, name_of.val[i]? = some n ∧ osec_of.val[n.val]? = some o ∧ x.2.2.val[i]? = some o) ?_
    ⟨0,Nat.zero_le _,rfl,len,by rw [← len]; exact size,fun i lt => absurd lt (Nat.not_lt_zero _)⟩
  rintro ⟨range,sizes,made⟩ ⟨k,within,at_,stop,count,found⟩
  dsimp only at at_ stop count found
  unfold input_sections_loop.body
  dsimp only [uncurry]
  refine .step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none =>
    obtain rfl : k = inputs.val.length := by have := over rfl; omega
    exact .ret ⟨count,found⟩
  | some new =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    refine .step fun n n_ => ?_
    have n_ := at_slice n n_
    rw [cut,List.getElem?_take_of_lt (by omega)] at n_
    simp only [MergeNameId.index,lift,bind_ok]
    refine .step fun input _ => .step fun size _ => .step fun old _ => .step fun p stays => ?_
    have stays : p.1 = range1 := by
      cases old with
      | none => rw [← returned stays]
      | some old =>
        obtain ⟨_,_,stays⟩ := bound stays
        obtain ⟨_,_,stays⟩ := bound stays
        rw [← returned stays]
    obtain ⟨range2,p⟩ := p
    cases stays
    refine .step fun s _ => .step fun o o_ => ?_
    have o_ := at_slice o o_
    rw [small_size] at o_
    refine .step fun w w_ => ?_
    obtain ⟨_,put⟩ := got_mut w w_
    refine .ret ⟨range.start.val+1,by omega,next_,by rw [same]; exact stop,by dsimp only; rw [put,List.length_set]; exact count,fun i lt' => ?_⟩
    dsimp only
    rw [put]
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with less | rfl
    · obtain ⟨n',o',h1,h2,h3⟩ := found i (by omega)
      exact ⟨n',o',h1,h2,by rw [List.getElem?_set_ne (by omega)]; exact h3⟩
    · exact ⟨n,o,n_,o_,List.getElem?_set_self (by omega)⟩

private theorem merge_flag : bald_elf_types.SHF_MERGE = ok 16#u64 := by
  unfold bald_elf_types.SHF_MERGE
  rw [Straight.shl _ 4#i32 (by decide)]; rfl

private theorem strings_flag : bald_elf_types.SHF_STRINGS = ok 32#u64 := by
  unfold bald_elf_types.SHF_STRINGS
  rw [Straight.shl _ 5#i32 (by decide)]; rfl

/-- Only the size of the entries and the flags of a section change, and it stays loaded. -/
structure Sized (old new : List OutputSection) : Prop where
  length : new.length = old.length
  kept : ∀ (x : Nat) (s : OutputSection), old[x]? = some s → ∃ t, new[x]? = some t ∧ Later s t ∧ t.align = s.align

theorem Sized.refl (l : List OutputSection) : Sized l l := ⟨rfl,fun _ s h => ⟨s,h,.refl s,rfl⟩⟩

theorem Sized.trans {a b c : List OutputSection} (h : Sized a b) (g : Sized b c) : Sized a c where
  length := g.length.trans h.length
  kept x s at_ := by
    obtain ⟨t,ht,l,e⟩ := h.kept x s at_
    obtain ⟨u,hu,m,f⟩ := g.kept x t ht
    exact ⟨u,hu,l.trans m,f.trans e⟩

theorem Sized.set {l : List OutputSection} {x : Nat} {s t : OutputSection} (at_ : l[x]? = some s) (h : Later s t) (e : t.align = s.align) :
    Sized l (l.set x t) := by
  refine ⟨by simp,fun y u hy => ?_⟩
  by_cases eq : x = y
  · subst eq
    rw [at_] at hy
    cases hy
    exact ⟨t,List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1,h,e⟩
  · exact ⟨u,by rw [List.getElem?_set_ne eq]; exact hy,.refl u,rfl⟩

theorem Sized.aligned {old new : List OutputSection} (h : Sized old new) (fine : Aligned old) : Aligned new := by
  intro t mt
  obtain ⟨x,at_⟩ := List.mem_iff_getElem?.mp mt
  have lt : x < old.length := by rw [← h.length]; exact (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨u,hu,_,e⟩ := h.kept x _ (List.getElem?_eq_getElem lt)
  rw [at_] at hu
  cases hu
  rw [e]
  exact fine _ (List.getElem_mem lt)

private theorem stays_loaded (a : Std.U64) : (a &&& ~~~(16#u64 ||| 32#u64)).val.testBit 1 = a.val.testBit 1 := by
  rw [UScalar.val_and,Nat.testBit_and]
  have : (~~~(16#u64 ||| 32#u64) : Std.U64).val = 18446744073709551567 := rfl
  rw [this,show Nat.testBit 18446744073709551567 1 = true from by decide,Bool.and_true]

theorem store_entry_sizes_gives (osec_of : Slice OutputSectionId) (sizes : Slice (Option (Std.U64 × Std.U64))) (sections : Slice OutputSection) :
    Gives (store_entry_sizes osec_of sizes sections) fun r => Sized sections.val r.val := by
  unfold store_entry_sizes store_entry_sizes_loop
  refine Gives.loops (fun x : core.ops.range.Range Std.Usize × Slice OutputSection => Sized sections.val x.2.val) ?_ (.refl _)
  rintro ⟨range,now⟩ sized
  dsimp only at sized
  unfold store_entry_sizes_loop.body
  dsimp only [uncurry]
  refine .step fun x next => ?_
  obtain ⟨o,range1⟩ := x
  cases o with
  | none => exact .ret sized
  | some new =>
    refine .step fun known _ => ?_
    cases known with
    | none => exact .ret sized
    | some p =>
      obtain ⟨size,flags⟩ := p
      refine .step fun o _ => ?_
      simp only [OutputSectionId.index,lift,bind_ok]
      refine .step fun w w_ => ?_
      obtain ⟨read_,put⟩ := slice_mut w w_
      obtain ⟨s,back⟩ := w
      dsimp only at read_ put
      dsimp only [uncurry]
      refine .step fun size1 _ => ?_
      simp only [merge_flag,strings_flag,bind_ok]
      split
      · refine .ret ?_
        dsimp only
        rw [put]
        exact sized.trans (.set read_ ⟨rfl,rfl,rfl,rfl,Nat.le_refl _,fun h => by dsimp only; rw [UScalar.val_or,Nat.testBit_or,stays_loaded,h]; rfl⟩ rfl)
      · refine .ret ?_
        dsimp only
        rw [put]
        exact sized.trans (.set read_ ⟨rfl,rfl,rfl,rfl,Nat.le_refl _,fun h => by dsimp only; rw [stays_loaded,h]⟩ rfl)

#print axioms input_sections_gives
#print axioms store_entry_sizes_gives
end bald_layout_bin_merge_finish
