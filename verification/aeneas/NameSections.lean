import ShardNames
import MergeReal

/-! `name_sections` gives each merged name an output section. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open _root_.bald_layout_bin_merge_dedup (next_range range_returns read_slice at_slice got_mut_returns push_returns)
open bald_layout_merge_types (OutputSectionId OutputSection)
open bald_layout_script_types (OutSecs)

variable {σ : Type} [Foreign σ] [Calls σ]

/-- A section that has been given flags or a larger alignment since. -/
structure Later (old new : OutputSection) : Prop where
  called : new.name = old.name
  size : new.size = old.size
  kind : new.sh_type = old.sh_type
  command : new.script_command = old.script_command
  align : old.align.val ≤ new.align.val
  loaded : old.flags.val.testBit 1 = true → new.flags.val.testBit 1 = true

theorem Later.refl (s : OutputSection) : Later s s := ⟨rfl,rfl,rfl,rfl,Nat.le_refl _,id⟩

theorem Later.trans {a b c : OutputSection} (h : Later a b) (g : Later b c) : Later a c :=
  ⟨g.called.trans h.called,g.size.trans h.size,g.kind.trans h.kind,g.command.trans h.command,Nat.le_trans h.align g.align,fun x => g.loaded (h.loaded x)⟩

/-- The old sections stay where they are, and the new ones behind them are empty. -/
structure Grown (old new : List OutputSection) : Prop where
  longer : old.length ≤ new.length
  kept : ∀ (x : Nat) (s : OutputSection), old[x]? = some s → ∃ t, new[x]? = some t ∧ Later s t
  empty : ∀ (x : Nat) (s : OutputSection), old.length ≤ x → new[x]? = some s → s.size = 0#u64

theorem Grown.refl (l : List OutputSection) : Grown l l :=
  ⟨Nat.le_refl _,fun _ s h => ⟨s,h,.refl s⟩,fun x _ le h => absurd (List.getElem?_eq_some_iff.mp h).1 (Nat.not_lt.mpr le)⟩

theorem Grown.trans {a b c : List OutputSection} (h : Grown a b) (g : Grown b c) : Grown a c where
  longer := Nat.le_trans h.longer g.longer
  kept x s at_ := by
    obtain ⟨t,ht,l⟩ := h.kept x s at_
    obtain ⟨u,hu,m⟩ := g.kept x t ht
    exact ⟨u,hu,l.trans m⟩
  empty x s le at_ := by
    by_cases lt : x < b.length
    · obtain ⟨t,ht,l⟩ := g.kept x _ (List.getElem?_eq_getElem lt)
      rw [at_] at ht
      cases ht
      rw [l.size]
      exact h.empty x _ le (List.getElem?_eq_getElem lt)
    · exact g.empty x s (Nat.not_lt.mp lt) at_

/-- One section changes. -/
theorem Grown.set {l : List OutputSection} {x : Nat} {s t : OutputSection} (at_ : l[x]? = some s) (h : Later s t) : Grown l (l.set x t) where
  longer := by simp
  kept y u hy := by
    by_cases eq : x = y
    · subst eq
      rw [at_] at hy
      cases hy
      exact ⟨t,List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1,h⟩
    · exact ⟨u,by rw [List.getElem?_set_ne eq]; exact hy,.refl u⟩
  empty y u le hy := by
    have := (List.getElem?_eq_some_iff.mp hy).1
    rw [List.length_set] at this
    omega

/-- What `get_sec` and `get_default_sec` do with a name. `T` says that the table of names fits the sections. -/
structure Finds (T : OutSecs → Prop) (get : OutSecs → Slice Std.U8 → Std.U64 → Std.U32 → Result (OutputSectionId × OutSecs)) : Prop where
  /-- They return a section of this name, which may be a new one at the end. -/
  get : ∀ out n flags kind, T out → out.secs.val.length + 1 < 2^32 → Ends (get out n flags kind) fun r => T r.2 ∧ ∃ s,
    r.2.secs.val[r.1.val]? = some s ∧ s.name = n ∧ (r.2 = out ∨ r.2.secs.val = out.secs.val ++ [s] ∧ s.size = 0#u64 ∧ ∃ k, s.align.val = 2^k)
  /-- Only names and script commands count for the table. -/
  edit : ∀ out (secs : alloc.vec.Vec OutputSection), T out → secs.val.map (fun s => (s.name,s.script_command)) = out.secs.val.map (fun s => (s.name,s.script_command)) →
    T {out with secs}

def Aligned (l : List OutputSection) : Prop := ∀ s ∈ l, ∃ k, s.align.val = 2^k

private theorem alloc_flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
  unfold bald_elf_types.SHF_ALLOC
  rw [Straight.shl _ 1#i32 (by decide)]; rfl

private theorem exec_flag : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by
  unfold bald_elf_types.SHF_EXECINSTR
  rw [Straight.shl _ 2#i32 (by decide)]; rfl

private theorem loaded_bit {a b : Std.U64} : (a ||| b).val.testBit 1 = (a.val.testBit 1 || b.val.testBit 1) := by
  rw [UScalar.val_or,Nat.testBit_or]

private theorem kept_bit {a : Std.U64} : (a &&& (2#u64 ||| 4#u64)).val.testBit 1 = a.val.testBit 1 := by
  rw [UScalar.val_and,Nat.testBit_and]
  have : (2#u64 ||| 4#u64 : Std.U64).val = 6 := rfl
  rw [this,show Nat.testBit 6 1 = true from rfl,Bool.and_true]

theorem Grown.push {l : List OutputSection} {s : OutputSection} (h : s.size = 0#u64) : Grown l (l ++ [s]) where
  longer := by simp
  kept x t at_ := ⟨t,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_,.refl t⟩
  empty x t le at_ := by
    rw [List.getElem?_append_right le] at at_
    have := List.mem_of_getElem? at_
    simp only [List.mem_singleton] at this
    rw [this,h]

private theorem max_val (a b : Std.U64) : (core.cmp.impls.OrdU64.max a b).val = max a.val b.val := by
  unfold core.cmp.impls.OrdU64.max
  split <;> rename_i h <;> simp only [UScalar.lt_equiv] at h <;> omega

private theorem power_max {a b : Nat} (ha : ∃ k, a = 2^k) (hb : ∃ k, max 1 b = 2^k) : ∃ k, max a b = 2^k := by
  rcases Nat.le_total b a with h | h
  · rw [Nat.max_eq_left h]; exact ha
  · obtain ⟨k,rfl⟩ := ha
    have := Nat.two_pow_pos k
    rw [Nat.max_eq_right h]
    rwa [Nat.max_eq_right (by omega)] at hb

private theorem whole {α : Type} (v : Slice α) (n : Std.Usize) (h : n.val = v.val.length) :
    Ends (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) v { «end» := n }) fun w => w = v := by
  have run : bald_layout_bin_merge_dedup.Returns (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) v { «end» := n }) := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index]
    split
    · exact ⟨_,rfl⟩
    · rename_i no
      exact absurd (by scalar_tac) no
  obtain ⟨w,run⟩ := run
  have is := bald_layout_bin_merge_dedup.to_words w run
  rw [h,List.take_length] at is
  exact ⟨w,run,(Slice.eq_iff _ _).mpr is⟩

/-- Every name has a section with its name and at least its alignment, and no section is lost. -/
theorem name_sections_ends {T : OutSecs → Prop} (names : Slice (Slice Std.U8)) (metadata : Slice bald_layout_bin_merge_names.MergeMetadata)
    (alignments : Slice Std.U64) (by_default : Bool) (out : OutSecs)
    (plain : Finds T (bald_layout_script_types.OutSecs.get_sec (σ := σ))) (default_ : Finds T (bald_layout_script_types.OutSecs.get_default_sec (σ := σ)))
    (known : names.val.length = metadata.val.length) (aligned : names.val.length = alignments.val.length) (table : T out)
    (room : out.secs.val.length + names.val.length < 2^32) (nodes : ∀ m ∈ metadata.val, m.mbind = 0#u32)
    (pow : ∀ a ∈ alignments.val, ∃ k, max 1 a.val = 2^k) (before : Aligned out.secs.val) :
    Ends (name_sections names metadata alignments by_default out) fun r => r.1.val.length = names.val.length ∧ Grown out.secs.val r.2.secs.val ∧
      Aligned r.2.secs.val ∧ r.2.secs.val.length ≤ out.secs.val.length + names.val.length ∧
      ∀ (i : Nat) (n : Slice Std.U8), names.val[i]? = some n → ∃ o s m a, r.1.val[i]? = some o ∧ r.2.secs.val[o.val]? = some s ∧ s.name = n ∧
        metadata.val[i]? = some m ∧ alignments.val[i]? = some a ∧ a.val ≤ s.align.val ∧ (m.flags.val.testBit 1 = true → s.flags.val.testBit 1 = true) := by
  obtain ⟨metadata1,run1,same1⟩ : Ends (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice bald_layout_bin_merge_names.MergeMetadata)
      metadata { «end» := Slice.len names }) fun w => w = metadata := whole metadata _ (by simp [known])
  obtain ⟨alignments1,run2,same2⟩ : Ends (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)
      alignments { «end» := Slice.len names }) fun w => w = alignments := whole alignments _ (by simp [aligned])
  subst same1; subst same2
  unfold name_sections name_sections_loop
  simp only [run1,run2,bind_ok]
  have len : (Slice.len names).val = names.val.length := by simp
  refine Ends.loops (fun x : core.ops.range.Range Std.Usize × OutSecs × alloc.vec.Vec OutputSectionId => ∃ k, k ≤ names.val.length ∧ x.1.start.val = k ∧
      x.1.end.val = names.val.length ∧ T x.2.1 ∧ Grown out.secs.val x.2.1.secs.val ∧ Aligned x.2.1.secs.val ∧ x.2.1.secs.val.length ≤ out.secs.val.length + k ∧
      x.2.2.val.length = k ∧ ∀ (i : Nat) (n : Slice Std.U8), i < k → names.val[i]? = some n → ∃ o s m a, x.2.2.val[i]? = some o ∧ x.2.1.secs.val[o.val]? = some s ∧
        s.name = n ∧ metadata1.val[i]? = some m ∧ alignments1.val[i]? = some a ∧ a.val ≤ s.align.val ∧ (m.flags.val.testBit 1 = true → s.flags.val.testBit 1 = true))
    (fun x => names.val.length - x.1.start.val) ?_
    ⟨0,Nat.zero_le _,rfl,len,table,.refl _,before,Nat.le_refl _,by simp [alloc.vec.Vec.with_capacity],fun i n lt => absurd lt (Nat.not_lt_zero _)⟩
  rintro ⟨range,secs,made⟩ ⟨k,within,at_,stop,table,grown,fine,few,count,found⟩
  dsimp only at at_ stop table grown fine few count found
  unfold name_sections_loop.body
  dsimp only [uncurry]
  refine (range_returns _).step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none =>
    obtain rfl : k = names.val.length := by have := over rfl; omega
    exact Ends.ret ⟨count,grown,fine,few,fun i n h => found i n (List.getElem?_eq_some_iff.mp h).1 h⟩
  | some new =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    refine (read_slice (by omega)).step fun m m_ => ?_
    have m_ := at_slice m m_
    have flat := nodes m (List.mem_of_getElem? m_)
    obtain ⟨n,read⟩ := read_slice (v := names) (i := range.start) (by omega)
    have n_ := at_slice n read
    have pick : ∃ id out', (if by_default = true then do
          let s ← Slice.index_usize names range.start
          let (id1,outsecs2) ← bald_layout_script_types.OutSecs.get_default_sec secs s m.flags m.kind
          ok (outsecs2,id1)
        else do
          let s ← Slice.index_usize names range.start
          let (id1,outsecs2) ← bald_layout_script_types.OutSecs.get_sec secs s m.flags m.kind
          ok (outsecs2,id1)) = ok (out',id) ∧ T out' ∧ ∃ s, out'.secs.val[id.val]? = some s ∧ s.name = n ∧
            (out' = secs ∨ out'.secs.val = secs.secs.val ++ [s] ∧ s.size = 0#u64 ∧ ∃ k, s.align.val = 2^k) := by
      cases by_default with
      | true =>
        obtain ⟨⟨id,out'⟩,ran,rest⟩ := default_.get secs n m.flags m.kind table (by omega)
        exact ⟨id,out',by simp only [ite_true,read,ran,bind_ok]; rfl,rest⟩
      | false =>
        obtain ⟨⟨id,out'⟩,ran,rest⟩ := plain.get secs n m.flags m.kind table (by omega)
        exact ⟨id,out',by simp only [Bool.false_eq_true,ite_false,read,ran,bind_ok]; rfl,rest⟩
    obtain ⟨id,out',ran,table',s,here,called,how⟩ := pick
    have grew : Grown secs.secs.val out'.secs.val := by
      rcases how with rfl | ⟨eq,zero,_⟩
      · exact .refl _
      · rw [eq]; exact .push zero
    have fine' : Aligned out'.secs.val := by
      rcases how with rfl | ⟨eq,_,p⟩
      · exact fine
      · rw [eq]
        intro t mt
        rcases List.mem_append.mp mt with mt | mt
        · exact fine t mt
        · rw [List.mem_singleton.mp mt]; exact p
    have few' : out'.secs.val.length ≤ secs.secs.val.length + 1 := by
      rcases how with rfl | ⟨eq,_⟩
      · omega
      · rw [eq]; simp
    have low := (List.getElem?_eq_some_iff.mp here).1
    simp only [flat,bne_self_eq_false,Bool.false_eq_true,ite_false,ran,bind_ok,OutputSectionId.index,uncurry]
    have cast_ : (UScalar.cast .Usize id : Std.Usize).val = id.val := bald_layout_bin_merge_dedup.small_size id
    refine (got_mut_returns (by rw [cast_]; exact low)).step fun w w_ => ?_
    obtain ⟨read_,put⟩ := got_mut w w_
    obtain ⟨sec,back⟩ := w
    dsimp only at read_ put
    rw [cast_] at read_ put
    rw [here] at read_
    cases read_
    simp only [alloc_flag,exec_flag,lift,bind_ok]
    refine (read_slice (by omega)).step fun a a_ => ?_
    have a_ := at_slice a a_
    refine (push_returns (by scalar_tac)).step fun made' push => ?_
    have push := pushed made' push
    have later : Later s {s with flags := s.flags ||| (m.flags &&& (2#u64 ||| 4#u64)), align := core.cmp.impls.OrdU64.max s.align a} := by
      refine ⟨rfl,rfl,rfl,rfl,?_,fun h => ?_⟩
      · dsimp only; rw [max_val]; exact Nat.le_max_left _ _
      · dsimp only; rw [loaded_bit,h]; rfl
    have moved := Grown.set here later
    rw [← put] at moved
    generalize top : ({s with flags := s.flags ||| (m.flags &&& (2#u64 ||| 4#u64)), align := core.cmp.impls.OrdU64.max s.align a} : OutputSection) = t at later moved ⊢
    have now : (back t).val[id.val]? = some t := by rw [put,List.getElem?_set_self low]
    refine Ends.ret ⟨⟨range.start.val+1,by omega,by dsimp only; omega,by dsimp only; rw [same]; exact stop,?_,?_,?_,?_,?_,?_⟩,by dsimp only; omega⟩
    · refine plain.edit out' (back t) table' ?_
      rw [put]
      refine List.ext_getElem? fun x => ?_
      rw [List.getElem?_map,List.getElem?_map]
      by_cases eq : id.val = x
      · subst eq
        rw [List.getElem?_set_self low,here]
        simp only [Option.map_some,later.called,later.command]
      · rw [List.getElem?_set_ne eq]
    · exact (grown.trans grew).trans moved
    · dsimp only
      rw [put]
      intro u mu
      rcases List.mem_or_eq_of_mem_set mu with mu | rfl
      · exact fine' u mu
      · subst top
        dsimp only
        rw [max_val]
        exact power_max (fine' s (List.mem_of_getElem? here)) (pow a (List.mem_of_getElem? a_))
    · dsimp only; rw [put,List.length_set]; omega
    · dsimp only; rw [push,List.length_append,count,List.length_singleton]; omega
    · intro i n' lt' at'
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with less | rfl
      · obtain ⟨o,u,m',a',h1,h2,h3,h4,h5,h6,h7⟩ := found i n' (by omega) at'
        obtain ⟨v,hv,l⟩ := (grew.trans moved).kept o.val u h2
        exact ⟨o,v,m',a',by rw [push,List.getElem?_append_left (by omega)]; exact h1,hv,l.called.trans h3,h4,h5,Nat.le_trans h6 l.align,fun h => l.loaded (h7 h)⟩
      · rw [n_] at at'
        cases at'
        refine ⟨id,t,m,a,by rw [push,List.getElem?_append_right (by omega),count,at_,Nat.sub_self]; rfl,now,later.called.trans called,m_,a_,?_,fun h => ?_⟩
        · subst top; dsimp only; rw [max_val]; exact Nat.le_max_right _ _
        · subst top; dsimp only; rw [loaded_bit,kept_bit,h,Bool.or_true]

#print axioms name_sections_ends
end bald_layout_bin_merge_finish
