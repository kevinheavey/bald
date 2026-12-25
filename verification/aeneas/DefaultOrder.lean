import OrderCalls
import LoopRun
import RankBands

/-! The order of an ordinary link's output sections: what `bald_layout_default_order::arrange` gives in the terms of stage 85. It
joins the proofs of the functions that `arrange` calls. -/
open Aeneas Aeneas.Std Result bald_layout_default_order
open Relr.Dynamic.Merge NameTests
namespace DefaultOrder
open LoadStage OrderCalls
variable {σ : Type} [bald_layout_builtin_order.Foreign σ]
-- The two builds of the crate do not need the same steps.
set_option linter.unusedSimpArgs false

abbrev number (id : Given.Id) : Nat := UScalar.val (ty := .U32) id

/-- Thread-local. -/
def Tls (s : Given.Section) : Prop := s.flags &&& 1024#u64 ≠ 0#u64

theorem tls_flag : bald_elf_types.SHF_TLS = ok 1024#u64 := by unfold bald_elf_types.SHF_TLS; rw [Straight.shl _ _ (by decide)]; rfl

/-- What each section's rank is in the end. -/
theorem linked_low (now : Bool) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) :
    RankBands.Bands flags ty (Rust.rank (bytes n) flags.val ty.val) ∧
      RankLink.linked now (bytes n) flags.val (Rust.rank (bytes n) flags.val ty.val) ≤ 100 := by
  obtain ⟨r,run,band⟩ := RankBands.bands n flags ty
  obtain ⟨r',run',is⟩ := RankNames.rank_exact n flags ty
  obtain rfl : r = r' := by rw [run] at run'; simpa using run'
  have is : r.val = Rust.rank (bytes n) flags.val ty.val := is
  rw [← is]
  refine ⟨band,?_⟩
  have low : r.val ≤ 100 := by
    unfold RankBands.Bands at band
    split at band <;> omega
  unfold RankLink.linked
  split
  · decide
  · split <;> [omega; (split <;> omega)]

/-- The section with its rank. -/
def Ranked (now : Bool) (s s' : Given.Section) : Prop := s' = { s with rank := s'.rank } ∧ s'.rank.val = RankFits.ranking now (taken s)

theorem cast_index (i : Std.Usize) (small : i.val ≤ Std.U32.max) :
    ∃ id, bald_layout_merge_types.OutputSectionId.from_usize_unchecked i = ok id ∧ number id = i.val := by
  refine ⟨UScalar.cast .U32 i,?_,?_⟩
  · unfold bald_layout_merge_types.OutputSectionId.from_usize_unchecked
    have fits : i ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize) := by
      show i.val ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val
      have : i.val ≤ 4294967295 := by scalar_tac
      simp [core.num.U32.MAX,U32.rMax]; omega
    simp only [lift,massert,fits,↓reduceIte,bind_ok]
  · show (UScalar.cast .U32 i : Std.U32).val = i.val
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)

/-- The state of the first loop before section `i`. -/
structure Progress (now : Bool) (secs : Slice Given.Section) (i : Nat) (secs' : Slice Given.Section) (order : alloc.vec.Vec Given.Id) (align : Std.U64) : Prop where
  length : secs'.val.length = secs.val.length
  ids : order.val.map number = List.range i
  done : ∀ (k : Nat) s, k < i → secs.val[k]? = some s → ∃ s', secs'.val[k]? = some s' ∧ Ranked now s s'
  rest : ∀ (k : Nat), i ≤ k → secs'.val[k]? = secs.val[k]?
  from_ : align = 0#u64 ∨ ∃ s ∈ secs.val, Tls s ∧ align = s.align
  most : ∀ (k : Nat) s, k < i → secs.val[k]? = some s → Tls s → s.align.val ≤ align.val

theorem ranked {now : Bool} {link : Given.Rules} (native : RankLink.Native now (rules link)) (secs : Slice Given.Section)
    (small : secs.val.length ≤ Std.U32.max) :
    ∃ secs' order align, rank (σ := Unit) secs link = ok ((order,align),secs') ∧ Progress now secs secs.val.length secs' order align := by
  unfold rank rank_loop
  suffices h : ∃ b : Slice Given.Section × alloc.vec.Vec Given.Id × Std.U64,
      loop (fun (a : Slice Given.Section × alloc.vec.Vec Given.Id × Std.U64 × Std.Usize) => rank_loop.body (σ := Unit) link a.1 a.2.1 a.2.2.1 a.2.2.2)
        (secs,alloc.vec.Vec.with_capacity Given.Id (Slice.len secs),0#u64,0#usize) = ok b ∧ Progress now secs secs.val.length b.1 b.2.1 b.2.2 by
    obtain ⟨⟨a,b,c⟩,run,p⟩ := h
    exact ⟨a,b,c,by simp only [run,bind_ok]; rfl,p⟩
  refine LoopRun.run _ secs.val.length
    (fun (k : Nat) (a : Slice Given.Section × alloc.vec.Vec Given.Id × Std.U64 × Std.Usize) => a.2.2.2.val = k ∧ k ≤ secs.val.length ∧
      Progress now secs k a.1 a.2.1 a.2.2.1)
    (fun (b : Slice Given.Section × alloc.vec.Vec Given.Id × Std.U64) => Progress now secs secs.val.length b.1 b.2.1 b.2.2) ?_ 0 _
    ⟨rfl,Nat.zero_le _,rfl,rfl,fun k s lt => absurd lt (Nat.not_lt_zero k),fun k _ => rfl,.inl rfl,fun k s lt => absurd lt (Nat.not_lt_zero k)⟩
  rintro k ⟨secs',order,align,i⟩ ⟨at_,le,p⟩
  simp only at at_ p
  subst at_
  have len : (Slice.len secs').val = secs.val.length := by simp [p.length]
  by_cases more : i.val < secs.val.length
  swap
  · right
    have : ¬ i < Slice.len secs' := by show ¬ i.val < (Slice.len secs').val; omega
    refine ⟨(secs',order,align),by unfold rank_loop.body; simp only [this,↓reduceIte],?_⟩
    rw [show secs.val.length = i.val by omega]; exact p
  left
  have go : i < Slice.len secs' := by show i.val < (Slice.len secs').val; omega
  obtain ⟨s,f⟩ : ∃ s, secs.val[i.val]? = some s := ⟨_,List.getElem?_eq_getElem more⟩
  have f' : secs'.val[i.val]? = some s := (p.rest _ (Nat.le_refl _)).trans f
  obtain ⟨r,runR,isR⟩ := RankNames.rank_exact s.name s.flags s.sh_type
  have isR : r.val = Rust.rank (bytes s.name) s.flags.val s.sh_type.val := isR
  obtain ⟨l,runL,isL⟩ := RankLink.linked_exact native r s.name s.flags s.sh_type
  rw [isR] at isL
  obtain ⟨id,runI,isI⟩ := cast_index i (by omega)
  obtain ⟨align',runA,isA,mostA⟩ : ∃ a, (if s.flags &&& 1024#u64 != 0#u64 then if s.align > align then ok s.align else ok align else ok align) = ok a ∧
      (a = align ∨ Tls s ∧ a = s.align) ∧ align.val ≤ a.val ∧ (Tls s → s.align.val ≤ a.val) := by
    by_cases t : Tls s
    · rw [ite_eq_left (bne_iff_ne.mpr t)]
      by_cases m : s.align > align
      · have : align.val < s.align.val := m
        rw [ite_eq_left m]; exact ⟨_,rfl,.inr ⟨t,rfl⟩,by omega,fun _ => Nat.le_refl _⟩
      · have : ¬ align.val < s.align.val := m
        rw [ite_eq_right m]; exact ⟨_,rfl,.inl rfl,Nat.le_refl _,fun _ => by omega⟩
    · rw [ite_eq_right (by rw [bne_iff_ne]; exact t)]; exact ⟨_,rfl,.inl rfl,Nat.le_refl _,fun h => absurd h t⟩
  have ids : order.val.length = i.val := by simpa using congrArg List.length p.ids
  obtain ⟨order',runP,isP⟩ := Straight.result (alloc.vec.Vec.push_spec order id (by scalar_tac))
  obtain ⟨j,runJ,wrap,isJ⟩ := LoopRun.up i (by scalar_tac)
  refine ⟨(secs'.set i { s with rank := UScalar.cast .U16 l },order',align',j),?_,more,isJ,more,?_⟩
  · unfold rank_loop.body
    have a : bald_layout_default_order.bald_layout_script_order.rank.section_rank (σ := Unit) s.name s.flags s.sh_type = ok r := runR
    have b : bald_layout_default_order.bald_layout_builtin_step.relro.linked_rank (σ := Unit) r s.name s.flags s.sh_type link = ok l := runL
    simp only [go,↓reduceIte,LoopRun.slot f',bind_ok,a,b,tls_flag,lift]
    simp only [uncurry_apply_pair,a,b,bind_ok]
    refine (Straight.pass runA _).trans ?_
    simp only [runI,runP,bind_ok,wrap,runJ]
  have low : l.val ≤ 100 := by rw [isL]; exact (linked_low now s.name s.flags s.sh_type).2
  have cast : (UScalar.cast .U16 l : Std.U16).val = l.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change l.val < 2^16; omega)
  have set_ : (secs'.set i { s with rank := UScalar.cast .U16 l }).val = secs'.val.set i.val { s with rank := UScalar.cast .U16 l } := by simp
  constructor
  · rw [set_,List.length_set]; exact p.length
  · rw [isP,List.map_append,p.ids,List.range_succ]; simp [isI]
  · intro k t lt g
    rw [set_]
    by_cases e : k = i.val
    · subst e
      obtain rfl := Option.some.inj (f.symm.trans g)
      refine ⟨_,List.getElem?_set_self (by rw [p.length]; exact more),rfl,?_⟩
      rw [cast,isL]; rfl
    · rw [List.getElem?_set_ne (Ne.symm e)]; exact p.done k t (by omega) g
  · intro k ge
    rw [set_,List.getElem?_set_ne (by omega)]; exact p.rest k (by omega)
  · rcases isA with rfl|⟨t,rfl⟩
    · exact p.from_
    · exact .inr ⟨s,List.mem_of_getElem? f,t,rfl⟩
  · intro k t lt g tls
    by_cases e : k = i.val
    · subst e
      obtain rfl := Option.some.inj (f.symm.trans g)
      exact mostA.2 tls
    · exact (p.most k t (by omega) g tls).trans mostA.1

/-- The first thread-local section gets the alignment, and nothing else changes. -/
structure Raised (secs : Slice Given.Section) (order : List Given.Id) (align : Std.U64) (secs' : Slice Given.Section) : Prop where
  length : secs'.val.length = secs.val.length
  same : ∀ (k : Nat) s, secs.val[k]? = some s → ∃ s', secs'.val[k]? = some s' ∧ s' = { s with align := s'.align } ∧
    (s'.align = s.align ∨ Tls s ∧ s'.align = align)
  first : ∀ (i : Nat) id s, order[i]? = some id → secs.val[number id]? = some s → Tls s →
    (∀ (j : Nat) id' t, j < i → order[j]? = some id' → secs.val[number id']? = some t → ¬ Tls t) →
    ∃ s', secs'.val[number id]? = some s' ∧ align.val ≤ s'.align.val

theorem aligned (secs : Slice Given.Section) (order : Slice Given.Id) (align : Std.U64)
    (known : ∀ id ∈ order.val, number id < secs.val.length) :
    ∃ secs', align_threads secs order align = ok secs' ∧ Raised secs order.val align secs' := by
  unfold align_threads align_threads_loop
  refine LoopRun.run _ order.val.length
    (fun (k : Nat) (a : Slice Given.Section × Std.Usize) => a.2.val = k ∧ a.1 = secs ∧
      ∀ (j : Nat) id t, j < k → order.val[j]? = some id → secs.val[number id]? = some t → ¬ Tls t)
    (fun (b : Slice Given.Section) => Raised secs order.val align b) ?_ 0 _
    ⟨rfl,rfl,fun j _ _ lt => absurd lt (Nat.not_lt_zero j)⟩
  rintro k ⟨outs,i⟩ ⟨at_,same,none_⟩
  simp only at at_ same
  subst at_ same
  by_cases more : i.val < order.val.length
  swap
  · right
    have : ¬ i < Slice.len order := by show ¬ i.val < (Slice.len order).val; simpa using more
    refine ⟨outs,by unfold align_threads_loop.body; simp only [this,↓reduceIte],rfl,fun k s h => ⟨s,h,rfl,.inl rfl⟩,fun n id s h f t _ => ?_⟩
    have : n < order.val.length := (List.getElem?_eq_some_iff.mp h).1
    exact absurd t (none_ n id s (by omega) h f)
  have go : i < Slice.len order := by show i.val < (Slice.len order).val; simpa using more
  obtain ⟨id,h⟩ : ∃ id, order.val[i.val]? = some id := ⟨_,List.getElem?_eq_getElem more⟩
  have inside := known id (List.mem_of_getElem? h)
  obtain ⟨s,f⟩ : ∃ s, outs.val[number id]? = some s := ⟨_,List.getElem?_eq_getElem inside⟩
  have cast : (UScalar.cast .Usize id : Std.Usize).val = number id := by simp
  have f' : outs.val[(UScalar.cast .Usize id : Std.Usize).val]? = some s := by rw [cast]; exact f
  have put (x : Given.Section) : (outs.set (UScalar.cast .Usize id) x).val = outs.val.set (number id) x := by simp [cast]
  have keep : outs.set (UScalar.cast .Usize id) s = outs := by
    apply Slice.ext; rw [put]
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp f
    rw [← is]; exact List.set_getElem_self lt
  by_cases t : Tls s
  swap
  · left
    obtain ⟨j,runJ,wrap,isJ⟩ := LoopRun.up i (by scalar_tac)
    have c : (s.flags &&& 1024#u64 != 0#u64) = false := by rw [bne_eq_false_iff_eq]; exact not_not.mp t
    refine ⟨(outs,j),?_,more,isJ,rfl,fun n id' u lt h' g => ?_⟩
    · unfold align_threads_loop.body bald_layout_merge_types.OutputSectionId.index
      simp only [go,↓reduceIte,LoopRun.peek h,bind_ok,LoopRun.slot f',tls_flag,lift]
      simp only [uncurry_apply_pair,c,Bool.false_eq_true,↓reduceIte,runJ,wrap,keep,bind_ok]
    · by_cases e : n = i.val
      · subst e
        obtain rfl := Option.some.inj (h.symm.trans h')
        obtain rfl := Option.some.inj (f.symm.trans g)
        exact t
      · exact none_ n id' u (by omega) h' g
  right
  have c : (s.flags &&& 1024#u64 != 0#u64) = true := bne_iff_ne.mpr t
  have here {n : Nat} {id' u} (h' : order.val[n]? = some id') (g : outs.val[number id']? = some u) (tls : Tls u)
      (before : ∀ (j : Nat) id t, j < n → order.val[j]? = some id → outs.val[number id]? = some t → ¬ Tls t) : id' = id := by
    have : n = i.val := by
      rcases Nat.lt_trichotomy n i.val with lt|e|gt
      · exact absurd tls (none_ n id' u lt h' g)
      · exact e
      · exact absurd t (before i.val id s gt h f)
    subst this; exact (Option.some.inj (h.symm.trans h')).symm
  by_cases m : s.align < align
  · refine ⟨outs.set (UScalar.cast .Usize id) { s with align },?_,?_⟩
    · unfold align_threads_loop.body bald_layout_merge_types.OutputSectionId.index
      simp only [go,↓reduceIte,LoopRun.peek h,bind_ok,LoopRun.slot f',tls_flag,lift]
      simp only [uncurry_apply_pair,c,m,↓reduceIte]
    refine ⟨by rw [put,List.length_set],fun k u g => ?_,fun n id' u h' g tls before => ?_⟩
    · rw [put]
      by_cases e : k = number id
      · subst e
        obtain rfl := Option.some.inj (f.symm.trans g)
        exact ⟨_,List.getElem?_set_self inside,rfl,.inr ⟨t,rfl⟩⟩
      · rw [List.getElem?_set_ne (Ne.symm e)]; exact ⟨u,g,rfl,.inl rfl⟩
    · obtain rfl := here h' g tls before
      rw [put]; exact ⟨_,List.getElem?_set_self inside,Nat.le_refl _⟩
  · refine ⟨outs,?_,rfl,fun k u g => ⟨u,g,rfl,.inl rfl⟩,fun n id' u h' g tls before => ?_⟩
    · unfold align_threads_loop.body bald_layout_merge_types.OutputSectionId.index
      simp only [go,↓reduceIte,LoopRun.peek h,bind_ok,LoopRun.slot f',tls_flag,lift]
      simp only [uncurry_apply_pair,c,m,↓reduceIte,keep]
    · obtain rfl := here h' g tls before
      obtain rfl := Option.some.inj (f.symm.trans g)
      have : ¬ s.align.val < align.val := m
      exact ⟨s,f,by omega⟩

private theorem bit {f : Std.U64} {n : Nat} (m : Std.U64) (is : m.val = 2^n) : f &&& m ≠ 0#u64 ↔ f.val.testBit n = true := by
  rw [ne_eq,UScalar.eq_equiv,UScalar.val_and,is]
  show ¬ f.val &&& 2^n = 0 ↔ _
  rw [Nat.and_two_pow]
  cases f.val.testBit n <;> simp

/-- What is named like a part of `.plt` is code. -/
theorem partly {now : Bool} {s : Step.Section} (p : RankFits.Plain now s)
    (named : bald_layout_builtin_order.bald_layout_default_names.plt_parts (OrderStage.sorted s).name ≠ ok none) :
    SectionKeys.memory (OrderStage.sorted s) ∧ s.flags &&& 1#u64 = 0#u64 ∧ s.flags &&& 4#u64 ≠ 0#u64 ∧ s.sh_type ≠ 8#u32 := by
  obtain ⟨a,b,c,d⟩ := p.parts (by_contra fun no => named (RankFits.no_parts _ no))
  refine ⟨(OrderStage.memory _).mpr ((allocated_bit s).mpr a),?_,(bit _ (n := 2) rfl).mpr c,fun e => d (by rw [e]; rfl)⟩
  by_contra no
  rw [(bit _ (n := 0) rfl).mp no] at b; cases b

/-! # The whole order -/

/-- The sections of an ordinary link before their layout. -/
structure Inputs (now : Bool) (outs : Slice Step.Section) : Prop where
  small : outs.val.length ≤ Std.U32.max
  aligns : ∀ s ∈ outs.val, Relr.Dynamic.Place.valid s.align.val
  sound : ∀ s ∈ outs.val, SectionKeys.Sound (OrderStage.sorted s)
  /-- Some of the rules ask for the rank that `arrange` gives. -/
  plain : ∀ s ∈ outs.val, ∀ r : Std.U16, r.val = RankFits.ranking now s → RankFits.Plain now { s with rank := r }
  notes : ∀ s ∈ outs.val, loaded s → s.sh_type = 7#u32 → s.flags &&& 1#u64 = 0#u64
  /-- In a shared library Bald puts notes after `.rodata`, also if that is writable or code. -/
  rodata : ∀ s ∈ outs.val, loaded s → bytes s.name = str ".rodata" → s.flags &&& 1#u64 = 0#u64 ∧ s.flags &&& 4#u64 = 0#u64
  /-- Notes are not code. -/
  data : ∀ s ∈ outs.val, loaded s → s.sh_type = 7#u32 → s.flags &&& 4#u64 = 0#u64
  /-- What has the name of an unwind table is no code, and no large data. -/
  tables : ∀ s ∈ outs.val, loaded s → s.flags &&& 1#u64 = 0#u64 → bald_layout_builtin_order.unwind_place false s.name ≠ ok none →
    s.flags &&& 4#u64 = 0#u64 ∧ 27 ≤ RankFits.ranking now s

/-- What the order leaves of a section: everything but its rank, and the alignment of the first thread-local one. -/
structure Kept (now : Bool) (s s' : Step.Section) : Prop where
  same : s' = { s with rank := s'.rank, align := s'.align }
  rank : s'.rank.val = RankFits.ranking now s
  align : s'.align = s.align ∨ s.flags &&& 1024#u64 ≠ 0#u64
  divides : max 1 s.align.val ∣ max 1 s'.align.val

/-- The rank fits the bands that the sort needs. -/
theorem banded {now : Bool} {s : Step.Section} (sound : SectionKeys.Sound (OrderStage.sorted s)) (plain : RankFits.Plain now s)
    (rank : s.rank.val = RankFits.ranking now s) : SectionKeys.Ranked (OrderStage.sorted s) := by
  obtain ⟨band,-⟩ := linked_low now s.name s.flags s.sh_type
  unfold RankFits.ranking RankLink.linked at rank
  unfold RankBands.Bands at band
  generalize Rust.rank (bytes s.name) s.flags.val s.sh_type.val = r at rank band
  have both : s.flags.val &&& 3 = 3 → s.flags &&& 2#u64 ≠ 0#u64 := fun h => (bit (n := 1) 2#u64 rfl).mpr (by
    have := congrArg (·.testBit 1) h; simpa [Nat.testBit_and,show Nat.testBit 3 1 = true by decide] using this)
  constructor
  · intro no
    have no : ¬ s.flags &&& 2#u64 ≠ 0#u64 := no
    rw [ite_eq_left (not_not.mp no)] at band
    rw [ite_eq_right (fun h => no (both h.1)),ite_eq_right (by omega),ite_eq_right (by omega)] at rank
    show s.rank = 100#u16
    rw [UScalar.eq_equiv,rank,band]; rfl
  · intro mem
    have mem : s.flags &&& 2#u64 ≠ 0#u64 := mem
    rw [ite_eq_right mem] at band
    show s.rank.val ≤ 46
    split at rank <;> [omega; (split at rank <;> [omega; (split at rank <;> omega)])]
  · rintro ⟨mem,z,t⟩
    have w := sound.writable mem z
    have mem : s.flags &&& 2#u64 ≠ 0#u64 := mem
    rw [ite_eq_right mem] at band
    have := band.2 z w
    rw [ite_eq_left (show s.flags &&& 1024#u64 = 0#u64 from t)] at this
    show 34 ≤ s.rank.val
    split at rank <;> [omega; (split at rank <;> [omega; (split at rank <;> omega)])]
  · rintro ⟨mem,z,t⟩
    have w := sound.writable mem z
    have mem : s.flags &&& 2#u64 ≠ 0#u64 := mem
    have t : s.flags &&& 1024#u64 ≠ 0#u64 := t
    rw [ite_eq_right mem] at band
    have := band.2 z w
    rw [ite_eq_right t] at this
    have name_ := plain.data ((bit (n := 10) 1024#u64 rfl).mp t)
    rw [ite_eq_right (fun h => name_ (by have := h.2; rw [Bool.and_eq_true] at this; exact List.contains_iff_mem.mp this.2)),
      ite_eq_right (by omega)] at rank
    show s.rank = 30#u16
    rw [UScalar.eq_equiv,rank,this]; rfl

/-- A plain section stays one when its alignment changes. -/
theorem plain_align {now : Bool} {s : Step.Section} {a : Std.U64} (p : RankFits.Plain now s) : RankFits.Plain now { s with align := a } :=
  ⟨p.linker,p.small,p.filled,p.thread,p.data,p.plts,p.slots,p.parts⟩

open bald_layout_builtin_step in
/-- `arrange` returns every section once, in an order that the layout of addresses and RELRO can use. -/
theorem arranged (total : SectionKeys.Total σ)
    {now : Bool} {link : Given.Rules} (native : RankLink.Native now (rules link)) {traits : plain.Rules} {T : Step.Section → plain.Traits}
    (on : traits.relro = true)
    (tests : ∀ s, relro.in_relro_for s now false = ok (T s).relro ∧ relro.has_lazy_header s = ok (T s).lazy)
    {outs : Slice Step.Section} (I : Inputs now outs) {F : Type} (inst : core.ops.function.FnOnce F Unit (alloc.vec.Vec Std.Usize)) (inputs : F)
    (ranks : NotePlaces.Total (inst.call_once inputs ())) (shared : Bool) :
    ∃ (order : alloc.vec.Vec Given.Id) (outs' : Slice Step.Section) (align : Std.U64),
      arrange (σ := Unit) inst (over given outs) link 62#u16 shared inputs = ok (order,over given outs') ∧
      (order.val.map number).Perm (List.range outs.val.length) ∧ outs'.val.length = outs.val.length ∧
      (∀ (k : Nat) s, outs.val[k]? = some s → ∃ s', outs'.val[k]? = some s' ∧ Kept now s s') ∧
      (∀ s ∈ outs'.val, RankFits.Ordinary now s ∧ SectionKeys.Ranked (OrderStage.sorted s) ∧ SectionKeys.Sound (OrderStage.sorted s) ∧
        Relr.Dynamic.Place.valid s.align.val) ∧
      SectionOrder.Final (over OrderStage.sorted outs') order.val ∧ RankFits.Placed (over OrderStage.sorted outs') order.val ∧
      OrderNotes.Behind (over OrderStage.sorted outs') order.val ∧
      Phases.Phased (SortLevels.Live (over OrderStage.sorted outs')) (SortLevels.Fits (over OrderStage.sorted outs')) 20 order.val ∧
      ((∀ s ∈ outs.val, s.flags &&& 1024#u64 ≠ 0#u64 → s.align.val ≤ align.val) ∧
        ∀ s ∈ outs'.val, s.flags &&& 1024#u64 ≠ 0#u64 → s.align.val ≤ align.val) ∧
      (∀ (i : Nat) id s, order.val[i]? = some id → outs'.val[number id]? = some s → s.flags &&& 1024#u64 ≠ 0#u64 →
        (∀ (j : Nat) id' t, j < i → order.val[j]? = some id' → outs'.val[number id']? = some t → t.flags &&& 1024#u64 = 0#u64) →
        align.val ≤ s.align.val) ∧ OrderNotes.Convex (OrderNotes.Code (over OrderStage.sorted outs')) order.val := by
  have val {α β : Type} (f : α → β) (s : Slice α) : (over f s).val = s.val.map f := by simp [over]
  have twice {α β γ : Type} (f : α → β) (g : β → γ) (s : Slice α) : over g (over f s) = over (fun x => g (f x)) s := by
    apply Slice.ext; simp [over]
  have len : (over given outs).val.length = outs.val.length := by rw [val,List.length_map]
  obtain ⟨secs,first,align,runR,p⟩ := ranked (σ := σ) native (over given outs) (by rw [len]; exact I.small)
  rw [len] at p
  -- The sections with their ranks.
  have back {k : Nat} {t : Given.Section} (f : secs.val[k]? = some t) : ∃ s, outs.val[k]? = some s ∧ Ranked now (given s) t := by
    have lt : k < outs.val.length := by have := (List.getElem?_eq_some_iff.mp f).1; rw [p.length,len] at this; exact this
    have g : (over given outs).val[k]? = some (given outs.val[k]) := by rw [val]; simp [lt]
    obtain ⟨t',f',r⟩ := p.done k _ lt g
    obtain rfl := Option.some.inj (f.symm.trans f')
    exact ⟨_,List.getElem?_eq_getElem lt,r⟩
  have good {k : Nat} {t : Given.Section} (f : secs.val[k]? = some t) : RankFits.Ordinary now (taken t) ∧
      SectionKeys.Ranked (OrderStage.sorted (taken t)) ∧ SectionKeys.Sound (OrderStage.sorted (taken t)) ∧
      Relr.Dynamic.Place.valid t.align.val ∧ (loaded (taken t) → t.sh_type = 7#u32 → t.flags &&& 1#u64 = 0#u64) ∧
      (loaded (taken t) → bytes t.name = str ".rodata" → t.flags &&& 1#u64 = 0#u64 ∧ t.flags &&& 4#u64 = 0#u64) ∧
      (loaded (taken t) → t.sh_type = 7#u32 → t.flags &&& 4#u64 = 0#u64) ∧ SortLevels.Fair (OrderStage.sorted (taken t)) := by
    obtain ⟨s,g,e,r⟩ := back f
    have m := List.mem_of_getElem? g
    have is : taken t = { s with rank := t.rank } := by rw [e]; rfl
    have pl := I.plain s m t.rank r
    have rk : (taken t).rank.val = RankFits.ranking now (taken t) := by
      show t.rank.val = _; rw [r,is]; rfl
    have so : SectionKeys.Sound (OrderStage.sorted (taken t)) := by rw [is]; exact ⟨(I.sound s m).writable,(I.sound s m).split⟩
    rw [← is] at pl
    refine ⟨⟨pl,rk⟩,banded so pl rk,so,by rw [e]; exact I.aligns s m,by rw [e]; exact I.notes s m,by rw [e]; exact I.rodata s m,
      by rw [e]; exact I.data s m,fun a b c => ?_,partly pl⟩
    have a : loaded (taken t) := (OrderStage.memory _).mp a
    have here := I.tables s m (by rw [is] at a; exact a) (by rw [is] at b; exact b) (by rw [is] at c; exact c)
    refine ⟨by rw [is]; exact here.1,?_⟩
    show 27 ≤ t.rank.val
    rw [r]; exact here.2
  let sorted_ := over (fun s => OrderStage.sorted (taken s)) secs
  have at_ {k : Nat} {s} (f : sorted_.val[k]? = some s) : ∃ t, secs.val[k]? = some t ∧ OrderStage.sorted (taken t) = s := by
    rw [val] at f; simpa using f
  have inj {s t : Step.Section} (h : OrderStage.sorted s = OrderStage.sorted t) : s = t := by
    cases s; cases t; simpa [OrderStage.sorted] using h
  have each : ∀ id ∈ first.val, ∃ t, secs.val[number id]? = some t := fun id m => by
    have : number id ∈ first.val.map number := List.mem_map_of_mem m
    rw [p.ids,List.mem_range] at this
    exact ⟨_,List.getElem?_eq_getElem (by rw [p.length,len]; exact this)⟩
  obtain ⟨mid,order,runS,runN,perm,final_,pairs,behind,phased,convex⟩ := OrderNotes.arranged total on tests sorted_
    (over (fun s => OrderNotes.moved (OrderStage.sorted (taken s))) secs) (by simp [sorted_,over]) first.slice
    (fun id m => by
      obtain ⟨t,f⟩ := each id m
      obtain ⟨o,r,so,-⟩ := good f
      exact ⟨_,by rw [val]; simp [show secs.val[id.val]? = some t from f],r,so,fun h => by_contra fun no => by
        obtain ⟨a,-,-,d⟩ := partly o.toPlain no
        exact h.elim (fun h => h a) fun h => d h.2.1⟩)
    (fun k s f => by
      obtain ⟨t,g,e⟩ := at_ f
      rw [← inj e]; exact (good g).1)
    (fun id m mv s f => by
      obtain ⟨t,g,rfl⟩ := at_ f
      obtain ⟨u,h,mem,ty⟩ := NotePlaces.moves_noted mv
      rw [val] at h
      obtain ⟨t',g',rfl⟩ : ∃ t', secs.val[id.val]? = some t' ∧ OrderNotes.moved (OrderStage.sorted (taken t')) = u := by simpa using h
      obtain rfl := Option.some.inj (g.symm.trans g')
      exact (good g).2.2.2.2.1 ((OrderStage.memory _).mp mem) ty)
    (fun id m s f mem name_ => by
      obtain ⟨t,g,rfl⟩ := at_ f
      exact (good g).2.2.2.2.2.1 ((OrderStage.memory _).mp mem) name_)
    (fun id m s f => by
      obtain ⟨t,g,rfl⟩ := at_ f
      exact (good g).2.2.2.2.2.2.2)
    (fun id m mv s f => by
      obtain ⟨t,g,rfl⟩ := at_ f
      obtain ⟨u,h,mem,ty⟩ := NotePlaces.moves_noted mv
      rw [val] at h
      obtain ⟨t',g',rfl⟩ : ∃ t', secs.val[id.val]? = some t' ∧ OrderNotes.moved (OrderStage.sorted (taken t')) = u := by simpa using h
      obtain rfl := Option.some.inj (g.symm.trans g')
      exact (good g).2.2.2.2.2.2.1 ((OrderStage.memory _).mp mem) ty)
    inst inputs ranks shared
  obtain ⟨outs₂,runA,q⟩ := aligned secs order.slice align fun id m => by
    obtain ⟨t,f⟩ := each id (perm.subset m)
    exact (List.getElem?_eq_some_iff.mp f).1
  -- Only an alignment differs from the sections that the sort saw.
  have fine {k : Nat} {u : Given.Section} (f : outs₂.val[k]? = some u) : ∃ t, secs.val[k]? = some t ∧ u = { t with align := u.align } ∧
      (u.align = t.align ∨ Tls t ∧ u.align = align) := by
    have lt : k < secs.val.length := by have := (List.getElem?_eq_some_iff.mp f).1; rw [q.length] at this; exact this
    obtain ⟨u',f',e,c⟩ := q.same k _ (List.getElem?_eq_getElem lt)
    obtain rfl := Option.some.inj (f.symm.trans f')
    exact ⟨_,List.getElem?_eq_getElem lt,e,c⟩
  have there : over given (over taken outs₂) = outs₂ := by
    apply Slice.ext; rw [val,val,List.map_map]
    conv_rhs => rw [← List.map_id outs₂.val]
    exact List.map_congr_left fun x _ => rfl
  have valid_ : align = 0#u64 ∨ Relr.Dynamic.Place.valid align.val := p.from_.imp id fun ⟨s,m,_,e⟩ => by
    rw [val] at m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    rw [e]; exact I.aligns u mu
  refine ⟨order,over taken outs₂,align,?_,?_,by rw [val,List.length_map,q.length,p.length,len],fun k s f => ?_,fun s m => ?_,?_,?_,?_,?_,⟨fun s m t => ?_,fun s m t => ?_⟩,
    fun i id s h f t before => ?_,convex.congr fun id m => ?_⟩
  rotate_right
  · obtain ⟨t,f⟩ := each id (perm.subset m)
    obtain ⟨u,h,e,-⟩ := q.same (number id) t f
    have a : sorted_.val[UScalar.val (ty := .U32) id]? = some (OrderStage.sorted (taken t)) := by rw [val]; simp [show secs.val[UScalar.val (ty := .U32) id]? = some t from f]
    have b : (over OrderStage.sorted (over taken outs₂)).val[UScalar.val (ty := .U32) id]? = some (OrderStage.sorted (taken u)) := by
      rw [val,val]; simp [show outs₂.val[UScalar.val (ty := .U32) id]? = some u from h]
    have fl : u.flags = t.flags := by rw [e]
    unfold OrderNotes.Code
    rw [a,b]
    simp only [Option.some.injEq,exists_eq_left']
    show (t.flags &&& 2#u64 ≠ 0#u64 ∧ t.flags &&& 1#u64 = 0#u64 ∧ t.flags &&& 4#u64 ≠ 0#u64) ↔ _
    rw [← fl]; rfl
  · unfold arrange
    rw [runR]
    simp only [bind_ok,lift]
    have a : bald_layout_default_order.bald_layout_builtin_order.sort (σ := Unit) false secs first.slice none 62#u16 = ok mid := runS
    have b : bald_layout_default_order.bald_layout_gnu_notes.place (σ := Unit) inst secs mid shared inputs = ok order := runN
    have slice (v : alloc.vec.Vec Given.Id) : alloc.vec.Vec.deref v = v.slice := Slice.ext _ _ (by simp [alloc.vec.Vec.deref]; rfl)
    simp only [uncurry_apply_pair,alloc.vec.Vec.deref_mut,slice,a,b,bind_ok,runA,there]
  · have := perm.map number
    exact this.trans (.of_eq p.ids)
  · obtain ⟨t,g,r⟩ := p.done k (given s) (by exact (List.getElem?_eq_some_iff.mp f).1) (by rw [val]; simp [f])
    obtain ⟨u,h,e,c⟩ := q.same k t g
    refine ⟨taken u,by rw [val]; simp [h],?_,?_,?_,?_⟩
    · rw [e,r.1]; rfl
    · show u.rank.val = _
      rw [e]; exact r.2
    · rcases c with c|⟨tls,-⟩
      · left; show u.align = s.align; rw [c,r.1]; rfl
      · right; have tls : t.flags &&& 1024#u64 ≠ 0#u64 := tls
        rw [r.1] at tls; exact tls
    · show max 1 s.align.val ∣ max 1 u.align.val
      rcases c with c|⟨tls,c⟩
      · rw [c,r.1]; exact Nat.dvd_refl _
      · have tls : t.flags &&& 1024#u64 ≠ 0#u64 := tls
        rw [r.1] at tls
        have le : s.align.val ≤ align.val := p.most k (given s) (List.getElem?_eq_some_iff.mp f).1 (by rw [val]; simp [f]) tls
        obtain ⟨a,isA⟩ := two (I.aligns s (List.mem_of_getElem? f))
        obtain ⟨b,isB⟩ : ∃ b, align.val = 2^b := by
          rcases valid_ with z|v
          · rw [z] at le; exact absurd le (by rw [isA]; simp)
          · exact two v
        rw [isA,isB] at le
        rw [c,isA,isB,Nat.max_eq_right (Nat.one_le_two_pow),Nat.max_eq_right (Nat.one_le_two_pow)]
        exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp le)
  · rw [val] at m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp mu
    obtain ⟨t,g,e,c⟩ := fine f
    obtain ⟨o,r,so,al,-⟩ := good g
    have is : taken u = { taken t with align := u.align } := by rw [e]; rfl
    refine ⟨by rw [is]; exact ⟨plain_align o.toPlain,o.ranked⟩,by rw [is]; exact ⟨r.last,r.low,r.zeros,r.threads⟩,
      by rw [is]; exact ⟨so.writable,so.split⟩,?_⟩
    show Relr.Dynamic.Place.valid u.align.val
    rcases c with c|⟨tls,c⟩
    · rw [c]; exact al
    · rw [c]
      rcases valid_ with z|v
      · obtain ⟨s,h,rk⟩ := back g
        have := p.most k (given s) (List.getElem?_eq_some_iff.mp h).1 (by rw [val]; simp [h]) (by
          have tls : t.flags &&& 1024#u64 ≠ 0#u64 := tls
          rw [rk.1] at tls; exact tls)
        have pos := Relr.Dynamic.Place.valid_pos (I.aligns s (List.mem_of_getElem? h))
        have this : s.align.val ≤ align.val := this
        rw [z] at this; exact absurd this (by simp; omega)
      · exact v
  · have move {k : Nat} {s} (f : (over OrderStage.sorted (over taken outs₂)).val[k]? = some s) :
        ∃ t, sorted_.val[k]? = some t ∧ s.flags = t.flags ∧ s.sh_type = t.sh_type := by
      rw [twice,val] at f
      obtain ⟨u,g,rfl⟩ : ∃ u, outs₂.val[k]? = some u ∧ OrderStage.sorted (taken u) = s := by simpa using f
      obtain ⟨t,h,e,-⟩ := fine g
      exact ⟨OrderStage.sorted (taken t),by rw [val]; simp [h],by rw [e]; rfl,by rw [e]; rfl⟩
    have mem {s t : OrderStage.Sorted} (a : s.flags = t.flags) : SectionKeys.memory s ↔ SectionKeys.memory t := by
      unfold SectionKeys.memory; rw [a]
    refine ⟨final_.front.imp fun h s t f g m => ?_,final_.threads.imp fun h s t f g z y => ?_⟩
    · obtain ⟨s',f',a,-⟩ := move f
      obtain ⟨t',g',b,-⟩ := move g
      exact (mem a).mpr (h s' t' f' g' ((mem b).mp m))
    · obtain ⟨s',f',a,a'⟩ := move f
      obtain ⟨t',g',b,b'⟩ := move g
      exact h s' t' f' g' ⟨(mem a).mp z.1,a' ▸ z.2.1,a ▸ z.2.2⟩ ⟨(mem b).mp y.1,b' ▸ y.2.1,b ▸ y.2.2⟩
  · refine pairs.imp fun h s t f g w v => ?_
    have move {k : Nat} {s} (f : (over OrderStage.sorted (over taken outs₂)).val[k]? = some s) :
        ∃ t, sorted_.val[k]? = some t ∧ s.flags = t.flags ∧ RelroOrder.place s = RelroOrder.place t := by
      rw [twice,val] at f
      obtain ⟨u,g,rfl⟩ : ∃ u, outs₂.val[k]? = some u ∧ OrderStage.sorted (taken u) = s := by simpa using f
      obtain ⟨t,h,e,-⟩ := fine g
      exact ⟨OrderStage.sorted (taken t),by rw [val]; simp [h],by rw [e]; rfl,by rw [e]; rfl⟩
    obtain ⟨s',f',a,a'⟩ := move f
    obtain ⟨t',g',b,b'⟩ := move g
    rw [a',b']; exact h s' t' f' g' (a ▸ w) (b ▸ v)
  · refine behind.imp fun h s t f g m n w => ?_
    have move {k : Nat} {s} (f : (over OrderStage.sorted (over taken outs₂)).val[k]? = some s) :
        ∃ t, sorted_.val[k]? = some t ∧ s.flags = t.flags := by
      rw [twice,val] at f
      obtain ⟨u,g,rfl⟩ : ∃ u, outs₂.val[k]? = some u ∧ OrderStage.sorted (taken u) = s := by simpa using f
      obtain ⟨t,h,e,-⟩ := fine g
      exact ⟨OrderStage.sorted (taken t),by rw [val]; simp [h],by rw [e]; rfl⟩
    obtain ⟨s',f',a⟩ := move f
    obtain ⟨t',g',b⟩ := move g
    unfold SectionKeys.memory at m n
    rw [a] at m w; rw [b] at n ⊢
    exact h s' t' f' g' m n w
  · have move {k : Nat} {s} (f : (over OrderStage.sorted (over taken outs₂)).val[k]? = some s) :
        ∃ t, sorted_.val[k]? = some t ∧ s.flags = t.flags ∧ s.sh_type = t.sh_type := by
      rw [twice,val] at f
      obtain ⟨u,g,rfl⟩ : ∃ u, outs₂.val[k]? = some u ∧ OrderStage.sorted (taken u) = s := by simpa using f
      obtain ⟨t,h,e,-⟩ := fine g
      exact ⟨OrderStage.sorted (taken t),by rw [val]; simp [h],by rw [e]; rfl,by rw [e]; rfl⟩
    refine phased.imp (fun i ⟨s,f,m⟩ => ?_) fun i j _ _ h s t f g => ?_
    · obtain ⟨s',f',a,-⟩ := move f
      exact ⟨s',f',by unfold SectionKeys.memory at m ⊢; rw [← a]; exact m⟩
    · obtain ⟨s',f',a,a'⟩ := move f
      obtain ⟨t',g',b,b'⟩ := move g
      have := h s' t' f' g'
      unfold SortLevels.Tail at this ⊢
      rw [a,a',b,b']; exact this
  · obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp m
    exact p.most k (given s) (List.getElem?_eq_some_iff.mp f).1 (by rw [val]; simp [f]) t
  · obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp m
    rw [val] at f
    obtain ⟨u,g,rfl⟩ : ∃ u, outs₂.val[k]? = some u ∧ taken u = s := by simpa using f
    obtain ⟨v,h,e,c⟩ := fine g
    show u.align.val ≤ align.val
    rcases c with c|⟨-,c⟩
    · have lt : k < (over given outs).val.length := by rw [← p.length]; exact (List.getElem?_eq_some_iff.mp h).1
      have f₀ := List.getElem?_eq_getElem lt
      obtain ⟨v',h',r⟩ := p.done k _ (by simpa [val] using lt) f₀
      obtain rfl := Option.some.inj (h.symm.trans h')
      have al : v.align = (over given outs).val[k].align := by rw [r.1]
      have fl : u.flags = (over given outs).val[k].flags := by rw [e]; show v.flags = _; rw [r.1]
      have t : u.flags &&& 1024#u64 ≠ 0#u64 := t
      rw [c,al]
      exact p.most k _ (by simpa [val] using lt) f₀ (by rw [fl] at t; exact t)
    · rw [c]
  · have move {k : Nat} {s : Step.Section} (f : (over taken outs₂).val[k]? = some s) :
        ∃ u t, outs₂.val[k]? = some u ∧ taken u = s ∧ secs.val[k]? = some t ∧ u.flags = t.flags := by
      rw [val] at f
      obtain ⟨u,g,rfl⟩ : ∃ u, outs₂.val[k]? = some u ∧ taken u = s := by simpa using f
      obtain ⟨t,h,e,-⟩ := fine g
      exact ⟨u,t,g,rfl,h,by rw [e]⟩
    obtain ⟨u,t',f',rfl,g,e⟩ := move f
    obtain ⟨u',f'',le⟩ := q.first i id t' h g (show t'.flags &&& _ ≠ _ by rw [← e]; exact t) fun j id' v lt h' g' => by
      obtain ⟨w,f₂,e',-⟩ := q.same _ v g'
      have := before j id' (taken w) lt h' (by rw [val]; simp [f₂])
      have this : w.flags &&& 1024#u64 = 0#u64 := this
      rw [e'] at this; exact not_not.mpr this
    obtain rfl := Option.some.inj (f'.symm.trans f'')
    exact le

/-- Such an order is one that `DefaultStage.Ready` asks for. It leaves no section out. -/
theorem usable {outs' : Slice Step.Section} {order : alloc.vec.Vec Given.Id} {n : Nat} (perm : (order.val.map number).Perm (List.range n))
    (len : outs'.val.length = n) (all : ∀ s ∈ outs'.val, SectionKeys.Ranked (OrderStage.sorted s) ∧ SectionKeys.Sound (OrderStage.sorted s) ∧
      Relr.Dynamic.Place.valid s.align.val) (final_ : SectionOrder.Final (over OrderStage.sorted outs') order.val) :
    ∃ ss, LoadBody.Ordered outs' order.slice ss ∧ Usual ss ∧ ss.length = n ∧ ∀ k < n, k ∈ order.val.map LoadBody.number := by
  have inside : ∀ id ∈ order.val, number id < outs'.val.length := fun id m => by
    rw [len]; exact List.mem_range.mp (perm.subset (List.mem_map_of_mem m))
  have row : ∃ ss : List Step.Section, order.val.map (fun id => outs'.val[number id]?) = ss.map some := by
    generalize order.val = l at inside
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons a l ih =>
      obtain ⟨ss,h⟩ := ih fun id m => inside id (List.mem_cons_of_mem a m)
      exact ⟨outs'.val[number a]'(inside a List.mem_cons_self) :: ss,by
        rw [List.map_cons,List.map_cons,h,List.getElem?_eq_getElem (inside a List.mem_cons_self)]⟩
  obtain ⟨ss,row⟩ := row
  have at_ {k : Nat} {s : Step.Section} (f : outs'.val[k]? = some s) : (over OrderStage.sorted outs').val[k]? = some (OrderStage.sorted s) := by
    simp [over,f]
  have mem {s : Step.Section} (m : s ∈ ss) : s ∈ outs'.val := by
    have : some s ∈ order.val.map fun id => outs'.val[number id]? := by rw [row]; exact List.mem_map_of_mem m
    obtain ⟨id,-,e⟩ := List.mem_map.mp this
    exact List.mem_of_getElem? e
  have row' : order.val.map (fun id => (over OrderStage.sorted outs').val[id.val]?) = ss.map fun s => some (OrderStage.sorted s) := by
    have := congrArg (List.map (Option.map OrderStage.sorted)) row
    simp only [List.map_map] at this
    rw [show ss.map (fun s => some (OrderStage.sorted s)) = ss.map (Option.map OrderStage.sorted ∘ some) from rfl,← this]
    exact List.map_congr_left fun id _ => by simp [over]
  refine ⟨ss,⟨row,perm.nodup_iff.mpr List.nodup_range⟩,OrderStage.usual row' (fun id m => ?_) final_ fun s m => (all s (mem m)).2.2,?_,
    fun k lt => perm.mem_iff.mpr (List.mem_range.mpr lt)⟩
  · have f := List.getElem?_eq_getElem (inside id m)
    obtain ⟨a,b,-⟩ := all _ (List.mem_of_getElem? f)
    exact ⟨_,at_ f,a,b⟩
  · have a := congrArg List.length row
    have b := perm.length_eq
    simp only [List.length_map,List.length_range] at a b; omega

#print axioms ranked
#print axioms aligned
#print axioms banded
#print axioms arranged
#print axioms usable
end DefaultOrder
