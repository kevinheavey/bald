import MergeNameIndex

/-! One input at a time: `ChunkNames::add` and `NameGroups::add` give it the row of its name, whose alignment is then at least as large, and add its counts. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_names
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- What a name takes over from its sections: the largest alignment, the flags of all, and whether one is loaded. -/
structure Trait where
  align : Nat
  flags : Nat
  alloc : Bool

/-- Both only grow. -/
instance : Preorder Trait where
  le x y := x.align ≤ y.align ∧ (∀ i, x.flags.testBit i = true → y.flags.testBit i = true) ∧ (x.alloc = true → y.alloc = true)
  le_refl _ := ⟨Nat.le_refl _,fun _ h => h,id⟩
  le_trans _ _ _ a b := ⟨a.1.trans b.1,fun i h => b.2.1 i (a.2.1 i h),fun h => b.2.2 (a.2.2 h)⟩

def Trait.join (x y : Trait) : Trait := ⟨max x.align y.align,x.flags ||| y.flags,x.alloc || y.alloc⟩

theorem Trait.left (x y : Trait) : x ≤ x.join y := ⟨Nat.le_max_left ..,fun i h => by simp [join,h],fun h => by simp [join,h]⟩
theorem Trait.right (x y : Trait) : y ≤ x.join y := ⟨Nat.le_max_right ..,fun i h => by simp [join,h],fun h => by simp [join,h]⟩

/-- A name, its traits so far and one of its counts. -/
abbrev Row := Key × Trait × Nat

/-- All names have this property with 1 and with their alignment. -/
def Every (P : Key → Nat → Prop) (rows : List Row) : Prop := ∀ r ∈ rows, P r.1 1 ∧ P r.1 r.2.1.align

/-- The rows after something with this name, alignment and count was added to row `i`. -/
structure Adds (before after : List Row) (key : Key) (align : Trait) (n i : Nat) : Prop where
  here : ∃ a m, after[i]? = some (key,a,m) ∧ align ≤ a
  keeps : ∀ (j : Nat) (k : Key) (a : Trait) (m : Nat), before[j]? = some (k,a,m) → ∃ a' m', after[j]? = some (k,a',m') ∧ a ≤ a'
  /-- A name comes from a section, and its alignment is 1 or that of one. -/
  every : ∀ P : Key → Nat → Prop, P key 1 → P key align.align → Every P before → Every P after
  total : (after.map (·.2.2)).sum = (before.map (·.2.2)).sum + n
  long : before.length ≤ after.length ∧ after.length ≤ before.length + 1

theorem sum_set {l : List Row} {i : Nat} {k k' : Key} {a a' : Trait} {m n : Nat} (here : l[i]? = some (k,a,m)) :
    ((l.set i (k',a',m+n)).map (·.2.2)).sum = (l.map (·.2.2)).sum + n := by
  induction l generalizing i with
  | nil => simp at here
  | cons x l ih =>
    cases i with
    | zero => simp at here; subst here; simp; omega
    | succ i => simp only [List.set_cons_succ,List.map_cons,List.sum_cons]; rw [ih (by simpa using here)]; omega

theorem adds_set {before : List Row} {i : Nat} {k : Key} {a align : Trait} {m n : Nat} (here : before[i]? = some (k,a,m)) :
    Adds before (before.set i (k,a.join align,m+n)) k align n i := by
  have lt := (List.getElem?_eq_some_iff.mp here).1
  refine ⟨⟨_,_,List.getElem?_set_self lt,Trait.right ..⟩,fun j k' a' m' old => ?_,fun P one new all r mr => ?_,sum_set here,by simp⟩
  · by_cases eq : i = j
    · subst eq
      rw [here] at old; cases old
      exact ⟨_,_,List.getElem?_set_self lt,Trait.left ..⟩
    · exact ⟨a',m',by rw [List.getElem?_set_ne eq]; exact old,le_refl _⟩
  · rcases List.mem_or_eq_of_mem_set mr with mr | rfl
    · exact all r mr
    · refine ⟨one,?_⟩
      rcases Nat.le_total a.align align.align with le | le
      · simpa [Trait.join,Nat.max_eq_right le] using new
      · simpa [Trait.join,Nat.max_eq_left le] using (all _ (List.mem_of_getElem? here)).2

theorem adds_push {before : List Row} {k : Key} {align a : Trait} {n : Nat} (le : align ≤ a) (new : a.align = max 1 align.align) : Adds before (before ++ [(k,a,n)]) k align n before.length := by
  refine ⟨⟨a,n,by simp,le⟩,fun j k' a' m' old => ⟨a',m',?_,le_refl _⟩,fun P one here all r mr => ?_,by simp,by simp⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).1]; exact old
  · rcases List.mem_append.mp mr with mr | mr
    · exact all r mr
    · obtain rfl := List.mem_singleton.mp mr
      refine ⟨one,?_⟩
      show P k a.align
      rw [new]
      rcases Nat.le_total 1 align.align with le | le
      · rw [Nat.max_eq_right le]; exact here
      · rw [Nat.max_eq_left le]; exact one

theorem Adds.trans {a b c : List Row} {k k' : Key} {al al' : Trait} {n n' i i' : Nat} (x : Adds a b k al n i) (y : Adds b c k' al' n' i') :
    ∀ (j : Nat) (k : Key) (al : Trait) (m : Nat), a[j]? = some (k,al,m) → ∃ al' m', c[j]? = some (k,al',m') ∧ al ≤ al' := by
  intro j k al m h
  obtain ⟨a1,m1,h1,l1⟩ := x.keeps j k al m h
  obtain ⟨a2,m2,h2,l2⟩ := y.keeps j k a1 m1 h1
  exact ⟨a2,m2,h2,l1.trans l2⟩

/-! ## The names of one chunk -/

def keyOf (s : NameStats) : Key := (s.meta.mbind,s.name)
def traitOf (s : NameStats) : Trait := ⟨s.align.val,s.meta.flags.val,s.alloc⟩
def traitOfH (h : Header) : Trait := ⟨h.align.val,h.meta.flags.val,h.meta.flags.val.testBit 1⟩
def fragRow (s : NameStats) : Row := (keyOf s,traitOf s,s.frags.val)
def byteRow (s : NameStats) : Row := (keyOf s,traitOf s,s.bytes.val)

/-- The sum of one of the counts. -/
def total (rows : List Row) : Nat := (rows.map (·.2.2)).sum

theorem total_mem {rows : List Row} {i : Nat} {k : Key} {a : Trait} {m : Nat} (here : rows[i]? = some (k,a,m)) : m ≤ total rows := by
  unfold total
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : Row => x.2.2) (List.mem_of_getElem? here))

theorem max_val (x y : Std.U64) : (core.cmp.impls.OrdU64.max x y).val = max x.val y.val := by
  simp only [core.cmp.impls.OrdU64.max]
  split <;> scalar_tac

theorem vec_at {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  simp only [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize]
  split
  · rename_i no; have no := no.symm.trans (show v.val[i.val]? = some x from h); simp at no
  · rename_i y eq; rw [show v.val[i.val]? = some y from eq] at h; cases h; rfl

theorem same_set {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) : l.set i x = l := by
  refine List.ext_getElem? fun j => ?_
  by_cases eq : i = j
  · subst eq; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1,h]
  · rw [List.getElem?_set_ne eq]

theorem map_at {α β : Type} {l : List α} {f : α → β} {i : Nat} {y : β} (h : (l.map f)[i]? = some y) : ∃ x, l[i]? = some x ∧ f x = y := by
  rw [List.getElem?_map] at h
  exact Option.map_eq_some_iff.mp h

/-- The test for `SHF_ALLOC`. -/
theorem loads {alloc : Std.U64} (is : bald_elf_types.SHF_ALLOC = ok alloc) (flags : Std.U64) : ((flags &&& alloc) != 0#u64) = flags.val.testBit 1 := by
  have two : alloc.val = 2^1 := by
    have : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
      simp only [bald_elf_types.SHF_ALLOC]
      rw [Straight.shl _ _ (by decide)]
      rfl
    rw [this] at is
    rw [← Result.ok_injective is]; rfl
  have val : (flags &&& alloc).val = 2^1 * (flags.val.testBit 1).toNat := by rw [UScalar.val_and,two,Nat.and_two_pow,Nat.mul_comm]
  cases b : flags.val.testBit 1 <;> rw [b] at val
  · have : flags &&& alloc = 0#u64 := UScalar.eq_of_val_eq val
    simp [this]
  · refine bne_iff_ne.mpr fun no => ?_
    rw [no] at val
    exact absurd val (by decide)

theorem chunk_add (c : ChunkNames) (h : Header) (own : Option Std.Usize) (good : Indexed c.index_of (c.stats.val.map keyOf))
    (frags : total (c.stats.val.map fragRow) + (own.map (·.val)).getD 0 ≤ Std.Usize.max)
    (bytes : total (c.stats.val.map byteRow) + (own.map fun _ => h.size.val).getD 0 < 2^64) :
    Gives (ChunkNames.add c h own) fun r => Indexed r.2.index_of (r.2.stats.val.map keyOf) ∧
      Adds (c.stats.val.map fragRow) (r.2.stats.val.map fragRow) (h.meta.mbind,h.name) (traitOfH h) ((own.map (·.val)).getD 0) r.1.val ∧
      Adds (c.stats.val.map byteRow) (r.2.stats.val.map byteRow) (h.meta.mbind,h.name) (traitOfH h) ((own.map fun _ => h.size.val).getD 0) r.1.val := by
  unfold ChunkNames.add
  dsimp only
  refine Gives.step fun r find => ?_
  have find := find_sound _ c.index_of _ (h.meta.mbind,h.name) good _ (by simp) (fun i k here => by
    obtain ⟨x,at_,rfl⟩ := map_at here
    show ChunkNames.add.closure.Insts.CoreOpsFunctionFnTupleUsizePairU32Shared1SliceU8.call c.stats i = _
    unfold ChunkNames.add.closure.Insts.CoreOpsFunctionFnTupleUsizePairU32Shared1SliceU8.call
    rw [vec_at at_]
    simp [keyOf]) r find
  obtain ⟨slot,index⟩ := r
  dsimp only at find ⊢
  -- The list in which the row is changed.
  refine Gives.step fun v v_ => Gives.step fun pair got_ => ?_
  obtain ⟨s,back⟩ := pair
  obtain ⟨here,put⟩ := got_mut _ got_
  dsimp only at here put ⊢
  have rows : (v = c.stats ∧ keyOf s = (h.meta.mbind,h.name) ∧ Indexed index (c.stats.val.map keyOf)) ∨
      (slot.val = c.stats.val.length ∧ keyOf s = (h.meta.mbind,h.name) ∧ s.align.val = 1 ∧ s.meta.flags = h.meta.flags ∧ s.frags.val = 0 ∧ s.bytes.val = 0 ∧ v.val = c.stats.val ++ [s] ∧
        Indexed index (c.stats.val.map keyOf ++ [(h.meta.mbind,h.name)])) := by
    rcases find with ⟨old,good⟩ | ⟨new,good⟩
    · refine .inl ?_
      obtain ⟨x,at_,eq⟩ := map_at old
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      rw [ite_eq_right (fun e => by have := congrArg UScalar.val e; simp at this; omega)] at v_
      obtain rfl := (show c.stats = v by simpa using v_)
      rw [at_] at here; cases here
      exact ⟨rfl,eq,good⟩
    · refine .inr ?_
      rw [List.length_map] at new
      rw [ite_eq_left (UScalar.eq_of_val_eq (by simp [new]))] at v_
      have is := pushed v v_
      rw [is,new] at here
      simp only [List.getElem?_append_right (le_refl _),Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at here
      subst here
      exact ⟨new,rfl,rfl,rfl,rfl,rfl,is,good⟩
  simp only [lift,bind_ok]
  refine Gives.step fun alloc alloc_ => ?_
  have loads := loads alloc_ h.meta.flags
  -- What is written there has the same name.
  have close (w : NameStats) (key : keyOf w = keyOf s) (al : traitOf w = (traitOf s).join (traitOfH h)) (m n : Nat) (fm : w.frags.val = s.frags.val + m) (bm : w.bytes.val = s.bytes.val + n) :
      Indexed index ((back w).val.map keyOf) ∧ Adds (c.stats.val.map fragRow) ((back w).val.map fragRow) (h.meta.mbind,h.name) (traitOfH h) m slot.val ∧
        Adds (c.stats.val.map byteRow) ((back w).val.map byteRow) (h.meta.mbind,h.name) (traitOfH h) n slot.val := by
    rw [put w]
    simp only [List.map_set]
    rcases rows with ⟨rfl,ks,good⟩ | ⟨new,ks,one,same,f0,b0,is,good⟩
    · refine ⟨?_,?_,?_⟩
      · rw [key,same_set (by rw [List.getElem?_map,here]; rfl)]
        exact good
      · have := adds_set (align := traitOfH h) (n := m) (show (c.stats.val.map fragRow)[slot.val]? = some (keyOf s,traitOf s,s.frags.val) by rw [List.getElem?_map,here]; rfl)
        rw [ks] at this
        simpa only [fragRow,key,ks,al,fm] using this
      · have := adds_set (align := traitOfH h) (n := n) (show (c.stats.val.map byteRow)[slot.val]? = some (keyOf s,traitOf s,s.bytes.val) by rw [List.getElem?_map,here]; rfl)
        rw [ks] at this
        simpa only [byteRow,key,ks,al,bm] using this
    · rw [is,new]
      refine ⟨?_,?_,?_⟩
      · simpa [key,ks] using good
      · have := adds_push (before := c.stats.val.map fragRow) (k := (h.meta.mbind,h.name)) (n := m) (Trait.right (traitOf s) (traitOfH h)) (by simp [Trait.join,traitOf,one])
        simpa [fragRow,key,ks,al,fm,f0] using this
      · have := adds_push (before := c.stats.val.map byteRow) (k := (h.meta.mbind,h.name)) (n := n) (Trait.right (traitOf s) (traitOfH h)) (by simp [Trait.join,traitOf,one])
        simpa [byteRow,key,ks,al,bm,b0] using this
  -- The counts of the row do not overflow.
  have small : s.frags.val ≤ total (c.stats.val.map fragRow) ∧ s.bytes.val ≤ total (c.stats.val.map byteRow) := by
    rcases rows with ⟨rfl,_⟩ | ⟨_,_,_,_,f0,b0,_⟩
    · exact ⟨total_mem (k := keyOf s) (a := traitOf s) (by rw [List.getElem?_map,here]; rfl),total_mem (k := keyOf s) (a := traitOf s) (by rw [List.getElem?_map,here]; rfl)⟩
    · omega
  cases own with
  | none =>
    refine Gives.ret ?_
    refine close _ ?_ ?_ 0 0 ?_ ?_
    · rfl
    · simp only [traitOf,traitOfH,Trait.join,max_val,UScalar.val_or,loads]
    · rfl
    · rfl
  | some n =>
    simp only [Option.map_some,Option.getD_some] at frags bytes ⊢
    obtain ⟨f1,run,wraps,sum⟩ := Straight.plusSize s.frags n (by omega)
    obtain ⟨b1,run',wraps',sum'⟩ := Straight.plus64 s.bytes h.size (by scalar_tac)
    simp only [run,wraps,run',wraps',lift,bind_ok]
    refine Gives.ret ?_
    refine close _ ?_ ?_ n.val h.size.val ?_ ?_
    · rfl
    · simp only [traitOf,traitOfH,Trait.join,max_val,UScalar.val_or,loads]
    · exact sum
    · exact sum'

/-! ## The names of the link -/

/-- The vectors of `NameGroups` hold these rows. -/
structure Grouped (g : NameGroups) (rows : List Row) : Prop where
  names : g.names.val = rows.map (·.1.2)
  meta_ : g.name_meta.val.map (·.mbind) = rows.map (·.1.1)
  align : g.name_align.val.map (·.val) = rows.map (·.2.1.align)
  flags : g.name_meta.val.map (·.flags.val) = rows.map (·.2.1.flags)
  frags : g.representative_frags_by_name.val.map (·.val) = rows.map (·.2.2)
  alloc : g.name_alloc.val = rows.map (·.2.1.alloc)
  index : Indexed g.index_of (rows.map (·.1))

theorem index_known (v : Std.Usize) (small : v.val < 2^32) : ∀ r, MergeNameId.from_usize_unchecked v = ok r → r.val = v.val := by
  intro r ran
  unfold MergeNameId.from_usize_unchecked at ran
  have cast : (UScalar.cast .U32 v : Std.U32).val = v.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
  simp only [lift,bind_ok] at ran
  first
    | (obtain ⟨_,_,ran⟩ := bound (m := massert _) ran; obtain rfl := (show _ = r by simpa using ran); exact cast)
    | (obtain rfl := (show _ = r by simpa using ran); exact cast)

theorem group_add (g : NameGroups) (s : NameStats) {rows : List Row} (h : Grouped g rows) (few : rows.length < 2^32)
    (frags : total rows + s.frags.val ≤ Std.Usize.max) (bytes : g.representative_bytes.val + s.bytes.val < 2^64) :
    Gives (NameGroups.add g s) fun r => ∃ rows', Grouped r.2 rows' ∧ Adds rows rows' (keyOf s) (traitOf s) s.frags.val r.1.val ∧
      r.2.representative_bytes.val = g.representative_bytes.val + s.bytes.val := by
  have size : g.names.val.length = rows.length := by rw [h.names]; simp
  unfold NameGroups.add
  dsimp only
  refine Gives.step fun r find => ?_
  have find := find_sound _ g.index_of _ (keyOf s) h.index _ (by simp [size]) (fun i k here => by
    obtain ⟨x,at_,rfl⟩ := map_at here
    have one : g.names.val[i.val]? = some x.1.2 := by rw [h.names,List.getElem?_map,at_]; rfl
    obtain ⟨m,two,eq⟩ := map_at (show (g.name_meta.val.map (·.mbind))[i.val]? = some x.1.1 by rw [h.meta_,List.getElem?_map,at_]; rfl)
    show NameGroups.add.closure.Insts.CoreOpsFunctionFnTupleUsizePairU32Shared1SliceU8.call (g.names,g.name_meta) i = _
    unfold NameGroups.add.closure.Insts.CoreOpsFunctionFnTupleUsizePairU32Shared1SliceU8.call
    change (do let mm : MergeMetadata ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice MergeMetadata) g.name_meta i
               let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice Std.U8)) g.names i
               ok (mm.mbind,s)) = _
    simp only [vec_at one,vec_at two,bind_tc_ok,eq]) r find
  obtain ⟨slot,index⟩ := r
  dsimp only at find ⊢
  refine Gives.step fun five five_ => ?_
  obtain ⟨names1,meta1,align1,frags1,alloc1⟩ := five
  -- The rows, with an empty one for a new name.
  have rows1 : ∃ (rows1 : List Row) (a : Trait) (m : Nat), rows1[slot.val]? = some (keyOf s,a,m) ∧ names1.val = rows1.map (·.1.2) ∧ meta1.val.map (·.mbind) = rows1.map (·.1.1) ∧
      align1.val.map (·.val) = rows1.map (·.2.1.align) ∧ meta1.val.map (·.flags.val) = rows1.map (·.2.1.flags) ∧ frags1.val.map (·.val) = rows1.map (·.2.2) ∧ alloc1.val = rows1.map (·.2.1.alloc) ∧ Indexed index (rows1.map (·.1)) ∧
      slot.val ≤ rows.length ∧ m ≤ total rows ∧ ∀ n : Nat, Adds rows (rows1.set slot.val (keyOf s,a.join (traitOf s),m+n)) (keyOf s) (traitOf s) n slot.val := by
    rcases find with ⟨old,good⟩ | ⟨new,good⟩
    · obtain ⟨⟨k,a,m⟩,at_,eq⟩ := map_at old
      dsimp only at eq
      subst eq
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      rw [ite_eq_right (fun e => by have := congrArg UScalar.val e; simp at this; omega)] at five_
      simp only [ok.injEq,Prod.mk.injEq] at five_
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := five_
      exact ⟨rows,a,m,at_,h.names,h.meta_,h.align,h.flags,h.frags,h.alloc,good,by omega,total_mem at_,fun n => adds_set at_⟩
    · rw [List.length_map] at new
      rw [ite_eq_left (UScalar.eq_of_val_eq (by simp [new,size]))] at five_
      obtain ⟨v5,p5,five_⟩ := bound five_
      obtain ⟨v6,p6,five_⟩ := bound five_
      obtain ⟨v7,p7,five_⟩ := bound five_
      obtain ⟨v8,p8,five_⟩ := bound five_
      obtain ⟨v9,p9,five_⟩ := bound five_
      simp only [ok.injEq,Prod.mk.injEq] at five_
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := five_
      refine ⟨rows ++ [(keyOf s,⟨1,s.meta.flags.val,false⟩,0)],⟨1,s.meta.flags.val,false⟩,0,by rw [new]; simp,?_,?_,?_,?_,?_,?_,by simpa using good,by omega,Nat.zero_le _,fun n => ?_⟩
      · rw [pushed _ p5,h.names]; simp [keyOf]
      · rw [pushed _ p6,List.map_append,h.meta_]; simp [keyOf]
      · rw [pushed _ p7,List.map_append,h.align]; simp
      · rw [pushed _ p6,List.map_append,h.flags]; simp
      · rw [pushed _ p8,List.map_append,h.frags]; simp
      · rw [pushed _ p9,h.alloc]; simp
      · rw [new]
        have := adds_push (before := rows) (k := keyOf s) (n := n) (Trait.right ⟨1,s.meta.flags.val,false⟩ (traitOf s)) rfl
        simpa using this
  obtain ⟨rows1,a,m,at_,n1,m1,a1,l1,f1,c1,good,low,most,adds⟩ := rows1
  simp only [lift,bind_ok]
  refine Gives.step fun top top_ => Gives.step fun p2 got2 => Gives.step fun p3 got3 => Gives.step fun p4 got4 => ?_
  obtain ⟨x2,back2⟩ := p2
  obtain ⟨x3,back3⟩ := p3
  obtain ⟨x4,back4⟩ := p4
  have top_ := got top top_
  obtain ⟨_,put2⟩ := got_mut _ got2
  obtain ⟨h3,put3⟩ := got_mut _ got3
  obtain ⟨h4,put4⟩ := got_mut _ got4
  dsimp only at put2 h3 put3 h4 put4 ⊢
  have top_ : top.val = a.align := by
    have := congrArg (·[slot.val]?) a1
    simp only [List.getElem?_map,top_,at_,Option.map_some,Option.some.injEq] at this
    exact this
  have x4_ : x4.val = m := by
    have := congrArg (·[slot.val]?) f1
    simp only [List.getElem?_map,h4,at_,Option.map_some,Option.some.injEq] at this
    exact this
  have x3_ : x3.mbind = s.meta.mbind := by
    have := congrArg (·[slot.val]?) m1
    simp only [List.getElem?_map,h3,at_,Option.map_some,Option.some.injEq] at this
    exact this
  have flags_ : x3.flags.val = a.flags := by
    have := congrArg (·[slot.val]?) l1
    simp only [List.getElem?_map,h3,at_,Option.map_some,Option.some.injEq] at this
    exact this
  have close (count : Std.Usize) (sum : Std.U64) (p5 : Bool × (Bool → alloc.vec.Vec Bool)) (ni : MergeNameId) (count_ : count.val = x4.val + s.frags.val)
      (sum_ : sum.val = g.representative_bytes.val + s.bytes.val) (got5 : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) alloc1 slot = ok p5)
      (ni_ : MergeNameId.from_usize_unchecked slot = ok ni) : ∃ rows',
        Grouped ⟨names1,back3 { x3 with flags := x3.flags ||| s.meta.flags },back2 (core.cmp.impls.OrdU64.max top s.align),back4 count,p5.2 (p5.1 || s.alloc),sum,index⟩ rows' ∧
          Adds rows rows' (keyOf s) (traitOf s) s.frags.val ni.val ∧ sum.val = g.representative_bytes.val + s.bytes.val := by
    have ni_ := index_known slot (by omega) ni ni_
    obtain ⟨h5,put5⟩ := got_mut _ got5
    rw [c1,List.getElem?_map,at_] at h5
    have h5 := Option.some.inj h5
    refine ⟨rows1.set slot.val (keyOf s,a.join (traitOf s),m + s.frags.val),⟨?_,?_,?_,?_,?_,?_,?_⟩,by rw [ni_]; exact adds _,sum_⟩
    · dsimp only; rw [List.map_set,n1]; exact (same_set (by rw [List.getElem?_map,at_]; rfl)).symm
    · dsimp only; rw [put3,List.map_set,List.map_set,m1]; dsimp only; rw [x3_]; rfl
    · dsimp only; rw [put2,List.map_set,List.map_set,a1,max_val,top_]; rfl
    · dsimp only; rw [put3,List.map_set,List.map_set,l1]; dsimp only; rw [UScalar.val_or,flags_]; rfl
    · dsimp only; rw [put4,List.map_set,List.map_set,f1,count_,x4_]
    · dsimp only; rw [put5,List.map_set,c1,← h5]; rfl
    · dsimp only; rw [List.map_set]; exact (same_set (l := rows1.map (·.1)) (by rw [List.getElem?_map,at_]; rfl)).symm ▸ good
  obtain ⟨count,run,wraps,count_⟩ := Straight.plusSize x4 s.frags (by omega)
  obtain ⟨sum,run',wraps',sum_⟩ := Straight.plus64 g.representative_bytes s.bytes (by scalar_tac)
  first
    | exact Gives.step fun c c_ => Gives.step fun p5 got5 => Gives.step fun d d_ => Gives.step fun ni ni_ => Gives.ret (close c d p5 ni
        (by obtain rfl := (show count = c by simpa using run.symm.trans c_); exact count_) (by obtain rfl := (show sum = d by simpa using run'.symm.trans d_); exact sum_) got5 ni_)
    | exact Gives.step fun p5 got5 => Gives.step fun ni ni_ => Gives.ret (close _ _ p5 ni ((congrArg UScalar.val wraps).trans count_) ((congrArg UScalar.val wraps').trans sum_) got5 ni_)

#print axioms adds_set
#print axioms adds_push
#print axioms chunk_add
#print axioms group_add
end bald_layout_bin_merge_names
