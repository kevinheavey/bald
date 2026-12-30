import MachoOrderFile
import MachoSteps
import ParLaws
import Straight
import Mathlib.Order.Prod.Lex.Basic

/-! `bald-macho-order-file` lists every atom once, in whatever order: file by file, and with an order file those that it names first. -/
open Aeneas Aeneas.Std Result bald_macho_order_file
open LoopInverse (step got rounds indexed)
open MachoSteps (next_is number_is numbered_is pushed lent)
open core.iter.traits.iterator
namespace MachoOrder
-- The overflow mode decides which form of a step applies.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- An atom as its file and section. -/
def place (a : bald_macho_ids.AtomId) : Nat × Nat := (a.object.val,a.section.val)

/-- Numbers of files and sections fit into the 32 bits that atoms have for them. -/
def Small (objects : List bald_macho_input.MachoObject) : Prop := objects.length ≤ 2^32 ∧ ∀ o ∈ objects, o.sections.val.length ≤ 2^32

/-- The sections of a file. -/
def count (objects : List bald_macho_input.MachoObject) (file : Nat) : Nat := ((objects[file]?).map (·.sections.val.length)).getD 0

/-- The atoms of some files. -/
def atoms (objects : List bald_macho_input.MachoObject) (files : List Nat) : List (Nat × Nat) := files.flatMap fun f => (List.range (count objects f)).map (f,·)

theorem atom_is {f s : Std.Usize} {a} (hf : f.val < 2^32) (hs : s.val < 2^32) (run : bald_macho_ids.AtomId.from_indices_unchecked f s = ok a) : place a = (f.val,s.val) := by
  unfold bald_macho_ids.AtomId.from_indices_unchecked bald_macho_ids.ObjectId.from_usize_unchecked bald_macho_ids.InputSectionId.from_usize_unchecked bald_macho_ids.AtomId.new at run
  simp only [lift,bind_ok] at run
  have is : a = ⟨UScalar.cast .U32 f,UScalar.cast .U32 s⟩ := by
    first
    | exact (got run).symm
    | obtain ⟨_,one,run1⟩ := step run
      obtain ⟨_,_,one1⟩ := step one
      obtain rfl := got one1
      obtain ⟨_,two,run2⟩ := step run1
      obtain ⟨_,_,two1⟩ := step two
      obtain rfl := got two1
      exact (got run2).symm
  rw [is]
  show ((UScalar.cast .U32 f : Std.U32).val,(UScalar.cast .U32 s : Std.U32).val) = _
  rw [UScalar.cast_val_eq,UScalar.cast_val_eq]
  exact congrArg₂ Prod.mk (Nat.mod_eq_of_lt hf) (Nat.mod_eq_of_lt hs)

/-- `every` goes through the sections of a file. -/
theorem file_is {file count : Std.Usize} {old new : alloc.vec.Vec bald_macho_ids.AtomId} (hf : file.val < 2^32) (hs : count.val ≤ 2^32)
    (run : every_loop0_loop0 ⟨0#usize,count⟩ old file = ok new) : new.val.map place = old.val.map place ++ (List.range count.val).map (file.val,·) := by
  unfold every_loop0_loop0 at run
  refine rounds (left := fun x => count.val-x.1.start.val)
    (keeps := fun x => x.1.end = count ∧ x.1.start.val ≤ count.val ∧ x.2.val.map place = old.val.map place ++ (List.range x.1.start.val).map (file.val,·))
    (post := fun r => r.val.map place = old.val.map place ++ (List.range count.val).map (file.val,·)) ?_ ?_ _ _ ⟨rfl,Nat.zero_le _,by simp⟩ run
  · rintro ⟨r,v⟩ ⟨r',v'⟩ ⟨e,most,is⟩ one
    change every_loop0_loop0.body _ _ _ = _ at one
    unfold every_loop0_loop0.body at one
    obtain ⟨⟨o,r1⟩,next,one1⟩ := step one
    dsimp only at e most is
    rcases number_is next with ⟨rfl,_⟩ | ⟨rfl,less,s_,e_⟩
    · simp at one1
    rw [e] at less
    obtain ⟨a,a_,one2⟩ := step one1
    obtain ⟨v1,v1_,one3⟩ := step one2
    obtain ⟨rfl,rfl⟩ : r1 = r' ∧ v1 = v' := by simpa using got one3
    refine ⟨⟨e_.trans e,by dsimp only; omega,?_⟩,by dsimp only; omega⟩
    dsimp only
    rw [pushed v1_,List.map_append,is,s_,List.range_succ,List.map_append,List.append_assoc]
    simp [atom_is hf (by omega) a_]
  · rintro ⟨r,v⟩ out ⟨e,most,is⟩ one
    change every_loop0_loop0.body _ _ _ = _ at one
    unfold every_loop0_loop0.body at one
    obtain ⟨⟨o,r1⟩,next,one1⟩ := step one
    dsimp only at e most is
    rcases number_is next with ⟨rfl,past⟩ | ⟨rfl,_⟩
    · obtain rfl : v = out := by simpa using got one1
      rw [e] at past
      rwa [show r.start.val = count.val by omega] at is
    · obtain ⟨_,_,one2⟩ := step one1
      obtain ⟨_,_,one3⟩ := step one2
      simp at one3

/-- **`every` lists every atom of the files.** -/
theorem every_is {objects : Slice bald_macho_input.MachoObject} {files : Slice Std.Usize} {out : alloc.vec.Vec bald_macho_ids.AtomId} (small : Small objects.val)
    (run : every objects files = ok out) : out.val.map place = atoms objects.val (files.val.map (·.val)) := by
  unfold every every_loop0 at run
  obtain ⟨_,_,run⟩ := step run
  obtain ⟨it0,begin_,run1⟩ := step run
  obtain rfl : (⟨files,0⟩ : core.slice.iter.Iter _) = it0 := got begin_
  refine rounds (left := fun x => files.val.length-x.1.i)
    (keeps := fun x => x.1.slice = files ∧ x.2.val.map place = atoms objects.val ((files.val.take x.1.i).map (·.val)))
    (post := fun r => r.val.map place = atoms objects.val (files.val.map (·.val))) ?_ ?_ _ _ ⟨rfl,by simp [atoms,alloc.vec.Vec.with_capacity]⟩ run1
  · rintro ⟨it,v⟩ ⟨it',v'⟩ ⟨sl,is⟩ one
    change every_loop0.body _ _ _ = _ at one
    unfold every_loop0.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    dsimp only at sl is
    rcases next_is next with ⟨rfl,_⟩ | ⟨f,rfl,f_,sl',i'⟩
    · simp at one1
    rw [sl] at f_
    obtain ⟨m,m_,one2⟩ := step one1
    obtain ⟨v1,v1_,one3⟩ := step one2
    obtain ⟨rfl,rfl⟩ : it1 = it' ∧ v1 = v' := by simpa using got one3
    have there := indexed m_
    have less := (List.getElem?_eq_some_iff.mp f_).1
    refine ⟨⟨sl'.trans sl,?_⟩,by dsimp only; omega⟩
    dsimp only
    rw [file_is (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp there).1 small.1) (by simpa using small.2 m (List.mem_of_getElem? there)) v1_,is,i',List.take_add_one,f_]
    simp [atoms,count,there]
  · rintro ⟨it,v⟩ out ⟨sl,is⟩ one
    change every_loop0.body _ _ _ = _ at one
    unfold every_loop0.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    dsimp only at sl is
    rcases next_is next with ⟨rfl,past⟩ | ⟨f,rfl,_⟩
    · obtain rfl : v = out := by simpa using got one1
      rwa [List.take_of_length_le (by rw [← sl]; exact past)] at is
    · obtain ⟨_,_,one2⟩ := step one1
      obtain ⟨_,_,one3⟩ := step one2
      simp at one3

/-! ### The atoms that an order file names -/

/-- An atom with its rank, in a file that has this position among all. -/
abbrev Row := Std.Usize × bald_macho_ids.AtomId

/-- The atom that a row is about. -/
def named (files : List Nat) (x : Row) : Nat × Nat := ((files[x.2.object.val]?).getD 0,x.2.section.val)

/-- The atoms of both lists. -/
def both (files : List Nat) (first : List Row) (rest : List bald_macho_ids.AtomId) : List (Nat × Nat) := first.map (named files) ++ rest.map place

theorem split_is {F : Type} {fn : core.ops.function.FnMut F Std.Usize (Option Std.Usize)} {files : List Nat} {f : Std.Usize × Std.Usize} {count : Std.Usize} {rank : F}
    {first first' : alloc.vec.Vec Row} {rest rest' : alloc.vec.Vec bald_macho_ids.AtomId} (at_ : files[f.1.val]? = some f.2.val) (hp : f.1.val < 2^32) (hf : f.2.val < 2^32)
    (hs : count.val ≤ 2^32) (run : split fn f count rank first rest = ok (first',rest')) :
    (both files first'.val rest'.val).Perm (both files first.val rest.val ++ (List.range count.val).map (f.2.val,·)) := by
  obtain ⟨position,file⟩ := f
  unfold split split_loop at run
  refine rounds (left := fun x => count.val-x.1.start.val)
    (keeps := fun x => x.1.end = count ∧ x.1.start.val ≤ count.val ∧
      (both files x.2.2.1.val x.2.2.2.val).Perm (both files first.val rest.val ++ (List.range x.1.start.val).map (file.val,·)))
    (post := fun r => (both files r.1.val r.2.val).Perm (both files first.val rest.val ++ (List.range count.val).map (file.val,·))) ?_ ?_ _ _ ⟨rfl,Nat.zero_le _,by simp⟩ run
  · rintro ⟨r,g,v,w⟩ ⟨r',g',v',w'⟩ ⟨e,most,is⟩ one
    change split_loop.body _ _ _ _ _ _ _ = _ at one
    unfold split_loop.body at one
    obtain ⟨⟨o,r1⟩,next,one1⟩ := step one
    dsimp only at e most is
    rcases number_is next with ⟨rfl,_⟩ | ⟨rfl,less,s_,e_⟩
    · simp at one1
    rw [e] at less
    obtain ⟨⟨k,g1⟩,_,one2⟩ := step one1
    have grown : (both files first.val rest.val ++ (List.range (r.start.val+1)).map (file.val,·)) =
        (both files first.val rest.val ++ (List.range r.start.val).map (file.val,·)) ++ [(file.val,r.start.val)] := by
      rw [List.range_succ,List.map_append,List.append_assoc]; rfl
    cases k with
    | none =>
      obtain ⟨a,a_,one3⟩ := step one2
      obtain ⟨w1,w1_,one4⟩ := step one3
      obtain ⟨rfl,rfl,rfl,rfl⟩ : r1 = r' ∧ g1 = g' ∧ v = v' ∧ w1 = w' := by simpa using got one4
      refine ⟨⟨e_.trans e,by dsimp only; omega,?_⟩,by dsimp only; omega⟩
      dsimp only
      rw [s_,grown]
      refine List.Perm.trans (.of_eq ?_) (is.append_right _)
      simp [both,pushed w1_,atom_is hf (by omega) a_]
    | some k =>
      obtain ⟨a,a_,one3⟩ := step one2
      obtain ⟨v1,v1_,one4⟩ := step one3
      obtain ⟨rfl,rfl,rfl,rfl⟩ : r1 = r' ∧ g1 = g' ∧ v1 = v' ∧ w = w' := by simpa using got one4
      refine ⟨⟨e_.trans e,by dsimp only; omega,?_⟩,by dsimp only; omega⟩
      dsimp only
      rw [s_,grown]
      refine List.Perm.trans ?_ (is.append_right _)
      have here : named files (k,a) = (file.val,r.start.val) := by
        obtain ⟨h1,h2⟩ := Prod.mk.inj (atom_is hp (by omega) a_)
        unfold named
        rw [h1,h2,show files[position.val]? = some file.val from at_]; rfl
      unfold both
      rw [pushed v1_,List.map_append,List.append_assoc,List.append_assoc,List.map_singleton,here]
      exact List.Perm.append_left _ List.perm_append_comm
  · rintro ⟨r,g,v,w⟩ ⟨v',w'⟩ ⟨e,most,is⟩ one
    change split_loop.body _ _ _ _ _ _ _ = _ at one
    unfold split_loop.body at one
    obtain ⟨⟨o,r1⟩,next,one1⟩ := step one
    dsimp only at e most is
    rcases number_is next with ⟨rfl,past⟩ | ⟨rfl,_⟩
    · obtain ⟨rfl,rfl⟩ : v = v' ∧ w = w' := by simpa using got one1
      rw [e] at past
      rwa [show r.start.val = count.val by omega] at is
    · obtain ⟨⟨k,_⟩,_,one2⟩ := step one1
      cases k <;> (obtain ⟨_,_,one3⟩ := step one2; obtain ⟨_,_,one4⟩ := step one3; simp at one4)

theorem ranked_loop_is {R F : Type} {fn : core.ops.function.FnMut R Std.Usize (Option Std.Usize)} {ranks : core.ops.function.Fn F bald_macho_input.MachoObject R}
    {objects : Slice bald_macho_input.MachoObject} {files : Slice Std.Usize} {f : F} {first : alloc.vec.Vec Row} {rest : alloc.vec.Vec bald_macho_ids.AtomId} (small : Small objects.val)
    (few : files.val.length ≤ 2^32) (run : ranked_loop fn ranks ⟨⟨files,0⟩,0#usize⟩ objects f (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) = ok (first,rest)) :
    (both (files.val.map (·.val)) first.val rest.val).Perm (atoms objects.val (files.val.map (·.val))) := by
  unfold ranked_loop at run
  refine rounds (left := fun x => files.val.length-x.1.iter.i)
    (keeps := fun x => x.1.iter.slice = files ∧ x.1.count.val = x.1.iter.i ∧
      (both (files.val.map (·.val)) x.2.1.val x.2.2.val).Perm (atoms objects.val ((files.val.take x.1.iter.i).map (·.val))))
    (post := fun r => (both (files.val.map (·.val)) r.1.val r.2.val).Perm (atoms objects.val (files.val.map (·.val)))) ?_ ?_ _ _ ⟨rfl,rfl,by simp [atoms,both]⟩ run
  · rintro ⟨it,v,w⟩ ⟨it',v',w'⟩ ⟨sl,at_,is⟩ one
    change ranked_loop.body _ _ _ _ _ _ _ = _ at one
    unfold ranked_loop.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    dsimp only at sl at_ is
    rcases numbered_is next with ⟨rfl,_⟩ | ⟨n,rfl,n_,sl',i',c'⟩
    · simp at one1
    rw [sl] at n_
    obtain ⟨m,m_,one2⟩ := step one1
    obtain ⟨g,_,one3⟩ := step one2
    obtain ⟨⟨v1,w1⟩,split_,one4⟩ := step one3
    obtain ⟨rfl,rfl,rfl⟩ : it1 = it' ∧ v1 = v' ∧ w1 = w' := by simpa using got one4
    have there := indexed m_
    have less := (List.getElem?_eq_some_iff.mp n_).1
    refine ⟨⟨sl'.trans sl,by dsimp only; omega,?_⟩,by dsimp only; omega⟩
    dsimp only
    refine (split_is (by dsimp only; rw [at_,List.getElem?_map,n_]; rfl) (by dsimp only; omega) (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp there).1 small.1)
      (by simpa using small.2 m (List.mem_of_getElem? there)) split_).trans ?_
    refine (is.append_right _).trans (.of_eq ?_)
    rw [i',List.take_add_one,n_]
    simp [atoms,count,there]
  · rintro ⟨it,v,w⟩ ⟨v',w'⟩ ⟨sl,at_,is⟩ one
    change ranked_loop.body _ _ _ _ _ _ _ = _ at one
    unfold ranked_loop.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    dsimp only at sl at_ is
    rcases numbered_is next with ⟨rfl,past⟩ | ⟨n,rfl,_⟩
    · obtain ⟨rfl,rfl⟩ : v = v' ∧ w = w' := by simpa using got one1
      rwa [List.take_of_length_le (by rw [← sl]; exact past)] at is
    · obtain ⟨_,_,one2⟩ := step one1
      obtain ⟨_,_,one3⟩ := step one2
      obtain ⟨_,_,one4⟩ := step one3
      exact absurd (got one4) (by simp)

/-! ### Sorting -/

abbrev Rank := ℕ ×ₗ ℕ ×ₗ ℕ
def key (x : Row) : Rank := toLex (x.1.val,toLex (x.2.object.val,x.2.section.val))

/-- One more field to compare. -/
theorem two {a b : ℕ} {o : Result (Option Ordering)} {α : Type} [LinearOrder α] {x y : α} (next : ∃ p, o = ok (some p) ∧ (p = .lt ↔ x < y)) :
    ∃ p, (match some (compare a b) with | some .eq => o | r => ok r) = ok (some p) ∧ (p = .lt ↔ (toLex (a,x) : ℕ ×ₗ α) < toLex (b,y)) := by
  rw [Prod.Lex.toLex_lt_toLex]
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · rw [Nat.compare_eq_lt.mpr h]; exact ⟨_,rfl,by simp [h]⟩
  · obtain ⟨p,p_,is⟩ := next
    rw [Nat.compare_eq_eq.mpr rfl]
    exact ⟨p,p_,by simp [is]⟩
  · rw [Nat.compare_eq_gt.mpr h]; exact ⟨_,rfl,by simp; omega⟩

abbrev ord := Pair.Insts.CoreCmpOrd core.cmp.OrdUsize bald_macho_ids.AtomId.Insts.CoreCmpOrd

theorem compares (x y : Row) : ∃ p, ord.partialOrdInst.partial_cmp x y = ok (some p) ∧ (p = .lt ↔ key x < key y) := by
  obtain ⟨a,c⟩ := x
  obtain ⟨a',c'⟩ := y
  have atom : ∃ p, bald_macho_ids.AtomId.Insts.CoreCmpPartialOrdAtomId.partial_cmp c c' = ok (some p) ∧
      (p = .lt ↔ (toLex (c.object.val,c.section.val) : ℕ ×ₗ ℕ) < toLex (c'.object.val,c'.section.val)) := by
    obtain ⟨p,p_,is⟩ := two (a := c.object.val) (b := c'.object.val) (o := ok (some (compare c.section.val c'.section.val))) (x := c.section.val) (y := c'.section.val)
      ⟨_,rfl,Nat.compare_eq_lt⟩
    refine ⟨p,p_ ▸ ?_,is⟩
    unfold bald_macho_ids.AtomId.Insts.CoreCmpPartialOrdAtomId.partial_cmp bald_macho_ids.AtomId.Insts.CoreCmpOrd.cmp bald_macho_ids.ObjectId.Insts.CoreCmpOrd.cmp
      bald_macho_ids.InputSectionId.Insts.CoreCmpOrd.cmp
    have h1 : core.cmp.impls.OrdU32.cmp c.object c'.object = compare c.object.val c'.object.val := rfl
    have h2 : core.cmp.impls.OrdU32.cmp c.section c'.section = compare c.section.val c'.section.val := rfl
    simp only [h1,h2,bind_ok]
    cases compare c.object.val c'.object.val <;> simp
  obtain ⟨p,p_,is⟩ := two (a := a.val) (b := a'.val) atom
  refine ⟨p,p_ ▸ ?_,is⟩
  show core.tuple.PartialOrdPair.partial_cmp _ _ _ _ = _
  unfold core.tuple.PartialOrdPair.partial_cmp
  have h1' : core.cmp.impls.PartialOrdUsize.partial_cmp a a' = some (compare a.val a'.val) := rfl
  cases ha : compare a.val a'.val <;> simp [liftFun2,h1',ha]

theorem ordered : core.slice.Slice.SortOrder ord fun x y => decide (key x < key y) := by
  refine ⟨fun x y => ?_,fun x y h => ?_,fun x y z h h' => ?_⟩
  · obtain ⟨p,p_,is⟩ := compares x y
    show core.cmp.PartialOrd.lt_body ord.partialOrdInst.partial_cmp x y = _
    unfold core.cmp.PartialOrd.lt_body
    rw [p_]
    refine (bind_ok _ _).trans (congrArg ok ?_)
    simp [is]
  · simp only [decide_eq_true_iff,decide_eq_false_iff_not] at *; exact not_lt.mpr h.le
  · simp only [decide_eq_false_iff_not,not_lt] at *; exact h.trans h'

theorem copied : ∀ (l : List bald_macho_ids.AtomId) {r}, List.clone bald_macho_ids.AtomId.Insts.CoreCloneClone.clone l = ok r → r.val = l := by
  intro l r run
  obtain ⟨r',run',is,_⟩ := Straight.result (List.clone_spec (clone := bald_macho_ids.AtomId.Insts.CoreCloneClone.clone) (l := l) fun _ _ => rfl)
  obtain rfl := got (run'.symm.trans run)
  exact is

/-- **`joined` names the files** of the first atoms. -/
theorem joined_is {files : Slice Std.Usize} {first : Slice Row} {rest : Slice bald_macho_ids.AtomId} {out : alloc.vec.Vec bald_macho_ids.AtomId}
    (real : ∀ f ∈ files.val, f.val < 2^32) (run : joined files first rest = ok out) : out.val.map place = both (files.val.map (·.val)) first.val rest.val := by
  unfold joined joined_loop at run
  obtain ⟨_,_,run1⟩ := step run
  obtain ⟨it0,begin_,run2⟩ := step run1
  obtain rfl : (⟨first,0⟩ : core.slice.iter.Iter _) = it0 := got begin_
  obtain ⟨v,looped,run3⟩ := step run2
  have half : v.val.map place = first.val.map (named (files.val.map (·.val))) := by
    refine rounds (left := fun x => first.val.length-x.1.i)
      (keeps := fun x => x.1.slice = first ∧ x.2.val.map place = (first.val.take x.1.i).map (named (files.val.map (·.val))))
      (post := fun r => r.val.map place = first.val.map (named (files.val.map (·.val)))) ?_ ?_ _ _ ⟨rfl,by simp [alloc.vec.Vec.with_capacity]⟩ looped
    · rintro ⟨it,v⟩ ⟨it',v'⟩ ⟨sl,is⟩ one
      change joined_loop.body _ _ _ = _ at one
      unfold joined_loop.body at one
      obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
      dsimp only at sl is
      rcases next_is next with ⟨rfl,_⟩ | ⟨⟨r,a⟩,rfl,a_,sl',i'⟩
      · simp at one1
      rw [sl] at a_
      obtain ⟨o1,o1_,one2⟩ := step one1
      obtain rfl := got o1_
      obtain ⟨o2,o2_,one3⟩ := step one2
      obtain rfl := got o2_
      obtain ⟨f,f_,one4⟩ := step one3
      obtain ⟨o3,o3_,one5⟩ := step one4
      obtain rfl := got o3_
      obtain ⟨o4,o4_,one6⟩ := step one5
      obtain rfl := got o4_
      obtain ⟨n,n_,one7⟩ := step one6
      obtain ⟨w,w_,one8⟩ := step one7
      obtain ⟨rfl,rfl⟩ : it1 = it' ∧ w = v' := by simpa using got one8
      have wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by simp
      have there := indexed f_
      rw [wide] at there
      have less := (List.getElem?_eq_some_iff.mp a_).1
      have here := atom_is (real f (List.mem_of_getElem? there)) (by rw [wide]; exact a.section.hBounds) n_
      refine ⟨⟨sl'.trans sl,?_⟩,by dsimp only; omega⟩
      dsimp only
      rw [pushed w_,List.map_append,is,i',List.take_add_one,a_,List.map_append]
      refine congrArg _ ?_
      show [place n] = [named _ (r,a)]
      rw [here,wide]
      unfold named
      rw [List.getElem?_map,there]; rfl
    · rintro ⟨it,v⟩ out ⟨sl,is⟩ one
      change joined_loop.body _ _ _ = _ at one
      unfold joined_loop.body at one
      obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
      dsimp only at sl is
      rcases next_is next with ⟨rfl,past⟩ | ⟨⟨r,a⟩,rfl,_⟩
      · obtain rfl : v = out := by simpa using got one1
        rwa [List.take_of_length_le (by rw [← sl]; exact past)] at is
      · obtain ⟨_,_,one2⟩ := step one1
        obtain ⟨_,_,one3⟩ := step one2
        obtain ⟨_,_,one4⟩ := step one3
        obtain ⟨_,_,one5⟩ := step one4
        obtain ⟨_,_,one6⟩ := step one5
        obtain ⟨_,_,one7⟩ := step one6
        obtain ⟨_,_,one8⟩ := step one7
        simp at one8
  unfold alloc.vec.Vec.extend_from_slice at run3
  split at run3
  · obtain ⟨c,c_,run4⟩ := step run3
    rw [← got run4]
    unfold both
    rw [show (alloc.vec.Vec.from (v.val ++ c.val) _).val = v.val ++ c.val from alloc.vec.Vec.from_val _ _,List.map_append,half,copied _ c_]
  · simp at run3

/-- **`ranked` lists every atom of the files**, those with a rank first. -/
theorem ranked_is {R F : Type} {fn : core.ops.function.FnMut R Std.Usize (Option Std.Usize)} {ranks : core.ops.function.Fn F bald_macho_input.MachoObject R}
    {objects : Slice bald_macho_input.MachoObject} {files : Slice Std.Usize} {f : F} {out : AtomOrder} (small : Small objects.val)
    (all : (files.val.map (·.val)).Perm (List.range objects.val.length)) (run : ranked fn ranks objects files f = ok out) :
    (out.atoms.val.map place).Perm (atoms objects.val (files.val.map (·.val))) := by
  unfold ranked at run
  obtain ⟨_,_,run⟩ := step run
  obtain ⟨it0,begin_,run1⟩ := step run
  obtain rfl : (⟨files,0⟩ : core.slice.iter.Iter _) = it0 := got begin_
  obtain ⟨it1,begin1,run1⟩ := step run1
  obtain rfl : (⟨⟨files,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter _)) = it1 := got begin1
  obtain ⟨⟨first,rest⟩,looped,run2⟩ := step run1
  obtain ⟨⟨s,back⟩,lent_,run3⟩ := step run2
  obtain ⟨s_,back_⟩ := lent lent_
  obtain ⟨t,sorted,run4⟩ := step run3
  obtain ⟨t',sorted',perm,_⟩ := Straight.result (core.slice.Slice.sort_unstable.spec ord s _ ordered)
  obtain rfl := got (sorted'.symm.trans sorted)
  obtain ⟨v,v_,run5⟩ := step run4
  obtain rfl := got run5
  have same {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have real : ∀ f ∈ files.val, f.val < 2^32 := fun f m =>
    Nat.lt_of_lt_of_le (List.mem_range.mp (all.mem_iff.mp (List.mem_map_of_mem (f := fun f : Std.Usize => f.val) m))) small.1
  have few : files.val.length ≤ 2^32 := by
    have := all.length_eq
    rw [List.length_map,List.length_range] at this
    rw [this]; exact small.1
  show (v.val.map place).Perm _
  rw [joined_is real v_,same,same,back_]
  refine List.Perm.trans ?_ (ranked_loop_is small few looped)
  unfold both
  exact ((perm.trans (.of_eq s_)).map _).append_right _

/-- **The files in another order**, if they have one. -/
theorem files_is {objects : Slice bald_macho_input.MachoObject} {v : alloc.vec.Vec Std.Usize} (run : files objects = ok (some v)) :
    (v.val.map (·.val)).Perm (List.range objects.val.length) := by
  unfold files at run
  obtain ⟨_,_,run1⟩ := step run
  obtain ⟨⟨b,_⟩,_,run2⟩ := step run1
  cases b with
  | false => simp [core.bool.Bool.then] at run2
  | true =>
  obtain ⟨w,w_,run3⟩ := step (show files.closure_1.Insts.CoreOpsFunctionFnOnceTupleVecUsize.call_once objects () >>= (fun x => ok (some x)) = ok (some v) from run2)
  obtain rfl := Option.some.inj (got run3)
  unfold files.closure_1.Insts.CoreOpsFunctionFnOnceTupleVecUsize.call_once at w_
  obtain ⟨u,u_,run4⟩ := step w_
  obtain ⟨xs,yields,xs_⟩ := Iterator.Yields.range 0#usize (Slice.len objects)
  have is := MachoSteps.collected u_
  rw [yields.contents] at is
  have is : xs = u.val := by simpa using got is
  have all : u.val.map UScalar.val = List.range objects.val.length := by rw [← is,xs_,List.range_eq_range']; simp
  obtain ⟨⟨s,back⟩,lent_,run5⟩ := step run4
  obtain ⟨s_,back_⟩ := lent lent_
  obtain ⟨t,sorted,run6⟩ := step run5
  obtain rfl := got run6
  rw [back_,← all,← s_]
  refine List.Perm.map _ ?_
  let at_ (x : Std.Usize) : Nat := ((objects.val[x.val]?).map (·.layout_order.val)).getD 0
  let k (x : Std.Usize) : ℕ ×ₗ ℕ := toLex (at_ x,x.val)
  have known : ∀ x ∈ s.val, ∃ n : Std.U32, files.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared6UsizePairU32Usize.call_mut objects x = ok ((n,x),objects) ∧ n.val = at_ x := by
    intro x m
    have less : x.val < objects.val.length := by
      have : x.val ∈ u.val.map UScalar.val := List.mem_map_of_mem (s_ ▸ m)
      rw [all] at this; exact List.mem_range.mp this
    obtain ⟨o,o_,_⟩ := Straight.result (Slice.index_usize_spec objects x less)
    refine ⟨o.layout_order,?_,by simp [at_,indexed o_]⟩
    unfold files.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared6UsizePairU32Usize.call_mut
    rw [o_]; exact bind_ok _ _
  have order : bald_par.sort.Order (fun x y => do
      let (a,_) ← files.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared6UsizePairU32Usize.call_mut objects x
      let (b,_) ← files.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared6UsizePairU32Usize.call_mut objects y
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU32 core.cmp.OrdUsize).cmp a b) s.val fun x y => decide (k x < k y) := by
    refine ⟨fun x hx y hy => ?_,fun x hx y hy h => ?_,fun x hx y hy z hz h h' => ?_⟩
    · obtain ⟨n,n_,hn⟩ := known x hx
      obtain ⟨m,m_,hm⟩ := known y hy
      beta_reduce
      rw [n_,m_]
      refine ⟨if compare n.val m.val = .eq then compare x.val y.val else compare n.val m.val,(bind_ok _ _).trans ((bind_ok _ _).trans ?_),?_⟩
      · show core.tuple.OrdPair.cmp _ _ _ _ = _
        unfold core.tuple.OrdPair.cmp
        have h1 : core.cmp.impls.OrdU32.cmp n m = compare n.val m.val := rfl
        have h2 : core.cmp.impls.OrdUsize.cmp x y = compare x.val y.val := rfl
        cases hc : compare n.val m.val <;> simp [liftFun2,h1,h2,hc]
      · rw [decide_eq_true_iff,Prod.Lex.toLex_lt_toLex,← hn,← hm]
        rcases Nat.lt_trichotomy n.val m.val with h | h | h
        · rw [Nat.compare_eq_lt.mpr h]; simp [h]
        · rw [Nat.compare_eq_eq.mpr h]; simpa [h] using Nat.compare_eq_lt
        · rw [Nat.compare_eq_gt.mpr h]; simp; omega
    · simp only [decide_eq_true_iff,decide_eq_false_iff_not] at *; exact not_lt.mpr h.le
    · simp only [decide_eq_false_iff_not,not_lt] at *; exact h.trans h'
  obtain ⟨t',made,t_⟩ := ParLaws.stable_ok order
  unfold alloc.slice.Slice.sort_by_key at sorted
  obtain rfl := got (made.symm.trans sorted)
  rw [t_]; exact List.mergeSort_perm ..

/-- **A list with every atom of the link**, each once. -/
def Listed (objects : List bald_macho_input.MachoObject) (l : List bald_macho_ids.AtomId) : Prop := (l.map place).Perm (atoms objects (List.range objects.length))

/-- That is what `every` and `ranked` give for the files in their own order or in that of `files`. -/
theorem listed {objects : List bald_macho_input.MachoObject} {files : List Nat} {l : List bald_macho_ids.AtomId} (all : files.Perm (List.range objects.length))
    (is : (l.map place).Perm (atoms objects files)) : Listed objects l :=
  is.trans (all.flatMap_right _)

theorem Listed.has {objects : List bald_macho_input.MachoObject} {l : List bald_macho_ids.AtomId} (h : Listed objects l) (f s : Nat) :
    (∃ a ∈ l, a.object.val = f ∧ a.section.val = s) ↔ ∃ o, objects[f]? = some o ∧ s < o.sections.val.length := by
  have : (∃ a ∈ l, a.object.val = f ∧ a.section.val = s) ↔ (f,s) ∈ l.map place := by simp [place]
  rw [this,h.mem_iff]
  unfold atoms count
  simp only [List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨f',less,s',less',rfl,rfl⟩
    rw [List.getElem?_eq_getElem less] at less'
    exact ⟨_,List.getElem?_eq_getElem less,less'⟩
  · rintro ⟨o,o_,less⟩
    exact ⟨f,(List.getElem?_eq_some_iff.mp o_).1,s,by rw [o_]; exact less,rfl,rfl⟩

theorem Listed.once {objects : List bald_macho_input.MachoObject} {l : List bald_macho_ids.AtomId} (h : Listed objects l) : l.Nodup := by
  refine List.Nodup.of_map place (h.nodup_iff.mpr ?_)
  unfold atoms
  refine List.nodup_flatMap.mpr ⟨fun f _ => List.nodup_range.map fun _ _ e => (Prod.mk.inj e).2,List.nodup_range.imp fun {f g} ne => ?_⟩
  intro x hx hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,e⟩ := List.mem_map.mp hy
  exact ne (Prod.mk.inj e).1.symm

#print axioms files_is
#print axioms every_is
#print axioms ranked_is
#print axioms Listed.has
#print axioms Listed.once
end MachoOrder
