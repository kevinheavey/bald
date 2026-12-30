import PeLevel
import PeQueueNames
import ForLoops

/-! One worker's part of what many files do to the names (`bald_pe_extract_level::go`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue
namespace PeLevelRust
open PeQueueRust
-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open bald_pe_extract_level (What Job PartFound)
open bald_pe_extract_level.providers (Words)
open PeLevel (Names Fetch)
open PeQueue (mark)

/-- The word of a name in a part of the table. -/
def wordAt (l : List Std.U64) (i : Nat) : Nat := ((l[i]?).map (·.val)).getD (2^63-1)

def actOf : What → PeLevel.Act
  | .Load => .load
  | .Define => .define
  | .Refer => .refer
  | .Claim => .claim
  | .End => .done

/-- What Bald's event says, in the job `job`. -/
def eventOf (job : Nat) (e : bald_pe_extract_level.Event) : PeLevel.Event := ⟨(job,e.at.val),e.id.val,actOf e.what⟩

def fetchOf (f : (Std.U32 × Std.U32) × Std.Usize × (Std.Usize × Std.U64)) : Fetch := ((f.1.1.val,f.1.2.val),f.2.1.val,(f.2.2.1.val,f.2.2.2.val))

/-- The tables say this of the names from `first` on. -/
structure Cells (first n : Nat) (s : List Std.U8) (w : List Std.U64) (spilled : List (Std.Usize × Std.U64)) (P : Nat → Option (Nat × Nat)) (g : Names) : Prop where
  long : s.length = n ∧ w.length = n
  defined : ∀ i < n, g.defined (first+i) = decide (bits s i &&& 1 ≠ 0)
  needed : ∀ i < n, g.needed (first+i) = decide (bits s i &&& 2 ≠ 0)
  settled : ∀ i < n, g.settled (first+i) = decide (wordAt w i &&& 2^63 ≠ 0)
  provider : ∀ i < n, P (first+i) = member spilled (wordAt w i)
  /-- Words that point to the list of large members point into it. -/
  sound : ∀ i < n, (P (first+i)).isSome = decide (wordAt w i &&& (2^63-1) ≠ 2^63-1)

theorem update_slice {α : Type} {v w : Slice α} {i : Std.Usize} {x : α} (h : Slice.update v i x = ok w) :
    i.val < v.val.length ∧ w.val = v.val.set i.val x := by
  simp only [Slice.update] at h
  split at h
  · simp at h
  · rename_i seen; cases same h; exact ⟨(List.getElem?_eq_some_iff.mp seen).1,by simp⟩

theorem index_mut_slice {α : Type} {v : Slice α} {i : Std.Usize} {x : α} {back} (h : Slice.index_mut_usize v i = ok (x,back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  simp only [Slice.index_mut_usize] at h
  obtain ⟨z,at_,h⟩ := bind_ok.mp h
  cases same h
  exact ⟨index_slice at_,fun _ => by simp⟩

theorem defined_val : bald_archive_extract.DEFINED.val = 1 := by unfold bald_archive_extract.DEFINED; rfl
theorem referenced_val : bald_archive_extract.REFERENCED.val = 2 := by unfold bald_archive_extract.REFERENCED; rfl

theorem flag_ok {s : Slice Std.U8} {i : Std.Usize} {b : Bool} (h : bald_archive_extract.Part.is_defined s i = ok b) :
    i.val < s.val.length ∧ b = decide (bits s.val i.val &&& 1 ≠ 0) := by
  unfold bald_archive_extract.Part.is_defined at h
  obtain ⟨x,at_,h⟩ := bind_ok.mp h
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  cases same h
  have at_ := index_slice at_
  refine ⟨(List.getElem?_eq_some_iff.mp at_).1,?_⟩
  unfold bits
  rw [at_]
  have zero : ∀ y : Std.U8, (y != 0#u8) = decide (y.val ≠ 0) := fun y => by
    by_cases h : y = 0#u8
    · subst h; rfl
    · have : y.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
      simp [h,this]
  rw [zero,UScalar.val_and,defined_val]; rfl

theorem or_bits {s t : Slice Std.U8} {i : Std.Usize} {x m : Std.U8} (at_ : s.val[i.val]? = some x) (h : t.val = s.val.set i.val (x ||| m)) :
    t.val.length = s.val.length ∧ bits t.val i.val = bits s.val i.val ||| m.val ∧ ∀ a, a ≠ i.val → bits t.val a = bits s.val a := by
  have small := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨by simp [h],?_,fun a ne => by simp [bits,h,List.getElem?_set_ne (Ne.symm ne)]⟩
  simp only [bits,h,at_,List.getElem?_set_self small,Option.map_some,Option.getD_some]
  exact UScalar.val_or ..

theorem define_ok {s t : Slice Std.U8} {i : Std.Usize} {back} (h : bald_archive_extract.Part.define s i = ok (t,back)) :
    (∀ x, back x = x) ∧ t.val.length = s.val.length ∧ bits t.val i.val = bits s.val i.val ||| 1 ∧ ∀ a, a ≠ i.val → bits t.val a = bits s.val a := by
  unfold bald_archive_extract.Part.define at h
  obtain ⟨x,at_,h⟩ := bind_ok.mp h
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  obtain ⟨u,put,h⟩ := bind_ok.mp h
  cases same h
  exact ⟨fun _ => rfl,defined_val ▸ or_bits (index_slice at_) (update_slice put).2⟩

theorem refer_bit_ok {s t : Slice Std.U8} {i : Std.Usize} {back} (h : bald_archive_extract.Part.reference s i = ok (t,back)) :
    (∀ x, back x = x) ∧ t.val.length = s.val.length ∧ bits t.val i.val = bits s.val i.val ||| 2 ∧ ∀ a, a ≠ i.val → bits t.val a = bits s.val a := by
  unfold bald_archive_extract.Part.reference at h
  obtain ⟨x,at_,h⟩ := bind_ok.mp h
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  obtain ⟨u,put,h⟩ := bind_ok.mp h
  cases same h
  exact ⟨fun _ => rfl,referenced_val ▸ or_bits (index_slice at_) (update_slice put).2⟩

open bald_pe_extract_level.providers (Reference)

/-- **`Words::refer`** settles a name that has a provider and returns that, once. -/
theorem refer_ok (wide : System.Platform.numBits = 64) {w v : Words} {i : Std.Usize} {r : Reference} {back} (h : Words.refer w i = ok (r,v,back)) :
    (∀ x : Words, (back x).words = x.words) ∧ v.spilled = w.spilled ∧ v.words.val.length = w.words.val.length ∧
      (∀ a, a ≠ i.val → wordAt v.words.val a = wordAt w.words.val a) ∧
      let word := wordAt w.words.val i.val
      let m := member w.spilled.val word
      (wordAt v.words.val i.val = if m.isSome then word ||| 2^63 else word) ∧
        match r with
        | .Fetch x => word &&& 2^63 = 0 ∧ m = some (x.1.val,x.2.val)
        | _ => word &&& 2^63 ≠ 0 ∨ m = none := by
  unfold Words.refer at h
  obtain ⟨⟨x,put⟩,got,h⟩ := bind_ok.mp h
  obtain ⟨at_,put_⟩ := index_mut_slice got
  have small := (List.getElem?_eq_some_iff.mp at_).1
  have is : wordAt w.words.val i.val = x.val := by simp [wordAt,at_]
  have still : (put x).val = w.words.val := by
    rw [put_]
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp at_
    exact List.set_getElem_self lt
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  rw [settled_val] at e
  cases same e
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  have flag : ((x &&& 0x8000000000000000#u64) != 0#u64) = decide (x.val &&& 2^63 ≠ 0) := by rw [not_zero,UScalar.val_and]; rfl
  rw [flag] at h
  dsimp only
  rw [is]
  split at h
  · rename_i set_
    have set_ : x.val &&& 2^63 ≠ 0 := by simpa using set_
    cases same h
    refine ⟨fun _ => rfl,rfl,by simp [still],fun a _ => by simp only [still],?_,.inl set_⟩
    simp only [still,is]
    have : x.val ||| 2^63 = x.val := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_or,Nat.testBit_two_pow]
      by_cases e : 63 = k
      · subst e
        have : x.val.testBit 63 = true := by
          by_contra no
          refine set_ (Nat.eq_of_testBit_eq fun j => ?_)
          rw [Nat.testBit_and,Nat.testBit_two_pow,Nat.zero_testBit]
          by_cases f : 63 = j
          · subst f; simp [Bool.eq_false_iff.mpr no]
          · simp [f]
        simp [this]
      · simp [e]
    rw [this,ite_self]
  · rename_i unset
    have unset : x.val &&& 2^63 = 0 := by simpa using unset
    obtain ⟨o,un,h⟩ := bind_ok.mp h
    have un := unpack_ok wide un
    cases o with
    | none =>
      cases same h
      have un : member w.spilled.val x.val = none := by rw [← un]; rfl
      exact ⟨fun _ => rfl,rfl,by simp [still],fun a _ => by simp only [still],by simp [still,is,un],.inr un⟩
    | some m =>
      obtain ⟨_,e,h⟩ := bind_ok.mp h
      cases same e
      cases same h
      have un : member w.spilled.val x.val = some (m.1.val,m.2.val) := by rw [← un]; rfl
      refine ⟨fun _ => rfl,rfl,by simp [put_],fun a ne => by simp [wordAt,put_,List.getElem?_set_ne (Ne.symm ne)],?_,unset,un⟩
      rw [un]
      simp only [wordAt,put_,List.getElem?_set_self small,Option.map_some,Option.getD_some,Option.isSome_some,ite_true]
      exact UScalar.val_or ..

theorem settled_hidden (w : Nat) : (w ||| 2^63) &&& (2^63-1) = w &&& (2^63-1) := by
  rw [Nat.and_or_distrib_right,show (2^63 : Nat) &&& (2^63-1) = 0 from rfl,Nat.or_zero]

theorem settled_member (spilled : List (Std.Usize × Std.U64)) (w : Nat) : member spilled (w ||| 2^63) = member spilled w := by
  have hidden : (w ||| 2^63) &&& (2^63-1) = w &&& (2^63-1) := by
    rw [Nat.and_or_distrib_right,show (2^63 : Nat) &&& (2^63-1) = 0 from rfl,Nat.or_zero]
  simp only [member,hidden]

theorem settled_flag (w : Nat) : (w ||| 2^63) &&& 2^63 ≠ 0 := by
  have : (w ||| 2^63) &&& 2^63 = 2^63 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_or]
    cases w.testBit i <;> cases (2^63 : Nat).testBit i <;> rfl
  rw [this]; decide

theorem or_flags {v w : List Std.U8} {i : Nat} {m : Nat} (here : bits w i = bits v i ||| m) (others : ∀ a, a ≠ i → bits w a = bits v a) (k : Nat) (a : Nat) :
    decide (bits w a &&& 2^k ≠ 0) = (decide (bits v a &&& 2^k ≠ 0) || (decide (a = i) && decide (m &&& 2^k ≠ 0))) := by
  by_cases e : a = i
  · subst e
    rw [here,Nat.and_or_distrib_right]
    by_cases x : bits v a &&& 2^k = 0 <;> simp [x,Nat.or_eq_zero_iff]
  · simp [others a e,e]

theorem size64 (wide : System.Platform.numBits = 64) : UScalar.size .Usize = 2^64 := by rw [UScalar.size_def]; simp only [UScalarTy.numBits,wide]

/-- An event of a part is of a name in it. -/
theorem place_ok {id first a : Std.Usize} (h : (id - first : Result Std.Usize) = ok a) (_le : first.val ≤ id.val) : a.val = id.val - first.val := by
  have := UScalar.sub_equiv id first
  rw [h] at this
  exact (Nat.sub_eq_of_eq_add this.2.1).symm

theorem place_wraps {id first a : Std.Usize} (h : lift (Std.Usize.wrapping_sub id first) = ok a) (le : first.val ≤ id.val) : a.val = id.val - first.val := by
  cases same h
  have one : first.val < UScalar.size .Usize := by have := first.hBounds; simpa [Usize.size,Usize.numBits] using this
  have two : id.val < UScalar.size .Usize := by have := id.hBounds; simpa [Usize.size,Usize.numBits] using this
  refine (UScalar.wrapping_sub_val_eq ..).trans ?_
  rw [show id.val + (UScalar.size .Usize - first.val) = (id.val - first.val) + UScalar.size .Usize by omega,Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- One event does what it says. -/
theorem event_ok (wide : System.Platform.numBits = 64) {first job : Std.Usize} {n : Nat} {P : Nat → Option (Nat × Nat)} {g : Names} {spilled : List (Std.Usize × Std.U64)}
    {it : core.slice.iter.Iter bald_pe_extract_level.Event} {back : Slice Std.U8 → Slice Std.U8} {back1 : Words → Slice Std.U64} {s : Slice Std.U8} {w : Words} {found : PartFound} {r}
    (h : bald_pe_extract_level.go_loop0_loop0.body first job it back back1 s w found = ok r)
    (low : ∀ e ∈ ForLoops.left it, first.val ≤ e.id.val) (is : w.spilled.val = spilled)
    (cells : Cells first.val n s.val w.words.val spilled P g) (b1 : ∀ x, back x = x) (b2 : ∀ x, back1 x = x.words) :
    match r with
    | .done (s',ws',sp',found',back',back1') => ForLoops.left it = [] ∧ s' = s ∧ ws' = w.words ∧ sp' = w.spilled ∧ found' = found ∧ (∀ x, back' x = x) ∧ ∀ x, back1' x = x
    | .cont (it',back',back1',s',w',found') => ∃ e, ForLoops.left it = e :: ForLoops.left it' ∧ w'.spilled = w.spilled ∧
        let e := eventOf (UScalar.cast .U32 job).val e
        Cells first.val n s'.val w'.words.val spilled P (g.step P e) ∧ (∀ x, back' x = x) ∧ (∀ x, back1' x = x.words) ∧
          found'.fetches.val.map fetchOf = found.fetches.val.map fetchOf ++ g.fetch P e := by
  unfold bald_pe_extract_level.go_loop0_loop0.body at h
  obtain ⟨⟨o,it'⟩,next,h⟩ := bind_ok.mp h
  have next := ForLoops.reads _ _ _ next
  cases o with
  | none =>
    cases same h
    exact ⟨next,rfl,rfl,rfl,rfl,b1,fun x => b2 _⟩
  | some e =>
    dsimp only at next h
    have low := low e (by rw [next]; exact List.mem_cons_self)
    obtain ⟨_,c,h⟩ := bind_ok.mp h
    cases same c
    obtain ⟨_,c,h⟩ := bind_ok.mp h
    cases same c
    have cast : (UScalar.cast .Usize e.id : Std.Usize).val = e.id.val := by
      rw [UScalar.cast_val_eq]
      refine Nat.mod_eq_of_lt ?_
      have : e.id.val < 2^32 := by simpa using e.id.hBounds
      simp only [UScalarTy.numBits,wide]; omega
    generalize (UScalar.cast .U32 job : Std.U32) = k at h ⊢
    generalize (UScalar.cast .Usize e.id : Std.Usize) = id at h cast
    obtain ⟨a,minus,h⟩ := bind_ok.mp h
    have a_ : a.val = id.val - first.val := by
      first
      | exact place_ok minus (by omega)
      | exact place_wraps minus (by omega)
    have place : first.val + a.val = e.id.val := by omega
    obtain ⟨b,flag,h⟩ := bind_ok.mp h
    obtain ⟨small,flag⟩ := flag_ok flag
    have small : a.val < n := cells.long.1 ▸ small
    rw [← cells.defined _ small,place] at flag
    have still : ∀ g' : Names, g' = g → ∀ s' : Slice Std.U8, s' = s → ∀ w' : Words, w'.words = w.words → Cells first.val n s'.val w'.words.val spilled P g' := by
      rintro _ rfl _ rfl w' e
      rw [e]; exact cells
    have at_ : ∀ i, (first.val + i = e.id.val) = (i = a.val) := fun i => by rw [eq_iff_iff]; omega
    cases act : e.what with
    | Load =>
      simp only [act] at h
      split at h
      · obtain ⟨v,push,h⟩ := bind_ok.mp h
        cases same h
        exact ⟨e,next,rfl,by simpa [Names.step,eventOf,actOf,act] using cells,b1,fun x => b2 _,by simp [Names.fetch,eventOf,actOf,act]⟩
      · cases same h
        exact ⟨e,next,rfl,by simpa [Names.step,eventOf,actOf,act] using cells,b1,fun x => b2 _,by simp [Names.fetch,eventOf,actOf,act]⟩
    | Claim =>
      simp only [act] at h
      split at h
      · cases same h
        exact ⟨e,next,rfl,by simpa [Names.step,eventOf,actOf,act] using cells,b1,fun x => b2 _,by simp [Names.fetch,eventOf,actOf,act]⟩
      · obtain ⟨v,push,h⟩ := bind_ok.mp h
        cases same h
        exact ⟨e,next,rfl,by simpa [Names.step,eventOf,actOf,act] using cells,b1,fun x => b2 _,by simp [Names.fetch,eventOf,actOf,act]⟩
    | End =>
      simp only [act] at h
      cases same h
      exact ⟨e,next,rfl,by simpa [Names.step,eventOf,actOf,act] using cells,b1,fun x => b2 _,by simp [Names.fetch,eventOf,actOf,act]⟩
    | Define =>
      simp only [act] at h
      obtain ⟨⟨s1,db⟩,def_,h⟩ := bind_ok.mp h
      obtain ⟨idb,len,here,others⟩ := define_ok def_
      cases same h
      refine ⟨e,next,rfl,?_,fun x => by dsimp only; rw [idb,b1],fun x => b2 _,by simp [Names.fetch,eventOf,actOf,act]⟩
      have flags := or_flags here others
      refine ⟨⟨len.trans cells.long.1,cells.long.2⟩,fun i lt => ?_,fun i lt => ?_,fun i lt => ?_,cells.provider,cells.sound⟩
      · have := flags 0 i
        simp only [Nat.pow_zero] at this
        rw [this]
        simp [Names.step,eventOf,actOf,act,mark,cells.defined i lt,at_ i,Bool.or_comm]
      · have := flags 1 i
        simp only [Nat.pow_one] at this
        rw [this]
        simp [Names.step,eventOf,actOf,act,cells.needed i lt]
      · simp [Names.step,eventOf,actOf,act,cells.settled i lt]
    | Refer =>
      simp only [act] at h
      split at h
      · rename_i yes
        subst flag
        cases same h
        exact ⟨e,next,rfl,by simpa [Names.step,eventOf,actOf,act,yes] using cells,b1,fun x => b2 _,by simp [Names.fetch,eventOf,actOf,act,yes]⟩
      · rename_i no
        subst flag
        obtain ⟨⟨s1,rb⟩,ref,h⟩ := bind_ok.mp h
        obtain ⟨idb,len,here,others⟩ := refer_bit_ok ref
        obtain ⟨⟨r1,w1,wb⟩,word,h⟩ := bind_ok.mp h
        obtain ⟨wid,sp,wlen,wothers,where_,what⟩ := refer_ok wide word
        rw [is,← cells.provider _ small,place] at where_ what
        have flags := or_flags here others
        have cells' : Cells first.val n s1.val w1.words.val spilled P (g.step P (eventOf k.val e)) := by
          refine ⟨⟨len.trans cells.long.1,wlen.trans cells.long.2⟩,fun i lt => ?_,fun i lt => ?_,fun i lt => ?_,fun i lt => ?_,fun i lt => ?_⟩
          · have := flags 0 i
            simp only [Nat.pow_zero] at this
            rw [this]
            simp [Names.step,eventOf,actOf,act,no,cells.defined i lt]
          · have := flags 1 i
            simp only [Nat.pow_one] at this
            rw [this]
            simp [Names.step,eventOf,actOf,act,no,mark,cells.needed i lt,at_ i,Bool.or_comm]
          · by_cases e_ : i = a.val
            · subst e_
              rw [where_]
              have := cells.settled _ lt
              rw [place] at this
              cases p : P e.id.val with
              | none => simp [Names.step,eventOf,actOf,act,no,place,p,this]
              | some m =>
                rw [Option.isSome_some,ite_eq_left rfl,decide_eq_true (settled_flag _)]
                simp [Names.step,eventOf,actOf,act,no,mark,place,p]
            · rw [wothers i e_,← cells.settled i lt]
              have : first.val + i ≠ e.id.val := by rw [ne_eq,at_ i]; exact e_
              cases p : P e.id.val <;> simp [Names.step,eventOf,actOf,act,no,mark,p,this]
          · by_cases e_ : i = a.val
            · subst e_
              rw [where_,cells.provider _ lt]
              split
              · rw [settled_member]
              · rfl
            · rw [wothers i e_]; exact cells.provider i lt
          · by_cases e_ : i = a.val
            · subst e_
              rw [where_,cells.sound _ lt]
              split
              · rw [settled_hidden]
              · rfl
            · rw [wothers i e_]; exact cells.sound i lt
        have settled := cells.settled _ small
        rw [place] at settled
        cases r1 with
        | Fetch m =>
          obtain ⟨v,push,h⟩ := bind_ok.mp h
          cases same h
          obtain ⟨un,off⟩ := what
          refine ⟨e,next,sp,cells',fun x => by dsimp only; rw [idb,b1],fun x => by dsimp only; rw [b2]; exact wid x,?_⟩
          rw [PartialLoop.pushed _ push,List.map_append]
          congr 1
          rw [un] at settled
          simp at settled
          simp [Names.fetch,eventOf,actOf,act,no,settled,off,fetchOf,cast]
        | Nothing =>
          cases same h
          refine ⟨e,next,sp,cells',fun x => by dsimp only; rw [idb,b1],fun x => by dsimp only; rw [b2]; exact wid x,?_⟩
          rcases what with x | x
          · rw [decide_eq_true x] at settled
            simp [Names.fetch,eventOf,actOf,act,settled]
          · simp [Names.fetch,eventOf,actOf,act,x]
        | Miss =>
          obtain ⟨v,push,h⟩ := bind_ok.mp h
          cases same h
          refine ⟨e,next,sp,cells',fun x => by dsimp only; rw [idb,b1],fun x => by dsimp only; rw [b2]; exact wid x,?_⟩
          rcases what with x | x
          · rw [decide_eq_true x] at settled
            simp [Names.fetch,eventOf,actOf,act,settled]
          · simp [Names.fetch,eventOf,actOf,act,x]

/-- **A worker's events of one job.** -/
theorem events_ok (wide : System.Platform.numBits = 64) {first job : Std.Usize} {n : Nat} {P : Nat → Option (Nat × Nat)} {g : Names} {spilled : List (Std.Usize × Std.U64)}
    {it : core.slice.iter.Iter bald_pe_extract_level.Event} {back : Slice Std.U8 → Slice Std.U8} {back1 : Words → Slice Std.U64} {s : Slice Std.U8} {w : Words} {found : PartFound} {s' ws' sp' found' back' back1'}
    (h : bald_pe_extract_level.go_loop0_loop0 it back back1 s w found first job = ok (s',ws',sp',found',back',back1'))
    (low : ∀ e ∈ ForLoops.left it, first.val ≤ e.id.val) (is : w.spilled.val = spilled)
    (cells : Cells first.val n s.val w.words.val spilled P g) (b1 : ∀ x, back x = x) (b2 : ∀ x, back1 x = x.words) :
    let es := (ForLoops.left it).map (eventOf (UScalar.cast .U32 job).val)
    Cells first.val n s'.val ws'.val spilled P (g.after P es) ∧ sp'.val = spilled ∧ (∀ x, back' x = x) ∧ (∀ x, back1' x = x) ∧
      found'.fetches.val.map fetchOf = found.fetches.val.map fetchOf ++ g.fetches P es := by
  unfold bald_pe_extract_level.go_loop0_loop0 at h
  dsimp only
  generalize ek : (UScalar.cast .U32 job).val = k
  refine ForLoops.over (rem := ForLoops.left) (it := it) (s := (back,back1,s,w,found))
    (inv := fun seen x => Cells first.val n x.2.2.1.val x.2.2.2.1.words.val spilled P (g.after P (seen.map (eventOf k))) ∧ x.2.2.2.1.spilled.val = spilled ∧
      (∀ y, x.1 y = y) ∧ (∀ y, x.2.1 y = y.words) ∧ x.2.2.2.2.fetches.val.map fetchOf = found.fetches.val.map fetchOf ++ g.fetches P (seen.map (eventOf k)))
    (post := fun y => Cells first.val n y.1.val y.2.1.val spilled P (g.after P ((ForLoops.left it).map (eventOf k))) ∧ y.2.2.1.val = spilled ∧
      (∀ x, y.2.2.2.2.1 x = x) ∧ (∀ x, y.2.2.2.2.2 x = x) ∧ y.2.2.2.1.fetches.val.map fetchOf = found.fetches.val.map fetchOf ++ g.fetches P ((ForLoops.left it).map (eventOf k)))
    h ⟨cells,is,b1,b2,by simp [Names.fetches]⟩ ?_
  rintro seen jt ⟨a,b,c,d,e⟩ r cut ⟨cells,is,b1,b2,fs⟩ run
  have := event_ok wide run (fun x m => low x (by rw [cut]; exact List.mem_append_right _ m)) is cells b1 b2
  rw [ek] at this
  cases r with
  | done y =>
    obtain ⟨s',ws',sp',found',back',back1'⟩ := y
    obtain ⟨none_,rfl,rfl,rfl,rfl,b1,b2⟩ := this
    exact ⟨none_,fun ⟨cells,is,_,_,fs⟩ => ⟨cells,is,b1,b2,fs⟩⟩
  | cont y =>
    obtain ⟨it',back',back1',s',w',found'⟩ := y
    obtain ⟨x,next,sp,cells',b1,b2,fs'⟩ := this
    refine ⟨x,next,?_,by dsimp only; rw [sp]; exact is,b1,b2,?_⟩
    · rw [List.map_append,PeLevel.after_append]; exact cells'
    · dsimp only at fs ⊢
      rw [fs',fs,List.map_append,PeLevel.fetches_append,List.append_assoc]
      simp [Names.fetches]

theorem deref_part {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem width_val : bald_pe_extract_level.WIDTH_BITS = 16#u32 := by unfold bald_pe_extract_level.WIDTH_BITS; rfl

theorem shifted16 (wide : System.Platform.numBits = 64) {x : Std.Usize} (small : x.val * 2^16 < 2^64) :
    (⟨x.bv.shiftLeft 16⟩ : Std.Usize).val = x.val * 2^16 := by
  change (x.bv <<< 16).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  refine Nat.mod_eq_of_lt ?_
  simp only [wide]
  exact small

theorem shl16 (wide : System.Platform.numBits = 64) {x y : Std.Usize} (h : (x <<< bald_pe_extract_level.WIDTH_BITS : Result Std.Usize) = ok y)
    (small : x.val * 2^16 < 2^64) : y.val = x.val * 2^16 := by
  rw [width_val] at h
  change UScalar.shiftLeft x (16#u32 : Std.U32).val = _ at h
  unfold UScalar.shiftLeft at h
  rw [ite_eq_left (by simp only [UScalarTy.numBits,wide]; decide)] at h
  cases same h
  exact shifted16 wide small

theorem shl16_wraps (wide : System.Platform.numBits = 64) {x y : Std.Usize} (h : lift (Std.Usize.wrapping_shl x bald_pe_extract_level.WIDTH_BITS) = ok y)
    (small : x.val * 2^16 < 2^64) : y.val = x.val * 2^16 := by
  rw [width_val] at h
  cases same h
  have : (16#u32 : Std.U32).val % UScalarTy.Usize.numBits = 16 := by simp only [UScalarTy.numBits,wide]; rfl
  refine Eq.trans ?_ (shifted16 wide small)
  change (x.bv.shiftLeft ((16#u32 : Std.U32).val % UScalarTy.Usize.numBits)).toNat = _
  rw [this]; rfl

/-- A job's events of a part. -/
def cutOf (j : Job) (part : Nat) : List bald_pe_extract_level.Event :=
  match j.starts.val[part]?, j.starts.val[part+1]? with
  | some a, some b => j.events.val.slice a.val b.val
  | _, _ => []

theorem job_ok (wide : System.Platform.numBits = 64) {j : Job} {part : Std.Usize} {s} (h : bald_pe_extract_level.Job.of j part = ok s) : s.val = cutOf j part.val := by
  have cast : ∀ x : Std.U32, (UScalar.cast .Usize x).val = x.val := fun x => by
    rw [UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt ?_
    have : x.val < 2^32 := by simpa using x.hBounds
    simp only [UScalarTy.numBits,wide]; omega
  unfold bald_pe_extract_level.Job.of at h
  obtain ⟨o,got,h⟩ := bind_ok.mp h
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get] at got
  unfold cutOf
  split at got
  · cases same got
    dsimp only at h
    split at h
    · rename_i two
      obtain ⟨a,one,h⟩ := bind_ok.mp h
      obtain ⟨b,two,h⟩ := bind_ok.mp h
      obtain ⟨_,c,h⟩ := bind_ok.mp h
      cases same c
      obtain ⟨_,c,h⟩ := bind_ok.mp h
      cases same c
      have one := index_slice one
      have two := index_slice two
      simp only [Slice.drop,Slice.from_val,List.getElem?_drop,deref_part] at one two
      rw [show part.val + (0#usize : Std.Usize).val = part.val from rfl] at one
      rw [show part.val + (1#usize : Std.Usize).val = part.val + 1 from rfl] at two
      rw [one,two]
      simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at h
      split at h
      · cases same h
        simp only [Slice.from_val,cast]
        rfl
      · simp at h
    · rename_i less
      cases same h
      have : j.starts.val[part.val+1]? = none := by
        apply List.getElem?_eq_none
        simp [Slice.drop,Slice.len,deref_part] at less
        omega
      rw [this]
      cases j.starts.val[part.val]? <;> rfl
  · rename_i no
    cases same got
    cases same h
    have : j.starts.val[part.val]? = none := by
      apply List.getElem?_eq_none
      simp [deref_part] at no
      omega
    rw [this]; rfl

/-- What the jobs do to a part of the names. -/
def partOf (jobs : List Job) (part : Nat) : List PeLevel.Event := jobs.zipIdx.flatMap fun x => (cutOf x.1 part).map (eventOf x.2)

/-- **`go`**: a worker does everything that the jobs do to its part of the names. -/
theorem go_ok (wide : System.Platform.numBits = 64) {jobs : Slice Job} {part : Std.Usize} {n : Nat} {P : Nat → Option (Nat × Nat)} {g : Names} {spilled : List (Std.Usize × Std.U64)}
    {s : Slice Std.U8} {w : Words} {found s' back w' back'} (h : bald_pe_extract_level.go jobs part s w = ok (found,s',back,w',back'))
    (few : jobs.val.length < 2^32) (low : ∀ j ∈ jobs.val, ∀ e ∈ cutOf j part.val, part.val * 2^16 ≤ e.id.val) (is : w.spilled.val = spilled)
    (cells : Cells (part.val * 2^16) n s.val w.words.val spilled P g) (small : part.val * 2^16 < 2^64) :
    Cells (part.val * 2^16) n s'.val w'.words.val spilled P (g.after P (partOf jobs.val part.val)) ∧ (∀ x, back x = x) ∧ (∀ x, (back' x).words = x.words) ∧
      found.fetches.val.map fetchOf = g.fetches P (partOf jobs.val part.val) := by
  unfold bald_pe_extract_level.go at h
  obtain ⟨f0,def_,h⟩ := bind_ok.mp h
  obtain ⟨first,shift,h⟩ := bind_ok.mp h
  have first_ : first.val = part.val * 2^16 := by
    first
    | exact shl16 wide shift small
    | exact shl16_wraps wide shift small
  obtain ⟨i,iter_,h⟩ := bind_ok.mp h
  cases same iter_
  obtain ⟨it,num,h⟩ := bind_ok.mp h
  cases same num
  obtain ⟨⟨t,ws,sp,f1,b,b'⟩,ran,h⟩ := bind_ok.mp h
  cases same h
  unfold bald_pe_extract_level.go_loop0 at ran
  have none_ : f0.fetches.val = [] := by
    unfold bald_pe_extract_level.PartFound.Insts.CoreDefaultDefault.default alloc.vec.Vec.Insts.CoreDefaultDefault.default at def_
    simp only [Std.bind_ok] at def_
    cases same def_
    rfl
  let k : List (Job × Nat) → List PeLevel.Event := fun l => l.flatMap fun x => (cutOf x.1 part.val).map (eventOf x.2)
  have := ForLoops.over (rem := ForLoops.numbered)
    (inv := fun seen x => Cells first.val n x.2.2.1.val x.2.2.2.1.val spilled P (g.after P (k seen)) ∧ x.2.2.2.2.1.val = spilled ∧
      (∀ y, x.1 y = y) ∧ (∀ y, x.2.1 y = y) ∧ x.2.2.2.2.2.fetches.val.map fetchOf = g.fetches P (k seen))
    (post := fun y => Cells first.val n y.1.val y.2.1.val spilled P (g.after P (k jobs.val.zipIdx)) ∧
      (∀ x, y.2.2.2.2.1 x = x) ∧ (∀ x, y.2.2.2.2.2 x = x) ∧ y.2.2.2.1.fetches.val.map fetchOf = g.fetches P (k jobs.val.zipIdx))
    ran ⟨by rw [first_]; exact cells,is,fun _ => rfl,fun _ => rfl,by simp [none_,k,Names.fetches]⟩ ?_
  · obtain ⟨a,b,c,d⟩ := this
    exact ⟨first_ ▸ a,b,fun x => c x.words,d⟩
  rintro seen jt ⟨a,b,c,d,e,f⟩ r cut ⟨cells,is,b1,b2,fs⟩ run
  have whole : ForLoops.numbered (⟨⟨jobs,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Job)) = jobs.val.zipIdx := by
    simp [ForLoops.numbered,ForLoops.left]
  unfold bald_pe_extract_level.go_loop0.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := ForLoops.reads_numbered _ _ _ next
  cases o with
  | none =>
    cases same run
    exact ⟨next,fun ⟨cells,_,b1,b2,fs⟩ => by rw [whole] at cells fs; exact ⟨cells,b1,b2,fs⟩⟩
  | some x =>
    obtain ⟨job,j⟩ := x
    dsimp only at next run
    obtain ⟨s3,part_,run⟩ := bind_ok.mp run
    have part_ := job_ok wide part_
    obtain ⟨_,into,run⟩ := bind_ok.mp run
    cases same into
    obtain ⟨⟨s4,s5,s6,f2,b3,b4⟩,ran,run⟩ := bind_ok.mp run
    cases same run
    have here : (j,job.val) ∈ jobs.val.zipIdx := by rw [← whole,cut,next]; simp
    have here := List.mem_zipIdx here
    have mine : j ∈ jobs.val := by rw [here.2.2]; exact List.getElem_mem _
    have num : (UScalar.cast .U32 job).val = job.val := by
      rw [UScalar.cast_val_eq]
      refine Nat.mod_eq_of_lt ?_
      have := here.2.1
      simp only [UScalarTy.numBits]; omega
    have := events_ok wide ran (by
      simp only [ForLoops.left,List.drop_zero,part_,first_]
      exact low j mine) is cells (fun _ => rfl) (fun _ => rfl)
    dsimp only at this
    simp only [ForLoops.left,List.drop_zero,part_,num] at this
    obtain ⟨cells',is',b3_,b4_,fs'⟩ := this
    have more : k (seen ++ [(j,job.val)]) = k seen ++ (cutOf j part.val).map (eventOf job.val) := by simp [k]
    refine ⟨_,next,?_,is',fun y => (congrArg a (b3_ y)).trans (b1 y),fun y => (congrArg b (b4_ y)).trans (b2 y),?_⟩
    · rw [more,PeLevel.after_append]; exact cells'
    · dsimp only at fs ⊢
      rw [fs',fs,more,PeLevel.fetches_append]
#print axioms go_ok

end PeLevelRust
