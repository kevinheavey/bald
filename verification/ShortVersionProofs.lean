import ShortOrderProofs

/-! Both descriptions read the same versions from the records of DT_VERNEED and DT_VERDEF. The reader of the detailed one goes through as many records as
there should be, and the short one follows them until one has no next. -/
namespace Short
open SystemLink (View)
open CoreLink (bind_ok)
open Relr

variable {b : ByteArray} {v : View} {moves : Bool}

/-- The address of record `j` if one follows the distances from `a`. -/
def following (b : ByteArray) (next : Nat) : Nat → Nat → Nat
  | 0, a => a
  | j+1, a => following b next j a+numberAt b (following b next j a+next) 4

theorem following_shift (b : ByteArray) (next a : Nat) : ∀ j, following b next (j+1) a = following b next j (a+numberAt b (a+next) 4)
  | 0 => rfl
  | j+1 => by
    rw [following,following_shift b next a j]
    rfl

theorem following_stays {next a : Nat} (zero : numberAt b (a+next) 4 = 0) : ∀ j, following b next j a = a
  | 0 => rfl
  | j+1 => by rw [following,following_stays zero j,zero]; rfl

/-- The short description stops where the next record is the same one. -/
theorem mem_chained {next : Nat} : ∀ {n a x : Nat}, x ∈ chained b next n a ↔ ∃ j < n, x = following b next j a
  | 0, a, x => by simp [chained]
  | n+1, a, x => by
    rw [chained,List.mem_cons]
    by_cases zero : numberAt b (a+next) 4 = 0
    · simp only [zero,ite_true,List.not_mem_nil,or_false]
      exact ⟨fun same => ⟨0,by omega,same⟩,fun ⟨j,_,same⟩ => by rw [same,following_stays zero]⟩
    · simp only [zero,ite_false,mem_chained]
      constructor
      · rintro (same | ⟨j,lt,same⟩)
        · exact ⟨0,by omega,same⟩
        · exact ⟨j+1,by omega,by rw [following_shift,same]⟩
      · rintro ⟨j,lt,same⟩
        cases j with
        | zero => exact .inl same
        | succ j => exact .inr ⟨j,by omega,by rw [same,following_shift]⟩

/-- What holds before each turn of a loop that never stops early holds at its end. -/
private theorem loop_ok {σ ε : Type} {f : Nat → σ → Except ε (ForInStep σ)} {I : Nat → σ → Prop} {stop : Nat}
    (step : ∀ i s r, i < stop → I i s → f i s = .ok r → ∃ s', r = .yield s' ∧ I (i+1) s') : ∀ (n i : Nat) (s t : σ), i+n = stop → I i s →
    forIn (List.range' i n) s f = .ok t → I stop t
  | 0, i, s, t, last, start, ok => by cases ok; rw [← last]; exact start
  | n+1, i, s, t, last, start, ok => by
    rw [List.range'_succ,List.forIn_cons] at ok
    cases here : f i s with
    | error e => rw [here] at ok; cases ok
    | ok r =>
      rw [here] at ok
      obtain ⟨s',rfl,next⟩ := step i s r (by omega) start here
      exact loop_ok step n (i+1) s' t (by omega) next ok

/-- One record that a library has to have, as the detailed description keeps it. -/
private def need (b : ByteArray) (a q : Nat) : Nat × List Nat × List Nat := (numberAt b (q+6) 2,string b (numberAt b (a+4) 4),string b (numberAt b (q+8) 4))

private theorem fields (k : Mappable moves b) (r : Reads b v) {a n w : Nat} (at_ : Mapping.mapRange v.segments b.size a w = some n) {i j : Nat} (lt : i < w) :
    SystemLink.Machine.x86.read b (n+i) j = numberAt b (a+i) j := by
  rw [machine_read]
  unfold numberAt
  rw [range_stored k r at_ (.inl lt)]

/-- The versions that a file needs. -/
private theorem needs_rows (k : Mappable moves b) (r : Reads b v) {strings first count : Nat} {out : List (Nat × List Nat × List Nat)} {weak : List Nat}
    (names : ∀ i, View.text b (strings+i) = string b i)
    (ok : View.needs (SystemLink.Machine.read .x86) b v.segments strings first count = .ok (out,weak)) :
    (∀ e, e ∈ out ↔ ∃ a ∈ chained b 12 count first, ∃ q ∈ neededBy b a, e = need b a q) ∧
    (∀ w, w ∈ weak ↔ ∃ a ∈ chained b 12 count first, ∃ q ∈ neededBy b a, numberAt b (q+4) 2 / 2 % 2 = 1 ∧ w = numberAt b (q+6) 2) ∧
    ∀ a ∈ chained b 12 count first, numberAt b a 2 = 1 ∧ ∀ q ∈ neededBy b a, numberAt b q 4 = sysvHash (string b (numberAt b (q+8) 4)) := by
  unfold View.needs at ok
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one] at ok
  obtain ⟨⟨out',weak',p'⟩,loop,ok⟩ := bind_ok.mp ok
  cases ok
  let I : Nat → (List (Nat × List Nat × List Nat) × List Nat × Nat) → Prop := fun i s => s.2.2 = following b 12 i first ∧
    (∀ e, e ∈ s.1 ↔ ∃ j < i, ∃ q ∈ neededBy b (following b 12 j first), e = need b (following b 12 j first) q) ∧
    (∀ w, w ∈ s.2.1 ↔ ∃ j < i, ∃ q ∈ neededBy b (following b 12 j first), numberAt b (q+4) 2 / 2 % 2 = 1 ∧ w = numberAt b (q+6) 2) ∧
    ∀ j < i, numberAt b (following b 12 j first) 2 = 1 ∧ ∀ q ∈ neededBy b (following b 12 j first), numberAt b q 4 = sysvHash (string b (numberAt b (q+8) 4))
  have done : I count (out',weak',p') := by
    refine loop_ok (I := I) ?_ count 0 _ _ (by omega) ⟨rfl,by simp,by simp,by simp⟩ loop
    rintro i ⟨o,w,p⟩ res _ ⟨here,outs,weaks,checks⟩ ok
    dsimp only at here
    subst here
    generalize pa : following b 12 i first = a at ok
    dsimp only at ok
    obtain ⟨n,at_,ok⟩ := bind_ok.mp ok
    split at at_
    case h_2 => cases at_
    rename_i n' at_n
    cases at_
    obtain ⟨_,test,ok⟩ := bind_ok.mp ok
    have test := checked test
    simp only [Bool.and_eq_true,beq_iff_eq] at test
    have f0 := fields k r at_n (i := 0) (j := 2) (by omega)
    simp only [Nat.add_zero] at f0
    rw [f0] at test
    simp only [fields k r at_n (i := 2) (by omega),fields k r at_n (i := 4) (by omega),fields k r at_n (i := 8) (by omega),fields k r at_n (i := 12) (by omega),names] at ok
    obtain ⟨⟨o2,w2,q2⟩,inner,ok⟩ := bind_ok.mp ok
    cases ok
    generalize start : a+numberAt b (a+8) 4 = q0 at inner
    have chain : ∀ q, q ∈ neededBy b a ↔ ∃ m < numberAt b (a+2) 2, q = following b 12 m q0 := fun q => by unfold neededBy; rw [mem_chained,start]
    let J : Nat → (List (Nat × List Nat × List Nat) × List Nat × Nat) → Prop := fun m s => s.2.2 = following b 12 m q0 ∧
      (∀ e, e ∈ s.1 ↔ e ∈ o ∨ ∃ l < m, e = need b a (following b 12 l q0)) ∧
      (∀ x, x ∈ s.2.1 ↔ x ∈ w ∨ ∃ l < m, numberAt b (following b 12 l q0+4) 2 / 2 % 2 = 1 ∧ x = numberAt b (following b 12 l q0+6) 2) ∧
      ∀ l < m, numberAt b (following b 12 l q0) 4 = sysvHash (string b (numberAt b (following b 12 l q0+8) 4))
    have turn : J (numberAt b (a+2) 2) (o2,w2,q2) := by
      refine loop_ok (I := J) ?_ _ 0 _ _ (by omega) ⟨rfl,by simp,by simp,by simp⟩ inner
      rintro m ⟨o3,w3,q3⟩ res _ ⟨here,outs,weaks,checks⟩ ok
      dsimp only at here
      subst here
      generalize pq : following b 12 m q0 = q at ok
      dsimp only at ok
      obtain ⟨n2,at_,ok⟩ := bind_ok.mp ok
      split at at_
      case h_2 => cases at_
      rename_i n3 at_m
      cases at_
      obtain ⟨_,hash,ok⟩ := bind_ok.mp ok
      have hash := checked hash
      have g0 := fields k r at_m (i := 0) (j := 4) (by omega)
      simp only [Nat.add_zero] at g0
      simp only [g0,fields k r at_m (i := 8) (by omega),beq_iff_eq,sysvHash_same] at hash
      simp only [fields k r at_m (i := 4) (by omega),fields k r at_m (i := 6) (by omega),fields k r at_m (i := 8) (by omega),
        fields k r at_m (i := 12) (by omega)] at ok
      have less : ∀ {P : Nat → Prop}, (∃ l < m+1, P l) ↔ (∃ l < m, P l) ∨ P m := fun {P} =>
        ⟨fun ⟨l,lt,h⟩ => (Nat.lt_succ_iff_lt_or_eq.mp lt).elim (fun lt => .inl ⟨l,lt,h⟩) fun same => .inr (same ▸ h),
          fun h => h.elim (fun ⟨l,lt,h⟩ => ⟨l,by omega,h⟩) fun h => ⟨m,by omega,h⟩⟩
      have all : ∀ l < m+1, numberAt b (following b 12 l q0) 4 = sysvHash (string b (numberAt b (following b 12 l q0+8) 4)) := fun l lt =>
        (Nat.lt_succ_iff_lt_or_eq.mp lt).elim (checks l) fun same => by rw [same,pq]; exact hash
      split at ok
      · rename_i flag
        cases ok
        refine ⟨_,rfl,by dsimp only; rw [following,pq],fun e => ?_,fun x => ?_,all⟩
        · rw [List.mem_cons,outs,less,pq,or_comm,or_assoc]; rfl
        · rw [List.mem_cons,weaks,less,pq,or_comm,or_assoc]
          simp only [beq_iff_eq.mp flag,true_and]
      · rename_i flag
        cases ok
        refine ⟨_,rfl,by dsimp only; rw [following,pq],fun e => ?_,fun x => ?_,all⟩
        · rw [List.mem_cons,outs,less,pq,or_comm,or_assoc]; rfl
        · have flag : ¬ numberAt b (q+4) 2 / 2 % 2 = 1 := by simpa using flag
          rw [weaks,less,pq]
          simp only [flag,false_and,or_false]
    obtain ⟨_,outs2,weaks2,checks2⟩ := turn
    dsimp only at outs2 weaks2 checks2
    have less : ∀ {P : Nat → Prop}, (∃ l < i+1, P l) ↔ (∃ l < i, P l) ∨ P i := fun {P} =>
      ⟨fun ⟨l,lt,h⟩ => (Nat.lt_succ_iff_lt_or_eq.mp lt).elim (fun lt => .inl ⟨l,lt,h⟩) fun same => .inr (same ▸ h),
        fun h => h.elim (fun ⟨l,lt,h⟩ => ⟨l,by omega,h⟩) fun h => ⟨i,by omega,h⟩⟩
    have several : ∀ {P : Nat → Prop}, (∃ q ∈ neededBy b a, P q) ↔ ∃ m < numberAt b (a+2) 2, P (following b 12 m q0) := fun {P} =>
      ⟨fun ⟨q,mem,h⟩ => by obtain ⟨m,lt,rfl⟩ := (chain q).mp mem; exact ⟨m,lt,h⟩,fun ⟨m,lt,h⟩ => ⟨_,(chain _).mpr ⟨m,lt,rfl⟩,h⟩⟩
    refine ⟨_,rfl,by dsimp only; rw [following,pa],fun e => ?_,fun x => ?_,fun j lt => ?_⟩
    · dsimp only
      rw [outs2,outs,less,pa,several]
    · dsimp only
      rw [weaks2,weaks,less,pa,several]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact checks j lt
      · rw [pa]
        refine ⟨test.1,fun q mem => ?_⟩
        obtain ⟨m,lt,rfl⟩ := (chain q).mp mem
        exact checks2 m lt
  obtain ⟨_,outs,weaks,checks⟩ := done
  have several : ∀ {P : Nat → Prop}, (∃ a ∈ chained b 12 count first, P a) ↔ ∃ j < count, P (following b 12 j first) := fun {P} =>
    ⟨fun ⟨a,mem,h⟩ => by obtain ⟨j,lt,rfl⟩ := mem_chained.mp mem; exact ⟨j,lt,h⟩,fun ⟨j,lt,h⟩ => ⟨_,mem_chained.mpr ⟨j,lt,rfl⟩,h⟩⟩
  refine ⟨fun e => (outs e).trans (several (P := fun a => ∃ q ∈ neededBy b a, e = need b a q)).symm,fun w => (weaks w).trans
    (several (P := fun a => ∃ q ∈ neededBy b a, numberAt b (q+4) 2 / 2 % 2 = 1 ∧ w = numberAt b (q+6) 2)).symm,fun a mem => ?_⟩
  obtain ⟨j,lt,rfl⟩ := mem_chained.mp mem
  exact checks j lt

/-- The versions that a file defines. The first record has the name of the file. A record keeps its name in the 28 bytes that both the record and the first name need. -/
private theorem defs_rows (k : Mappable moves b) (r : Reads b v) {strings first count : Nat} {out : List (Nat × List Nat)}
    (names : ∀ i, View.text b (strings+i) = string b i) (near : ∀ a ∈ chained b 16 count first, numberAt b (a+12) 4 < 28)
    (ok : View.defs (SystemLink.Machine.read .x86) b v.segments strings first count = .ok out) :
    (∀ e, e ∈ out ↔ ∃ j < count, j ≠ 0 ∧ e = (j+1,string b (numberAt b (following b 16 j first+numberAt b (following b 16 j first+12) 4) 4))) ∧
    ∀ j < count, let a := following b 16 j first
      numberAt b a 2 = 1 ∧ numberAt b (a+4) 2 = j+1 ∧ (numberAt b (a+2) 2 % 2 = 1 ↔ j = 0) ∧ numberAt b (a+8) 4 = sysvHash (string b (numberAt b (a+numberAt b (a+12) 4) 4)) := by
  unfold View.defs at ok
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one] at ok
  obtain ⟨⟨out',p'⟩,loop,ok⟩ := bind_ok.mp ok
  cases ok
  let name : Nat → Name := fun a => string b (numberAt b (a+numberAt b (a+12) 4) 4)
  let I : Nat → (List (Nat × List Nat) × Nat) → Prop := fun i s => s.2 = following b 16 i first ∧
    (∀ e, e ∈ s.1 ↔ ∃ j < i, j ≠ 0 ∧ e = (j+1,name (following b 16 j first))) ∧
    ∀ j < i, let a := following b 16 j first
      numberAt b a 2 = 1 ∧ numberAt b (a+4) 2 = j+1 ∧ (numberAt b (a+2) 2 % 2 = 1 ↔ j = 0) ∧ numberAt b (a+8) 4 = sysvHash (name a)
  have done : I count (out',p') := by
    refine loop_ok (I := I) ?_ count 0 _ _ (by omega) ⟨rfl,by simp,by simp⟩ loop
    rintro i ⟨o,p⟩ res lt ⟨here,outs,checks⟩ ok
    dsimp only at here
    subst here
    have small := near _ (mem_chained.mpr ⟨i,lt,rfl⟩)
    generalize pa : following b 16 i first = a at ok small
    dsimp only at ok
    split at ok
    case h_2 => cases ok
    rename_i n at_n
    have f0 := fields k r at_n (i := 0) (j := 2) (by omega)
    simp only [Nat.add_zero] at f0
    simp only [f0,fields k r at_n (i := 2) (by omega),fields k r at_n (i := 4) (by omega),fields k r at_n (i := 8) (by omega),fields k r at_n (i := 12) (by omega),
      fields k r at_n (i := 16) (by omega),fields k r at_n small,names] at ok
    obtain ⟨_,test,ok⟩ := bind_ok.mp ok
    have test := checked test
    simp only [Bool.and_eq_true,beq_iff_eq,sysvHash_same] at test
    obtain ⟨⟨⟨one,number⟩,base⟩,hash⟩ := test
    have base : numberAt b (a+2) 2 % 2 = 1 ↔ i = 0 := by
      have := congrArg (· = true) base
      simpa using this
    have less : ∀ {P : Nat → Prop}, (∃ l < i+1, P l) ↔ (∃ l < i, P l) ∨ P i := fun {P} =>
      ⟨fun ⟨l,lt,h⟩ => (Nat.lt_succ_iff_lt_or_eq.mp lt).elim (fun lt => .inl ⟨l,lt,h⟩) fun same => .inr (same ▸ h),
        fun h => h.elim (fun ⟨l,lt,h⟩ => ⟨l,by omega,h⟩) fun h => ⟨i,by omega,h⟩⟩
    have all : ∀ j < i+1, let a := following b 16 j first
        numberAt b a 2 = 1 ∧ numberAt b (a+4) 2 = j+1 ∧ (numberAt b (a+2) 2 % 2 = 1 ↔ j = 0) ∧ numberAt b (a+8) 4 = sysvHash (name a) := fun j lt => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact checks j lt
      · dsimp only
        rw [pa]
        exact ⟨one,number,base,hash⟩
    split at ok
    · rename_i zero
      cases ok
      refine ⟨_,rfl,by dsimp only; rw [following,pa],fun e => ?_,all⟩
      have zero : i ≠ 0 := by simpa using zero
      rw [List.mem_cons,outs,less,pa,or_comm]
      simp only [ne_eq,zero,not_false_eq_true,true_and]
      rfl
    · rename_i zero
      cases ok
      refine ⟨_,rfl,by dsimp only; rw [following,pa],fun e => ?_,all⟩
      have zero : i = 0 := by simpa using zero
      rw [outs,less]
      simp only [zero,ne_eq,not_true_eq_false,false_and,or_false]
  exact done.2

/-- What the versions of a view say about the short list of versions. -/
structure SameVersions (b : ByteArray) (v : View) : Prop where
  /-- A version that a library has to have. -/
  needed : ∀ w lib name, (w,lib,name) ∈ v.versions ↔ ∃ a ∈ versionTable b 0x6ffffffe 12, ∃ q ∈ neededBy b a,
    w = numberAt b (q+6) 2 ∧ lib = string b (numberAt b (a+4) 4) ∧ name = string b (numberAt b (q+8) 4)
  optional : ∀ w, w ∈ v.optional ↔ ∃ a ∈ versionTable b 0x6ffffffe 12, ∃ q ∈ neededBy b a, numberAt b (q+4) 2 / 2 % 2 = 1 ∧ w = numberAt b (q+6) 2
  /-- The loader compares hashes first. -/
  hashed : ∀ a ∈ versionTable b 0x6ffffffe 12, numberAt b a 2 = 1 ∧ ∀ q ∈ neededBy b a, numberAt b q 4 = sysvHash (string b (numberAt b (q+8) 4))
  /-- A version of the file itself, apart from its first record. -/
  own : ∀ w name, (w,name) ∈ v.own ↔ ∃ a ∈ versionTable b 0x6ffffffc 16, numberAt b (a+4) 2 ≠ 1 ∧
    w = numberAt b (a+4) 2 ∧ name = string b (numberAt b (a+numberAt b (a+12) 4) 4)
  defined : ∀ a ∈ versionTable b 0x6ffffffc 16, numberAt b a 2 = 1 ∧ 1 ≤ numberAt b (a+4) 2 ∧ (numberAt b (a+2) 2 % 2 = 1 ↔ numberAt b (a+4) 2 = 1) ∧
    numberAt b (a+8) 4 = sysvHash (string b (numberAt b (a+numberAt b (a+12) 4) 4))

private theorem strings_at (k : Mappable moves b) (r : Reads b v) {s n : Nat} (tag5 : tag b 5 = some s) (at_ : Mapping.mapRange v.segments b.size s 1 = some n) (i : Nat) :
    View.text b (n+i) = string b i := by
  have := range_stored k r at_ (i := 0) (.inr rfl)
  simp only [Nat.add_zero] at this
  rw [view_text]
  unfold string
  rw [tag5,Option.getD_some,this]

/-- The two steps of the reader. -/
private theorem names_parts {number : ByteArray → Nat → Nat → Nat} {ss : List Mapping.Segment} {ts : Elf.Tags} {vs : List (Nat × List Nat × List Nat)} {os : List Nat}
    {own : List (Nat × List Nat)} (ok : View.names number b ss ts = .ok (vs,os,own)) :
    (ts.lookup 0x6ffffffe = none ∧ vs = [] ∧ os = [] ∨ ∃ p n s off, ts.lookup 0x6ffffffe = some p ∧ ts.lookup 0x6fffffff = some n ∧ ts.lookup 5 = some s ∧
      Mapping.mapRange ss b.size s 1 = some off ∧ View.needs number b ss off p n = .ok (vs,os)) ∧
    (ts.lookup 0x6ffffffc = none ∧ own = [] ∨ ∃ p n s off, ts.lookup 0x6ffffffc = some p ∧ ts.lookup 0x6ffffffd = some n ∧ ts.lookup 5 = some s ∧
      Mapping.mapRange ss b.size s 1 = some off ∧ View.defs number b ss off p n = .ok own) := by
  unfold View.names at ok
  dsimp only at ok
  have finish : ∀ {x : List (Nat × List Nat × List Nat) × List Nat} {y : List (Nat × List Nat)}, (pure (x.1,x.2,y) : SystemLink.Result _) = .ok (vs,os,own) → x = (vs,os) ∧ y = own := by
    intro x y h
    have h := Except.ok.inj h
    simp only [Prod.mk.injEq] at h
    exact ⟨Prod.ext h.1 h.2.1,h.2.2⟩
  split at ok
  · rename_i t1 _
    obtain ⟨x,made,ok⟩ := bind_ok.mp ok
    cases made
    split at ok
    · rename_i t2 _
      obtain ⟨y,made,ok⟩ := bind_ok.mp ok
      cases made
      obtain ⟨a,b⟩ := finish ok
      cases a; cases b
      exact ⟨.inl ⟨t1,rfl,rfl⟩,.inl ⟨t2,rfl⟩⟩
    · rename_i p n s t2 t3 t4
      split at ok
      · rename_i off at_
        obtain ⟨y,made,ok⟩ := bind_ok.mp ok
        obtain ⟨a,b⟩ := finish ok
        cases a; cases b
        exact ⟨.inl ⟨t1,rfl,rfl⟩,.inr ⟨p,n,s,off,t2,t3,t4,at_,made⟩⟩
      · obtain ⟨_,no,_⟩ := bind_ok.mp ok; cases no
    · obtain ⟨_,no,_⟩ := bind_ok.mp ok; cases no
  · rename_i p1 n1 s1 u1 u2 u3
    split at ok
    · rename_i off1 at1
      obtain ⟨x,made1,ok⟩ := bind_ok.mp ok
      split at ok
      · rename_i t2 _
        obtain ⟨y,made,ok⟩ := bind_ok.mp ok
        cases made
        obtain ⟨a,b⟩ := finish ok
        cases a; cases b
        exact ⟨.inr ⟨p1,n1,s1,off1,u1,u2,u3,at1,made1⟩,.inl ⟨t2,rfl⟩⟩
      · rename_i p n s t2 t3 t4
        split at ok
        · rename_i off at_
          obtain ⟨y,made,ok⟩ := bind_ok.mp ok
          obtain ⟨a,b⟩ := finish ok
          cases a; cases b
          exact ⟨.inr ⟨p1,n1,s1,off1,u1,u2,u3,at1,made1⟩,.inr ⟨p,n,s,off,t2,t3,t4,at_,made⟩⟩
        · obtain ⟨_,no,_⟩ := bind_ok.mp ok; cases no
      · obtain ⟨_,no,_⟩ := bind_ok.mp ok; cases no
    · obtain ⟨_,no,_⟩ := bind_ok.mp ok; cases no
  · obtain ⟨_,no,_⟩ := bind_ok.mp ok; cases no

theorem linked_versions (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) (near : ∀ a ∈ versionTable b 0x6ffffffc 16, numberAt b (a+12) 4 < 28) :
    SameVersions b v := by
  have r := linked_reads ok
  obtain ⟨_,_,_,found,_⟩ := View.read_dynamic ok
  obtain ⟨first,second⟩ := names_parts found
  simp only [linked_tag ok] at first second
  have needs : (∀ e, e ∈ v.versions ↔ ∃ a ∈ versionTable b 0x6ffffffe 12, ∃ q ∈ neededBy b a, e = need b a q) ∧
      (∀ w, w ∈ v.optional ↔ ∃ a ∈ versionTable b 0x6ffffffe 12, ∃ q ∈ neededBy b a, numberAt b (q+4) 2 / 2 % 2 = 1 ∧ w = numberAt b (q+6) 2) ∧
      ∀ a ∈ versionTable b 0x6ffffffe 12, numberAt b a 2 = 1 ∧ ∀ q ∈ neededBy b a, numberAt b q 4 = sysvHash (string b (numberAt b (q+8) 4)) := by
    unfold versionTable
    rcases first with ⟨t1,vs,os⟩ | ⟨p,n,s,off,t1,t2,t3,at_,first⟩
    · rw [vs,os,t1]
      simp
    · rw [t1]
      simp only [Option.elim,show 0x6ffffffe+1 = 0x6fffffff by decide,t2,Option.getD_some]
      exact needs_rows k r (strings_at k r t3 at_) first
  have defs : (∀ e, e ∈ v.own ↔ ∃ a ∈ versionTable b 0x6ffffffc 16, numberAt b (a+4) 2 ≠ 1 ∧ e = (numberAt b (a+4) 2,string b (numberAt b (a+numberAt b (a+12) 4) 4))) ∧
      ∀ a ∈ versionTable b 0x6ffffffc 16, numberAt b a 2 = 1 ∧ 1 ≤ numberAt b (a+4) 2 ∧ (numberAt b (a+2) 2 % 2 = 1 ↔ numberAt b (a+4) 2 = 1) ∧
        numberAt b (a+8) 4 = sysvHash (string b (numberAt b (a+numberAt b (a+12) 4) 4)) := by
    unfold versionTable at near ⊢
    rcases second with ⟨t1,own⟩ | ⟨p,n,s,off,t1,t2,t3,at_,second⟩
    · rw [own,t1]
      simp
    · rw [t1] at near ⊢
      simp only [Option.elim,show 0x6ffffffc+1 = 0x6ffffffd by decide,t2,Option.getD_some] at near ⊢
      obtain ⟨outs,checks⟩ := defs_rows k r (strings_at k r t3 at_) near second
      constructor
      · intro e
        rw [outs]
        constructor
        · rintro ⟨j,lt,ne,same⟩
          obtain ⟨_,number,_⟩ := checks j lt
          exact ⟨_,mem_chained.mpr ⟨j,lt,rfl⟩,by omega,by rw [number]; exact same⟩
        · rintro ⟨a,mem,ne,same⟩
          obtain ⟨j,lt,rfl⟩ := mem_chained.mp mem
          obtain ⟨_,number,_⟩ := checks j lt
          exact ⟨j,lt,by omega,by rw [number] at same; exact same⟩
      · intro a mem
        obtain ⟨j,lt,rfl⟩ := mem_chained.mp mem
        obtain ⟨one,number,base,hash⟩ := checks j lt
        exact ⟨one,by omega,base.trans (by omega),hash⟩
  refine ⟨fun w lib name => (needs.1 _).trans ?_,needs.2.1,needs.2.2,fun w name => (defs.1 _).trans ?_,defs.2⟩
  · simp only [need,Prod.mk.injEq]
  · simp only [Prod.mk.injEq]

/-! ## The version of a row -/

theorem lookup_mem {α : Type} : ∀ {l : List (Nat × α)} {w : Nat} {x : α}, l.lookup w = some x → (w,x) ∈ l
  | [], _, _, no => by cases no
  | (u,y) :: l, w, x, at_ => by
    rw [List.lookup_cons] at at_
    by_cases same : w = u
    · subst same
      simp only [beq_self_eq_true] at at_
      cases at_
      exact List.mem_cons_self ..
    · rw [show (w == u) = false from beq_eq_false_iff_ne.mpr same] at at_
      exact List.mem_cons_of_mem _ (lookup_mem at_)

private theorem find_number : ∀ {l : List Tagged}, (l.map (·.number)).Nodup → ∀ {t : Tagged}, t ∈ l → l.find? (·.number == t.number) = some t
  | u :: l, once, t, mem => by
    rw [List.map_cons,List.nodup_cons] at once
    rw [List.find?_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · have : u.number ≠ t.number := fun same => once.1 (by rw [same]; exact List.mem_map_of_mem mem)
      rw [show (u.number == t.number) = false from beq_eq_false_iff_ne.mpr this]
      exact find_number once.2 mem

/-- A row has the version with its number, if there is only one. -/
theorem row_version (once : ((versions b).map (·.number)).Nodup) {t : Tagged} (mem : t ∈ versions b) {i : Nat} (same : (nameRow b i).number = t.number)
    (some_ : 2 ≤ t.number) : (nameRow b i).version = some t.version := by
  have shape : (nameRow b i).version = if (nameRow b i).number < 2 then none else ((versions b).find? (·.number == (nameRow b i).number)).map (·.version) := rfl
  rw [shape,same,ite_eq_right_iff.mpr (fun lt => absurd lt (by omega)),find_number once mem]
  rfl

namespace SameVersions

/-- The version that the file asks a library for is the one of the row. -/
theorem asked (h : SameVersions b v) (once : ((versions b).map (·.number)).Nodup) {i w : Nat} {s : View.Symbol} (row : ReadRow b v s (nameRow b i) w)
    {lib name : List Nat} (at_ : s.version = some (lib,name)) (low : 2 ≤ w) (high : w < 2^15) :
    (nameRow b i).version = some (sysvHash name,name) ∧ ∃ t ∈ versions b, t.number = w ∧ t.library = some lib ∧ t.version = (sysvHash name,name) := by
  rw [row.version] at at_
  obtain ⟨a,ma,q,mq,number,rfl,rfl⟩ := (h.needed _ _ _).mp (lookup_mem at_)
  have hash := (h.hashed a ma).2 q mq
  have mem : (⟨w,(sysvHash (string b (numberAt b (q+8) 4)),string b (numberAt b (q+8) 4)),some (string b (numberAt b (a+4) 4)),numberAt b (q+4) 2⟩ : Tagged) ∈ versions b := by
    unfold versions
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,ma,List.mem_map.mpr ⟨q,mq,?_⟩⟩)
    rw [← number,hash,Nat.mod_eq_of_lt high]
  exact ⟨row_version once mem (by rw [row.number]; exact Nat.mod_eq_of_lt high) low,_,mem,rfl,rfl,rfl⟩

/-- The version under which the file exports a name is the one of the row. -/
theorem exported (h : SameVersions b v) (once : ((versions b).map (·.number)).Nodup) {i w : Nat} {s : View.Symbol} (row : ReadRow b v s (nameRow b i) w)
    {name : List Nat} {hidden : Bool} (at_ : s.tag = some (name,hidden)) (plain : w ≠ 0x8001) :
    (nameRow b i).version = some (sysvHash name,name) ∧ (nameRow b i).hidden = hidden := by
  rw [row.tag] at at_
  split at at_
  · rename_i same; exact absurd same plain
  · obtain ⟨n,found,same⟩ := Option.map_eq_some_iff.mp at_
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    obtain ⟨a,ma,first,number,rfl⟩ := (h.own _ _).mp (lookup_mem found)
    have hash := (h.defined a ma).2.2.2
    have low := (h.defined a ma).2.1
    have mem : (⟨w % 2^15,(sysvHash (string b (numberAt b (a+numberAt b (a+12) 4) 4)),string b (numberAt b (a+numberAt b (a+12) 4) 4)),none,numberAt b (a+2) 2⟩ : Tagged) ∈
        versions b := by
      unfold versions
      refine List.mem_append_right _ (List.mem_map.mpr ⟨a,ma,?_⟩)
      rw [← number,hash,Nat.mod_mod]
    exact ⟨row_version once mem row.number (by dsimp only; omega),row.hidden⟩

end SameVersions
end Short
