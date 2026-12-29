import MachoDriverSelection
import MachoLoading
import IteratorStream
import LoopRounds
import Straight

/-! The names that `bald_macho_driver_selection` keeps: which are defined, which wait for the archive's index, and which members are loaded. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
open IteratorStream (Reads)
namespace MachoLoadNames
open MachoLoading (World mark)
-- Some rewrites below are used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- A list of flags. -/
def Flags (v : alloc.vec.Vec Bool) (n : Nat) (f : Nat → Bool) : Prop := v.val.length = n ∧ ∀ i < n, v.val[i]? = some (f i)

theorem Flags.get {v n f} (h : Flags v n f) {i : Std.Usize} (lt : i.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v i = ok (f i.val) := by
  rw [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize]
  simp only [alloc.vec.Vec.getElem?_Nat_eq,h.2 _ lt]

theorem Flags.put {v n f} (h : Flags v n f) {i : Std.Usize} (lt : i.val < n) :
    ∃ x, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v i = ok (x,v.set i) ∧
      Flags (v.set i true) n (mark f i.val) := by
  refine ⟨f i.val,?_,by simp [h.1],fun j lj => ?_⟩
  · rw [alloc.vec.Vec.index_mut_slice_index,alloc.vec.Vec.index_mut_usize]
    simp only [alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,h.2 _ lt,lift,bind_ok,bind_tc_ok]
  · rw [alloc.vec.Vec.set_val_eq,List.getElem?_set]
    unfold mark
    have := h.1
    by_cases e : i.val = j
    · subst e; simp [this,lt]
    · rw [ite_eq_right e,h.2 j lj]; simp [Ne.symm e]

theorem Flags.none {v : alloc.vec.Vec Bool} {n : Nat} (h : v.val = List.replicate n false) : Flags v n (fun _ => false) :=
  ⟨by simp [h],fun i lt => by simp [h,lt]⟩

theorem Flags.same {v n f g} (h : Flags v n f) (e : ∀ i < n, f i = g i) : Flags v n g := ⟨h.1,fun i lt => by rw [h.2 i lt,e i lt]⟩

/-! ## Bits -/

/-- Whether a name waits for the archive's index. -/
def waits (v : alloc.vec.Vec Std.U64) (i : Nat) : Bool := ((v.val[i/64]?).map (·.val.testBit (i%64))).getD false

/-- The lowest bit of a number, and the number without it. -/
theorem lowest (b : Std.U64) (some_ : b.val ≠ 0) : ∃ z : Nat, (UScalar.cast .Usize (core.num.U64.trailing_zeros b)).val = z ∧ z < 64 ∧
    b.val.testBit z = true ∧ (∀ j < z, b.val.testBit j = false) ∧
    ∃ c, b - 1#u64 = ok c ∧ Std.U64.wrapping_sub b 1#u64 = c ∧ ∀ j, (b &&& c).val.testBit j = (b.val.testBit j && decide (j ≠ z)) := by
  have w : b.bv ≠ 0#64 := fun h => some_ (by show b.bv.toNat = 0; rw [h]; rfl)
  have small : b.bv.ctz.toNat < 64 := BitVec.lt_def.mp (BitVec.ctz_lt_iff_ne_zero.mpr w)
  have top := BitVec.getLsbD_true_ctz_of_ne_zero (x := b.bv) w
  have low (j) (h : j < b.bv.ctz.toNat) := BitVec.getLsbD_false_of_lt_ctz (x := b.bv) (i := j) h
  refine ⟨b.bv.ctz.toNat,?_,small,top,low,?_⟩
  · rw [UScalar.cast_val_eq]
    have : (core.num.U64.trailing_zeros b).val = b.bv.ctz.toNat := by
      show (b.bv.ctz.setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    rw [this]
    have := UScalarTy.Usize_numBits_eq
    exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with e | e <;> simp [e] <;> omega)
  · obtain ⟨c,run,run',is⟩ := Straight.minus64 b 1#u64 (by scalar_tac)
    refine ⟨c,run,run',fun j => ?_⟩
    rw [UScalar.val_and,Nat.testBit_and,is]
    generalize b.bv.ctz.toNat = z at *
    have top : b.val.testBit z = true := top
    have low : ∀ j < z, b.val.testBit j = false := low
    obtain ⟨q,eq⟩ : 2^z ∣ b.val := by
      refine Nat.dvd_of_mod_eq_zero (Nat.eq_of_testBit_eq fun i => ?_)
      rw [Nat.testBit_mod_two_pow,Nat.zero_testBit]
      by_cases h : i < z <;> simp [h,low]
    have odd : q%2 = 1 := by
      rw [eq,Nat.testBit_two_pow_mul] at top
      simpa [Nat.testBit_zero] using top
    have less : b.val - (1#u64 : Std.U64).val = 2^z*(q-1) + (2^z-1) := by
      have : (1#u64 : Std.U64).val = 1 := rfl
      have pos := Nat.two_pow_pos z
      have : 2^z*(q-1) + 2^z = 2^z*q := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    rw [less,Nat.testBit_two_pow_mul_add _ (by have := Nat.two_pow_pos z; omega)]
    by_cases h : j < z
    · simp [h,low j h]
    · rw [ite_eq_right h,eq,Nat.testBit_two_pow_mul]
      by_cases e : j = z
      · subst e
        have : (q-1)%2 = 0 := by omega
        simp [Nat.testBit_zero,this]
      · obtain ⟨k,hk⟩ : ∃ k, j - z = k+1 := ⟨j-z-1,by omega⟩
        have : (q-1)/2 = q/2 := by omega
        simp [hk,Nat.testBit_succ,this,e]

/-! ## What the names stand for -/

variable {w : World} {names members : Nat} {s : MachoLoading.State} {left : CoreLink.Pool MachoLoading.Task} {n : Names}

/-- Nothing is left to load for a name. -/
def Settled (w : World) (s : MachoLoading.State) (left : CoreLink.Pool MachoLoading.Task) (i : Nat) : Prop :=
  ∀ m ∈ w.asks s i, left.work? m = none

/-- `n` has the names of `s`, and the members that are gone from `left` are loaded. -/
structure Holds (w : World) (names members : Nat) (s : MachoLoading.State) (left : CoreLink.Pool MachoLoading.Task) (n : Names) : Prop where
  count : n.definers.val.length = names
  definers : ∀ i d, n.definers.val[i]? = some d → w.definer i = if d.val = Std.Usize.max then none else some d.val
  able : ∀ i m, w.definer i = some m → m < members
  defined : Flags n.defined names s.defined
  pulled : Flags n.pulled members (fun m => (left.work? m).isNone)
  work : ∀ m < members, left.work? m = none ∨ left.work? m = some (w.work m)
  room : names ≤ 64*n.pending.val.length

/-- The names that wait are wanted, and `r` or more. Such names wait or are settled. -/
def Waiting (w : World) (names : Nat) (s : MachoLoading.State) (left : CoreLink.Pool MachoLoading.Task) (v : alloc.vec.Vec Std.U64) (r : Nat) : Prop :=
  (∀ i, waits v i = true → i < names ∧ r ≤ i ∧ s.wanted i = true) ∧
  ∀ i < names, r ≤ i → s.wanted i = true → waits v i = true ∨ Settled w s left i

theorem Holds.frame (h : Holds w names members s left n) {t : MachoLoading.State} {v : alloc.vec.Vec Std.U64}
    (same : ∀ i, t.defined i = s.defined i) (size : v.val.length = n.pending.val.length) :
    Holds w names members t left { n with pending := v } :=
  ⟨h.count,h.definers,h.able,h.defined.same fun i _ => (same i).symm,h.pulled,h.work,by rw [size]; exact h.room⟩

/-- `pull` asks for a member as the walk does. -/
theorem pull_is (h : Holds w names members s left n) {id : Std.Usize} (lt : id.val < names) :
    ∃ o n', Names.pull n id = ok (o,n') ∧ n'.pending = n.pending ∧ Holds w names members s (left.take (w.asks s id.val)).1 n' ∧
      match o with
      | none => left.take (w.asks s id.val) = (left,[]) ∧ Settled w s left id.val
      | some m => m.val < members ∧ w.asks s id.val = [m.val] ∧ left.work? m.val = some (w.work m.val) := by
  obtain ⟨d,at_⟩ : ∃ d, n.definers.val[id.val]? = some d := ⟨_,List.getElem?_eq_getElem (by rw [h.count]; exact lt)⟩
  have is := h.definers _ _ at_
  have read : Slice.index_usize n.definers id = ok d := by
    simp [Slice.index_usize,at_]
  have quiet (e : ∀ m ∈ w.asks s id.val, left.work? m = none) : left.take (w.asks s id.val) = (left,[]) := by
    revert e; generalize w.asks s id.val = ms; intro e
    induction ms with
    | nil => rfl
    | cons m ms ih => rw [CoreLink.Pool.take]; simp only [e m (by simp)]; exact ih fun m' h => e m' (by simp [h])
  unfold Names.pull
  rw [read]
  simp only [lift,bind_ok,bind_tc_ok,h.defined.get lt]
  have none_ (e : ∀ m ∈ w.asks s id.val, left.work? m = none) : ∃ o n', (ok (none,n) : Result (Option Std.Usize × Names)) = ok (o,n') ∧
      n'.pending = n.pending ∧ Holds w names members s (left.take (w.asks s id.val)).1 n' ∧
      match o with
      | none => left.take (w.asks s id.val) = (left,[]) ∧ Settled w s left id.val
      | some m => m.val < members ∧ w.asks s id.val = [m.val] ∧ left.work? m.val = some (w.work m.val) :=
    ⟨_,_,rfl,rfl,by rw [quiet e]; exact h,quiet e,e⟩
  by_cases def_ : s.defined id.val = true
  · simp only [def_,ite_true]
    exact none_ (by simp [World.asks,def_])
  · simp only [def_,Bool.false_eq_true,ite_false]
    by_cases top : d = core.num.Usize.MAX
    · simp only [top,ite_true]
      have : w.definer id.val = none := by rw [is,top]; simp [core.num.Usize.MAX]
      exact none_ (by simp [World.asks,def_,this])
    · simp only [top,ite_false]
      have some_ : w.definer id.val = some d.val := by
        rw [is,ite_eq_right]
        intro e; exact top (UScalar.eq_of_val_eq (by rw [e]; simp [core.num.Usize.MAX]))
      have asks : w.asks s id.val = [d.val] := by simp [World.asks,def_,some_]
      have small := h.able _ _ some_
      rw [h.pulled.get small]
      simp only [lift,bind_ok,bind_tc_ok]
      rcases h.work _ small with gone | there
      · simp only [gone,Option.isNone_none,ite_true]
        exact none_ (by simp [asks,gone])
      · simp only [there,Option.isNone_some,Bool.false_eq_true,ite_false]
        obtain ⟨x,run,flags⟩ := h.pulled.put small
        refine ⟨some d,{ n with pulled := n.pulled.set d true },by simp only [run,lift,bind_ok,bind_tc_ok]; rfl,rfl,?_,small,asks,there⟩
        have taken : (left.take (w.asks s id.val)).1 = left.setIfInBounds d.val none := by
          rw [asks,CoreLink.Pool.take]; simp only [there]; rfl
        rw [taken]
        refine ⟨h.count,h.definers,h.able,h.defined,flags.same fun i _ => ?_,fun m lt => ?_,h.room⟩
        · rw [CoreLink.Pool.work?_taken]; unfold mark
          by_cases e : i = d.val <;> simp [e]
        · rw [CoreLink.Pool.work?_taken]
          by_cases e : m = d.val
          · simp [e]
          · simpa [e] using h.work m lt

theorem waits_put {v : alloc.vec.Vec Std.U64} {k : Std.Usize} (lt : k.val < v.val.length) (x : Std.U64) (i : Nat) :
    waits (v.set k x) i = if i/64 = k.val then x.val.testBit (i%64) else waits v i := by
  unfold waits
  rw [alloc.vec.Vec.set_val_eq,List.getElem?_set]
  by_cases e : k.val = i/64
  · simp [← e,lt]
  · rw [ite_eq_right e,ite_eq_right (Ne.symm e)]

theorem wait_is (n : Names) {id : Std.Usize} (lt : id.val < 64*n.pending.val.length) :
    ∃ v, Names.wait n id = ok { n with pending := v } ∧ v.val.length = n.pending.val.length ∧
      ∀ i, waits v i = (decide (i = id.val) || waits n.pending i) := by
  unfold Names.wait
  obtain ⟨a,modular,is⟩ := Straight.result (UScalar.rem_spec id (y := 64#usize) (by decide))
  obtain ⟨b,over,quot⟩ := UScalar.div_spec id (y := 64#usize) (by decide)
  have six : (64#usize : Std.Usize).val = 64 := rfl
  rw [six] at is quot
  have small : a.val < 64 := by omega
  obtain ⟨p,shift,shift',one⟩ : ∃ p, (1#u64 <<< a : Result Std.U64) = ok p ∧ Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 a) = p ∧
      ∀ j, p.val.testBit j = decide (j = a.val) := by
    refine ⟨⟨(1#u64 : Std.U64).bv <<< a.val⟩,?_,?_,fun j => ?_⟩
    · change UScalar.shiftLeft_UScalar _ _ = _
      have : a.val < UScalarTy.U64.numBits := small
      simp only [UScalar.shiftLeft_UScalar,UScalar.shiftLeft,this,ite_true]
      rfl
    · apply (UScalar.eq_equiv_bv_eq _ _).mpr
      change (1#u64 : Std.U64).bv.shiftLeft _ = _
      refine congrArg (1#u64 : Std.U64).bv.shiftLeft ?_
      change (UScalar.cast .U32 a).val % 64 = _
      rw [UScalar.cast_val_eq]
      change a.val % 2^32 % 64 = _
      omega
    · change ((1#u64 : Std.U64).bv <<< a.val).toNat.testBit j = _
      change (1 <<< a.val % 2^64).testBit j = _
      rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) small),Nat.testBit_two_pow]
      exact decide_eq_decide.mpr eq_comm
  have at_ : b.val < n.pending.val.length := by omega
  refine ⟨n.pending.set b (n.pending.val[b.val] ||| p),?_,by simp,fun i => ?_⟩
  · simp only [modular,over,shift,shift',lift,bind_ok,bind_tc_ok,lift,alloc.vec.Vec.index_mut_slice_index,alloc.vec.Vec.index_mut_usize,
      alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,List.getElem?_eq_getElem at_]
    rfl
  · rw [waits_put at_,UScalar.val_or,Nat.testBit_or,one]
    by_cases e : i/64 = b.val
    · rw [ite_eq_left e]
      unfold waits
      rw [e,List.getElem?_eq_getElem at_]
      have : (i%64 = a.val) ↔ i = id.val := by omega
      simp [this,Bool.or_comm]
    · have : i ≠ id.val := by omega
      simp [e,this]

theorem settled_pending {v : alloc.vec.Vec Std.U64} {r r' : Nat} (h : Waiting w names s left v r) (more : r ≤ r')
    (none_ : ∀ i, r ≤ i → i < r' → waits v i = false) : Waiting w names s left v r' ∧
      ∀ i < names, r ≤ i → i < r' → s.wanted i = true → Settled w s left i := by
  refine ⟨⟨fun i on => ?_,fun i lt le want => h.2 i lt (by omega) want⟩,fun i lt le lt' want => ?_⟩
  · obtain ⟨lt,le,want⟩ := h.1 i on
    refine ⟨lt,?_,want⟩
    by_contra c
    rw [none_ i le (by omega)] at on
    exact Bool.noConfusion on
  · rcases h.2 i lt le want with on | done
    · rw [none_ i le lt'] at on; exact Bool.noConfusion on
    · exact done

/-- Taking a member settles more names. -/
theorem Settled.taken {ms : List Nat} {i : Nat} (h : Settled w s left i) : Settled w s (left.take ms).1 i := by
  intro m hm
  obtain ⟨taken,_,_,_,rest⟩ := CoreLink.Pool.take_exact (p := left) (is := ms)
  rw [rest m]; split
  · rfl
  · exact h m hm

/-- After its own request a name is settled. -/
theorem settled_self (i : Nat) : Settled w s (left.take (w.asks s i)).1 i := by
  intro m hm
  obtain ⟨taken,_,which,_,rest⟩ := CoreLink.Pool.take_exact (p := left) (is := w.asks s i)
  rw [rest m]; split
  · rfl
  · rename_i no
    by_contra some_
    exact no ((which m).mpr ⟨hm,Option.isSome_iff_ne_none.mpr some_⟩)

/-- What `register` finds: the first waiting name that loads a member, or none. -/
def Found (w : World) (names members : Nat) (s : MachoLoading.State) (left : CoreLink.Pool MachoLoading.Task) (r : Nat) (n' : Names)
    (word : Std.Usize) : Option (Std.Usize × Std.Usize) → Prop
  | none => Holds w names members s left n' ∧ ∀ i < names, r ≤ i → s.wanted i = true → Settled w s left i
  | some (m,id) => r ≤ id.val ∧ id.val < names ∧ (∀ i < id.val, r ≤ i → s.wanted i = true → Settled w s left i) ∧ s.wanted id.val = true ∧
      m.val < members ∧ w.asks s id.val = [m.val] ∧ left.work? m.val = some (w.work m.val) ∧ 64*word.val ≤ id.val+1 ∧
      Holds w names members s (left.take (w.asks s id.val)).1 n' ∧ Waiting w names s (left.take (w.asks s id.val)).1 n'.pending (id.val+1)

theorem register_is (k : Nat) : ∀ {n : Names} {r : Nat} {word : Std.Usize}, Holds w names members s left n → Waiting w names s left n.pending r →
    64*word.val ≤ r → (n.pending.val.length - word.val) + (names - r) ≤ k → names ≤ Std.Usize.max →
    ∃ o n' word', Names.register n word = ok (o,n',word') ∧ n'.pending.val.length = n.pending.val.length ∧ Found w names members s left r n' word' o := by
  induction k with
  | zero =>
    intro n r word h wait low small _
    have := h.room
    have end_ : ¬ word < alloc.vec.Vec.len n.pending := by
      intro lt; have : word.val < n.pending.val.length := lt; omega
    refine ⟨none,n,word,LoopRounds.last (by simp only [Names.register_loop.body,end_,ite_false]),rfl,h,fun i lt le _ => by omega⟩
  | succ k ih =>
    intro n r word h wait low small few
    have room := h.room
    by_cases lt : word < alloc.vec.Vec.len n.pending
    swap
    · have : ¬ word.val < n.pending.val.length := lt
      exact ⟨none,n,word,LoopRounds.last (by simp only [Names.register_loop.body,lt,ite_false]),rfl,h,fun i lt le _ => by omega⟩
    have at_ : word.val < n.pending.val.length := lt
    have cap := n.pending.property
    obtain ⟨bits,get⟩ : ∃ b, n.pending.val[word.val]? = some b := ⟨_,List.getElem?_eq_getElem at_⟩
    have here (j : Nat) (hj : j/64 = word.val) : waits n.pending j = bits.val.testBit (j%64) := by simp [waits,hj,get]
    by_cases zero : bits = 0#u64
    · obtain ⟨next,run,run',is⟩ := Straight.plusSize word 1#usize (by scalar_tac)
      have is : next.val = word.val+1 := is
      have none_ : ∀ i, r ≤ i → i < max r (64*(word.val+1)) → waits n.pending i = false := fun i le lt => by
        rw [here i (by omega),zero]; exact Nat.zero_testBit _
      obtain ⟨wait',done⟩ := settled_pending wait (Nat.le_max_left r (64*(word.val+1))) none_
      obtain ⟨o,n',word',go,size,found⟩ := ih (word := next) h wait' (by omega) (by omega) few
      refine ⟨o,n',word',(LoopRounds.more ?_).trans go,size,?_⟩
      · simp only [Names.register_loop.body,lt,ite_true,alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,get,
          zero,run,run',lift,bind_ok,bind_tc_ok]
      · match o with
        | none =>
          refine ⟨found.1,fun i li le want => ?_⟩
          by_cases b : i < max r (64*(word.val+1))
          · exact done i li le b want
          · exact found.2 i li (by omega) want
        | some (m,id) =>
          obtain ⟨a,b,c,rest⟩ := found
          refine ⟨by omega,b,fun i li le want => ?_,rest⟩
          by_cases b' : i < max r (64*(word.val+1))
          · exact done i (by omega) le b' want
          · exact c i li (by omega) want
    · obtain ⟨z,tz,z64,on,low',c,sub,sub',others⟩ := lowest bits (fun e => zero (UScalar.eq_of_val_eq e))
      have is : waits n.pending (64*word.val+z) = true := by
        rw [here _ (by omega),show (64*word.val+z)%64 = z by omega]; exact on
      obtain ⟨small',le,want⟩ := wait.1 _ is
      obtain ⟨p,mul,mul',pv⟩ := Straight.timesSize word 64#usize (by change word.val*64 ≤ _; omega)
      have pv : p.val = word.val*64 := pv
      obtain ⟨id,add,add',iv⟩ := Straight.plusSize p (UScalar.cast .Usize (core.num.U64.trailing_zeros bits)) (by rw [tz,pv]; omega)
      rw [tz,pv] at iv
      have iv : id.val = 64*word.val+z := by omega
      have new (i : Nat) : waits (n.pending.set word (bits &&& c)) i = (waits n.pending i && decide (i ≠ id.val)) := by
        rw [waits_put at_]
        by_cases e : i/64 = word.val
        · rw [ite_eq_left e,others,here i e]
          have : (i%64 ≠ z) ↔ i ≠ id.val := by omega
          simp [this]
        · have : i ≠ id.val := by omega
          simp [e,this]
      obtain ⟨o,n',pull,pend,hold,found⟩ := pull_is (h.frame (v := n.pending.set word (bits &&& c)) (t := s) (fun _ => rfl) (by simp)) (id := id) (by omega)
      have before : ∀ i < id.val, r ≤ i → s.wanted i = true → Settled w s left i := fun i li le' want' => by
        rcases wait.2 i (by omega) le' want' with on' | done
        · rw [here i (by omega),low' _ (by omega)] at on'; exact Bool.noConfusion on'
        · exact done
      have wait' : Waiting w names s (left.take (w.asks s id.val)).1 n'.pending (id.val+1) := by
        rw [pend]
        refine ⟨fun i on' => ?_,fun i li le' want' => ?_⟩
        · simp only [new,Bool.and_eq_true,decide_eq_true_eq] at on'
          obtain ⟨li,le',want'⟩ := wait.1 i on'.1
          refine ⟨li,?_,want'⟩
          by_contra gt
          rw [here i (by omega),low' _ (by omega)] at on'
          exact Bool.noConfusion on'.1
        · rcases wait.2 i li (by omega) want' with on' | done
          · exact .inl (by simp only [new,on']; simp; omega)
          · exact .inr done.taken
      have body : Names.register_loop.body n word = (do
          let (o,n') ← Names.pull { n with pending := n.pending.set word (bits &&& c) } id
          match o with
          | none => ok (ControlFlow.cont (n',word))
          | some member => ok (ControlFlow.done (some (member,id),n',word))) := by
        simp only [Names.register_loop.body,lt,ite_true,alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_mut_slice_index,alloc.vec.Vec.index_mut_usize,
          alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,get,zero,ite_false,sub,sub',mul,mul',add,add',lift,bind_ok,bind_tc_ok]
        rfl
      rw [pull] at body
      match o with
      | none =>
        obtain ⟨same,done⟩ := found
        rw [same] at hold wait'
        obtain ⟨o,n'',word',go,size,found⟩ := ih (word := word) hold wait' (by omega) (by rw [pend]; simp only [alloc.vec.Vec.set_val_eq,List.length_set]; omega) few
        refine ⟨o,n'',word',(LoopRounds.more (body.trans (by simp only [lift,bind_ok,bind_tc_ok]; rfl))).trans go,by rw [size,pend]; simp,?_⟩
        have all : ∀ i < id.val+1, r ≤ i → s.wanted i = true → Settled w s left i := fun i li le' want' => by
          by_cases e : i = id.val
          · rw [e]; exact done
          · exact before i (by omega) le' want'
        match o with
        | none =>
          refine ⟨found.1,fun i li le' want' => ?_⟩
          by_cases b : i < id.val+1
          · exact all i b le' want'
          · exact found.2 i li (by omega) want'
        | some (m,id') =>
          obtain ⟨a,b,c',rest⟩ := found
          refine ⟨by omega,b,fun i li le' want' => ?_,rest⟩
          by_cases b' : i < id.val+1
          · exact all i b' le' want'
          · exact c' i li (by omega) want'
      | some m =>
        refine ⟨some (m,id),n',word,LoopRounds.last (body.trans (by simp only [lift,bind_ok,bind_tc_ok]; rfl)),by rw [pend]; simp,?_⟩
        exact ⟨by omega,by omega,before,by rw [iv]; exact want,found.1,found.2.1,found.2.2,by omega,hold,wait'⟩

#print axioms pull_is
#print axioms wait_is
#print axioms register_is
end MachoLoadNames
