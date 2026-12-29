import PeQueueNames
import PartialLoop

/-! What `Providers::provide` does when a library that is read offers a name. -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
open bald_pe_extract_level.providers (Providers)
namespace PeQueueRust
-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The word of a name says that a library offers it. -/
def provided (p : Providers) (id : Nat) : Bool := decide (word p id &&& (2^63-1) ≠ 2^63-1)

/-- Words that point to the list of large members point into it. -/
def Sound (p : Providers) : Prop := ∀ id, (offers p id).isSome = provided p id

theorem slot_val : ((0x4000000000000000#u64 : Std.U64) >>> 43#u32 : Result Std.U64) = ok 0x80000#u64 := rfl
theorem offset_val : ((1#u64 : Std.U64) <<< 43#u32 : Result Std.U64) = ok 0x80000000000#u64 := rfl

theorem pack_ok {m : Std.Usize × Std.U64} {r : Option Std.U64} (h : bald_pe_extract_level.providers.pack m = ok r) :
    ∀ k, r = some k → m.1.val < 2^19 ∧ m.2.val < 2^43 ∧ k.val = m.1.val * 2^43 + m.2.val := by
  obtain ⟨slot,offset⟩ := m
  unfold bald_pe_extract_level.providers.pack at h
  have by_ : bald_pe_extract_level.providers.OFFSET_BITS = 43#u32 := by unfold bald_pe_extract_level.providers.OFFSET_BITS; rfl
  simp only [spilled_val,by_,Std.bind_ok,slot_val,offset_val] at h
  obtain ⟨_,conv,h⟩ := bind_ok.mp h
  cases same conv
  obtain ⟨_,okay,h⟩ := bind_ok.mp h
  cases same okay
  obtain ⟨_,go,h⟩ := bind_ok.mp h
  cases same go
  obtain ⟨b,s,fits,shift,h⟩ : ∃ (b : Bool) (s : Std.U64),
      (if (UScalar.cast .U64 slot : Std.U64) < 0x80000#u64 then ok (decide (offset < 0x80000000000#u64)) else ok false) = ok b ∧
      s = ⟨(UScalar.cast .U64 slot).bv <<< 43⟩ ∧ core.bool.Bool.then_some b (s ||| offset) = ok r := by
    first
    | obtain ⟨_,e,h⟩ := bind_ok.mp h
      cases same e
      obtain ⟨b,fits,h⟩ := bind_ok.mp h
      obtain ⟨_,e,h⟩ := bind_ok.mp h
      cases same e
      obtain ⟨_,e,h⟩ := bind_ok.mp h
      cases same e
      simp only [lift,Std.bind_ok] at fits
      exact ⟨b,_,fits,rfl,h⟩
    | obtain ⟨b,fits,h⟩ := bind_ok.mp h
      obtain ⟨s,shift,h⟩ := bind_ok.mp h
      obtain ⟨_,e,h⟩ := bind_ok.mp h
      cases same e
      exact ⟨b,s,fits,(same shift).symm,h⟩
  cases same h
  intro k is
  have val : (UScalar.cast .U64 slot).val = slot.val := by
    rw [UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le slot.hBounds (Nat.pow_le_pow_right (by decide) ?_))
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits,e]
  cases b with
  | false => cases is
  | true =>
    cases is
    split at fits
    · rename_i less
      have less : slot.val < 2^19 := by rw [← val]; exact less
      have low : offset.val < 2^43 := of_decide_eq_true (same fits)
      refine ⟨less,low,?_⟩
      subst shift
      have : (⟨(UScalar.cast .U64 slot).bv <<< 43⟩ : Std.U64).val = slot.val * 2^43 := by
        show ((UScalar.cast .U64 slot).bv <<< 43).toNat = _
        rw [BitVec.toNat_shiftLeft,show (UScalar.cast .U64 slot).bv.toNat = slot.val from val,Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
      rw [UScalar.val_or,this,Nat.mul_comm]
      exact (Nat.two_pow_add_eq_or_of_lt low _).symm
    · cases same fits

theorem high_and {k : Nat} (small : k < 2^63) : k &&& 2^63 = 0 := by
  rw [Nat.and_two_pow,Nat.testBit_lt_two_pow small]; rfl

theorem word_low (a : Nat) {k : Nat} (small : k < 2^63) : (a &&& 2^63 ||| k) &&& (2^63-1) = k := by
  rw [Nat.and_or_distrib_right,Nat.and_assoc,show (2^63 : Nat) &&& (2^63-1) = 0 from rfl,Nat.and_zero,Nat.zero_or,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt small]

theorem word_high (a : Nat) {k : Nat} (small : k < 2^63) : (a &&& 2^63 ||| k) &&& 2^63 = a &&& 2^63 := by
  rw [Nat.and_or_distrib_right,high_and small,Nat.or_zero,Nat.and_assoc,Nat.and_self]

/-- What a word means that holds a member itself. -/
theorem member_packed (l : List (Std.Usize × Std.U64)) (a : Nat) {s o : Nat} (hs : s < 2^19) (ho : o < 2^43) :
    member l (a &&& 2^63 ||| (s * 2^43 + o)) = some (s,o) := by
  have small : s * 2^43 + o < 2^62 := by omega
  unfold member
  dsimp only
  rw [word_low a (by omega),ite_eq_right (by omega),Nat.and_two_pow,Nat.testBit_lt_two_pow small]
  simp only [Bool.toNat_false,Nat.zero_mul,ne_eq,not_true,ite_false,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  rw [show (s * 2^43 + o) / 2^43 = s by omega,show (s * 2^43 + o) % 2^43 = o by omega]

/-- What a word means that points to the list. -/
theorem member_spilled (l : List (Std.Usize × Std.U64)) (a : Nat) {i : Nat} (small : i < 2^62-1) :
    member l (a &&& 2^63 ||| (2^62 ||| i)) = (l[i]?).map fun m => (m.1.val,m.2.val) := by
  have sum : 2^62 ||| i = 2^62 + i := by
    have := Nat.two_pow_add_eq_or_of_lt (by omega : i < 2^62) 1
    rw [Nat.mul_one] at this
    exact this.symm
  have low : (2^62 ||| i) &&& (2^62-1) = i := by rw [sum,Nat.and_two_pow_sub_one_eq_mod]; omega
  have high : (2^62 ||| i) &&& 2^62 ≠ 0 := by
    rw [Nat.and_or_distrib_right,Nat.and_self]
    intro z
    have := (Nat.or_eq_zero_iff.mp z).1
    omega
  unfold member
  dsimp only
  rw [word_low a (by omega),ite_eq_right (by omega),ite_eq_left high,low]

/-- A longer list doesn't change what a word means that pointed into it. -/
theorem member_append {l : List (Std.Usize × Std.U64)} (m : Std.Usize × Std.U64) {w : Nat}
    (sound : (member l w).isSome = decide (w &&& (2^63-1) ≠ 2^63-1)) : member (l ++ [m]) w = member l w := by
  unfold member at sound ⊢
  dsimp only at sound ⊢
  split
  · rfl
  · rename_i some_
    rw [ite_eq_right some_,decide_eq_true some_] at sound
    split
    · rename_i far
      rw [ite_eq_left far] at sound
      rw [Option.isSome_map] at sound
      obtain ⟨x,is⟩ := Option.isSome_iff_exists.mp sound
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp is).1]
    · rfl

theorem settle_sound {p q : Providers} {id : Std.Usize} (h : Providers.settle p id = ok q) (sound : Sound p) : Sound q := by
  obtain ⟨_,here,others⟩ := settle_ok h
  intro a
  rw [(settle_offers h).1,sound a]
  by_cases e : a = id.val
  · subst e
    have : (word p id.val ||| 2^63) &&& (2^63-1) = word p id.val &&& (2^63-1) := by
      rw [Nat.and_or_distrib_right,show (2^63 : Nat) &&& (2^63-1) = 0 from rfl,Nat.or_zero]
    simp only [provided,here,this]
  · simp only [provided,others a e]

theorem provides_ok {p : Providers} {id : Std.Usize} {b : Bool} (h : Providers.provides p id = ok b) : b = provided p id.val := by
  unfold Providers.provides at h
  obtain ⟨o,got,h⟩ := bind_ok.mp h
  have got : p.words.val[id.val]? = o := by
    simpa [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref] using got
  unfold provided word
  rw [got]
  cases o with
  | none => cases same h; simp
  | some w =>
    simp only [core.option.Option.is_some_and,Providers.provides.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool.call_once,
      settled_val,none_val,Std.bind_ok] at h
    obtain ⟨_,e,h⟩ := bind_ok.mp h
    cases same e
    obtain ⟨_,e,h⟩ := bind_ok.mp h
    cases same e
    cases same h
    have low : (w &&& ~~~0x8000000000000000#u64).val = w.val &&& (2^63-1) := by rw [UScalar.val_and]; congr 1
    rw [Option.map_some,Option.getD_some,← low]
    by_cases e : w &&& ~~~0x8000000000000000#u64 = 0x7fffffffffffffff#u64
    · rw [e]; rfl
    · have : (w &&& ~~~0x8000000000000000#u64).val ≠ 2^63-1 := fun x => e (UScalar.eq_of_val_eq x)
      exact (bne_iff_ne.mpr e).trans (decide_eq_true this).symm

set_option maxRecDepth 4000 in
theorem referenced_ok {s : bald_archive_extract.IdState} {id : Std.Usize} {b : Bool}
    (h : bald_archive_extract.IdState.referenced_undefined s id = ok b) :
    b = (!decide (bits s.bits.val id.val &&& 1 ≠ 0) && decide (bits s.bits.val id.val &&& 2 ≠ 0)) := by
  unfold bald_archive_extract.IdState.referenced_undefined at h
  obtain ⟨o,got,h⟩ := bind_ok.mp h
  have got : s.bits.val[id.val]? = o := by
    simpa [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref] using got
  unfold bits
  rw [got]
  cases o with
  | none => cases same h; rfl
  | some w =>
    obtain ⟨i,e,h⟩ := bind_ok.mp h
    cases same e
    obtain ⟨_,e,h⟩ := bind_ok.mp h
    simp only [core.ops.bit.BitAndSharedU8.bitand] at e
    cases same e
    cases same h
    have all : ∀ x < 256, decide (x &&& 3 = 2) = (!decide (x &&& 1 ≠ 0) && decide (x &&& 2 ≠ 0)) := by decide
    rw [Option.map_some,Option.getD_some,← all w.val (by simpa using w.hBounds)]
    simp only [bald_archive_extract.DEFINED,bald_archive_extract.REFERENCED]
    refine decide_eq_decide.mpr ?_
    rw [UScalar.eq_equiv,UScalar.val_and]
    exact Iff.rfl

/-- **`Providers::provide`** gives one name its member and leaves the rest alone. -/
theorem provide_ok {p q : Providers} {id : Std.Usize} {m : Std.Usize × Std.U64} (h : Providers.provide p id m = ok q) (sound : Sound p) :
    offers q id.val = some (m.1.val,m.2.val) ∧ (∀ a, a ≠ id.val → offers q a = offers p a) ∧ (∀ a, settledAt q a = settledAt p a) ∧ Sound q := by
  unfold Providers.provide at h
  obtain ⟨o,packed,h⟩ := bind_ok.mp h
  have packed := pack_ok packed
  -- Whatever way the member was packed.
  have both : ∀ {p1 : Providers} {k : Std.U64}, p1.words = p.words → k.val < 2^63-1 → (∀ a, a ≠ id.val → offers p1 a = offers p a) →
      (∀ a, member p1.spilled.val (a &&& 2^63 ||| k.val) = some (m.1.val,m.2.val)) →
      (do
        let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) p1.words id
        let i1 ← bald_pe_extract_level.providers.SETTLED
        let i2 ← lift (i &&& i1)
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) p1.words id
        let i3 ← lift (i2 ||| k)
        ok ({p1 with words := back i3} : Providers)) = ok q →
      offers q id.val = some (m.1.val,m.2.val) ∧ (∀ a, a ≠ id.val → offers q a = offers p a) ∧ (∀ a, settledAt q a = settledAt p a) ∧ Sound q := by
    intro p1 k words small others is run
    obtain ⟨w,at_,run⟩ := bind_ok.mp run
    rw [settled_val,Std.bind_ok] at run
    obtain ⟨_,e,run⟩ := bind_ok.mp run
    cases same e
    obtain ⟨⟨x,put⟩,got,run⟩ := bind_ok.mp run
    obtain ⟨at2,put_⟩ := index_mut_vec got
    obtain ⟨_,e,run⟩ := bind_ok.mp run
    cases same e
    cases same run
    have lt := (List.getElem?_eq_some_iff.mp at2).1
    have here0 : word p id.val = w.val := by simp [word,← words,index_vec at_]
    have here : ∀ {s}, word ⟨put (w &&& 0x8000000000000000#u64 ||| k),s⟩ id.val = w.val &&& 2^63 ||| k.val := by
      intro s
      simp only [word,put_,List.getElem?_set_self lt,Option.map_some,Option.getD_some,UScalar.val_or,UScalar.val_and]
      rfl
    have there : ∀ {s} a, a ≠ id.val → word ⟨put (w &&& 0x8000000000000000#u64 ||| k),s⟩ a = word p a := by
      intro s a ne
      simp [word,put_,← words,List.getElem?_set_ne (Ne.symm ne)]
    have off : ∀ a, a ≠ id.val → offers ⟨put (w &&& 0x8000000000000000#u64 ||| k),p1.spilled⟩ a = offers p a := fun a ne => by
      rw [← others a ne]
      simp only [offers,there a ne]
      simp only [word,words]
    have mine : offers ⟨put (w &&& 0x8000000000000000#u64 ||| k),p1.spilled⟩ id.val = some (m.1.val,m.2.val) := by
      simp only [offers,here,is]
    refine ⟨mine,off,fun a => ?_,fun a => ?_⟩
    · by_cases e : a = id.val
      · subst e; simp only [settledAt,here,here0,word_high _ (by omega : k.val < 2^63)]
      · simp only [settledAt,there a e]
    · by_cases e : a = id.val
      · subst e
        rw [mine]
        simp only [provided,here,word_low _ (by omega : k.val < 2^63)]
        simp; omega
      · rw [off a e,sound a]
        simp only [provided,there a e]
  cases o with
  | some k =>
    obtain ⟨hs,ho,e⟩ := packed k rfl
    obtain ⟨_,start,h⟩ := bind_ok.mp h
    cases same start
    exact both rfl (by omega) (fun _ _ => rfl) (fun a => by rw [e]; exact member_packed _ a hs ho) h
  | none =>
    obtain ⟨⟨p1,k⟩,start,h⟩ := bind_ok.mp h
    obtain ⟨_,e,start⟩ := bind_ok.mp start
    cases same e
    rw [spilled_val] at start
    obtain ⟨_,e,start⟩ := bind_ok.mp start
    cases same e
    obtain ⟨n,less,start⟩ := bind_ok.mp start
    obtain ⟨_,few,start⟩ := bind_ok.mp start
    obtain ⟨v,push,start⟩ := bind_ok.mp start
    obtain ⟨_,e,start⟩ := bind_ok.mp start
    cases same e
    cases same start
    have pushed : v.val = p.spilled.val ++ [m] := PartialLoop.pushed _ push
    have len : (UScalar.cast .U64 p.spilled.len : Std.U64).val = p.spilled.val.length := by
      rw [UScalar.cast_val_eq]
      refine (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le p.spilled.len.hBounds (Nat.pow_le_pow_right (by decide) ?_))).trans
        (by simp [alloc.vec.Vec.len])
      rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits,e]
    have few : p.spilled.val.length < 2^62-1 := by
      have : n = 0x3fffffffffffffff#u64 := (same less).symm
      subst this
      unfold massert at few
      split at few
      · rename_i lt
        rw [← len]; exact lt
      · simp at few
    dsimp only at h
    have k : (0x4000000000000000#u64 ||| UScalar.cast .U64 p.spilled.len : Std.U64).val = 2^62 ||| p.spilled.val.length := by
      rw [UScalar.val_or,len]; rfl
    refine both (p1 := ⟨p.words,v⟩) rfl ?_ (fun a ne => ?_) (fun a => ?_) h
    · rw [k]
      have := Nat.or_lt_two_pow (n := 63) (by omega : 2^62 < 2^63) (by omega : p.spilled.val.length < 2^63)
      have := Nat.two_pow_add_eq_or_of_lt (by omega : p.spilled.val.length < 2^62) 1
      rw [Nat.mul_one] at this
      omega
    · show member v.val (word p a) = member p.spilled.val (word p a)
      rw [pushed]
      exact member_append m (sound a)
    · dsimp only
      rw [k,member_spilled _ a (by omega),pushed]; simp
#print axioms provide_ok

end PeQueueRust
