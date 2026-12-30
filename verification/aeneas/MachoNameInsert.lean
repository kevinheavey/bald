import MachoArchiveNumbers
import MachoNameTable
import LoopRounds
import Straight

/-! `insert` puts a name into the table, also while other threads do. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_archive_numbers
open MachoNameTable
namespace MachoNameInsert
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {κ : Type}

/-- What a slot holds for number `p`, whose name has the hash `hash`. -/
def code (hash p : Nat) : Nat := hash / 2^32 * 2^32 + p

/-- The names of a table of Bald, by their hashes. -/
structure Hashed (N : Names κ) (hash : Nat → Nat) : Prop where
  home : ∀ p, N.home p = hash p
  small : ∀ p, hash p < 2^64
  same : ∀ {p q}, N.name p = N.name q → hash p = hash q

/-- The number `p` in 64 bits as a slot holds it. -/
def Held (hash : Nat → Nat) (v : Std.U64) (p : Nat) : Prop := p < 2^32-1 ∧ v.val = code (hash p) p

/-- **What `insert` relies on,** in whatever order threads take turns. `means w A` says that the table is `A` in state `w`, and `Other` what other threads may
do to it between two steps. A load may give an older number of the slot. Only steps of the same slot need to have one order for all threads. -/
structure Contract {W : Type} (inst : table.Slots W) (N : Names κ) (hash : Nat → Nat) (limit : Nat) (Other : Slots → Slots → Prop) (means : W → Slots → Prop) : Prop where
  refl : ∀ A, Other A A
  trans : ∀ {A B C}, Other A B → Other B C → Other A C
  safe : ∀ {A B}, Other A B → Good N A → Under N limit A → Grows N A B ∧ Good N B ∧ Under N limit B
  count : ∀ {w A}, means w A → ∃ n, inst.count w = ok n ∧ n.val = N.n
  load : ∀ {w A} {s : Std.Usize}, means w A → Good N A → Under N limit A → s.val < N.n → ∃ v w' B, inst.load w s = ok (v,w') ∧ means w' B ∧ Other A B ∧
    (v = table.EMPTY ∨ ∃ p q, Held hash v p ∧ p < limit ∧ B s.val = some q ∧ q ≤ p ∧ N.name q = N.name p)
  claim : ∀ {w A} {s : Std.Usize} {new p}, means w A → Good N A → Under N limit A → s.val < N.n → Held hash new p → ∃ v w' B, inst.claim w s new = ok (v,w') ∧ Other A B ∧
    ((v = table.EMPTY ∧ B s.val = none ∧ means w' (Function.update B s.val (some p))) ∨
      ∃ q, Held hash v q ∧ B s.val = some q ∧ means w' B)
  lower : ∀ {w A} {s : Std.Usize} {new p q}, means w A → Good N A → Under N limit A → s.val < N.n → Held hash new p → A s.val = some q → N.name p = N.name q →
    ∃ w' B r, inst.lower w s new = ok w' ∧ Other A B ∧ B s.val = some r ∧ means w' (Function.update B s.val (some (min r p)))

variable {W F : Type} {inst : table.Slots W} {fn : core.ops.function.Fn F Std.Usize Bool} {N : Names κ} {hash : Nat → Nat} {limit : Nat}
  {Other : Slots → Slots → Prop} {means : W → Slots → Prop}

/-! ## Words -/

theorem empty_val : table.EMPTY.val = 2^64-1 := by
  unfold table.EMPTY; simp [core.num.U64.MAX,U64.max,U64.numBits,U64.rMax]

theorem Held.not_empty {v : Std.U64} {p : Nat} (h : Held hash v p) : v ≠ table.EMPTY := by
  intro e
  have := h.2
  rw [e,empty_val,code] at this
  have := h.1
  omega

theorem usize_bits : (2:Nat)^32 ≤ 2^UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with e | e <;> simp [e]

theorem number_is {v : Std.U64} {p : Nat} (h : Held hash v p) : ∃ i, table.number v = ok i ∧ i.val = p := by
  refine ⟨UScalar.cast .Usize (UScalar.cast .U32 v),by simp [table.number,lift],?_⟩
  have := h.1
  have big := usize_bits
  rw [UScalar.cast_val_eq,UScalar.cast_val_eq,h.2,code]
  simp only [UScalarTy.U32_numBits_eq]
  rw [show hash p / 2^32*2^32+p = p + 2^32*(hash p / 2^32) by ring,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem entry_is {h : Std.U64} {p : Std.Usize} (small : p.val < 2^32-1) : ∃ v, table.entry h p = ok v ∧ v.val = code h.val p.val := by
  have e1 := Straight.shr h 32#i32 (by decide)
  have e2 := Straight.shl (⟨h.bv >>> (32#i32).toNat⟩ : Std.U64) 32#i32 (by decide)
  have e3 := Straight.shrU64 h 32#i32 (by decide)
  have e4 := Straight.shlU64 (⟨h.bv >>> (32#i32).toNat⟩ : Std.U64) 32#i32 (by decide)
  refine ⟨⟨(h.bv >>> (32#i32).toNat) <<< (32#i32).toNat ||| p.bv.setWidth 64⟩,by simp only [table.entry,e1,e2,e3,e4,lift,bind_ok]; rfl,?_⟩
  change ((h.bv >>> 32) <<< 32 ||| p.bv.setWidth 64).toNat = _
  have hv : h.bv.toNat = h.val := rfl
  have pv : p.bv.toNat = p.val := rfl
  have lt : h.val < 2^64 := by have := h.bv.isLt; simpa [hv] using this
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,hv,pv,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (a := p.val) (by omega),Nat.mod_eq_of_lt (a := h.val / 2^32 * 2^32) (by omega),code,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt (by omega)]

theorem upper {v h : Std.U64} : ∃ a b, v >>> 32#i32 = ok a ∧ h >>> 32#i32 = ok b ∧ Std.U64.wrapping_shr v (IScalar.hcast .U32 32#i32) = a ∧
    Std.U64.wrapping_shr h (IScalar.hcast .U32 32#i32) = b ∧ (a = b ↔ v.val / 2^32 = h.val / 2^32) := by
  refine ⟨_,_,Straight.shr v 32#i32 (by decide),Straight.shr h 32#i32 (by decide),Straight.shrU64 v 32#i32 (by decide),Straight.shrU64 h 32#i32 (by decide),?_⟩
  rw [UScalar.eq_equiv_bv_eq]
  change v.bv >>> 32 = h.bv >>> 32 ↔ _
  rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  rfl

theorem code_upper {h p : Nat} (small : p < 2^32-1) : code h p / 2^32 = h / 2^32 := by unfold code; omega

/-! ## The search -/

/-- The slot after another. -/
theorem next_is {mask : Std.Usize} (size : mask.val+1 = N.n) (fits : N.n ≤ Std.Usize.max) (pow : ∃ k, N.n = 2^k) {s : Std.Usize} {p j : Nat} (at_ : s.val = N.spot p j) :
    ∃ i, s + 1#usize = ok i ∧ Std.Usize.wrapping_add s 1#usize = i ∧ (i &&& mask).val = N.spot p (j+1) := by
  have lt : s.val < N.n := at_ ▸ spot_lt p j
  obtain ⟨i,run,wrap,val⟩ := Straight.plusSize s 1#usize (by simp; omega)
  refine ⟨i,run,wrap,?_⟩
  obtain ⟨k,hk⟩ := pow
  rw [UScalar.val_and,show mask.val = 2^k-1 by omega,Nat.and_two_pow_sub_one_eq_mod,val,at_,← hk]
  simp [Names.spot,Nat.add_assoc]

/-- Where a search begins. -/
theorem first_is {mask : Std.Usize} (size : mask.val+1 = N.n) (fits : N.n ≤ Std.Usize.max) (pow : ∃ k, N.n = 2^k) {h : Std.U64} {p : Nat} (hv : h.val = N.home p) :
    (UScalar.cast .Usize h &&& mask).val = N.spot p 0 := by
  obtain ⟨k,hk⟩ := pow
  have dvd : N.n ∣ 2^UScalarTy.Usize.numBits := by
    have top : Std.Usize.max < 2^UScalarTy.Usize.numBits := by simp [Std.Usize.max,Std.Usize.numBits]
    have le : 2^k ≤ 2^UScalarTy.Usize.numBits := by omega
    rw [hk]; exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by omega)).mp le)
  rw [UScalar.val_and,show mask.val = 2^k-1 by omega,Nat.and_two_pow_sub_one_eq_mod,UScalar.cast_val_eq,← hk,Nat.mod_mod_of_dvd _ dvd,hv,Names.spot,Nat.add_zero]

/-- What a finished `insert` has done to the table. -/
structure Put (N : Names κ) (Other : Slots → Slots → Prop) (A : Slots) (p s : Nat) (B : Slots) : Prop where
  good : Good N B
  grows : Grows N A B
  entered : Entered N B p s
  /-- Between other threads' steps, this one gives one slot the number `p`, or does nothing. -/
  how : ∃ C, Other A C ∧ ((B = C ∧ ∃ q ≤ p, C s = some q ∧ N.name q = N.name p) ∨
    (C s = none ∧ B = Function.update C s (some p)) ∨ ∃ q, C s = some q ∧ N.name q = N.name p ∧ B = Function.update C s (some (min q p)))

/-- What `insert` does with a slot that holds `held`: a round of its loop that loads this. -/
def settle (inst : table.Slots W) (fn : core.ops.function.Fn F Std.Usize Bool) (hash : Std.U64) (is : F) (mask : Std.Usize) (new : Std.U64) (held : Std.U64)
    (slots : W) (slot : Std.Usize) : Result (ControlFlow (W × Std.Usize) (Std.Usize × W)) :=
  table.insert_loop.body { inst with load := fun w _ => ok (held,w) } fn hash is mask new slots slot

theorem body_load {h new held : Std.U64} {is : F} {mask slot : Std.Usize} {w w1 : W} (load : inst.load w slot = ok (held,w1)) (some_ : held ≠ table.EMPTY) :
    table.insert_loop.body inst fn h is mask new w slot = settle inst fn h is mask new held w1 slot := by
  simp [settle,table.insert_loop.body,load,some_]

theorem body_claim {h new held : Std.U64} {is : F} {mask slot : Std.Usize} {w w1 w2 : W} (load : inst.load w slot = ok (table.EMPTY,w1))
    (claim : inst.claim w1 slot new = ok (held,w2)) (some_ : held ≠ table.EMPTY) :
    table.insert_loop.body inst fn h is mask new w slot = settle inst fn h is mask new held w2 slot := by
  simp [settle,table.insert_loop.body,load,claim,some_]

section
variable [DecidableEq κ] (law : Contract inst N hash limit Other means) (hashed : Hashed N hash) (pow : ∃ k, N.n = 2^k) {mask : Std.Usize} (size : mask.val+1 = N.n) (fits : N.n ≤ Std.Usize.max)
  {is : F} {p : Nat} (tells : ∀ i : Std.Usize, i.val < limit → fn.call is i = ok (decide (N.name i.val = N.name p)))
  {h new : Std.U64} (hv : h.val = hash p) (nv : Held hash new p)
include law hashed pow size fits tells hv nv

theorem settle_is {held : Std.U64} {w : W} {A : Slots} {s : Std.Usize} {j q q' : Nat} (m : means w A) (good : Good N A) (u : Under N limit A)
    (at_ : s.val = N.spot p j) (hq : Held hash held q') (lt : q' < limit) (there : A s.val = some q) (le : q ≤ q') (same : N.name q = N.name q') :
    (∃ w' B, settle inst fn h is mask new held w s = ok (done (s,w')) ∧ means w' B ∧ Put N Other A p s.val B) ∨
    (N.name q ≠ N.name p ∧ ∃ s' : Std.Usize, settle inst fn h is mask new held w s = ok (cont (w,s')) ∧ s'.val = N.spot p (j+1)) := by
  have inside : s.val < N.n := at_ ▸ spot_lt p j
  obtain ⟨a,b,ea,eb,wa,wb,ab⟩ := upper (v := held) (h := h)
  obtain ⟨i,run,wrap,val⟩ := next_is size fits pow at_
  obtain ⟨n,number,nval⟩ := number_is hq
  have call := tells n (by omega)
  rw [nval] at call
  rw [hq.2,code_upper hq.1,hv] at ab
  by_cases e : N.name q' = N.name p
  · left
    have eq : a = b := ab.mpr (by rw [hashed.same e])
    have order : new.val < held.val ↔ p < q' := by rw [nv.2,hq.2,code,code,hashed.same e]; omega
    by_cases l : p < q'
    · obtain ⟨w',B,r,lower,other,at',m'⟩ := law.lower m good u inside nv there (e ▸ same.symm)
      obtain ⟨g,good',u'⟩ := law.safe other good u
      obtain ⟨r',rle,re,rs⟩ := g _ _ inside there
      rw [at'] at re; cases re
      have rp : N.name r = N.name p := rs.trans (same.trans e)
      have low : N.name (min r p) = N.name p := by rw [Nat.min_def]; split <;> first | exact rp | rfl
      have done_ : Good N (Function.update B s.val (some (min r p))) ∧ Grows N B (Function.update B s.val (some (min r p))) :=
        good'.set at' (low.trans rp.symm) (Nat.min_le_left ..)
      refine ⟨w',_,?_,m',done_.1,g.trans done_.2,⟨inside,min r p,Nat.min_le_right ..,by simp,?_⟩,B,other,.inr (.inr ⟨r,at',rp,rfl⟩)⟩
      · simp [settle,table.insert_loop.body,hq.not_empty,ea,eb,wa,wb,eq,number,call,e,lower,lift,order.mpr l]
      · exact low
    · refine ⟨w,A,?_,m,good,.refl,⟨inside,q,by omega,there,same.trans e⟩,A,law.refl A,.inl ⟨rfl,q,by omega,there,same.trans e⟩⟩
      simp [settle,table.insert_loop.body,hq.not_empty,ea,eb,wa,wb,eq,number,call,e,lift,show ¬ new.val < held.val from fun x => l (order.mp x)]
  · right
    refine ⟨same ▸ e,i &&& mask,?_,val⟩
    by_cases eq : a = b <;> simp [settle,table.insert_loop.body,hq.not_empty,ea,eb,wa,wb,eq,number,call,e,run,wrap,lift]

/-- **`insert` puts a name into the table,** at whatever moments other threads take their turns. -/
theorem loop_is (few : limit < N.n) : ∀ (todo j : Nat) {w : W} {A : Slots} {s : Std.Usize}, j + todo = N.n → means w A → Good N A → Under N limit A →
    s.val = N.spot p j → Passed N A p j →
    ∃ s' w' B, table.insert_loop inst fn w h is mask new s = ok (s',w') ∧ means w' B ∧ Put N Other A p s'.val B := by
  intro todo
  induction todo with
  | zero =>
    intro j w A s sum _ good u _ passed
    exact (good.room u few p fun i lt => (passed i (by omega)).imp fun _ x => x.1).elim
  | succ todo ih =>
    intro j w A s sum m good u at_ passed
    have inside : s.val < N.n := at_ ▸ spot_lt p j
    -- After steps of other threads, the walk goes on as before.
    have on : ∀ {w1 w2 : W} {B : Slots} {held : Std.U64} {q q' : Nat}, Other A B → means w1 B → Held hash held q' → q' < limit → B s.val = some q → q ≤ q' →
        N.name q = N.name q' → table.insert_loop.body inst fn h is mask new w s = settle inst fn h is mask new held w1 s →
        ∃ s' w' C, table.insert_loop inst fn w h is mask new s = ok (s',w') ∧ means w' C ∧ Put N Other A p s'.val C := by
      intro w1 _ B held q q' other m1 hq lt there le same step
      obtain ⟨g,good1,u1⟩ := law.safe other good u
      rcases settle_is law hashed pow size fits tells hv nv m1 good1 u1 at_ hq lt there le same with ⟨w',C,run,m',put⟩ | ⟨ne,s',run,at'⟩
      · obtain ⟨D,o,rest⟩ := put.how
        refine ⟨s,w',C,?_,m',put.good,g.trans put.grows,put.entered,D,law.trans other o,rest⟩
        rw [table.insert_loop]
        exact LoopRounds.last (step.trans run)
      · obtain ⟨t,w',C,run',m',put⟩ := ih (j+1) (by omega) m1 good1 u1 at' fun i lt => by
          by_cases c : i = j
          · rw [c,← at_]; exact ⟨q,there,ne⟩
          · exact passed.grows g i (by omega)
        obtain ⟨D,o,rest⟩ := put.how
        refine ⟨t,w',C,?_,m',put.good,g.trans put.grows,put.entered,D,law.trans other o,rest⟩
        rw [table.insert_loop] at run' ⊢
        rw [← run']
        exact LoopRounds.more (step.trans run)
    obtain ⟨v,w1,B,load,m1,other,what⟩ := law.load m good u inside
    rcases what with rfl | ⟨q',q,hq,lt,there,le,same⟩
    · obtain ⟨g,good1,u1⟩ := law.safe other good u
      obtain ⟨v',w2,C,claim,other',what⟩ := law.claim m1 good1 u1 inside nv
      obtain ⟨g',good2,u2⟩ := law.safe other' good1 u1
      rcases what with ⟨rfl,free,m2⟩ | ⟨q,hq,there,m2⟩
      · have done_ := good2.claim (p := p) (j := j) (by omega) (passed.grows (g.trans g')) (at_ ▸ free)
        rw [← at_] at done_
        refine ⟨s,w2,_,?_,m2,done_.1,(g.trans g').trans done_.2,⟨inside,p,Nat.le_refl _,by simp,rfl⟩,C,law.trans other other',.inr (.inl ⟨free,rfl⟩)⟩
        rw [table.insert_loop]
        exact LoopRounds.last (by simp [table.insert_loop.body,load,claim])
      · refine on (w2 := w2) (law.trans other other') m2 hq (u2 _ _ inside there) there (Nat.le_refl _) rfl
          (body_claim load claim hq.not_empty)
    · refine on (w2 := w1) other m1 hq lt there le same (body_load load hq.not_empty)

theorem insert_is (few : limit < N.n) {w : W} {A : Slots} {place : Std.Usize} (pv : place.val = p) (m : means w A) (good : Good N A) (u : Under N limit A) :
    ∃ s w' B, table.insert inst fn w h place is = ok (s,w') ∧ means w' B ∧ Put N Other A p s.val B := by
  obtain ⟨n,count,nn⟩ := law.count m
  obtain ⟨mask',run,wrap,mv⟩ := Straight.minusSize n 1#usize (by simp; have := N.some_; omega)
  have same : mask' = mask := UScalar.eq_of_val_eq (by rw [mv]; simp; omega)
  subst same
  obtain ⟨v,entry,val⟩ := entry_is (h := h) (p := place) (by rw [pv]; exact nv.1)
  have : v = new := UScalar.eq_of_val_eq (by rw [val,nv.2,hv,pv])
  subst this
  have start : (UScalar.cast .Usize h &&& mask').val = N.spot p 0 := first_is size fits pow (by rw [hv,hashed.home])
  obtain ⟨s,w',B,loop,rest⟩ := loop_is law hashed pow size fits tells hv nv few N.n 0 (by omega) m good u start (by intro i lt; omega)
  exact ⟨s,w',B,by simp [table.insert,count,run,wrap,entry,lift,loop],rest⟩

end

#print axioms entry_is
#print axioms settle_is
#print axioms insert_is
end MachoNameInsert
