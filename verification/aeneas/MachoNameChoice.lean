import MachoSymbolPlan
import Straight

/-! Which definition a name gets, when threads go through the definitions in any order. -/
open Aeneas Aeneas.Std Result bald_macho_symbol_plan
namespace MachoNameChoice
set_option linter.unusedSimpArgs false

/-! ## What threads share -/

/-- **What `offer` relies on about a table of least numbers.** `now w` are the numbers in some state of this thread, which others may lower at any time. `gave` has
what this thread stored. -/
structure Lowers {W : Type} (inst : choose.Least W) (names : Nat) (now : W → Nat → Nat) (gave : W → Nat → Nat → Prop) : Prop where
  load : ∀ w (n : Std.Usize), n.val < names → ∃ v w', inst.load w n = ok (v,w') ∧ (∀ m, now w' m ≤ now w m) ∧ now w' n.val ≤ v.val ∧ gave w' = gave w
  lower : ∀ w (n : Std.Usize) (x : Std.U64), n.val < names → ∃ w', inst.lower w n x = ok w' ∧ (∀ m, now w' m ≤ now w m) ∧ now w' n.val ≤ x.val ∧
    ∀ m y, gave w' m y ↔ gave w m y ∨ m = n.val ∧ y = x.val

/-- **And about the bits.** `on` are those that are set, and `won` those that this thread was the first to set. -/
structure Sets {W : Type} (inst : choose.Kinds W) (names : Nat) (on won : W → Nat → Nat → Prop) : Prop where
  owned : ∀ w m b, won w m b → on w m b
  load : ∀ w (n : Std.Usize), n.val < names → ∃ v w', inst.load w n = ok (v,w') ∧ (∀ m b, on w m b → on w' m b) ∧
    (∀ b, v.val.testBit b = true → on w' n.val b) ∧ won w' = won w
  set : ∀ w (n : Std.Usize) (x : Std.U8), n.val < names → ∃ v w', inst.set w n x = ok (v,w') ∧ (∀ m b, on w m b → on w' m b) ∧
    (∀ b, x.val.testBit b = true → on w' n.val b) ∧ (∀ b, on w n.val b → v.val.testBit b = true) ∧ ∀ m b, won w' m b ↔ won w m b ∨ m = n.val ∧ x.val.testBit b = true ∧ v.val.testBit b = false

/-! ## One definition -/

/-- The number of a definition in the order of preference. -/
def key (strong : Bool) (position : Nat) : Nat := if strong then position else position + 2^63

variable {L K : Type} {least_ : choose.Least L} {kinds_ : choose.Kinds K} {names : Nat} {now : L → Nat → Nat} {gave : L → Nat → Nat → Prop}
  {on won : K → Nat → Nat → Prop}

/-- What is left after a number was offered. -/
structure Lowered (now : L → Nat → Nat) (gave : L → Nat → Nat → Prop) (w w' : L) (n x : Nat) : Prop where
  less : ∀ m, now w' m ≤ now w m
  at_ : now w' n ≤ x
  gave : ∀ m y, gave w' m y → gave w m y ∨ m = n ∧ y = x

theorem least_is (law : Lowers least_ names now gave) (w : L) {n : Std.Usize} (lt : n.val < names) (x : Std.U64) :
    ∃ w', choose.least least_ w n x = ok w' ∧ Lowered now gave w w' n.val x.val := by
  obtain ⟨v,w1,load,less,at_,same⟩ := law.load w n lt
  by_cases l : x < v
  · obtain ⟨w2,lower,less',at',gives⟩ := law.lower w1 n x lt
    exact ⟨w2,by simp only [choose.least,load,bind_ok,bind_tc_ok,uncurry,l,ite_true,lower],fun m => (less' m).trans (less m),at',fun m y h => by rw [gives,same] at h; exact h⟩
  · refine ⟨w1,by simp only [choose.least,load,bind_ok,bind_tc_ok,uncurry,l,ite_false],less,at_.trans ?_,fun m y h => .inl (same ▸ h)⟩
    have : ¬ x.val < v.val := l
    omega

/-- What one call of `offer` has done with a definition. -/
structure Offered (now : L → Nat → Nat) (gave : L → Nat → Nat → Prop) (on won : K → Nat → Nat → Prop) (first first' chosen chosen' : L) (kinds kinds' : K)
    (nm kind position : Nat) (repeated : Bool) : Prop where
  least : Lowered now gave first first' nm position
  best : Lowered now gave chosen chosen' nm (key (kind == 1) position)
  grows : ∀ m b, on kinds m b → on kinds' m b
  has : ∀ b, kind.testBit b = true → on kinds' nm b
  /-- It wins no bits but its own, and a strong definition wins the first bit exactly if none came before. -/
  own : ∀ m b, won kinds' m b → won kinds m b ∨ m = nm ∧ kind.testBit b = true
  wins : kind = 1 → (repeated = false ↔ won kinds' nm 0 ∧ ¬ won kinds nm 0)
  weak : kind ≠ 1 → repeated = false

theorem later : ∃ l, choose.LATER = ok l ∧ l.val = 2^63 := by
  have e1 := Straight.shl 1#u64 63#i32 (by decide)
  have e2 := Straight.shlU64 1#u64 63#i32 (by decide)
  exact ⟨⟨(1#u64).bv <<< (63#i32).toNat⟩,by unfold choose.LATER; simp only [e1,e2,lift],by decide⟩

theorem or_later {x l : Std.U64} (small : x.val < 2^63) (hl : l.val = 2^63) : (x ||| l).val = x.val + 2^63 := by
  rw [UScalar.val_or,hl,Nat.or_comm]
  have := Nat.two_pow_add_eq_or_of_lt small 1
  rw [Nat.mul_one] at this
  omega

/-- **One definition.** -/
theorem offer_is (law : Lowers least_ names now gave) (sets : Sets kinds_ names on won) (first chosen : L) (kinds : K) {nm : Std.Usize} (lt : nm.val < names)
    (kind : Std.U8) (position : Std.U64) (small : position.val < 2^63) :
    ∃ repeated first' chosen' kinds', choose.offer least_ kinds_ (first,chosen) kinds nm kind position = ok (repeated,first',chosen',kinds') ∧
      Offered now gave on won first first' chosen chosen' kinds kinds' nm.val kind.val position.val repeated := by
  obtain ⟨first',run1,h1⟩ := least_is law first lt position
  have one : choose.STRONG.val = 1 := by unfold choose.STRONG; rfl
  have bit : ∀ v : Std.U8, ((v &&& choose.STRONG) != 0#u8) = v.val.testBit 0 := by
    intro v
    rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,UScalar.eq_equiv,UScalar.val_and,one,Nat.testBit_zero,Nat.and_one_is_mod]
    simp
  by_cases s : kind = choose.STRONG
  · obtain ⟨v,k1,set,grows,has,old,wins⟩ := sets.set kinds nm choose.STRONG lt
    obtain ⟨chosen',run2,h2⟩ := least_is law chosen lt position
    have kv : kind.val = 1 := by rw [s,one]
    refine ⟨v.val.testBit 0,first',chosen',k1,?_,h1,by simpa [key,kv] using h2,grows,fun b h => has b (by rw [one]; rwa [kv] at h),fun m b h => ?_,fun _ => ?_,fun h => absurd kv h⟩
    · simp only [choose.offer,s,ite_true,set,bind_ok,bind_tc_ok,uncurry,lift,run1,run2,bit]
    · exact ((wins m b).mp h).imp id fun h => ⟨h.1,by rw [kv,← one]; exact h.2.1⟩
    · rw [wins,one]
      constructor
      · intro free
        exact ⟨.inr ⟨rfl,by decide,free⟩,fun w => by rw [old 0 (sets.owned _ _ _ w)] at free; cases free⟩
      · rintro ⟨w | ⟨_,_,free⟩,not⟩
        · exact absurd w not
        · exact free
  · have kv : kind.val ≠ 1 := fun h => s (UScalar.eq_of_val_eq (by rw [h,one]))
    obtain ⟨l,later_,lv⟩ := later
    obtain ⟨v,k1,load,grows,has,same⟩ := sets.load kinds nm lt
    obtain ⟨chosen',run2,h2⟩ := least_is law chosen lt (position ||| l)
    have h2 : Lowered now gave chosen chosen' nm.val (key (kind.val == 1) position.val) := by
      rw [or_later small lv] at h2; simpa [key,kv] using h2
    by_cases more : (kind &&& ~~~ v) = 0#u8
    · refine ⟨false,first',chosen',k1,?_,h1,h2,grows,fun b h => has b ?_,fun m b h => .inl (same ▸ h),fun h => absurd h kv,fun _ => rfl⟩
      · simp only [choose.offer,s,ite_false,later_,load,bind_ok,bind_tc_ok,uncurry,lift,run1,run2,more,bne_self_eq_false,Bool.false_eq_true]
      · have z := congrArg (fun x : Std.U8 => x.bv.toNat.testBit b) more
        have hb : b < 8 := by
          by_contra out
          rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (by scalar_tac : kind.val < 2^8) (Nat.pow_le_pow_right (by omega) (by omega)))] at h; cases h
        have z' : (kind.bv &&& ~~~ v.bv).getLsbD b = false := by
          have : (kind &&& ~~~ v).bv = kind.bv &&& ~~~ v.bv := rfl
          rw [← this,more]; simp
        have hk : kind.bv.getLsbD b = true := h
        simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,hk,Bool.true_and] at z'
        change v.bv.getLsbD b = true
        simpa [hb] using z'
    · obtain ⟨v2,k2,set,grows',has',_,wins⟩ := sets.set k1 nm kind lt
      refine ⟨false,first',chosen',k2,?_,h1,h2,fun m b h => grows' m b (grows m b h),has',fun m b h => ?_,fun h => absurd h kv,fun _ => rfl⟩
      · have : ((kind &&& ~~~ v) != 0#u8) = true := by simpa using more
        simp only [choose.offer,s,ite_false,later_,load,bind_ok,bind_tc_ok,uncurry,lift,run1,run2,this,ite_true,set]
      · exact ((wins m b).mp h).imp (same ▸ ·) fun h => ⟨h.1,h.2.1⟩

/-! ## All definitions -/

/-- A definition: its object, its row there, the number of its name, and what is known of it (`STRONG` is 1). -/
structure Def where
  object : Nat
  symbol : Nat
  named : Nat
  kind : Nat
  deriving DecidableEq

def Def.strong (d : Def) : Bool := d.kind == 1

/-- Where a definition is among all symbols of all objects. -/
def Def.place (d : Def) : Nat := d.object * 2^32 + d.symbol

def Def.key (d : Def) : Nat := MachoNameChoice.key d.strong d.place

/-- The positions that Bald gives to definitions fit into 63 bits, and no two are the same. -/
structure Rows (ds : List Def) : Prop where
  small : ∀ d ∈ ds, d.object+1 < 2^31 ∧ d.symbol < 2^32
  apart : ∀ d ∈ ds, ∀ e ∈ ds, d.object = e.object → d.symbol = e.symbol → d = e

theorem Rows.place {ds : List Def} (h : Rows ds) {d e : Def} (hd : d ∈ ds) (he : e ∈ ds) (same : d.place = e.place) : d = e := by
  have := h.small d hd
  have := h.small e he
  unfold Def.place at same
  exact h.apart d hd e he (by omega) (by omega)

/-- A call of `offer` for one definition, with the states before and after it. -/
structure Call (now : L → Nat → Nat) (gave : L → Nat → Nat → Prop) (on won : K → Nat → Nat → Prop) where
  d : Def
  first : L
  first' : L
  chosen : L
  chosen' : L
  kinds : K
  kinds' : K
  repeated : Bool
  offered : Offered now gave on won first first' chosen chosen' kinds kinds' d.named d.kind d.place repeated

/-- **What all threads leave.** `first` and `chosen` are the numbers at the end. They are no higher than what any call saw, and each is what the table began with or what
some call stored. Of the calls that set a bit, one was the first. -/
structure Joined (calls : List (Call now gave on won)) (first chosen : Nat → Nat) : Prop where
  low : ∀ c ∈ calls, (∀ m, first m ≤ now c.first' m) ∧ ∀ m, chosen m ≤ now c.chosen' m
  first : ∀ n, first n = 2^64-1 ∨ ∃ c ∈ calls, gave c.first' n (first n) ∧ ¬ gave c.first n (first n)
  chosen : ∀ n, chosen n = 2^64-1 ∨ ∃ c ∈ calls, gave c.chosen' n (chosen n) ∧ ¬ gave c.chosen n (chosen n)
  someone : ∀ c ∈ calls, ∀ n b, on c.kinds' n b → ∃ e ∈ calls, won e.kinds' n b ∧ ¬ won e.kinds n b
  once : ∀ c ∈ calls, ∀ e ∈ calls, ∀ n b, won c.kinds' n b → ¬ won c.kinds n b → won e.kinds' n b → ¬ won e.kinds n b → c = e

/-- The least of the numbers `f` that the definitions of each name have. -/
def Least (ds : List Def) (f : Def → Nat) (t : Nat → Nat) : Prop :=
  (∀ d ∈ ds, t d.named ≤ f d) ∧ ∀ n, t n = 2^64-1 ∨ ∃ d ∈ ds, d.named = n ∧ t n = f d

variable {calls : List (Call now gave on won)} {first chosen : Nat → Nat}

theorem firsts_are (j : Joined calls first chosen) : Least (calls.map (·.d)) Def.place first := by
  refine ⟨fun d hd => ?_,fun n => (j.first n).imp id ?_⟩
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    exact ((j.low c hc).1 _).trans c.offered.least.at_
  · rintro ⟨c,hc,new,old⟩
    rcases c.offered.least.gave _ _ new with h | ⟨h,e⟩
    · exact absurd h old
    · exact ⟨c.d,List.mem_map_of_mem hc,h.symm,e⟩

theorem chosen_are (j : Joined calls first chosen) : Least (calls.map (·.d)) Def.key chosen := by
  refine ⟨fun d hd => ?_,fun n => (j.chosen n).imp id ?_⟩
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    exact ((j.low c hc).2 _).trans c.offered.best.at_
  · rintro ⟨c,hc,new,old⟩
    rcases c.offered.best.gave _ _ new with h | ⟨h,e⟩
    · exact absurd h old
    · exact ⟨c.d,List.mem_map_of_mem hc,h.symm,e⟩

/-- **Bald notices that a name has two strong definitions,** and only then. -/
theorem repeated_is (j : Joined calls first chosen) (plain : ∀ c ∈ calls, c.d.kind = 1 ∨ c.d.kind.testBit 0 = false) :
    (∃ c ∈ calls, c.repeated = true) ↔ ∃ c ∈ calls, ∃ e ∈ calls, c ≠ e ∧ c.d.named = e.d.named ∧ c.d.kind = 1 ∧ e.d.kind = 1 := by
  constructor
  · rintro ⟨c,hc,rep⟩
    have k : c.d.kind = 1 := by by_contra k; rw [c.offered.weak k] at rep; cases rep
    -- Another call was the first to set the bit of this name.
    obtain ⟨e,he,new,old⟩ := j.someone c hc c.d.named 0 (c.offered.has 0 (by rw [k]; decide))
    rcases e.offered.own _ _ new with h | ⟨h,b⟩
    · exact absurd h old
    · refine ⟨c,hc,e,he,fun eq => ?_,h,k,(plain e he).resolve_right (by rw [b]; decide)⟩
      subst eq
      rw [(c.offered.wins k).mpr ⟨new,old⟩] at rep; cases rep
  · rintro ⟨c,hc,e,he,ne,same,k,k'⟩
    by_contra none_
    have no : ∀ x ∈ calls, x.repeated = false := fun x hx => by
      cases r : x.repeated with
      | false => rfl
      | true => exact absurd ⟨x,hx,r⟩ none_
    have a := (c.offered.wins k).mp (no c hc)
    have b := (e.offered.wins k').mp (no e he)
    rw [← same] at b
    exact ne (j.once c hc e he _ _ a.1 a.2 b.1 b.2)

/-! ## Reading the choice -/

/-- The definition with the least number. -/
theorem Least.there {ds : List Def} {f : Def → Nat} {t : Nat → Nat} (h : Least ds f t) (small : ∀ d ∈ ds, f d < 2^64-1) {d : Def} (hd : d ∈ ds) :
    ∃ b ∈ ds, b.named = d.named ∧ t d.named = f b ∧ ∀ e ∈ ds, e.named = d.named → f b ≤ f e := by
  rcases h.2 d.named with m | ⟨b,hb,same,eq⟩
  · have := h.1 d hd; have := small d hd; omega
  · exact ⟨b,hb,same,eq,fun e he s => by rw [← eq,← s]; exact h.1 e he⟩

theorem place_lt {ds : List Def} (rows : Rows ds) {d : Def} (hd : d ∈ ds) : d.place < 2^63 := by
  have := rows.small d hd; unfold Def.place; omega

theorem key_lt {ds : List Def} (rows : Rows ds) {d : Def} (hd : d ∈ ds) : d.key < 2^64-1 := by
  have := rows.small d hd; unfold Def.key MachoNameChoice.key Def.place; split <;> omega

theorem position_is {o s : Std.Usize} (ho : o.val < 2^31) (hs : s.val < 2^32) : ∃ p, choose.position o s = ok p ∧ p.val = o.val * 2^32 + s.val := by
  have e1 := Straight.shl (UScalar.cast .U64 o) 32#i32 (by decide)
  have e2 := Straight.shlU64 (UScalar.cast .U64 o) 32#i32 (by decide)
  refine ⟨⟨(UScalar.cast .U64 o).bv <<< (32#i32).toNat ||| (UScalar.cast .U64 s).bv⟩,by simp only [choose.position,e1,e2,lift,bind_ok,bind_tc_ok]; rfl,?_⟩
  change ((o.bv.setWidth 64) <<< 32 ||| s.bv.setWidth 64).toNat = _
  have ov : o.bv.toNat = o.val := rfl
  have sv : s.bv.toNat = s.val := rfl
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,BitVec.toNat_setWidth,ov,sv,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (a := s.val) (by omega),
    Nat.mod_eq_of_lt (a := o.val) (by omega),Nat.mod_eq_of_lt (by omega),Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt (by omega)]

/-- The object and row of a position, whether or not its definition is weak. -/
theorem choice_reads {d : Def} (ho : d.object < 2^31) (hs : d.symbol < 2^32) {f c : Std.U64} (hc : c.val = d.key) :
    ∃ o s, choose.choice f c f = ok (some (o,s)) ∧ o.val = d.object ∧ s.val = d.symbol := by
  obtain ⟨l,later_,lv⟩ := later
  have clear : (c &&& ~~~ l).val = d.place := by
    have lb : l.bv = 0x8000000000000000#64 := BitVec.eq_of_toNat_eq (by change l.val = _; rw [lv]; rfl)
    change (c.bv &&& ~~~ l.bv).toNat = _
    have small : d.place < 2^63 := by unfold Def.place; omega
    rw [BitVec.toNat_and,show (~~~ l.bv).toNat = 2^63-1 by rw [lb]; decide,Nat.and_two_pow_sub_one_eq_mod]
    change c.val % 2^63 = _
    rw [hc]; unfold Def.key MachoNameChoice.key; split <;> omega
  generalize gx : c &&& ~~~ l = x at clear
  have wide : (2:Nat)^32 ≤ 2^UScalarTy.Usize.numBits := by rcases System.Platform.numBits_eq with e | e <;> simp [e]
  have e1 := Straight.shr x 32#i32 (by decide)
  have e2 := Straight.shrU64 x 32#i32 (by decide)
  refine ⟨UScalar.cast .Usize (⟨x.bv >>> (32#i32).toNat⟩ : Std.U64),UScalar.cast .Usize (UScalar.cast .U32 x),?_,?_,?_⟩
  · simp only [choose.choice,bne_self_eq_false,Bool.false_eq_true,ite_false,later_,lift,bind_ok,bind_tc_ok,gx,e1,e2]
  · rw [UScalar.cast_val_eq]
    change (x.bv >>> 32).toNat % _ = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change x.val / 2^32 % _ = _
    rw [clear,show d.place / 2^32 = d.object by unfold Def.place; omega]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [UScalar.cast_val_eq,UScalar.cast_val_eq,clear]
    simp only [UScalarTy.U32_numBits_eq]
    rw [show d.place % 2^32 = d.symbol by unfold Def.place; omega]
    exact Nat.mod_eq_of_lt (by omega)

/-- **What Bald takes for each definition.** `first` and `chosen` are the least numbers of the names. The first definition of a name stands for the name, and gives
the object and row of the definition `b` that the name is bound to: no other of that name is strong if `b` isn't, or of the same strength and before it. The others
give nothing. -/
theorem choice_is {ds : List Def} (rows : Rows ds) {first chosen : Nat → Nat} (hf : Least ds Def.place first) (hc : Least ds Def.key chosen) {d : Def} (hd : d ∈ ds)
    {f c p : Std.U64} (fv : f.val = first d.named) (cv : c.val = chosen d.named) (pv : p.val = d.place) :
    ((∀ e ∈ ds, e.named = d.named → d.place ≤ e.place) → ∃ o s, choose.choice f c p = ok (some (o,s)) ∧ ∃ b ∈ ds, b.named = d.named ∧ o.val = b.object ∧ s.val = b.symbol ∧
      ∀ e ∈ ds, e.named = d.named → b.key ≤ e.key) ∧
    ((∃ e ∈ ds, e.named = d.named ∧ e.place < d.place) → choose.choice f c p = ok none) := by
  obtain ⟨a,ha,an,ae,al⟩ := hf.there (fun e he => by have := place_lt rows he; omega) hd
  obtain ⟨b,hb,bn,be,bl⟩ := hc.there (fun _ he => key_lt rows he) hd
  constructor
  · intro least
    have same : f = p := UScalar.eq_of_val_eq (by rw [fv,pv,ae]; exact Nat.le_antisymm (al d hd rfl) (least a ha an))
    obtain ⟨bo,bs⟩ := rows.small b hb
    obtain ⟨o,s,run,ov,sv⟩ := choice_reads (f := f) (by omega) bs (cv.trans be)
    exact ⟨o,s,by rw [← same]; exact run,b,hb,bn,ov,sv,bl⟩
  · rintro ⟨e,he,en,lt⟩
    have : f ≠ p := fun h => by
      have := al e he en
      rw [← ae,← fv,h,pv] at this; omega
    simp [choose.choice,this]


/-- **The entries that threads make are the chosen definitions.** An entry is a name with the object and row of its definition. Each definition asks `choice`, once all threads are done with the least positions.
So a name with definitions has exactly one entry, for the best of them, and other names have none. -/
theorem entries_are {ds : List Def} (rows : Rows ds) {first chosen : Nat → Nat} (hf : Least ds Def.place first) (hc : Least ds Def.key chosen)
    {entries : List (Nat × Nat × Nat)} (made : ∀ n o s, (n,o,s) ∈ entries ↔ ∃ d ∈ ds, d.named = n ∧ ∃ (f c p : Std.U64) (o' s' : Std.Usize), f.val = first d.named ∧ c.val = chosen d.named ∧
      p.val = d.place ∧ choose.choice f c p = ok (some (o',s')) ∧ o'.val = o ∧ s'.val = s) (n : Nat) :
    ((∃ d ∈ ds, d.named = n) → ∃ b ∈ ds, b.named = n ∧ (∀ e ∈ ds, e.named = n → b.key ≤ e.key) ∧ ∀ o s, (n,o,s) ∈ entries ↔ o = b.object ∧ s = b.symbol) ∧
      ((¬∃ d ∈ ds, d.named = n) → ∀ o s, (n,o,s) ∉ entries) := by
  refine ⟨fun some_ => ?_,fun no o s h => ?_⟩
  · obtain ⟨d0,hd0,rfl⟩ := some_
    have word : ∀ x, x < 2^64 → ∃ u : Std.U64, u.val = x := fun x h => ⟨⟨BitVec.ofNat 64 x⟩,by simp [UScalar.val]; omega⟩
    obtain ⟨a,ha,an,ae,al⟩ := hf.there (fun e he => by have := place_lt rows he; omega) hd0
    obtain ⟨b,hb,bn,be,bl⟩ := hc.there (fun _ he => key_lt rows he) hd0
    -- Two definitions with the least key are the same.
    have one : ∀ e ∈ ds, e.named = d0.named → (∀ y ∈ ds, y.named = d0.named → e.key ≤ y.key) → e = b := fun e he en el => by
      have k : e.key = b.key := Nat.le_antisymm (el b hb bn) (bl e he en)
      refine rows.place he hb ?_
      have p1 := place_lt rows he
      have p2 := place_lt rows hb
      unfold Def.key key at k
      split at k <;> split at k <;> omega
    refine ⟨b,hb,bn,bl,fun o s => ⟨fun h => ?_,?_⟩⟩
    · obtain ⟨d,hd,dn,f,c,p,o',s',fv,cv,pv,run,rfl,rfl⟩ := (made _ o s).mp h
      obtain ⟨yes,no⟩ := choice_is rows hf hc hd fv cv pv
      by_cases least : ∀ e ∈ ds, e.named = d.named → d.place ≤ e.place
      · obtain ⟨o2,s2,run2,e,he,en,ov,sv,el⟩ := yes least
        rw [run] at run2
        have := Result.ok_injective run2
        simp only [Option.some.injEq,Prod.mk.injEq] at this
        obtain ⟨rfl,rfl⟩ := this
        have := one e he (en.trans dn) (by rw [← dn]; exact el)
        subst this; exact ⟨ov,sv⟩
      · have : ∃ e ∈ ds, e.named = d.named ∧ e.place < d.place := by
          by_contra c; exact least fun e he en => Nat.le_of_not_lt fun l => c ⟨e,he,en,l⟩
        rw [no this] at run
        cases Result.ok_injective run
    · rintro ⟨rfl,rfl⟩
      obtain ⟨f,fv⟩ := word (first a.named) (by rw [an,ae]; have := place_lt rows ha; omega)
      obtain ⟨c,cv⟩ := word (chosen a.named) (by rw [an,be]; have := key_lt rows hb; omega)
      obtain ⟨p,pv⟩ := word a.place (by have := place_lt rows ha; omega)
      obtain ⟨o2,s2,run,e,he,en,ov,sv,el⟩ := (choice_is rows hf hc ha fv cv pv).1 fun e he en => al e he (en.trans an)
      have := one e he (en.trans an) (by rw [← an]; exact el)
      subst this
      exact (made _ _ _).mpr ⟨a,ha,an,f,c,p,o2,s2,fv,cv,pv,run,ov,sv⟩
  · obtain ⟨d,hd,dn,_⟩ := (made n o s).mp h; exact no ⟨d,hd,dn⟩

#print axioms least_is
#print axioms offer_is
#print axioms firsts_are
#print axioms chosen_are
#print axioms repeated_is
#print axioms position_is
#print axioms choice_is
#print axioms entries_are
end MachoNameChoice
