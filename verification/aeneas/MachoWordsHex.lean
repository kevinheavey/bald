import MachoWordsNumbers

/-! Hexadecimal numbers in options. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open RustText
open MachoLink.Options (after)
open bald_args_macho_settings.setting
set_option linter.unusedSimpArgs false

theorem nibble_ok {c : Char} {n : Nat} (h : MachoLink.Options.nibble c = some n) :
    (48 ≤ c.toNat ∧ c.toNat < 103 ∧ c.toNat ≠ 88) ∧ n < 16 ∧ ∃ d : Std.U8, bald_args_macho_settings.setting.nibble (code c) = ok (some d) ∧ d.val = n := by
  unfold MachoLink.Options.nibble at h
  have big (k : Std.U8) (a : Nat) (e : k.val = a) (hi : 65 ≤ a) (g : a ≤ c.toNat) (t : c.toNat ≤ a+5) (low : c.toNat < 128) :
      ∃ i j : Std.U8, code c - k = ok i ∧ Std.U8.wrapping_sub (code c) k = i ∧ i + 10#u8 = ok j ∧ Std.U8.wrapping_add i 10#u8 = j ∧ j.val = c.toNat - a + 10 := by
    have v := code_val low
    obtain ⟨i,i1,i2,i3⟩ := subs (code c) k (by omega)
    obtain ⟨j,j1,j2,j3⟩ := adds i 10#u8 (by rw [i3,v,e]; simp; omega)
    exact ⟨i,j,i1,i2,j1,j2,by rw [j3,i3,v,e]; rfl⟩
  split at h
  · rename_i r
    cases h
    have v := code_val (c := c) (by omega)
    obtain ⟨i,i1,i2,i3⟩ := subs (code c) 48#u8 (by rw [v]; exact r.1)
    have i2 : Std.U8.wrapping_sub (code c) 48#u8 = i := i2
    refine ⟨by omega,by omega,i,?_,by rw [i3,v]; rfl⟩
    simp only [bald_args_macho_settings.setting.nibble,i1,i2,lift,bind_ok,bind_tc_ok]
    simp [UScalar.le_equiv,v,r.1,r.2]
  split at h
  · rename_i r
    cases h
    obtain ⟨i,j,i1,i2,j1,j2,j3⟩ := big 97#u8 97 rfl (by omega) r.1 (by omega) (by omega)
    have v := code_val (c := c) (by omega)
    refine ⟨by omega,by omega,j,?_,by omega⟩
    simp only [bald_args_macho_settings.setting.nibble,i1,i2,j1,j2,lift,bind_ok,bind_tc_ok]
    have n1 : ¬ c.toNat ≤ 57 := by omega
    simp [UScalar.le_equiv,v,r.1,r.2,n1]
  split at h
  · rename_i r
    cases h
    obtain ⟨i,j,i1,i2,j1,j2,j3⟩ := big 65#u8 65 rfl (by omega) r.1 (by omega) (by omega)
    have v := code_val (c := c) (by omega)
    refine ⟨by omega,by omega,j,?_,by omega⟩
    simp only [bald_args_macho_settings.setting.nibble,i1,i2,j1,j2,lift,bind_ok,bind_tc_ok]
    have n1 : ¬ c.toNat ≤ 57 := by omega
    have n2 : ¬ 97 ≤ c.toNat := by omega
    have n3 : 48 ≤ c.toNat := by omega
    simp [UScalar.le_equiv,v,r.1,r.2,n1,n2,n3]
  · cases h

def place (n : Nat) (c : Char) : Option Nat := (MachoLink.Options.nibble c).map (16*n+·)

theorem place_some {n m : Nat} {c : Char} (h : place n c = some m) : ∃ d, MachoLink.Options.nibble c = some d ∧ m = 16*n+d := by
  obtain ⟨d,a,b⟩ := Option.map_eq_some_iff.mp h
  exact ⟨d,a,b.symm⟩

theorem places_grow : ∀ {cs : List Char} {n m : Nat}, cs.foldlM place n = some m → n ≤ m
  | [], n, m, h => by cases h; exact Nat.le_refl _
  | c::cs, n, m, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨k,a,b⟩ := Option.bind_eq_some_iff.mp h
    have := places_grow b
    obtain ⟨d,_,rfl⟩ := place_some a
    omega

theorem hexadecimal_loop_ok (s : Slice Std.U8) : ∀ (cs : List Char) (p : Std.Usize) (v : Std.U64) (n : Nat),
    s.val.drop p.val = cs.map code → cs.foldlM place v.val = some n → n < 2^64 → ∃ m : Std.U64, hexadecimal_loop s v p = ok (some m) ∧ m.val = n
  | [], p, v, n, h, e, small => by
    cases e
    refine ⟨v,LoopRounds.last ?_,rfl⟩
    have : ¬ p < Slice.len s := by
      have := List.drop_eq_nil_iff.mp h
      rw [UScalar.lt_equiv,slice_len]; omega
    simp [hexadecimal_loop.body,this]
  | c::cs, p, v, n, h, e, small => by
    rw [List.foldlM_cons] at e
    obtain ⟨k,a,b⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨d,d1,rfl⟩ := place_some a
    obtain ⟨_,d2,d',d3,rfl⟩ := nibble_ok d1
    have grow := places_grow b
    obtain ⟨inside,at_,q,q1,q2,q3,q4⟩ := at_index (l := cs.map code) h
    have top : (v.bv >>> 60).toNat = 0 := by
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      have : v.bv.toNat = v.val := rfl
      omega
    let w : Std.U64 := UScalar.or ⟨v.bv <<< 4⟩ (core.convert.num.FromU64U8.from d')
    have wv : w.val = 16*v.val+d'.val := by
      have low : d'.bv.toNat < 16 := d2
      show (v.bv <<< 4 ||| (core.convert.num.FromU64U8.from d').bv).toNat = _
      have x : (v.bv <<< 4).toNat = 2^4*v.val := by
        rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mul_comm]
        exact Nat.mod_eq_of_lt (by have : v.bv.toNat = v.val := rfl; show _ < 2^64; omega)
      have y : (core.convert.num.FromU64U8.from d').val = d'.val := by
        simp only [core.convert.num.FromU64U8.from,UScalar.val,BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (Nat.lt_trans low (show 16 < 2^64 by decide))
      have y : (core.convert.num.FromU64U8.from d').bv.toNat = d'.val := y
      rw [BitVec.toNat_or,x,y,← Nat.two_pow_add_eq_or_of_lt d2]
    obtain ⟨m,run,mv⟩ := hexadecimal_loop_ok s cs q w n q4 (by rw [wv]; exact b) small
    refine ⟨m,?_,mv⟩
    rw [← run]
    refine LoopRounds.more ?_
    have i1 : p < Slice.len s := by rw [UScalar.lt_equiv,slice_len]; exact inside
    have t1 : v >>> 60#i32 = ok (⟨v.bv >>> 60⟩ : Std.U64) := rfl
    have t2 : Std.U64.wrapping_shr v (IScalar.hcast .U32 60#i32) = (⟨v.bv >>> 60⟩ : Std.U64) := rfl
    have t3 : v <<< 4#i32 = ok (⟨v.bv <<< 4⟩ : Std.U64) := rfl
    have t4 : Std.U64.wrapping_shl v (IScalar.hcast .U32 4#i32) = (⟨v.bv <<< 4⟩ : Std.U64) := rfl
    have t5 : (⟨v.bv >>> 60⟩ : Std.U64) = 0#u64 := UScalar.eq_of_val_eq top
    simp only [hexadecimal_loop.body,at_,d3,lift,bind_ok,bind_tc_ok,t1,t2,t3,t4,t5,q1,q2,core.option.Try.branch]
    simp [i1]
    rfl

theorem places_plain : ∀ {cs : List Char} {n m : Nat}, cs.foldlM place n = some m → ∀ c ∈ cs, 48 ≤ c.toNat ∧ c.toNat < 103 ∧ c.toNat ≠ 88
  | c::cs, n, m, h, x, i => by
    rw [List.foldlM_cons] at h
    obtain ⟨k,a,b⟩ := Option.bind_eq_some_iff.mp h
    rcases List.mem_cons.mp i with rfl | i
    · obtain ⟨d,d1,_⟩ := place_some a
      exact (nibble_ok d1).1
    · exact places_plain b x i

/-- Digits without a prefix or a sign. -/
theorem bare_ok {b : Str} {y : String} (t : Text b y) {n : Nat} (d : y.toList.foldlM place 0 = some n) (some_ : y.toList ≠ []) (small : n < 2^64) :
    (∀ b' : Slice Std.U8, b'.val = Slice.val b → ∃ m : Std.U64, hexadecimal b' = ok (some m) ∧ m.val = n) ∧
      (∀ (c : Char) (k : Std.U8), core.str.pattern.character c = [k] → k.val < 48 → core.str.Str.strip_prefix core.str.pattern.PatternChar b c = ok none) := by
  have low := places_plain d
  have v : Slice.val b = y.toList.map code := by rw [text_iff.mp t,plain fun c m => by have := low c m; omega]
  constructor
  · intro b' e
    obtain ⟨m,run,mv⟩ := hexadecimal_loop_ok b' y.toList 0#usize 0#u64 n (by simpa using e.trans v) (by simpa using d) small
    refine ⟨m,?_,mv⟩
    have : ¬ b'.val = [] := by rw [e,v]; simpa using some_
    simp only [hexadecimal]
    simp [core.slice.Slice.is_empty,this,run]
  · intro c k ck kl
    rw [CliText.stripByte b c k ck,ite_eq_right]
    obtain ⟨x,xs,e⟩ := List.exists_cons_of_ne_nil some_
    simp only [CliText.bytes,v,e,List.map_cons,List.head?_cons,Option.some.injEq]
    intro z
    have := low x (by rw [e]; exact List.mem_cons_self)
    rw [← z,code_val (by omega)] at kl
    omega

/-- Both skip the same prefix. -/
theorem skipped {w : String} {n : Nat} (h : MachoLink.Options.hexadecimal w = .ok n) {b : Str} (t : Text b w) :
    ∃ d y, Text d y ∧ y.toList.foldlM place 0 = some n ∧ y.toList ≠ [] ∧ n < 2^64 ∧ ∀ z z',
      core.str.Str.strip_prefix core.str.pattern.PatternStr b (toStr "0x" z) = ok (some d) ∨
      core.str.Str.strip_prefix core.str.pattern.PatternStr b (toStr "0x" z) = ok none ∧
        (core.str.Str.strip_prefix core.str.pattern.PatternStr b (toStr "0X" z') = ok (some d) ∨
          core.str.Str.strip_prefix core.str.pattern.PatternStr b (toStr "0X" z') = ok none ∧ d = b) := by
  unfold MachoLink.Options.hexadecimal at h
  have read {y : String} (h : (match y.toList.foldlM (init := 0) fun n c => (MachoLink.Options.nibble c).map (16*n+·) with
      | some n => do CoreLink.require (!y.toList.isEmpty && n < 2^64) s!"invalid number {w}"; pure n
      | _ => throw s!"invalid number {w}") = .ok n) : y.toList.foldlM place 0 = some n ∧ y.toList ≠ [] ∧ n < 2^64 := by
    split at h
    · rename_i m e
      obtain ⟨u,h⟩ := needed h
      cases h
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at u
      exact ⟨e,by simpa using u.1,u.2⟩
    · cases h
  cases a : after "0x" w with
  | some x =>
    rw [a] at h
    obtain ⟨p,q,r⟩ := read (y := x) h
    have e := MachoLink.Options.after_some a
    obtain ⟨d,c,u⟩ := cut (h := small (by decide +kernel)) t e
    exact ⟨d,x,u,p,q,r,fun _ _ => .inl c⟩
  | none =>
  cases a' : after "0X" w with
  | some x =>
    rw [a,a'] at h
    obtain ⟨p,q,r⟩ := read (y := x) h
    have e := MachoLink.Options.after_some a'
    obtain ⟨d,c,u⟩ := cut (h := small (by decide +kernel)) t e
    exact ⟨d,x,u,p,q,r,fun _ _ => .inr ⟨uncut t e (by decide +kernel) (by decide +kernel),.inl c⟩⟩
  | none =>
    rw [a,a'] at h
    obtain ⟨p,q,r⟩ := read (y := w) h
    have low := places_plain p
    have v : Slice.val b = w.toList.map code := by rw [text_iff.mp t,plain fun c m => by have := low c m; omega]
    have no (k : Std.U8) (kk : k.val = 120 ∨ k.val = 88) (l : String) (z) (lb : bytes l = [48#u8,k]) :
        core.str.Str.strip_prefix core.str.pattern.PatternStr b (toStr l z) = ok none := by
      rw [strip,ite_eq_right]
      rw [toStr_bytes,lb,v]
      intro z
      obtain ⟨xs,e⟩ := List.isPrefixOf_iff_prefix.mp z
      have : k ∈ w.toList.map code := by rw [← e]; simp
      obtain ⟨c,m,ck⟩ := List.mem_map.mp this
      have := low c m
      rw [← ck,code_val (by omega)] at kk
      omega
    exact ⟨b,w,t,p,q,r,fun _ _ => .inr ⟨no 120#u8 (.inl rfl) _ _ (by decide +kernel),.inr ⟨no 88#u8 (.inr rfl) _ _ (by decide +kernel),rfl⟩⟩⟩

/-- What both read from the value of `-headerpad` or `-stack_size`. Bald refuses the largest. -/
theorem size_ok {w : String} {n : Nat} (h : MachoLink.Options.hexadecimal w = .ok n) {b : Str} (t : Text b w) {o : String} (oo : o ∈ ["-headerpad","-stack_size"]) (z) :
    ∃ r, size (toStr o z) b = ok r ∧ ∀ m, r = some m → m.val = n := by
  obtain ⟨d,y,u,p,q,r,f⟩ := skipped h t
  obtain ⟨num,sign⟩ := bare_ok u p q r
  obtain ⟨b',e1,e2⟩ := asBytes d
  obtain ⟨m,run,mv⟩ := num b' e2
  have plus := sign '+' 43#u8 (by decide +kernel) (by simp)
  have minus := sign '-' 45#u8 (by decide +kernel) (by simp)
  have f := f (small (by decide +kernel)) (small (by decide +kernel))
  have t1 : m >>> 63#i32 = ok (⟨m.bv >>> 63⟩ : Std.U64) := rfl
  have t2 : Std.U64.wrapping_shr m (IScalar.hcast .U32 63#i32) = (⟨m.bv >>> 63⟩ : Std.U64) := rfl
  unfold size
  simp only [List.mem_cons,List.not_mem_nil,or_false] at oo
  rcases oo with rfl | rfl <;> rcases f with f | ⟨f,f' | ⟨f',rfl⟩⟩
  all_goals
    first
    | simp only [f,f',bind_ok,bind_tc_ok]
    | simp only [f,bind_ok,bind_tc_ok]
    simp [LiteralText.toStr_inj,plus,minus,e1,run,core.option.Option.unwrap_or,lift,core.option.Try.branch,t1,t2,mv]
  all_goals
    by_cases top : (⟨m.bv >>> 63⟩ : Std.U64) = 0#u64
    · exact ⟨some m,by simp [top],fun _ e => by cases e; exact mv⟩
    · exact ⟨none,by simp [top],fun _ e => by cases e⟩
#print axioms size_ok
end bald_args_macho_words
