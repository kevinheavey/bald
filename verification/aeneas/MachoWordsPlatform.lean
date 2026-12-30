import MachoWordsHex

/-! Platforms in options. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open MachoLink.Read (decimal platformNames)
open bald_args_values.macho bald_args_macho
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000

/-- A byte of a platform's name, as Bald compares it. -/
def folded (b : Std.U8) : Std.U8 := if b = 32#u8 then 45#u8 else ⟨if b.bv > 64#8 && b.bv < 91#8 then b.bv ||| 32#8 else b.bv⟩

theorem folded_ok (b : Std.U8) : (if b = 32#u8 then ok 45#u8 else core.num.U8.to_ascii_lowercase b) = ok (folded b) := by
  unfold folded core.num.U8.to_ascii_lowercase
  split <;> rfl

theorem named_loop_ok (p q : Slice Std.U8) (l : p.val.length = q.val.length) : ∀ (n : Nat) (k : Std.Usize), n = q.val.length - k.val →
    named_loop p q k = ok (decide ((p.val.drop k.val).map folded = q.val.drop k.val))
  | 0, k, e => by
    refine LoopRounds.last ?_
    have : ¬ k < Slice.len q := by rw [UScalar.lt_equiv,slice_len]; omega
    simp [named_loop.body,this,List.drop_eq_nil_of_le (show p.val.length ≤ k.val by omega),List.drop_eq_nil_of_le (show q.val.length ≤ k.val by omega)]
  | n+1, k, e => by
    have iq : k.val < q.val.length := by omega
    obtain ⟨x,xs,dp⟩ := List.exists_cons_of_ne_nil (show p.val.drop k.val ≠ [] by rw [ne_eq,List.drop_eq_nil_iff]; omega)
    obtain ⟨y,ys,dq⟩ := List.exists_cons_of_ne_nil (show q.val.drop k.val ≠ [] by rw [ne_eq,List.drop_eq_nil_iff]; omega)
    obtain ⟨_,ap,r',_,z,r4,r5⟩ := at_index dp
    obtain ⟨_,aq,r,r1,r2,r3,r6⟩ := at_index dq
    have i1 : k < Slice.len q := by rw [UScalar.lt_equiv,slice_len]; exact iq
    have f := folded_ok x
    rw [r4,← r3] at r5
    rw [dp,dq,List.map_cons]
    by_cases s : folded x = y
    · rw [show named_loop p q k = named_loop p q r from LoopRounds.more ?_,named_loop_ok p q l n r (by omega),r5,r6]
      · simp only [List.cons.injEq,s,true_and]
      · simp only [named_loop.body,i1,ap,aq,bind_ok,bind_tc_ok,f,r1,r2,lift,ite_true]
        rw [ite_eq_right (by rw [s]; simp)]
    · refine (LoopRounds.last (y := false) ?_).trans ?_
      · simp only [named_loop.body,i1,ap,aq,bind_ok,bind_tc_ok,f,ite_true]
        rw [ite_eq_left (by simpa using s)]
      · simp only [List.cons.injEq,s,false_and,decide_false]

theorem named_ok (p q : Slice Std.U8) : named p q = ok (decide (p.val.map folded = q.val)) := by
  unfold named
  by_cases l : p.val.length = q.val.length
  · have := named_loop_ok p q l _ 0#usize rfl
    simp only [show ((0#usize : Std.Usize).val) = 0 from rfl,List.drop_zero] at this
    simp [UScalar.eq_equiv,slice_len,l,this]
  · have : ¬ p.val.map folded = q.val := fun e => l (by have := congrArg List.length e; simpa using this)
    simp [UScalar.eq_equiv,slice_len,l,this]

abbrev is (p : Slice Std.U8) (n : Str) := platform_number.closure.Insts.CoreOpsFunctionFnTupleShared2StrBool.call p n

theorem is_ok (p : Slice Std.U8) (n : String) (h) : is p (toStr n h) = ok (decide (p.val.map folded = bytes n)) := by
  obtain ⟨b,e,v⟩ := asBytes (toStr n h)
  simp only [is,platform_number.closure.Insts.CoreOpsFunctionFnTupleShared2StrBool.call,e,bind_ok,bind_tc_ok,named_ok,v,toStr_bytes]

/-- A number above the limit. -/
theorem component_over (text : Slice Std.U8) (limit : Std.U32) (low : limit.val < 2^16) : ∀ (cs : List Char) (p : Std.Usize) (v : Std.U32) (n : Nat),
    text.val.drop p.val = cs.map code → cs.foldlM digit v.val = some n → v.val ≤ limit.val → limit.val < n →
    component_loop text p limit v = ok (.Err true)
  | [], p, v, n, h, e, a, b => by cases e; omega
  | c::cs, p, v, n, h, e, small, big => by
    rw [List.foldlM_cons] at e
    obtain ⟨k,a,b⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨d1,d2,rfl⟩ := digit_some a
    obtain ⟨inside,at_,q,q1,q2,q3,q4⟩ := at_index (l := cs.map code) h
    obtain ⟨ten,low',wide,sum,a1,a2,b1,b2,w,c1,c2,c3⟩ := digit_step v c ⟨d1,d2⟩ (by omega)
    have v := code_val (c := c) (by omega)
    have i1 : p < Slice.len text := by rw [UScalar.lt_equiv,slice_len]; exact inside
    have i2 : ¬ (code c).val = 46 := by omega
    have i3 : core.num.U8.is_ascii_digit (code c) = ok true := by
      simp [core.num.U8.is_ascii_digit,UScalar.le_equiv,v]; omega
    by_cases over : limit.val < sum.val
    · refine LoopRounds.last ?_
      simp only [component_loop.body,at_,i3,lift,bind_ok,bind_tc_ok,a1,a2,b1,b2,w,c1,c2,q1,q2]
      simp [i1,at_,i2,i3,a1,a2,b1,b2,w,c1,c2,over,q1,q2,lift]
    · rw [← component_over text limit low cs q sum n q4 (by rw [c3]; exact b) (by omega) big]
      refine LoopRounds.more ?_
      simp only [component_loop.body,at_,i3,lift,bind_ok,bind_tc_ok,a1,a2,b1,b2,w,c1,c2,q1,q2]
      simp [i1,at_,i2,i3,a1,a2,b1,b2,w,c1,c2,over,q1,q2,lift]

/-- The names in the order that Bald tries them. -/
def order : List (String × Std.U32) := [("macos",1#u32),("ios",2#u32),("tvos",3#u32),("watchos",4#u32),("bridgeos",5#u32),("maccatalyst",6#u32),
  ("mac-catalyst",6#u32),("ios-macabi",6#u32),("iossimulator",7#u32),("ios-simulator",7#u32),("tvossimulator",8#u32),("tvos-simulator",8#u32),
  ("watchossimulator",9#u32),("watchos-simulator",9#u32),("driverkit",10#u32),("xros",11#u32),("visionos",11#u32),("xrsimulator",12#u32),
  ("xros-simulator",12#u32),("visionos-simulator",12#u32)]

abbrev first (p : Slice Std.U8) (xs : List (String × Std.U32)) : Option Std.U32 := (xs.find? fun x => decide (p.val.map folded = bytes x.1)).map (·.2)

theorem name_step {p : Slice Std.U8} {n : String} {h} {v : Std.U32} {rest : Result (Option Std.U32)} {xs : List (String × Std.U32)} (r : rest = ok (first p xs)) :
    (do let b ← platform_number.closure.Insts.CoreOpsFunctionFnTupleShared2StrBool.call p (toStr n h); if b then ok (some v) else rest) = ok (first p ((n,v)::xs)) := by
  rw [show platform_number.closure.Insts.CoreOpsFunctionFnTupleShared2StrBool.call p (toStr n h) = ok (decide (p.val.map folded = bytes n)) from is_ok p n h]
  by_cases e : p.val.map folded = bytes n
  · simp only [e,decide_true,bind_ok,bind_tc_ok,ite_true,first,List.find?_cons,Option.map_some]
  · simp only [e,decide_false,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,first,List.find?_cons,r]

/-- The number of the first name, for a platform that is not a number. -/
theorem platform_name (p : Slice Std.U8) (some_ : p.val ≠ []) {r} (run : component p 0#usize 12#u32 = ok r)
    (no : ∀ x, r = .Ok x → x.2.val = p.val.length → x.1 = 0#u32) : platform_number p = ok (first p order) := by
  have empty : core.slice.Slice.is_empty p = ok false := by simp [core.slice.Slice.is_empty,some_]
  unfold platform_number
  rw [empty]
  simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  rw [run]
  simp only [bind_ok,bind_tc_ok]
  unfold order
  cases r with
  | Err e => iterate 20 refine name_step ?_
             rfl
  | Ok x =>
    obtain ⟨x,q⟩ := x
    have z : q.val = p.val.length → x = 0#u32 := no _ rfl
    change (if q = Slice.len p then (if (x != 0#u32) = true then ok (some x) else _) else _) = _
    by_cases e : q = Slice.len p
    · rw [ite_eq_left e,ite_eq_right (by rw [z (by rw [e,slice_len])]; simp)]
      iterate 20 refine name_step ?_
      rfl
    · rw [ite_eq_right e]
      iterate 20 refine name_step ?_
      rfl

theorem letter (text : Slice Std.U8) (limit : Std.U32) {x : Std.U8} {xs : List Std.U8} (h : text.val = x::xs) (l : 97 ≤ x.val) :
    component text 0#usize limit = ok (.Err false) := by
  obtain ⟨inside,at_,_⟩ := at_index (p := 0#usize) (l := xs) (x := x) (by simpa using h)
  refine LoopRounds.last ?_
  have i1 : 0#usize < Slice.len text := by rw [UScalar.lt_equiv,slice_len]; exact inside
  have i2 : ¬ x.val = 46 := by omega
  have i3 : core.num.U8.is_ascii_digit x = ok false := by simp [core.num.U8.is_ascii_digit]; omega
  simp only [component_loop.body,at_,i3,bind_ok,bind_tc_ok]
  rw [ite_eq_left i1,ite_eq_left (by simpa [UScalar.eq_equiv] using i2)]
  rfl

theorem platform_ok {w : String} {b : Slice Std.U8} (t : b.val = bytes w) {n : Nat}
    (h : (match decimal w.toList, platformNames.lookup w with | some n, _ | none, some n => .ok n | _, _ => .error "") = (.ok n : CoreLink.Result Nat)) :
    ∃ r, platform_number b = ok r ∧ ∀ m, r = some m → m.val = n := by
  have full : ¬ b.val = [] := by
    intro e
    have : w = "" := bytes_inj (t.symm.trans e)
    subst this
    rw [show decimal "".toList = none from rfl,show platformNames.lookup "" = none by decide +kernel] at h
    cases h
  split at h
  · rename_i m _ dec
    cases h
    have low := ascii dec
    have v : b.val = w.toList.map code := by rw [t,plain low]
    -- No name starts with a digit.
    obtain ⟨x,xs,e⟩ := List.exists_cons_of_ne_nil full
    have x_ : 48 ≤ x.val ∧ x.val ≤ 57 := by
      obtain ⟨c,cs,ce⟩ := List.exists_cons_of_ne_nil (decimal_some dec).1
      have := (decimal_some dec).2
      rw [ce,List.foldlM_cons] at this
      obtain ⟨k,a,_⟩ := Option.bind_eq_some_iff.mp this
      have := digit_some a
      rw [v,ce,List.map_cons] at e
      cases e
      rw [code_val (by omega)]
      omega
    have empty : core.slice.Slice.is_empty b = ok false := by simp [core.slice.Slice.is_empty,full]
    have run : ∃ r, component b 0#usize 12#u32 = ok r ∧ (∀ x, r = .Ok x → x.1.val = n) := by
      by_cases s : n ≤ 12
      · obtain ⟨q,m,run,mv,_⟩ := component_ok b 12#u32 (by simp) w.toList [] 0#usize 0#u32 n (by simpa using v) (.inl rfl) (by simpa using (decimal_some dec).2) (by simpa using s)
        exact ⟨_,run,fun _ e => by cases e; exact mv⟩
      · exact ⟨_,component_over b 12#u32 (by simp) w.toList 0#usize 0#u32 n (by simpa using v) (by simpa using (decimal_some dec).2) (by simp) (by simp; omega),fun _ e => by cases e⟩
    obtain ⟨r,run,rv⟩ := run
    have none_ : first b order = none := by
      have heads : ∀ y ∈ order, ∀ c ∈ (bytes y.1).head?, 97 ≤ c.val := by decide +kernel
      rw [first,Option.map_eq_none_iff,List.find?_eq_none]
      intro y m
      simp only [decide_eq_true_eq]
      intro z
      rw [e,List.map_cons] at z
      have := heads y m (folded x) (by rw [← z]; rfl)
      have : (folded x).val = x.val := by
        have a : ¬ x = 32#u8 := fun k => by rw [k] at x_; simp at x_
        have b : ¬ x.bv > 64#8 := by rw [gt_iff_lt,BitVec.lt_def]; have : x.bv.toNat = x.val := rfl; simp; omega
        simp [folded,a,b]
      omega
    by_cases z : ∃ x, r = .Ok x ∧ x.2.val = b.val.length ∧ x.1 ≠ 0#u32
    · obtain ⟨⟨m,q⟩,rfl,l,nz⟩ := z
      have := rv _ rfl
      refine ⟨some m,?_,fun _ e => by cases e; exact this⟩
      unfold platform_number
      rw [empty]
      simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
      rw [run]
      simp only [bind_ok,bind_tc_ok]
      change (if q = Slice.len b then (if (m != 0#u32) = true then ok (some m) else _) else _) = _
      rw [ite_eq_left (UScalar.eq_of_val_eq (by rw [slice_len]; exact l)),ite_eq_left (by simpa using nz)]
    · refine ⟨none,(platform_name b full run fun x e l => ?_).trans (by rw [none_]),fun _ e => by cases e⟩
      by_contra k
      exact z ⟨x,e,l,k⟩
  · rename_i m dec found
    cases h
    have m := MachoLink.Options.lookup_mem found
    have heads : ∀ y ∈ platformNames, ∃ c ∈ (bytes y.1).head?, 97 ≤ c.val := by decide +kernel
    have same : ∀ y ∈ platformNames, ∀ r, ((order.find? fun x => decide ((bytes y.1).map folded = bytes x.1)).map (·.2)) = some r → r.val = y.2 := by
      decide +kernel
    obtain ⟨c,h1,h2⟩ := heads _ m
    obtain ⟨xs,e⟩ : ∃ xs, bytes w = c::xs := by
      cases z : bytes w with
      | nil => rw [z] at h1; simp at h1
      | cons y ys => rw [z] at h1; simp at h1; exact ⟨ys,by rw [h1]⟩
    refine ⟨_,platform_name b full (letter b 12#u32 (t.trans e) h2) (fun _ k => by cases k),fun r k => same _ m r ?_⟩
    rw [← k,first,t]
  · cases h
end bald_args_macho_words
