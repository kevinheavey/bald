import ShortDecodeProofs
import LinkCrel

/-! The Lean linker and the short description read the same relocations from an object file. -/
namespace Short
open SystemLink CoreLink

/-- What the last group does to a signed number of `n` bits. -/
def lowered (signed : Bool) (v n : Nat) : Int := if signed && decide (2^(n-1) ≤ v) then (v : Int)-2^n else v

theorem leb_size (b : ByteArray) : ∀ (fuel p : Nat), (leb b fuel p).1 < 2^(leb b fuel p).2.1
  | 0, p => by simp [leb]
  | fuel+1, p => by
    unfold leb
    have := byte_small b p
    split
    · rename_i lt; simpa using lt
    · have ih := leb_size b fuel (p+1)
      generalize leb b fuel (p+1) = r at ih ⊢
      obtain ⟨v,n,q⟩ := r
      dsimp only at ih ⊢
      rw [Nat.pow_add]
      omega

theorem lowered_next {signed : Bool} {a v n : Nat} (small : a < 128) (some_ : 7 ≤ n) : lowered signed (a+128*v) (n+7) = a+128*lowered signed v n := by
  unfold lowered
  have one : 2^(n+7-1) = 128*2^(n-1) := by rw [show n+7-1 = 7+(n-1) by omega,Nat.pow_add]
  have two : (2 : Int)^(n+7) = 128*2^n := by rw [Int.pow_add]; omega
  have same : decide (2^(n+7-1) ≤ a+128*v) = decide (2^(n-1) ≤ v) := by rw [one]; exact decide_eq_decide.mpr (by omega)
  rw [same,two]
  split <;> omega

/-- A number in groups of 7 bits: the loop of the Lean linker and the recursion of the short description agree. `e` is a part of `b`. -/
theorem leb_same {b e : ByteArray} {s start : Nat} {signed : Bool} (look : ∀ i x, e[i]? = some x → byte b (s+i) = x.toNat) {w next : Nat}
    (ok : LinkCrel.leb e start signed = .ok (w,next)) :
    let r := leb b 10 (s+start)
    r.2.2 = s+next ∧ start < next ∧ (w : Int) = lowered signed r.1 r.2.1 % 2^64 ∧ (signed = false → r.1 < 2^64) := by
  dsimp only
  unfold LinkCrel.leb at ok
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  obtain ⟨⟨r,last⟩,ok,done⟩ := bind_ok.mp ok
  have done : r = some (w,next) := by
    cases r with
    | none => cases done
    | some r => cases done; rfl
  subst done
  have all : ∀ (left i value : Nat), left+i = 10 → ∀ {f : Nat → Option (Nat × Nat) × Nat → Except String (ForInStep (Option (Nat × Nat) × Nat))},
      (∀ i s, f i s = match e[start+i]? with
        | some x => do
          if i == 9 then Relr.Elf.need (x.toNat%128 == 0 || x.toNat%128 == (if signed = true then 127 else 1)) "overflow in CREL LEB128"
          let value := s.2+(x.toNat%128) <<< (7*i)
          if x.toNat < 128 then
            let value := if (signed && decide (x.toNat%128 ≥ 64) && decide (i < 9)) = true then value+(2^64-2^(7*(i+1))) else value
            return .done (some (value%2^64,start+i+1),value)
          return .yield (none,value)
        | none => throw "truncated CREL LEB128") →
      forIn (List.range' i left) (none,value) f = .ok (some (w,next),last) →
      let r := leb b left (s+start+i)
      r.2.2 = s+next ∧ start < next ∧ 7 ≤ r.2.1 ∧ (w : Int) = ((value : Int)+lowered signed r.1 r.2.1*2^(7*i)) % 2^64 ∧ (signed = false → r.1 < 2^(64-7*i)) := by
    intro left
    induction left with
    | zero => intro i value _ f _ ok; cases ok
    | succ left ih =>
      intro i value sum f spec ok
      rw [List.range'_succ,List.forIn_cons,spec] at ok
      cases at_ : e[start+i]? with
      | none => rw [at_] at ok; cases ok
      | some x =>
        rw [at_] at ok
        have is := look _ _ at_
        rw [← Nat.add_assoc] at is
        have small := byte_small b (s+start+i)
        rw [show leb b (left+1) (s+start+i) = if byte b (s+start+i) < 128 then (byte b (s+start+i),7,s+start+i+1) else
          let (v,n,q) := leb b left (s+start+i+1); (byte b (s+start+i)-128+128*v,n+7,q) from rfl]
        rw [is] at small ⊢
        have power : 2^(7*(i+1)) = 128*2^(7*i) := by rw [show 7*(i+1) = 7+7*i by omega,Nat.pow_add]
        dsimp only at ok
        have low : i = 9 → x.toNat%128 = 0 ∨ x.toNat%128 = if signed then 127 else 1 := by
          rintro rfl
          simp only [BEq.rfl,ite_true] at ok
          obtain ⟨_,ok,_⟩ := bind_ok.mp ok
          obtain ⟨u,ok,_⟩ := bind_ok.mp ok
          have h : (x.toNat%128 == 0 || x.toNat%128 == (if signed = true then 127 else 1)) = true := by
            unfold Relr.Elf.need at ok
            by_cases h : (x.toNat%128 == 0 || x.toNat%128 == (if signed = true then 127 else 1)) = true
            · exact h
            · rw [ite_eq_right h] at ok; cases ok
          simpa only [Bool.or_eq_true,beq_iff_eq] using h
        obtain ⟨r,step,ok⟩ := bind_ok.mp ok
        have step : r = if x.toNat < 128 then
            let v := if (signed && decide (x.toNat%128 ≥ 64) && decide (i < 9)) = true then value+(x.toNat%128) <<< (7*i)+(2^64-2^(7*(i+1))) else value+(x.toNat%128) <<< (7*i)
            .done (some (v%2^64,start+i+1),v) else .yield (none,value+(x.toNat%128) <<< (7*i)) := by
          split at step
          · obtain ⟨_,_,step⟩ := bind_ok.mp step
            split at step <;> (rename_i h; simp only [h,ite_true,ite_false]; cases step; rfl)
          · split at step <;> (rename_i h; simp only [h,ite_true,ite_false]; cases step; rfl)
        subst step
        rw [Nat.shiftLeft_eq] at ok
        have positive : 0 < 2^(7*i) := Nat.two_pow_pos _
        by_cases lt : x.toNat < 128
        · rw [ite_eq_left lt] at ok ⊢
          cases ok
          have mod_ : x.toNat%128 = x.toNat := Nat.mod_eq_of_lt lt
          rw [mod_] at low ⊢
          dsimp only
          refine ⟨by omega,by omega,Nat.le_refl _,?_,fun e => ?_⟩
          · unfold lowered
            have cast : (2 : Int)^(7*i) = ((2^(7*i) : Nat) : Int) := by simp
            rw [cast]
            cases signed with
            | false => simp
            | true =>
              rw [show (true && decide (2^(7-1) ≤ x.toNat)) = decide (64 ≤ x.toNat) from rfl]
              simp only [Bool.and_eq_true,decide_eq_true_eq]
              by_cases nine : i = 9
              · subst nine
                have := low rfl
                rw [ite_eq_right (by omega)]
                simp only [ite_true] at this
                split <;> omega
              · have bound : 2^(7*(i+1)) ≤ 2^63 := Nat.pow_le_pow_right (by omega) (by omega)
                rw [power] at bound ⊢
                generalize 2^(7*i) = P at bound positive ⊢
                by_cases top : 64 ≤ x.toNat
                · rw [ite_eq_left ⟨top,by omega⟩,ite_eq_left top,Int.sub_mul]
                  have : ((x.toNat*P : Nat) : Int) = (x.toNat : Int)*P := by simp
                  rw [← this]
                  generalize x.toNat*P = z
                  omega
                · rw [ite_eq_right (by omega),ite_eq_right top]
                  simp
          · subst e
            by_cases nine : i = 9
            · subst nine; have := low rfl; simp at this; omega
            · exact Nat.lt_of_lt_of_le lt (show 2^7 ≤ _ from Nat.pow_le_pow_right (by omega) (by omega))
        · rw [ite_eq_right lt] at ok ⊢
          have := ih (i+1) _ (by omega) spec ok
          rw [show s+start+(i+1) = s+start+i+1 by omega] at this
          generalize leb b left (s+start+i+1) = r at this ⊢
          obtain ⟨v,n,q⟩ := r
          dsimp only at this ⊢
          obtain ⟨h1,h2,h3,h4,h5⟩ := this
          have mod_ : x.toNat%128 = x.toNat-128 := by omega
          rw [mod_] at h4
          refine ⟨h1,h2,by omega,?_,fun e => ?_⟩
          · rw [h4,lowered_next (by omega) h3]
            have cast : (2 : Int)^(7*i) = ((2^(7*i) : Nat) : Int) := by simp
            have cast' : (2 : Int)^(7*(i+1)) = ((2^(7*(i+1)) : Nat) : Int) := by simp
            rw [cast,cast',power]
            generalize 2^(7*i) = P
            generalize lowered signed v n = z
            congr 1
            push_cast
            rw [Int.add_mul,Int.add_assoc]
            congr 2
            rw [← Int.mul_assoc,Int.mul_comm z]
          · have := h5 e
            have big : 2^(64-7*i) = 128*2^(64-7*(i+1)) := by
              by_cases h : i ≤ 8
              · rw [show 64-7*i = 7+(64-7*(i+1)) by omega,Nat.pow_add]
              · -- Nothing is left behind the last group.
                obtain rfl : left = 0 := by omega
                cases ok
            omega
  have := all 10 0 0 rfl (fun i s => ?_) ok
  · dsimp only at this
    simp only [Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.zero_add,Nat.sub_zero] at this
    exact ⟨this.1,this.2.1,by simpa using this.2.2.2.1,this.2.2.2.2⟩
  · cases e[start+i]? with
    | none => rfl
    | some x =>
      dsimp only
      by_cases h1 : (i == 9) = true <;> by_cases h2 : x.toNat < 128 <;>
        by_cases h3 : (signed && decide (x.toNat%128 ≥ 64) && decide (i < 9)) = true <;> simp only [h1,h2,h3,ite_true,ite_false,Bool.false_eq_true] <;> rfl

/-! ## Compact relocations -/

theorem bit (x i : Nat) : (x &&& 2^i != 0) = (x/2^i%2 == 1) := by
  have one : (x &&& 2^i)/2^i = x/2^i%2 := by
    rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_self (Nat.two_pow_pos _),
      Nat.and_one_is_mod]
  have two : x &&& 2^i ≤ 2^i := Nat.and_le_right
  rw [← one]
  have pos : 0 < 2^i := Nat.two_pow_pos _
  have dvd : (x &&& 2^i) = 0 ∨ (x &&& 2^i) = 2^i := by
    have back : (x &&& 2^i)/2^i ≤ 1 := by rw [one]; omega
    by_cases h : (x &&& 2^i) = 2^i
    · exact .inr h
    · left
      have zero : (x &&& 2^i) / 2^i = 0 := Nat.div_eq_of_lt (by omega)
      rw [one] at zero
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases e : i = j
      · subst e; rw [Nat.testBit_eq_decide_div_mod_eq,zero]; rfl
      · simp [e]
  rcases dvd with h | h
  · rw [h]; simp
  · rw [h,Nat.div_self pos]; simp

theorem delta_same {b e : ByteArray} {s pos base bits next v : Nat} {changed : Bool} (look : ∀ i x, e[i]? = some x → byte b (s+i) = x.toNat) (small : base < 2^bits)
    (fits : bits ≤ 64) (ok : LinkCrel.delta e pos base bits changed = .ok (v,next)) :
    let r := sleb b changed (s+pos)
    r.2 = s+next ∧ v = (((base : Int)+r.1) % 2^bits).toNat ∧ v < 2^bits := by
  unfold LinkCrel.delta at ok
  unfold sleb
  cases changed with
  | false =>
    cases ok
    refine ⟨rfl,?_,small⟩
    have : ((2 : Int)^bits) = ((2^bits : Nat) : Int) := by simp
    simp only [Bool.not_false,ite_true,Int.add_zero]
    rw [this,← Int.natCast_emod,Int.toNat_natCast,Nat.mod_eq_of_lt small]
  | true =>
    obtain ⟨⟨d,q⟩,read,ok⟩ := bind_ok.mp ok
    cases ok
    obtain ⟨h1,h2,h3,_⟩ := leb_same look read
    dsimp only at h1 h3 ⊢
    generalize leb b 10 (s+pos) = r at h1 h3 ⊢
    obtain ⟨w,n,q⟩ := r
    have there : (if w < 2^(n-1) then (w : Int) else (w : Int)-2^n) = lowered true w n := by
      unfold lowered
      simp only [Bool.true_and,decide_eq_true_eq]
      split <;> split <;> first | rfl | omega
    simp only [Bool.not_true,Bool.false_eq_true,ite_false] at h1 ⊢
    refine ⟨h1,?_,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    rw [there]
    dsimp only at h3
    generalize lowered true w n = z at h3
    have split_ : (2 : Int)^64 = 2^bits*2^(64-bits) := by rw [← Int.pow_add]; congr 1; omega
    have same : ((base : Int)+d) % 2^bits = ((base : Int)+z) % 2^bits := by
      rw [h3,Int.add_emod,Int.emod_emod_of_dvd z ⟨_,split_⟩,← Int.add_emod]
    rw [← same]
    have : ((2 : Int)^bits) = ((2^bits : Nat) : Int) := by simp
    rw [this,← Int.natCast_add,← Int.natCast_emod,Int.toNat_natCast]

theorem signed_same (v : Nat) : CoreLink.signed 8 v = signed v := rfl

theorem signed_back (v : Nat) (z : Int) : ((signed v+z) % 2^64).toNat = (((v : Int)+z) % 2^64).toNat := by
  unfold signed
  split <;> omega

/-- The fields of a record in the short description. -/
def ours (r : SystemLink.Reloc) : Reloc := ⟨r.offset,r.code,r.symbol,r.addend⟩

/-- What the Lean linker reads for one record. -/
theorem read_parts {e : ByteArray} {h : Nat} {c next : LinkCrel.Cursor} {x : LinkCrel.Record} (read : LinkCrel.read e h c = .ok (x,next)) :
    ∃ z hi p1 symbol p2 code p3 addend p4, e[c.pos]? = some z ∧ (z.toNat < 128 ∧ hi = 0 ∧ p1 = c.pos+1 ∨ ¬z.toNat < 128 ∧ LinkCrel.leb e (c.pos+1) false = .ok (hi,p1)) ∧
      LinkCrel.delta e p1 c.symbol 32 (z.toNat &&& 1 != 0) = .ok (symbol,p2) ∧ LinkCrel.delta e p2 c.code 32 (z.toNat &&& 2 != 0) = .ok (code,p3) ∧
      LinkCrel.delta e p3 c.addend 64 (LinkCrel.explicit h && z.toNat &&& 4 != 0) = .ok (addend,p4) ∧
      let flags := if LinkCrel.explicit h then 3 else 2
      let units := (c.units+((z.toNat%128) >>> flags + hi <<< (7-flags))) % 2^64
      x = ⟨(units <<< (h%4)) % 2^64,symbol,code,addend⟩ ∧ next = ⟨p4,units,symbol,code,addend⟩ := by
  unfold LinkCrel.read at read
  split at read
  case h_2 => cases read
  rename_i z at_
  dsimp only at read
  split at read
  all_goals
    rename_i test
    obtain ⟨⟨hi,p1⟩,more,read⟩ := bind_ok.mp read
    obtain ⟨⟨symbol,p2⟩,r1,read⟩ := bind_ok.mp read
    obtain ⟨⟨code,p3⟩,r2,read⟩ := bind_ok.mp read
    obtain ⟨⟨addend,p4⟩,r3,read⟩ := bind_ok.mp read
    cases read
  · cases more
    exact ⟨z,0,_,symbol,p2,code,p3,addend,p4,at_,.inl ⟨test,rfl,rfl⟩,r1,r2,r3,rfl,rfl⟩
  · exact ⟨z,hi,p1,symbol,p2,code,p3,addend,p4,at_,.inr ⟨test,more⟩,r1,r2,r3,rfl,rfl⟩

theorem many_same {b e : ByteArray} {s h : Nat} (look : ∀ i x, e[i]? = some x → byte b (s+i) = x.toNat) : ∀ {n : Nat} {c : LinkCrel.Cursor} {acc xs : List LinkCrel.Record}
    {stop : Nat}, c.units < 2^64 → c.symbol < 2^32 → c.code < 2^32 → c.addend < 2^64 → LinkCrel.many e h n c acc = .ok (xs,stop) →
    ∃ rs, xs = acc.reverse++rs ∧ readCompact b (LinkCrel.explicit h) (h%4) n (s+c.pos) c.units c.symbol c.code (signed c.addend) =
      rs.map fun r => ours (.ofCrel r)
  | 0, c, acc, xs, stop, _, _, _, _, ok => by
    cases ok
    exact ⟨[],by simp,rfl⟩
  | n+1, c, acc, xs, stop, u, y, k, a, ok => by
    unfold LinkCrel.many at ok
    obtain ⟨⟨x,next⟩,read,ok⟩ := bind_ok.mp ok
    obtain ⟨z,hi,p1,symbol,p2,code,p3,addend,p4,at_,more,r1,r2,r3,rfl,rfl⟩ := read_parts read
    have is := look _ _ at_
    obtain ⟨d1,v1,s1⟩ := delta_same look y (by omega) r1
    obtain ⟨d2,v2,s2⟩ := delta_same look k (by omega) r2
    obtain ⟨d3,v3,s3⟩ := delta_same look a (by omega) r3
    obtain ⟨rs,rfl,rest⟩ := many_same look (Nat.mod_lt _ (by omega)) s1 s2 s3 ok
    refine ⟨_ :: rs,by rw [List.reverse_cons,List.append_assoc]; rfl,?_⟩
    rw [List.map_cons,← rest]
    clear ok rest read
    conv => lhs; unfold readCompact
    rw [is]
    have b0 := bit z.toNat 0
    have b1 := bit z.toNat 1
    have b2 := bit z.toNat 2
    simp only [Nat.pow_zero,Nat.div_one,Nat.pow_one,Nat.reducePow] at b0 b1 b2
    rw [b0] at d1 v1
    rw [b1] at d2 v2
    rw [b2] at d3 v3
    obtain ⟨m,more_⟩ : ∃ m, (if z.toNat < 128 then (0,0,s+c.pos+1) else leb b 10 (s+c.pos+1)) = (hi,m,s+p1) := by
      rcases more with ⟨lt,rfl,rfl⟩ | ⟨ge,read⟩
      · exact ⟨0,by rw [ite_eq_left lt]; rfl⟩
      · obtain ⟨h1,_,h3,h4⟩ := leb_same look read
        rw [ite_eq_right ge]
        rw [← Nat.add_assoc] at h1 h3 h4
        generalize leb b 10 (s+c.pos+1) = r at h1 h3 h4 ⊢
        obtain ⟨v,m,q⟩ := r
        have := h4 rfl
        simp only [lowered,Bool.false_and,Bool.false_eq_true,ite_false] at h1 h3 this
        exact ⟨m,by rw [h1]; congr 1; omega⟩
    dsimp only
    rw [more_]
    dsimp only
    rw [d1,← v1,d2,← v2,d3,signed_back,← v3]
    simp only [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.add_assoc]
    rfl

/-- A compact table of the Lean linker, in the part of `b` from `s` on. -/
theorem table_same {b e : ByteArray} {s : Nat} {t : LinkCrel.Table} (look : ∀ i x, e[i]? = some x → byte b (s+i) = x.toNat) (ok : LinkCrel.decode e = .ok t) :
    let r := leb b 10 s
    readCompact b (r.1/4%2 == 1) (r.1%4) (r.1/8) r.2.2 0 0 0 0 = t.rows.map fun r => ours (.ofCrel r) := by
  unfold LinkCrel.decode at ok
  obtain ⟨⟨h,start⟩,head,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨xs,stop⟩,many,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨h1,_,h3,h4⟩ := leb_same look head
  rw [Nat.add_zero] at h1 h3 h4
  obtain ⟨rs,rfl,same⟩ := many_same look (Nat.two_pow_pos 64) (Nat.two_pow_pos 32) (Nat.two_pow_pos 32) (Nat.two_pow_pos 64) many
  dsimp only
  have := h4 rfl
  have value : (leb b 10 s).1 = h := by
    simp only [lowered,Bool.false_and,Bool.false_eq_true,ite_false] at h3
    omega
  rw [value,h1]
  have two := bit h 2
  unfold LinkCrel.explicit at same
  rw [show (4 : Nat) = 2^2 from rfl,two] at same
  exact same

/-! ## The relocations of a section -/

/-- The relocation tables that the Lean linker finds for a section. -/
theorem tables_same {f : Relr.Elf.Objects.FileInfo} (i : Nat) :
    ((relocTables f).getD i #[]).toList = f.sections.toList.filter fun t => t.relocations && t.info == i := by
  unfold relocTables
  rw [← Array.foldl_toList]
  have all : ∀ (ts : List Relr.Elf.Objects.Section) (m : Std.HashMap Nat (Array Relr.Elf.Objects.Section)),
      ((ts.foldl (fun m t => if t.relocations = true then m.alter t.info fun ts => some ((ts.getD #[]).push t) else m) m).getD i #[]).toList =
        (m.getD i #[]).toList ++ ts.filter fun t => t.relocations && t.info == i := by
    intro ts
    induction ts with
    | nil => intro m; simp
    | cons t ts ih =>
      intro m
      rw [List.foldl_cons,ih,List.filter_cons]
      by_cases r : t.relocations = true
      · rw [ite_eq_left r,r]
        by_cases e : t.info = i
        · subst e
          simp [Std.HashMap.getD_eq_getD_getElem?]
        · simp [Std.HashMap.getD_alter,e]
      · simp [r]
  simpa using all f.sections.toList {}

theorem x86_info (v : Nat) : Relr.Elf.Format.info {} v = (v/2^32,v%2^32) := rfl
theorem x86_signed (v : Nat) : Relr.Elf.Format.signed {} v = signed v := by
  unfold Relr.Elf.Format.signed signed
  rfl
theorem x86_row : SystemLink.Machine.relocation .x86 = 24 := rfl
theorem x86_plain : (SystemLink.Machine.x86 == SystemLink.Machine.sparc) = false ∧ (SystemLink.Machine.x86 == SystemLink.Machine.sh) = false ∧
    SystemLink.Machine.inPlace .x86 = false ∧ Relr.Elf.Format.word {} = 8 := ⟨rfl,rfl,rfl,rfl⟩

theorem num_halves (b : ByteArray) (p : Nat) : num b p 8 / 2^32 = num b (p+4) 4 ∧ num b p 8 % 2^32 = num b p 4 := by
  have := byte_small b p
  have := byte_small b (p+1)
  have := byte_small b (p+2)
  have := byte_small b (p+3)
  simp only [num,List.range,List.range.loop,List.foldr,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd]
  omega

theorem extract_look {b : ByteArray} {start size : Nat} (i : Nat) (x : UInt8) (at_ : (b.extract start (start+size))[i]? = some x) :
    byte b (start+i) = x.toNat := by
  have at_ : (b.extract start (start+size)).data[i]? = some x := at_
  rw [ByteArray.data_extract,Array.getElem?_extract] at at_
  split at at_
  · unfold byte
    obtain ⟨lt,e⟩ := Array.getElem?_eq_some_iff.mp at_
    rw [dite_eq_left (show start+i < b.size from lt),← e]
    rfl
  · cases at_

/-- The rows of one table in the short description. -/
def rowsOf (b : ByteArray) (kind start size : Nat) : List Reloc :=
  if kind == 4 then
    (List.range (size/24)).map fun i =>
      let p := start+24*i
      ⟨num b p 8,num b (p+8) 4,num b (p+12) 4,signed (num b (p+16) 8)⟩
  else if kind == 0x40000014 then
    let (head,_,p) := leb b 10 start
    readCompact b (head / 4 % 2 == 1) (head % 4) (head/8) p 0 0 0 0
  else []

theorem relocs_same {b : ByteArray} {f : Relr.Elf.Objects.FileInfo} {tables : Array Relr.Elf.Objects.Section} {s : Relr.Elf.Objects.Section}
    {out : Array SystemLink.Reloc} (ok : SystemLink.readRelocs .x86 b f tables s = .ok out) :
    out.toList.map ours = (tables.toList.flatMap fun t => rowsOf b t.kind t.start t.size).filter (·.kind != 0) := by
  unfold SystemLink.readRelocs at ok
  dsimp only at ok
  obtain ⟨out',loop,ok⟩ := bind_ok.mp ok
  cases ok
  rw [← Array.forIn_toList] at loop
  refine CoreLink.loop_ok (P := fun before (out : Array SystemLink.Reloc) => out.toList.map ours = (before.flatMap fun t => rowsOf b t.kind t.start t.size).filter (·.kind != 0))
    loop (by simp) fun before t after out r _ sofar turn => ?_
  rw [List.flatMap_append,List.filter_append]
  split at turn
  · rename_i crel
    obtain ⟨rs,read,turn⟩ := bind_ok.mp turn
    cases turn
    refine ⟨_,rfl,?_⟩
    unfold readCrel at read
    obtain ⟨_,_,read⟩ := bind_ok.mp read
    obtain ⟨table,decoded,read⟩ := bind_ok.mp read
    obtain ⟨_,_,read⟩ := bind_ok.mp read
    have rows : rs = table.rows.map .ofCrel := by
      have all : ∀ {xs : List LinkCrel.Record} {ys : List SystemLink.Reloc}, (xs.mapM fun x => do
          require (x.symbol < f.symbols.size || x.code == 0) "invalid relocation symbol"
          return SystemLink.Reloc.ofCrel x) = Except.ok ys → ys = xs.map .ofCrel := by
        intro xs
        induction xs with
        | nil => intro ys ok; cases ok; rfl
        | cons x xs ih =>
          intro ys ok
          rw [List.mapM_cons] at ok
          obtain ⟨y,one,ok⟩ := bind_ok.mp ok
          obtain ⟨_,_,one⟩ := bind_ok.mp one
          cases one
          obtain ⟨zs,more,ok⟩ := bind_ok.mp ok
          cases ok
          rw [List.map_cons,ih more]
      exact all read
    have same := table_same (b := b) (s := t.start) extract_look decoded
    rw [List.flatMap_singleton,show rowsOf b t.kind t.start t.size = table.rows.map fun r => ours (.ofCrel r) by
      rw [← same]; unfold rowsOf; rw [beq_iff_eq.mp crel]; rfl]
    rw [← sofar,rows,Array.toList_append,List.map_append,List.filter_map,List.filter_map,List.map_map]
    rfl
  · obtain ⟨_,shape,turn⟩ := bind_ok.mp turn
    obtain ⟨more,inner,turn⟩ := bind_ok.mp turn
    cases turn
    have kind : t.kind = 4 := by
      have := checked shape
      simp only [show SystemLink.Machine.inPlace .x86 = false from rfl,Bool.false_eq_true,ite_false,Bool.and_eq_true,beq_iff_eq] at this
      exact this.1.1.1
    refine ⟨_,rfl,?_⟩
    simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at inner
    let at_ := fun i => (⟨num b (t.start+24*i) 8,num b (t.start+24*i+8) 4,num b (t.start+24*i+12) 4,signed (num b (t.start+24*i+16) 8)⟩ : Reloc)
    have done := CoreLink.loop_ok (P := fun is (o : Array SystemLink.Reloc) => o.toList.map ours = out.toList.map ours ++ (is.map at_).filter (·.kind != 0))
      inner (by simp) fun is i _ o r _ sofar turn => ?_
    · rw [List.flatMap_singleton,done,sofar,kind]
      congr 1
      unfold rowsOf
      simp only [BEq.rfl,ite_true]
      rw [List.range_eq_range']
      rw [show [:t.size/SystemLink.Machine.relocation .x86].size = t.size/24 from Nat.div_one _]
    · have halves := num_halves b (t.start+24*i+8)
      rw [show t.start+24*i+8+4 = t.start+24*i+12 by omega] at halves
      simp only [x86_plain,x86_format,x86_row,Bool.false_or,Bool.false_and,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,usual_address,x86_info,x86_signed,
        Nat.reduceMul,halves.1,halves.2] at turn
      obtain ⟨own,value,turn⟩ := bind_ok.mp turn
      obtain ⟨_,_,turn⟩ := bind_ok.mp turn
      have value := Except.ok.inj value
      subst value
      rw [List.map_append,List.filter_append,← List.append_assoc,← sofar]
      split at turn
      · rename_i some_
        cases turn
        refine ⟨_,rfl,?_⟩
        rw [Array.toList_push,List.map_append,List.map_cons,List.map_nil,List.map_cons,List.map_nil,List.filter_cons,ite_eq_left (by exact some_)]
        simp only [List.filter_nil,ours,at_]
      · rename_i none_
        cases turn
        refine ⟨_,rfl,?_⟩
        rw [List.map_cons,List.map_nil,List.filter_cons,ite_eq_right (by exact none_)]
        simp

/-- The Lean linker reads the relocations of each loaded section with this function. -/
theorem decoded_relocs {b : ByteArray} {f : ObjectFile} (ok : ObjectFile.decode b = .ok f) (x86 : f.machine = .x86) {n : Nat} {s : Section}
    (at_ : (readSections b)[n]? = some s) (live : s.loaded = true) :
    ∃ i, Tables b i ∧ SystemLink.readRelocs .x86 b i ((relocTables i).getD n #[]) (row b n) = .ok f.sections[n]!.relocs := by
  unfold ObjectFile.decode at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i m machine
  obtain ⟨i,info,ok⟩ := bind_ok.mp ok
  split at ok
  case h_2 => cases ok
  rename_i names named
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨sections,ss,ok⟩ := bind_ok.mp ok
  obtain ⟨symbols,ys,ok⟩ := bind_ok.mp ok
  have both : m = .x86 ∧ f.sections = sections := by
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; exact ⟨x86,rfl⟩
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; exact ⟨x86,rfl⟩
  obtain ⟨rfl,same⟩ := both
  have t := readInfo_tables info
  refine ⟨i,t,?_⟩
  obtain ⟨size,each⟩ := array_mapM_ok ss
  have lt := (Array.getElem?_eq_some_iff.mp at_).1
  obtain ⟨c,hc,read⟩ := each n (row b n) (by rw [t.sections,Array.getElem?_map,Array.getElem?_range,ite_eq_left lt]; rfl)
  rw [same,show sections[n]! = c by rw [getElem!_def,hc]]
  have flags : ((row b n).flags &&& 2 != 0 && (row b n).flags &&& 0x80000000 == 0) = true := by
    rw [ours_section lt] at at_
    cases at_
    exact live
  unfold SystemLink.readSection at read
  dsimp only at read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  rw [ite_eq_left flags,ite_eq_left (show ((row b n).flags &&& 2 != 0 && (row b n).flags &&& 0x80000000 == 0 || (row b n).kind == 7) = true by rw [flags]; rfl)] at read
  obtain ⟨relocs,rs,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  cases read
  exact rs

theorem flatMap_only {α β : Type} (p q : α → Bool) (g : α → List β) (none_ : ∀ x, p x = false → g x = []) :
    ∀ xs : List α, (xs.filter fun x => p x && q x).flatMap g = (xs.filter q).flatMap g
  | [] => rfl
  | x :: xs => by
    have ih := flatMap_only p q g none_ xs
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp [ih,none_ x,hp]

/-- **Both read the same relocations** of a loaded section. Those of old constructor lists count from the other end in the short description. -/
theorem relocations_same {b : ByteArray} {f : ObjectFile} (ok : ObjectFile.decode b = .ok f) (x86 : f.machine = .x86) (member : Bool) {n : Nat} {s : Section}
    (at_ : (readSections b)[n]? = some s) (live : s.loaded = true) :
    (readObject b member).relocs[n]! = f.sections[n]!.relocs.toList.map fun r => { ours r with offset := s.source r.offset } := by
  obtain ⟨i,t,read⟩ := decoded_relocs ok x86 at_ live
  have lt := (Array.getElem?_eq_some_iff.mp at_).1
  have same := relocs_same read
  rw [tables_same,flatMap_only _ _ _ (fun t no => by
    unfold rowsOf
    simp only [Relr.Elf.Objects.Section.relocations,Bool.or_eq_false_iff] at no
    simp only [no.1.1,Bool.false_eq_true,ite_false]
    rw [ite_eq_right (by have := no.2; simpa [Relr.Elf.Objects.crelKind] using this)])] at same
  have pairs : ∀ (g : Nat → Nat → Nat → List Reloc), ((readSections b).toList.filter fun t => t.info == n).flatMap (fun t => g t.kind t.offset t.size) =
      (i.sections.toList.filter fun t => t.info == n).flatMap fun t => g t.kind t.start t.size := by
    intro g
    have := congrArg (fun (xs : List (Nat × Nat × Nat × Nat)) => (xs.filter fun x => x.2.2.2 == n).flatMap fun x => g x.1 x.2.1 x.2.2.1) (paired t)
    simpa only [List.filter_map,List.flatMap_map,Function.comp_def] using this
  rw [← pairs] at same
  unfold readObject
  dsimp only
  rw [getElem!_pos _ n (by simpa using lt)]
  simp only [Array.getElem_map,Array.getElem_range]
  unfold readRelocs
  rw [show (readSections b)[n]! = s by rw [getElem!_def,at_]]
  have whole := congrArg (List.map fun r : Reloc => { r with offset := s.source r.offset }) same
  rw [List.map_map] at whole
  exact whole.symm

/-- **Both read the same object** from its bytes. -/
theorem object_same {b : ByteArray} {f : ObjectFile} (ok : ObjectFile.decode b = .ok f) (x86 : f.machine = .x86) (member : Bool)
    (first : ∀ s, (readObject b member).symbols[0]? = some s → s.bind = 0 ∧ s.place = 0)
    (plain : ∀ (n : Nat), n < f.symbols.size → f.symbols[n]!.name.splitOn "@" = [f.symbols[n]!.name])
    (stays : ∀ (n : Nat), n < f.symbols.size → f.symbols[n]!.binding ≠ 0 → ∀ k, f.symbols[n]!.location = .inside k → f.sections[k]!.flags &&& 0x80000000 = 0) :
    SameObject (readObject b member) f :=
  decoded_same ok x86 member first plain stays fun _ _ at_ live => relocations_same ok x86 member at_ live

end Short
