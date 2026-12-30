import MachoWordsHandlers
import LoopRounds
import ParseLoops

/-! Numbers and versions in options. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open MachoLink.Read (decimal fields readVersion)
open bald_args_macho_numbers
set_option linter.unusedSimpArgs false

/-- A character of one byte. -/
def code (c : Char) : Std.U8 := ⟨BitVec.ofNat 8 c.toNat⟩

theorem code_val {c : Char} (h : c.toNat < 128) : (code c).val = c.toNat := by
  simp only [code,UScalar.val,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simpa using (by omega : c.toNat < 256))

theorem plain {w : String} (h : ∀ c ∈ w.toList, c.toNat < 128) : bytes w = w.toList.map code := by
  have one : ∀ k : Fin 128, (String.singleton (Char.ofNat k.val)).toByteArray.data.toList = [UInt8.ofNat k.val] := by decide +kernel
  have go : ∀ cs : List Char, (∀ c ∈ cs, c.toNat < 128) → bytes (String.ofList cs) = cs.map code := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro h
      have e : String.ofList (c::cs) = String.singleton c ++ String.ofList cs := by
        apply String.toList_inj.mp; simp
      rw [e,bytes_append,ih fun x m => h x (List.mem_cons_of_mem _ m)]
      have := one ⟨c.toNat,h c List.mem_cons_self⟩
      simp only [Char.ofNat_toNat] at this
      simp only [bytes,this,List.map_cons,List.map_nil,List.singleton_append,code]
      rfl
  have := go w.toList h
  rwa [String.ofList_toList] at this

/-! Decimal digits -/

def digit (n : Nat) (c : Char) : Option Nat := if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (10*n+(c.toNat-48)) else none

theorem digit_some {n m : Nat} {c : Char} (h : digit n c = some m) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 ∧ m = 10*n+(c.toNat-48) := by
  unfold digit at h
  split at h
  · rename_i k; cases h; exact ⟨k.1,k.2,rfl⟩
  · cases h

theorem digits_grow : ∀ {cs : List Char} {n m : Nat}, cs.foldlM digit n = some m → n ≤ m
  | [], n, m, h => by cases h; exact Nat.le_refl _
  | c::cs, n, m, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨k,a,b⟩ := Option.bind_eq_some_iff.mp h
    have := digits_grow b
    have := digit_some a
    omega

theorem decimal_some {cs : List Char} {n : Nat} (h : decimal cs = some n) : cs ≠ [] ∧ cs.foldlM digit 0 = some n := by
  unfold decimal at h
  split at h
  · cases h
  · rename_i k; exact ⟨by simpa using k,h⟩

/-! Sums in either overflow mode. -/

theorem adds {ty} (x y : UScalar ty) (h : x.val + y.val < 2^ty.numBits) : ∃ z : UScalar ty, x + y = ok z ∧ UScalar.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  have v : (UScalar.wrapping_add x y).val = x.val + y.val := by
    rw [UScalar.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalar.size] using h)
  refine ⟨_,?_,rfl,v⟩
  have := UScalar.add_equiv x y
  cases e : x + y <;> simp [e] at this
  · congr 1; exact UScalar.eq_of_val_eq (this.2.1.trans v.symm)
  · omega

theorem subs {ty} (x y : UScalar ty) (h : y.val ≤ x.val) : ∃ z : UScalar ty, x - y = ok z ∧ UScalar.wrapping_sub x y = z ∧ z.val = x.val - y.val := by
  have := x.hBounds
  have v : (UScalar.wrapping_sub x y).val = x.val - y.val := by
    rw [UScalar.wrapping_sub_val_eq]
    simp only [UScalar.size]
    rw [show x.val + (2^ty.numBits - y.val) = (x.val - y.val) + 2^ty.numBits by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_,?_,rfl,v⟩
  have := UScalar.sub_equiv x y
  cases e : x - y <;> simp [e] at this
  · congr 1; exact UScalar.eq_of_val_eq (by omega)
  · omega

theorem muls {ty} (x y : UScalar ty) (h : x.val * y.val < 2^ty.numBits) : ∃ z : UScalar ty, x * y = ok z ∧ UScalar.wrapping_mul x y = z ∧ z.val = x.val * y.val := by
  have v : (UScalar.wrapping_mul x y).val = x.val * y.val := by
    rw [UScalar.wrapping_mul_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalar.size] using h)
  refine ⟨_,?_,rfl,v⟩
  have := UScalar.mul_equiv x y
  rw [show UScalar.mul x y = x * y from rfl] at this
  cases e : x * y <;> simp [e] at this
  · congr 1; exact UScalar.eq_of_val_eq (this.2.1.trans v.symm)
  · simp only [UScalar.max] at this; omega

/-- The next digit of a number that fits. -/
theorem digit_step (value : Std.U32) (c : Char) (d : 48 ≤ c.toNat ∧ c.toNat ≤ 57) (small : value.val < 2^17) :
    ∃ (ten : Std.U32) (low : Std.U8) (wide sum : Std.U32), value * 10#u32 = ok ten ∧ Std.U32.wrapping_mul value 10#u32 = ten ∧
      code c - 48#u8 = ok low ∧ Std.U8.wrapping_sub (code c) 48#u8 = low ∧ core.convert.num.FromU32U8.from low = wide ∧
      ten + wide = ok sum ∧ Std.U32.wrapping_add ten wide = sum ∧ sum.val = 10*value.val+(c.toNat-48) := by
  have v := code_val (c := c) (by omega)
  obtain ⟨ten,a1,a2,a3⟩ := muls value 10#u32 (by simp; omega)
  obtain ⟨low,b1,b2,b3⟩ := subs (code c) 48#u8 (by rw [v]; exact d.1)
  have e : (core.convert.num.FromU32U8.from low).val = low.val := by
    have : low.bv.toNat < 256 := low.bv.isLt
    simp only [core.convert.num.FromU32U8.from,UScalar.val,BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans this (by decide))
  have b3 : low.val = c.toNat - 48 := by rw [b3,v]; rfl
  have a3 : ten.val = value.val*10 := by rw [a3]; rfl
  obtain ⟨sum,c1,c2,c3⟩ := adds ten (core.convert.num.FromU32U8.from low) (by rw [a3,e,b3]; simp; omega)
  exact ⟨ten,low,_,sum,a1,a2,b1,b2,rfl,c1,c2,by rw [c3,a3,e,b3]; omega⟩

theorem at_index {l : List Std.U8} {text : Slice Std.U8} {p : Std.Usize} {x : Std.U8} (h : text.val.drop p.val = x::l) :
    p.val < text.val.length ∧ Slice.index_usize text p = ok x ∧
      ∃ q : Std.Usize, p + 1#usize = ok q ∧ Std.Usize.wrapping_add p 1#usize = q ∧ q.val = p.val+1 ∧ text.val.drop q.val = l := by
  have inside : p.val < text.val.length := by
    by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
  rw [List.drop_eq_getElem_cons inside,List.cons.injEq] at h
  refine ⟨inside,?_,?_⟩
  · simp only [Slice.index_usize]
    have : text[p]? = some x := by simp [List.getElem?_eq_getElem inside,h.1]
    simp only [this]
  · obtain ⟨q,a,b,c⟩ := adds p 1#usize (by have := text.property; simp; scalar_tac)
    exact ⟨q,a,b,c,by rw [c]; exact h.2⟩

theorem slice_len {α : Type} (l : Slice α) : (Slice.len l).val = l.val.length := by simp [Slice.len]

/-- One number of a version. -/
theorem component_ok (text : Slice Std.U8) (limit : Std.U32) (low : limit.val < 2^16) : ∀ (cs : List Char) (rest : List Std.U8) (p : Std.Usize) (v : Std.U32) (n : Nat),
    text.val.drop p.val = cs.map code ++ rest → (rest = [] ∨ rest.head? = some 46#u8) → cs.foldlM digit v.val = some n → n ≤ limit.val →
    ∃ (q : Std.Usize) (m : Std.U32), component_loop text p limit v = ok (.Ok (m,q)) ∧ m.val = n ∧ q.val = p.val + cs.length ∧ text.val.drop q.val = rest
  | [], rest, p, v, n, h, stop, e, small => by
    cases e
    refine ⟨p,v,?_,rfl,by simp,by simpa using h⟩
    refine LoopRounds.last ?_
    simp only [component_loop.body]
    rcases stop with rfl | stop
    · have : ¬ p < Slice.len text := by
        have := List.drop_eq_nil_iff.mp (by simpa using h : text.val.drop p.val = [])
        rw [UScalar.lt_equiv,slice_len]; omega
      simp [this]
    · cases rest with
      | nil => simp at stop
      | cons x xs =>
        cases stop
        obtain ⟨inside,at_,_⟩ := at_index (by simpa using h : text.val.drop p.val = 46#u8::xs)
        have : p < Slice.len text := by rw [UScalar.lt_equiv,slice_len]; exact inside
        simp [this,at_]
  | c::cs, rest, p, v, n, h, stop, e, small => by
    rw [List.foldlM_cons] at e
    obtain ⟨k,a,b⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨d1,d2,rfl⟩ := digit_some a
    have grow := digits_grow b
    obtain ⟨inside,at_,q,q1,q2,q3,q4⟩ := at_index (by simpa using h : text.val.drop p.val = code c::(cs.map code ++ rest))
    obtain ⟨ten,low',wide,sum,a1,a2,b1,b2,w,c1,c2,c3⟩ := digit_step v c ⟨d1,d2⟩ (by omega)
    obtain ⟨z,m,run,mz,zq,more⟩ := component_ok text limit low cs rest q sum n q4 stop (by rw [c3]; exact b) small
    refine ⟨z,m,?_,mz,by rw [zq,q3]; simp; omega,more⟩
    rw [← run]
    refine LoopRounds.more ?_
    have v := code_val (c := c) (by omega)
    have i1 : p < Slice.len text := by rw [UScalar.lt_equiv,slice_len]; exact inside
    have i2 : ¬ (code c).val = 46 := by omega
    have i3 : core.num.U8.is_ascii_digit (code c) = ok true := by
      simp [core.num.U8.is_ascii_digit,UScalar.le_equiv,v]; omega
    have i4 : ¬ limit.val < sum.val := by omega
    simp only [component_loop.body,at_,i3,lift,bind_ok,bind_tc_ok,a1,a2,b1,b2,w,c1,c2,q1,q2]
    simp [i1,at_,i2,i3,a1,a2,b1,b2,w,c1,c2,i4,q1,q2,lift]

/-! Versions -/

theorem fields_cons (c : Char) (cs : List Char) : ∃ f fs, fields cs = f::fs ∧ fields (c::cs) = if c = '.' then []::f::fs else (c::f)::fs := by
  have some_ : ∀ cs, fields cs ≠ [] := by
    intro cs
    cases cs with
    | nil => simp [fields]
    | cons c cs => simp only [fields]; split <;> [simp; (split <;> simp)]
  cases e : fields cs with
  | nil => exact absurd e (some_ cs)
  | cons f fs => exact ⟨f,fs,rfl,by simp only [fields,e]⟩

/-- A version is its fields with dots between them. -/
theorem fields_join : ∀ cs : List Char, ∃ f fs, fields cs = f::fs ∧ cs = f ++ (fs.map fun g => '.'::g).flatten
  | [] => ⟨[],[],rfl,rfl⟩
  | c::cs => by
    obtain ⟨f,fs,e,k⟩ := fields_join cs
    obtain ⟨f',fs',e',k'⟩ := fields_cons c cs
    rw [e] at e'; cases e'
    by_cases d : c = '.'
    · subst d; exact ⟨[],f::fs,by rw [k',ite_eq_left rfl],by simp [← k]⟩
    · exact ⟨c::f,fs,by rw [k',ite_eq_right d],by simp [← k]⟩

theorem limit_ok (k : Std.Usize) (h : k.val < 3) : ∃ l : Std.U32, Array.index_usize LIMITS k = ok l ∧ l.val = if k.val = 0 then 65535 else 255 := by
  unfold LIMITS
  have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
  rcases this with e | e | e <;> simp [Array.index_usize,Array.make,e]

abbrev Three := Std.Array Std.U32 3#usize

def slot (a : Three) (k : Nat) : Nat := a.val[k]?.elim 0 UScalar.val

theorem slot_set (a : Three) (k : Std.Usize) (m : Std.U32) (h : k.val < 3) (j : Nat) : slot (a.set k m) j = if j = k.val then m.val else slot a j := by
  have l : a.val.length = 3 := a.property
  simp only [slot,Std.Array.set_val_eq,List.getElem?_set]
  by_cases e : j = k.val
  · subst e; simp [l,h]
  · simp [e,Ne.symm e]

theorem slot_get (a : Three) (k : Std.Usize) (h : k.val < 3) : ∃ x, Array.index_usize a k = ok x ∧ x.val = slot a k.val := by
  have l : a.val.length = 3 := a.property
  have e : a.val[k.val]? = some a.val[k.val] := List.getElem?_eq_getElem (by omega)
  exact ⟨a.val[k.val],by simp [Array.index_usize,e],by simp [slot,e]⟩

/-- The three fields in one number. -/
theorem packs (x y z : Std.U32) (hx : x.val < 2^16) (hy : y.val < 2^8) (hz : z.val < 2^8) :
    (UScalar.or (UScalar.or (⟨x.bv <<< 16⟩ : Std.U32) ⟨y.bv <<< 8⟩) z).val = x.val*2^16+y.val*2^8+z.val := by
  have a : (x.bv <<< 16).toNat = 2^16*x.val := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mul_comm]
    exact Nat.mod_eq_of_lt (by have : x.bv.toNat < 2^16 := hx; show _ < 2^32; omega)
  have b : (y.bv <<< 8).toNat = 2^8*y.val := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mul_comm]
    exact Nat.mod_eq_of_lt (by have : y.bv.toNat < 2^8 := hy; show _ < 2^32; omega)
  show ((x.bv <<< 16 ||| y.bv <<< 8) ||| z.bv).toNat = _
  rw [BitVec.toNat_or,BitVec.toNat_or,a,b]
  have c : z.bv.toNat = z.val := rfl
  rw [c,← Nat.two_pow_add_eq_or_of_lt (by omega : 2^8*y.val < 2^16) x.val]
  rw [show 2^16*x.val+2^8*y.val = 2^8*(2^8*x.val+y.val) by ring,← Nat.two_pow_add_eq_or_of_lt hz]
  ring

/-- One round reads one number. -/
theorem packed_round (text : Slice Std.U8) (gaps : Bool) (a : Three) (k p : Std.Usize) (cs : List Char) (rest : List Std.U8) (n : Nat)
    (h : text.val.drop p.val = cs.map code ++ rest) (stop : rest = [] ∨ rest.head? = some 46#u8) (kk : k.val < 3) (dec : decimal cs = some n)
    (small : n ≤ if k.val = 0 then 65535 else 255) :
    ∃ m : Std.U32, m.val = n ∧
      (∀ xs, rest = 46#u8::xs → ∃ q r : Std.Usize, packed_loop.body text gaps a k p = ok (.cont (a.set k m,q,r)) ∧ q.val = k.val+1 ∧ text.val.drop r.val = xs) ∧
      (rest = [] → slot (a.set k m) 0 < 2^16 → slot (a.set k m) 1 < 2^8 → slot (a.set k m) 2 < 2^8 →
        ∃ v, packed_loop.body text gaps a k p = ok (.done (.Ok v)) ∧ v.val = slot (a.set k m) 0*2^16+slot (a.set k m) 1*2^8+slot (a.set k m) 2) := by
  obtain ⟨some_,sum⟩ := decimal_some dec
  obtain ⟨l,l1,l2⟩ := limit_ok k kk
  obtain ⟨q,m,run,mz,qz,next⟩ := component_ok text l (by rw [l2]; split <;> omega) cs rest p 0#u32 n h stop (by simpa using sum) (by rw [l2]; exact small)
  refine ⟨m,mz,?_⟩
  obtain ⟨c,cs,rfl⟩ := List.exists_cons_of_ne_nil some_
  rw [List.foldlM_cons] at sum
  obtain ⟨z,z1,_⟩ := Option.bind_eq_some_iff.mp sum
  obtain ⟨d1,d2,_⟩ := digit_some z1
  obtain ⟨inside,at_,_⟩ := at_index (by simpa using h : text.val.drop p.val = code c::(cs.map code ++ rest))
  have v := code_val (c := c) (by omega)
  have i1 : ¬ p.val = text.val.length := by omega
  have i2 : ¬ (code c).val = 46 := by omega
  have i3 : ¬ k.val = 3 := by omega
  obtain ⟨_,g1,_⟩ := slot_get a k kk
  obtain ⟨k',k1,k2,k3⟩ := adds k 1#usize (by simp; scalar_tac)
  have k2 : Std.Usize.wrapping_add k 1#usize = k' := k2
  have run : component text p l = ok (.Ok (m,q)) := run
  constructor
  · rintro xs rfl
    obtain ⟨inside',_,r,r1,r2,r3,r4⟩ := at_index next
    have i4 : ¬ q.val = text.val.length := by omega
    have r5 : (q.val+1) % Usize.size = r.val := by rw [← r2]; simp
    refine ⟨k',r,?_,k3,r4⟩
    simp only [packed_loop.body,at_,l1,run,Array.index_mut_usize,g1,lift,bind_ok,bind_tc_ok,k1,k2,r1,r2]
    simp [UScalar.eq_equiv,slice_len,i1,at_,i2,i3,l1,run,Array.index_mut_usize,g1,k1,i4,r1,r5]
  · rintro rfl b0 b1 b2
    have i4 : q.val = text.val.length := by
      have := List.drop_eq_nil_iff.mp next
      have := congrArg List.length h
      simp only [List.append_nil,List.length_drop,List.length_map] at this
      omega
    have i5 : ¬ k'.val = 0 := by rw [k3]; simp
    obtain ⟨x0,s0,e0⟩ := slot_get (a.set k m) 0#usize (by simp)
    obtain ⟨x1,s1,e1⟩ := slot_get (a.set k m) 1#usize (by simp)
    obtain ⟨x2,s2,e2⟩ := slot_get (a.set k m) 2#usize (by simp)
    simp only [show (0#usize : Std.Usize).val = 0 from rfl,show (1#usize : Std.Usize).val = 1 from rfl,show (2#usize : Std.Usize).val = 2 from rfl] at e0 e1 e2
    refine ⟨_,?_,(packs x0 x1 x2 (e0 ▸ b0) (e1 ▸ b1) (e2 ▸ b2)).trans (by rw [e0,e1,e2])⟩
    have h16 : x0 <<< 16#i32 = ok (⟨x0.bv <<< 16⟩ : Std.U32) := rfl
    have h8 : x1 <<< 8#i32 = ok (⟨x1.bv <<< 8⟩ : Std.U32) := rfl
    have w16 : Std.U32.wrapping_shl x0 (IScalar.hcast .U32 16#i32) = (⟨x0.bv <<< 16⟩ : Std.U32) := rfl
    have w8 : Std.U32.wrapping_shl x1 (IScalar.hcast .U32 8#i32) = (⟨x1.bv <<< 8⟩ : Std.U32) := rfl
    simp only [packed_loop.body,at_,l1,run,Array.index_mut_usize,g1,lift,bind_ok,bind_tc_ok,k1,k2]
    simp [UScalar.eq_equiv,slice_len,i1,at_,i2,i3,l1,run,Array.index_mut_usize,g1,k1,i4,i5,s0,s1,s2,h16,h8,w16,w8,lift]
    rfl

theorem ascii {cs : List Char} {n : Nat} (h : decimal cs = some n) : ∀ c ∈ cs, c.toNat < 128 := by
  have go : ∀ (cs : List Char) (v n : Nat), cs.foldlM digit v = some n → ∀ c ∈ cs, c.toNat < 128 := by
    intro cs
    induction cs with
    | nil => intro _ _ _ c m; simp at m
    | cons d cs ih =>
      intro v n h c m
      rw [List.foldlM_cons] at h
      obtain ⟨k,a,b⟩ := Option.bind_eq_some_iff.mp h
      rcases List.mem_cons.mp m with rfl | m
      · have := digit_some a; omega
      · exact ih _ _ b c m
  exact go cs 0 n (decimal_some h).2

theorem each : ∀ {gs : List (List Char)} {ns : List Nat}, gs.mapM decimal = some ns → List.Forall₂ (fun g n => decimal g = some n) gs ns
  | [], ns, h => by cases h; exact .nil
  | g::gs, ns, h => by
    rw [List.mapM_cons] at h
    obtain ⟨n,a,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ms,b,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .cons a (each b)

theorem each_mem : ∀ {gs : List (List Char)} {ns : List Nat}, List.Forall₂ (fun g n => decimal g = some n) gs ns → ∀ g ∈ gs, ∃ n, decimal g = some n
  | _, _, .cons a l, g, m => (List.mem_cons.mp m).elim (fun e => ⟨_,e ▸ a⟩) (each_mem l g)

/-- The number that both read from a version. -/
theorem version_ok {w : String} {n : Nat} (h : readVersion w = .ok n) {s : Slice Std.U8} (e : s.val = bytes w) (gaps : Bool) :
    ∃ v, packed s gaps = ok (.Ok v) ∧ v.val = n := by
  unfold readVersion at h
  obtain ⟨f,fs,split_,join⟩ := fields_join w.toList
  rw [split_] at h
  cases d : (f::fs).mapM decimal with
  | none => rw [d] at h; cases h
  | some ns =>
  rw [d] at h
  obtain ⟨fits,h⟩ : (ns.length ≤ 3 ∧ ns[0]?.getD 0 < 2^16 ∧ ns[1]?.getD 0 < 2^8 ∧ ns[2]?.getD 0 < 2^8) ∧
      ns[0]?.getD 0*2^16+ns[1]?.getD 0*2^8+ns[2]?.getD 0 = n := by
    obtain ⟨t,h⟩ := needed h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at t
    cases h
    exact ⟨⟨t.1.1.1,t.1.1.2,t.1.2,t.2⟩,rfl⟩
  have d := each d
  have all : ∀ c ∈ w.toList, c.toNat < 128 := by
    rw [join]
    intro c m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨n,k⟩ := each_mem d f List.mem_cons_self; exact ascii k c m
    · obtain ⟨_,g',m'⟩ := List.mem_flatten.mp m
      obtain ⟨g,m1,rfl⟩ := List.mem_map.mp g'
      rcases List.mem_cons.mp m' with rfl | m'
      · decide
      · obtain ⟨n,k⟩ := each_mem d g (List.mem_cons_of_mem _ m1); exact ascii k c m'
  have text : s.val = f.map code ++ (fs.map fun g => 46#u8::g.map code).flatten := by
    rw [e,plain all,join,List.map_append,List.map_flatten,List.map_map]
    rfl
  have rep (j : Nat) (h : j < 3) : slot (Std.Array.repeat 3#usize 0#u32) j = 0 := by
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [slot,Std.Array.repeat]
  let a : Three := Std.Array.repeat 3#usize 0#u32
  have start : s.val.drop (0#usize : Std.Usize).val = s.val := by simp
  unfold packed packed_loop
  cases d with | @cons _ n0 _ ms d0 ds =>
  simp only [List.length_cons,List.getElem?_cons_zero,Option.getD_some,List.getElem?_cons_succ] at fits h
  cases ds with
  | nil =>
    obtain ⟨m,m1,_,l⟩ := packed_round s gaps a 0#usize 0#usize f [] n0 (by rw [start,text]; simp) (.inl rfl) (by simp) d0 (by simp; omega)
    have q0 : slot (a.set 0#usize m) 0 = n0 := by rw [slot_set _ _ _ (by simp)]; exact m1
    have q1 : slot (a.set 0#usize m) 1 = 0 := by rw [slot_set _ _ _ (by simp)]; exact rep 1 (by omega)
    have q2 : slot (a.set 0#usize m) 2 = 0 := by rw [slot_set _ _ _ (by simp)]; exact rep 2 (by omega)
    obtain ⟨v,v1,v2⟩ := l rfl (by rw [q0]; exact fits.2.1) (by rw [q1]; omega) (by rw [q2]; omega)
    exact ⟨v,LoopRounds.last v1,by rw [v2,q0,q1,q2]; exact h⟩
  | @cons g n1 fs ms d1 ds =>
  obtain ⟨m,m1,go,_⟩ := packed_round s gaps a 0#usize 0#usize f (46#u8::(g.map code ++ (fs.map fun g => 46#u8::g.map code).flatten)) n0
    (by rw [start,text]; simp only [List.map_cons,List.flatten_cons,List.cons_append]) (.inr rfl) (by simp) d0 (by simp; omega)
  obtain ⟨k,p,go1,k1,p1⟩ := go _ rfl
  have k1 : k.val = 1 := by rw [k1]; rfl
  have q0 : slot (a.set 0#usize m) 0 = n0 := by rw [slot_set _ _ _ (by simp)]; exact m1
  have q1 : slot (a.set 0#usize m) 1 = 0 := by rw [slot_set _ _ _ (by simp)]; exact rep 1 (by omega)
  have q2 : slot (a.set 0#usize m) 2 = 0 := by rw [slot_set _ _ _ (by simp)]; exact rep 2 (by omega)
  simp only [List.length_cons,List.getElem?_cons_zero,Option.getD_some,List.getElem?_cons_succ] at fits h
  cases ds with
  | nil =>
    obtain ⟨m',m1',_,l⟩ := packed_round s gaps (a.set 0#usize m) k p g [] n1 (by rw [p1]; simp) (.inl rfl) (by omega) d1 (by rw [k1]; simp; omega)
    have r0 : slot ((a.set 0#usize m).set k m') 0 = n0 := by rw [slot_set _ _ _ (by omega),k1]; exact q0
    have r1 : slot ((a.set 0#usize m).set k m') 1 = n1 := by rw [slot_set _ _ _ (by omega),k1]; exact m1'
    have r2 : slot ((a.set 0#usize m).set k m') 2 = 0 := by rw [slot_set _ _ _ (by omega),k1]; exact q2
    obtain ⟨v,v1,v2⟩ := l rfl (by rw [r0]; exact fits.2.1) (by rw [r1]; exact fits.2.2.1) (by rw [r2]; omega)
    exact ⟨v,(LoopRounds.more (x := (a,0#usize,0#usize)) go1).trans (LoopRounds.last (x := (a.set 0#usize m,k,p)) v1),by rw [v2,r0,r1,r2]; exact h⟩
  | @cons g' n2 fs ms d2 ds =>
  cases ds with
  | cons _ _ => simp only [List.length_cons] at fits; omega
  | nil =>
    obtain ⟨m',m1',go',_⟩ := packed_round s gaps (a.set 0#usize m) k p g (46#u8::g'.map code) n1 (by rw [p1]; simp) (.inr rfl) (by omega) d1 (by rw [k1]; simp; omega)
    obtain ⟨k',p',go2,k2,p2⟩ := go' _ rfl
    have k2 : k'.val = 2 := by rw [k2,k1]
    obtain ⟨m'',m2',_,l⟩ := packed_round s gaps ((a.set 0#usize m).set k m') k' p' g' [] n2 (by rw [p2]; simp) (.inl rfl) (by omega) d2 (by rw [k2]; simp at fits ⊢; omega)
    have r0 : slot (((a.set 0#usize m).set k m').set k' m'') 0 = n0 := by rw [slot_set _ _ _ (by omega),slot_set _ _ _ (by omega),k1,k2]; exact q0
    have r1 : slot (((a.set 0#usize m).set k m').set k' m'') 1 = n1 := by rw [slot_set _ _ _ (by omega),slot_set _ _ _ (by omega),k1,k2]; exact m1'
    have r2 : slot (((a.set 0#usize m).set k m').set k' m'') 2 = n2 := by rw [slot_set _ _ _ (by omega),k2]; exact m2'
    obtain ⟨v,v1,v2⟩ := l rfl (by rw [r0]; exact fits.2.1) (by rw [r1]; exact fits.2.2.1) (by rw [r2]; exact fits.2.2.2)
    exact ⟨v,((LoopRounds.more (x := (a,0#usize,0#usize)) go1).trans (LoopRounds.more (x := (a.set 0#usize m,k,p)) go2)).trans
      (LoopRounds.last (x := ((a.set 0#usize m).set k m',k',p')) v1),by rw [v2,r0,r1,r2]; exact h⟩
#print axioms version_ok
end bald_args_macho_words
