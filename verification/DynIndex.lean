import DynIndexMir
import DynHash

namespace Relr.Dynamic.Index
open Mir

set_option maxHeartbeats 1000000

private theorem mask (x : BitVec 32) :
    x &&& 0x80808080 = 0 ↔ x.getLsbD 7 = false ∧ x.getLsbD 15 = false ∧
      x.getLsbD 23 = false ∧ x.getLsbD 31 = false := by
  have bits : ∀ i : Fin 32, (0x80808080 : BitVec 32).getLsbD i =
      decide (i.val = 7 ∨ i.val = 15 ∨ i.val = 23 ∨ i.val = 31) := by decide
  constructor
  · intro eq
    have each (i : Fin 32) := congrArg (fun x : BitVec 32 => x.getLsbD i) eq
    have point (i : Fin 32) (h : i.val = 7 ∨ i.val = 15 ∨ i.val = 23 ∨ i.val = 31) :
        x.getLsbD i = false := by
      have e := each i
      rw [BitVec.getLsbD_and,bits,decide_eq_true h] at e
      simpa using e
    exact ⟨point 7 (by decide),point 15 (by decide),point 23 (by decide),point 31 (by decide)⟩
  · rintro ⟨a,b,c,d⟩
    simp at a b c d
    apply BitVec.eq_of_getLsbD_eq
    intro i inside
    rw [BitVec.getLsbD_and,bits ⟨i,inside⟩]
    by_cases hi : i = 7 ∨ i = 15 ∨ i = 23 ∨ i = 31
    · rcases hi with e|e|e|e <;> simp [e,a,b,c,d]
    · simp [hi]

private theorem pack {n : Nat} (x : BitVec n) (a : Byte) :
    (x ++ a).toNat = 256*x.toNat + a.toNat := by
  rw [BitVec.toNat_append,Nat.shiftLeft_eq,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt a.isLt]

private theorem high (x : BitVec 32) (i : Nat) (lt : i < 32) :
    ((x-0x01010101) &&& ~~~x).getLsbD i = false ↔
      x.toNat/2^i%2 = 1 ∨ ((4278124287+x.toNat)%2^32)/2^i%2 ≠ 1 := by
  rw [BitVec.getLsbD_and,BitVec.getLsbD_not]
  change (((x-0x01010101).toNat.testBit i && (decide (i < 32) && !x.toNat.testBit i)) = false) ↔ _
  rw [BitVec.toNat_sub,show 2^32 - (0x01010101 : BitVec 32).toNat = 4278124287 from rfl]
  simp [Nat.testBit_eq_decide_div_mod_eq,lt]
  omega

theorem zero (a b c d : Byte) :
    hasZero a b c d = (a == 0 || b == 0 || c == 0 || d == 0) := by
  apply Bool.eq_iff_iff.mpr
  dsimp only [hasZero]
  rw [bne_iff_ne,Ne,mask,high _ _ (by decide),high _ 15 (by decide),
    high _ 23 (by decide),high _ 31 (by decide)]
  simp only [pack,Bool.or_eq_true,beq_iff_eq,BitVec.toNat_eq,show (0 : Byte).toNat = 0 from rfl]
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  omega

theorem checked_products (a b c d : Byte) :
    a.toNat*33+b.toNat < 2^32 ∧ c.toNat*33+d.toNat < 2^32 ∧
    (a.toNat*33+b.toNat)*1089+(c.toNat*33+d.toNat) < 2^32 := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  omega

theorem four_bytes (h : Nat) (a b c d : Byte) :
    four h a b c d = one (one (one (one h a) b) c) d := by
  simp only [four,one,Nat.mod_add_mod]
  omega

private theorem block (h : Nat) (xs : List Byte) : blocks h xs = tail h xs := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] => rfl
  | a::b::c::d::ys =>
    rw [blocks,zero]
    have ih := block (four h a b c d) ys
    by_cases ha : a = 0
    · simp [ha,tail]
    by_cases hb : b = 0
    · simp [hb,tail]
    by_cases hc : c = 0
    · simp [hc,tail]
    by_cases hd : d = 0
    · simp [hd,tail]
    simp only [tail,Bool.or_eq_true,beq_iff_eq,ha,hb,hc,hd,or_self,ite_false]
    rw [ih,four_bytes]

private theorem append (xs ys : List Byte) (h : Nat) :
    tail h (xs++ys) =
      if xs.contains 0 then tail h xs else tail (tail h xs) ys := by
  induction xs generalizing h with
  | nil => simp [tail]
  | cons a xs ih =>
    by_cases ha : a = 0
    · simp [ha,tail]
    simp only [List.cons_append,tail,beq_iff_eq,ha,ih,List.contains_cons,Bool.or_eq_true,Ne.symm ha,false_or,ite_false]

private theorem counted (xs : List Byte) (h : Nat) :
    direct h xs = xs.foldl one h := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] => rfl
  | a::b::c::d::ys =>
    rw [direct,counted ys,four_bytes]
    rfl

private theorem folded (xs : List Byte) :
    xs.foldl one seed = HashIndex.gnuHash (xs.map BitVec.toNat) := by
  rw [HashIndex.gnuHash,List.foldl_map]
  congr 1
  funext h b
  simp [one,Nat.mod_add_mod,Nat.mul_comm 33]

theorem direct_hash (xs : List Byte) :
    direct seed xs = HashIndex.gnuHash (xs.map BitVec.toNat) := (counted _ _).trans (folded _)

private theorem terminated (xs ys : List Byte) (h : Nat) (clean : 0 ∉ xs) :
    tail h (xs ++ 0 :: ys) = xs.foldl one h := by
  induction xs generalizing h with
  | nil => simp [tail]
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at clean
    simp only [List.cons_append,tail,beq_iff_eq,Ne.symm clean.1,ite_false,List.foldl_cons,ih _ clean.2]

theorem string_hash (xs ys : List Byte) (clean : 0 ∉ xs) :
    cstr (xs ++ 0 :: ys) = HashIndex.gnuHash (xs.map BitVec.toNat) := by
  let all := xs ++ 0 :: ys
  have cut : cstr all = tail seed all := by
    unfold cstr
    split
    · rename_i h
      have nil : all = [] := List.isEmpty_iff.mp h
      rw [nil]; rfl
    split
    · rfl
    · dsimp only
      rw [block,← append,List.take_append_drop]
  exact cut.trans ((terminated xs ys seed clean).trans (folded xs))

theorem dimensions (first n bits : Nat) :
    let s := shape first n bits
    0 < s.buckets ∧ (∃ k, k ≤ 30 ∧ s.words = 2^k) := by
  simp only [shape]
  refine ⟨by omega,?_⟩
  split
  · exact ⟨0,by decide,rfl⟩
  · let k := ((n*12/bits+1)-1).log2+1
    by_cases bound : k ≤ 30
    · exact ⟨k,bound,Nat.min_eq_left (Nat.pow_le_pow_right (by decide) bound)⟩
    · exact ⟨30,by decide,Nat.min_eq_right (Nat.pow_le_pow_right (by decide) (show 30 ≤ k by omega))⟩

variable {s : Shape} {v out : State} {k : Nat} {xs : List Nat}

private theorem splitRun {h : Nat} (ok : run s k v (h::xs) = some out) :
    (∀ p, v.prev = some p → p ≤ bucketOf s h) ∧
      run s (k+1) (advance s k v h) xs = some out := by
  rw [run] at ok
  split at ok
  · contradiction
  · rename_i no
    refine ⟨?_,ok⟩
    intro p hp
    simp [descends,hp] at no
    exact no

private theorem above {p : Nat} (ok : run s k v xs = some out)
    (prev : v.prev = some p) : ∀ h ∈ xs, p ≤ bucketOf s h := by
  induction xs generalizing v k p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨bound,next⟩ := splitRun ok
    have le := bound p prev
    intro h hh
    rcases List.mem_cons.mp hh with rfl|member
    · exact le
    exact Nat.le_trans le (ih next rfl _ member)

theorem ordered (s : Shape) (xs : List Nat) :
    (run s 0 blank xs).isSome ↔
      xs.Pairwise (fun a b => bucketOf s a ≤ bucketOf s b) := by
  suffices aux : ∀ (k : Nat) (v : State),
      (run s k v xs).isSome ↔
        (∀ p, v.prev = some p → ∀ h ∈ xs, p ≤ bucketOf s h) ∧
          xs.Pairwise (fun a b => bucketOf s a ≤ bucketOf s b) by
    simpa [blank] using aux 0 blank
  induction xs with
  | nil => simp [run]
  | cons x xs ih =>
    intro k v
    constructor
    · intro pass
      obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp pass
      have next := (splitRun hw).2
      exact ⟨fun _ prev => above hw prev,List.pairwise_cons.mpr
        ⟨above next rfl,((ih _ _).mp (Option.isSome_iff_exists.mpr ⟨w,next⟩)).2⟩⟩
    · rintro ⟨bound,pw⟩
      have first : descends v (bucketOf s x) = false := by
        cases prev : v.prev with
        | none => simp [descends,prev]
        | some p => simp [descends,prev,bound p prev x (by simp)]
      rw [run,ite_eq_right (by simp [first])]
      apply (ih _ _).mpr
      simp only [advance,Option.some.injEq,forall_eq',List.pairwise_cons] at *
      exact pw

private theorem bloomKeep (ok : run s k v xs = some out) (i j : Nat)
    (present : (v.bloom i).testBit j) : (out.bloom i).testBit j := by
  induction xs generalizing k v with
  | nil => cases ok; exact present
  | cons x xs ih =>
    apply ih (splitRun ok).2
    simp only [advance]
    split <;> simp [Nat.testBit_or,present]

theorem bloom (ok : run s k v xs = some out) {h : Nat} (mem : h ∈ xs)
    {n : Nat} (size : s.words = 2^n) :
    let word := out.bloom (h/s.bits%s.words)
    word.testBit (h%s.bits) ∧ word.testBit ((h >>> 26)%s.bits) := by
  induction xs generalizing k v with
  | nil => contradiction
  | cons x xs ih =>
    have next := (splitRun ok).2
    rcases List.mem_cons.mp mem with rfl|mem
    · have eq : wordOf s h = h/s.bits%s.words := by simp [wordOf,size]
      dsimp only
      constructor <;> apply bloomKeep next <;>
        simp [advance,eq,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow]
    exact ih next mem

private theorem older (ok : run s k v xs = some out) (i : Nat) (lt : i+1 < k) :
    out.chain i = v.chain i := by
  have same : Mir.mark v.chain k i = v.chain i := by
    simp [Mir.mark,show i ≠ k-1 by omega]
  induction xs generalizing v k with
  | nil => cases ok; exact same
  | cons x xs ih =>
    have next := (splitRun ok).2
    have step : Mir.mark (advance s k v x).chain (k+1) i = (advance s k v x).chain i := by
      simp [Mir.mark,show i ≠ k by omega]
    rw [ih next (by omega) step]
    simp only [advance]
    split
    · rename_i eq; exact False.elim (by have := eq_of_beq eq; omega)
    · split <;> first | exact same | rfl | simp_all

def lastInBucket (s : Shape) (h : Nat) (after : List Nat) :=
  after.head?.map (bucketOf s) != some (bucketOf s h)

private theorem row {h : Nat} (ok : run s k v (h::xs) = some out) :
    out.chain k = (h &&& (2^32-2)) ||| (if lastInBucket s h xs then 1 else 0) := by
  have next := (splitRun ok).2
  cases xs with
  | nil =>
    cases next
    simp [lastInBucket,Mir.mark,advance]
  | cons x xs =>
    rw [older (splitRun next).2 k (by omega)]
    by_cases eq : bucketOf s x = bucketOf s h
    · simp [lastInBucket,advance,eq]
    · simp [lastInBucket,advance,Mir.mark,eq,Ne.symm eq]

theorem chain (before after : List Nat) (h : Nat)
    (ok : run s k v (before ++ h::after) = some out) (fit : h < 2^32) :
    let c := out.chain (k+before.length)
    c/2 = h/2 ∧ (c%2 == 1) = lastInBucket s h after := by
  induction before generalizing k v with
  | nil =>
    simp only [List.nil_append] at ok
    have div : (h &&& (2^32-2))/2 = h/2 := by
      rw [Nat.and_div_two]
      change h/2 &&& (2^31-1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
    have even : (h &&& (2^32-2))%2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (h &&& (2^32-2)) with eq|eq
      · exact eq
      · have bad := Nat.and_mod_two_eq_one.mp eq
        omega
    dsimp only [List.length_nil,Nat.add_zero]
    rw [row ok]
    cases lastInBucket s h after <;> simp [Nat.or_div_two,div,Nat.or_mod_two_eq_one,even]
  | cons x xs ih =>
    have result := ih (splitRun ok).2
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using result

private theorem later {p b : Nat} (ok : run s k v xs = some out)
    (prev : v.prev = some p) (lo : b ≤ p) : out.head b = v.head b := by
  induction xs generalizing v k p with
  | nil => cases ok; rfl
  | cons x xs ih =>
    obtain ⟨le,next⟩ := splitRun ok
    have bound := le _ prev
    rw [ih next rfl (by omega)]
    simp only [advance,prev]
    split
    · rename_i test
      simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at test
      exact False.elim (test.1 (congrArg some (by omega)))
    · rfl

theorem first_head (before after : List Nat) (h : Nat)
    (ok : run s k v (before ++ h::after) = some out)
    (fresh : v.prev ≠ some (bucketOf s h))
    (none : ∀ x ∈ before, bucketOf s x ≠ bucketOf s h) :
    out.head (bucketOf s h) = s.first + (k+before.length) := by
  induction before generalizing k v with
  | nil =>
    rw [later (splitRun ok).2 rfl (Nat.le_refl _)]
    simp [advance,fresh]
  | cons x xs ih =>
    have result := ih (splitRun ok).2 (by simp [advance,none x (by simp)])
      (fun y hy => none y (by simp [hy]))
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using result

theorem empty_head (ok : run s k v xs = some out)
    (b : Nat) (none : ∀ x ∈ xs, bucketOf s x ≠ b) : out.head b = v.head b := by
  induction xs generalizing v k with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [ih (splitRun ok).2 (fun y hy => none y (by simp [hy]))]
    simp [advance,Ne.symm (none x (by simp))]

theorem wire_size (s : Shape) (v : State) (n : Nat) :
    (wire s n v).length = 16 + s.bits/8*s.words + 4*s.buckets + 4*n := by
  simp [wire,byteSize,Nat.mul_comm,Nat.add_assoc]

def table (s : Shape) (v : State) (n : Nat) : HashIndex.Table :=
  ⟨.gnu (Array.ofFn (fun i : Fin s.words => v.bloom i)) 26,
    Array.ofFn (fun i : Fin s.buckets => v.head i), s.first,
    Array.ofFn (fun i : Fin n => v.chain i)⟩


private theorem chainRead (s : Shape) (v : State) (n i : Nat) (hi : i < n) :
    (table s v n).chains[i]? = some (v.chain i) := by
  rw [Array.getElem?_eq_getElem (by simpa [table] using hi)]
  simp [table]

private theorem walkStep (s : Shape) (v : State) (n i fuel : Nat)
    (lo : 0 < s.first) (hi : i < n) :
    (table s v n).walk (fuel+1) (s.first+i) =
      (if v.chain i%2 == 1 then some [s.first+i] else
        ((table s v n).walk fuel (s.first+(i+1))).map ((s.first+i) :: ·)) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s.first+i ≠ 0)
  rw [hj,HashIndex.Table.walk]
  have cond : ¬ j+1 < (table s v n).first := by simp only [table]; omega
  have sub : j+1-(table s v n).first = i := by simp only [table]; omega
  rw [ite_eq_right cond,sub,chainRead _ _ _ _ hi]
  have fmt : (table s v n).format = .gnu (Array.ofFn (fun i : Fin s.words => v.bloom i)) 26 := rfl
  simp only [Option.bind_eq_bind,Option.bind_some,fmt]
  have eq : j+1 = s.first+i := hj.symm
  cases bit : v.chain i%2 == 1 <;> simp only [ite_true,Bool.false_eq_true,ite_false,eq,HashIndex.Table.walk]
  · rw [Nat.add_assoc]
    cases (table s v n).walk fuel (s.first+(i+1)) <;> simp [hj]
  · simp [hj]

private theorem reaches {all : List Nat} (lo : 0 < s.first)
    (fit : ∀ h ∈ all, h < 2^32) (ok : run s 0 blank all = some out)
    (before : List Nat) (x : Nat) (tail : List Nat) (fuel : Nat)
    (eq : all = before ++ x::tail) (enough : tail.length < fuel) :
    ∃ rows, (table s out all.length).walk fuel (s.first+before.length) = some rows ∧
      ∀ pre h post, x::tail = pre ++ h::post →
        (∀ y ∈ pre, bucketOf s y = bucketOf s h) → s.first+(before.length+pre.length) ∈ rows := by
  have bound : before.length < all.length := by rw [eq]; simp
  have small := fit x (by rw [eq]; simp)
  have chainBit := (chain before tail x (k := 0) (eq ▸ ok) small).2
  rw [Nat.zero_add] at chainBit
  cases fuel with
  | zero => omega
  | succ fuel =>
    rw [walkStep _ _ _ _ _ lo bound,chainBit]
    cases tail with
    | nil =>
      refine ⟨[s.first+before.length],by simp [lastInBucket],?_⟩
      intro pre h post e _
      cases pre with
      | nil => simp
      | cons y ys => simp at e
    | cons y ys =>
      have rest : all = (before ++ [x]) ++ y::ys := by simp [eq]
      obtain ⟨rows,path,hit⟩ := reaches lo fit ok (before++[x]) y ys fuel rest (by simp at enough; omega)
      simp only [List.length_append,List.length_singleton] at path hit
      by_cases same : bucketOf s y = bucketOf s x
      · refine ⟨(s.first+before.length)::rows,by simp [lastInBucket,same,path],?_⟩
        intro pre h post e hp
        cases pre with
        | nil => simp
        | cons z zs =>
          obtain ⟨_,e⟩ := List.cons.inj e
          have hh := hit zs h post e (fun w hw => hp w (by simp [hw]))
          apply List.mem_cons_of_mem
          simpa [Nat.add_assoc,Nat.add_comm 1] using hh
      · refine ⟨[s.first+before.length],by simp [lastInBucket,same],?_⟩
        intro pre h post e hp
        cases pre with
        | nil => simp
        | cons z zs =>
          obtain ⟨rfl,tl⟩ := List.cons.inj e
          have hx := hp x (by simp)
          cases zs with
          | nil =>
            have hy : y = h := (List.cons.inj tl).1
            exact False.elim (same (by rw [hy,hx]))
          | cons w ws =>
            have hw := hp w (by simp)
            have hy := (List.cons.inj tl).1
            exact False.elim (same (by rw [hy,hw,hx]))
termination_by tail.length

private theorem splitBucket (s : Shape) (pre : List Nat) (h : Nat)
    (order : (pre ++ [h]).Pairwise (fun x y => bucketOf s x ≤ bucketOf s y)) :
    ∃ front rest, pre = front ++ rest ∧
      (∀ y ∈ front, bucketOf s y ≠ bucketOf s h) ∧
      (∀ y ∈ rest, bucketOf s y = bucketOf s h) := by
  induction pre with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨le,order⟩ := List.pairwise_cons.mp order
    by_cases same : bucketOf s x = bucketOf s h
    · refine ⟨[],x::xs,rfl,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · exact same
      exact Nat.le_antisymm ((List.pairwise_append.mp order).2.2 y mem h (by simp))
        (same ▸ le y (List.mem_append.mpr (.inl mem)))
    · obtain ⟨front,rest,eq,skip,hit⟩ := ih order
      exact ⟨x::front,rest,by simp [eq],by simp [same]; exact skip,hit⟩

private theorem pathMember (lo : 0 < s.first) (buckets : 0 < s.buckets)
    {all : List Nat} (fit : ∀ h ∈ all, h < 2^32)
    (ok : run s 0 blank all = some out) (pre after : List Nat) (h : Nat)
    (eq : all = pre ++ h :: after) :
    ∃ rows, (table s out all.length).path (bucketOf s h) = some rows ∧ s.first+pre.length ∈ rows := by
  have order := (ordered s all).mp (Option.isSome_iff_exists.mpr ⟨out,ok⟩)
  have part : all = (pre ++ [h]) ++ after := by simp [eq]
  rw [part] at order
  obtain ⟨front,rest,e,skip,hit⟩ := splitBucket s pre h (List.pairwise_append.mp order).1
  obtain ⟨x,xs,hx⟩ : ∃ x xs, rest ++ h::after = x::xs := by
    cases rest <;> exact ⟨_,_,rfl⟩
  have total : all = front ++ x::xs := by rw [← hx,← List.append_assoc,← e,eq]
  have he : bucketOf s x = bucketOf s h := by
    cases rest with
    | nil => exact congrArg (bucketOf s) (List.cons.inj hx).1.symm
    | cons y ys => exact (congrArg (bucketOf s) (List.cons.inj hx).1.symm).trans (hit y (by simp))
  have prehead := first_head front xs x (k := 0) (v := blank) (s := s) (out := out)
    (by rw [← total]; exact ok) (by simp [blank]) (by rw [he]; exact skip)
  rw [he,Nat.zero_add] at prehead
  obtain ⟨rows,walk,find⟩ := reaches lo fit ok front x xs all.length total (by rw [total]; simp; omega)
  refine ⟨rows,?_,by simpa [e] using find rest h after hx.symm hit⟩
  have head : (table s out all.length).heads[bucketOf s h]? = some (s.first+front.length) := by
    rw [Array.getElem?_eq_getElem (by simpa [table,bucketOf] using Nat.mod_lt h buckets)]
    simp [table,prehead]
  rw [HashIndex.Table.path,head]
  have len : (table s out all.length).chains.size = all.length := by simp [table]
  rw [len]
  exact walk

private theorem getWord (n i : Nat) (f : Nat → Nat) (hi : i < n) :
    (Array.ofFn (fun k : Fin n => f k)).getD i 0 = f i := by
  unfold Array.getD
  rw [dite_eq_left (by simpa using hi)]
  exact Array.getElem_ofFn _

private theorem hashFits (n : NameBytes) : HashIndex.gnuHash n < 2^32 := by
  suffices ∀ h : Nat, h < 2^32 → n.foldl (fun v c => (33*v+c)%2^32) h < 2^32 from
    this 5381 (by decide)
  induction n with
  | nil => exact fun _ h => h
  | cons x _ ih => exact fun _ _ => ih _ (Nat.mod_lt _ (by decide))

/-- Querying the generated ELF64 table recovers every matching export.
No call to the validating decoder or table-validity assumption is needed. -/
theorem candidates (lo : 0 < s.first) (buckets : 0 < s.buckets)
    (bits : s.bits = 64) {exp : Nat} (size : s.words = 2^exp)
    (initial exports : List NameBytes) (start : initial.length = s.first)
    (ok : run s 0 blank (exports.map HashIndex.gnuHash) = some out)
    (name : NameBytes) (i : Nat) :
    let names := initial ++ exports
    let indices := List.range' s.first exports.length
    i ∈ (table s out exports.length).candidates names indices name ↔
      i ∈ indices ∧ names[i]? = some name := by
  dsimp only
  constructor
  · intro member
    unfold HashIndex.Table.candidates at member
    split at member
    · simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at member
      exact ⟨member.2.2,member.2.1.2⟩
    · contradiction
  · rintro ⟨mem,eq⟩
    obtain ⟨j,hj,e⟩ := List.mem_range'.mp mem
    have pos : i = s.first+j := by omega
    rw [List.getElem?_append_right (by omega : initial.length ≤ i),pos,
      start,Nat.add_sub_cancel_left] at eq
    have split : exports = exports.take j ++ name :: exports.drop (j+1) := by
      rw [List.getElem?_eq_getElem hj,Option.some.injEq] at eq
      rw [← eq]
      rw [← List.drop_eq_getElem_cons hj,List.take_append_drop]
    let pre := (exports.take j).map HashIndex.gnuHash
    let post := (exports.drop (j+1)).map HashIndex.gnuHash
    have count : pre.length = j := by simp [pre,Nat.min_eq_left (Nat.le_of_lt hj)]
    let hs := exports.map HashIndex.gnuHash
    have layout : hs = pre ++ HashIndex.gnuHash name :: post := by
      have m := congrArg (List.map HashIndex.gnuHash) split
      simpa only [List.map_append,List.map_cons] using m
    have fit : ∀ h ∈ hs, h < 2^32 := by
      intro h hh
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hh
      exact hashFits x
    obtain ⟨rows,path,found⟩ := pathMember lo buckets fit ok pre post _ layout
    have len : hs.length = exports.length := List.length_map _
    rw [len] at path
    rw [count,← pos] at found
    have hash := (chain pre post (HashIndex.gnuHash name) (s := s) (v := blank) (k := 0)
      (out := out) (by rw [← layout]; exact ok) (hashFits _)).1
    rw [Nat.zero_add,count] at hash
    have yes := bloom ok (show HashIndex.gnuHash name ∈ hs by rw [layout]; simp) size
    rw [bits] at yes
    let t := table s out exports.length
    have isBloom : t.bloomOK name = true := by
      have hi := Nat.mod_lt (HashIndex.gnuHash name/64) (show 0 < s.words by rw [size]; exact Nat.pow_pos (by decide))
      simp only [t,HashIndex.Table.bloomOK,table,Array.size_ofFn]
      rw [getWord _ _ _ hi]
      exact Bool.and_eq_true _ _ |>.mpr yes
    have isHash : t.fingerprint name i = true := by
      simp only [t,HashIndex.Table.fingerprint,table,pos,Nat.add_sub_cancel_left]
      rw [getWord _ _ _ hj,hash,beq_self_eq_true]
    have isBucket : t.bucket name = bucketOf s (HashIndex.gnuHash name) := by
      simp [t,HashIndex.Table.bucket,table,bucketOf]
    rw [HashIndex.Table.candidates,ite_eq_left isBloom,isBucket,path]
    apply List.mem_filter.mpr
    have indexed : (initial++exports)[i]? = some name := by
      rw [List.getElem?_append_right (by omega : initial.length ≤ i),pos,start,Nat.add_sub_cancel_left]
      exact eq
    exact ⟨found,(Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr
      ⟨isHash,decide_eq_true indexed⟩,decide_eq_true mem⟩⟩


/-- The producer theorem requires only an initial unindexed part
(including symbol zero) and a bucket-ordered list of exported names. -/
theorem producer (initial : List NameBytes) (positive : 0 < initial.length)
    (exports : List (List Byte)) :
    let s := shape initial.length exports.length 64
    let hashes := exports.map (direct seed)
    let names := exports.map (List.map BitVec.toNat)
    hashes.Pairwise (fun x y => bucketOf s x ≤ bucketOf s y) →
      ∃ out, run s 0 blank hashes = some out ∧
        ∀ name i, i ∈ (table s out exports.length).candidates
            (initial ++ names) (List.range' initial.length exports.length) name ↔
          i ∈ List.range' initial.length exports.length ∧ (initial ++ names)[i]? = some name := by
  intro s hashes names order
  obtain ⟨out,ok⟩ := Option.isSome_iff_exists.mp ((ordered s hashes).mpr order)
  obtain ⟨b,exp,_,size⟩ := dimensions initial.length exports.length 64
  have hs : hashes = names.map HashIndex.gnuHash := by
    simp only [hashes,names,List.map_map]
    apply List.map_congr_left
    intro bytes _
    exact direct_hash bytes
  refine ⟨out,ok,?_⟩
  rw [hs] at ok
  intro name i
  have result := candidates (s := s) positive b rfl size initial names rfl ok name i
  have len : names.length = exports.length := List.length_map _
  rw [len] at result
  exact result

end Relr.Dynamic.Index
