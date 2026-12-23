import MachoTrieNodes

/-! The room that Bald sets aside for a node of an export trie. -/
open Aeneas Aeneas.Std Result
open CoreLink (padded_length)
open MachoLink.Tables (uleb spare)
open MachoLink.Tables.Trie (leafBytes)
open MachoOctets (octet octets step next_some next_none)
open MachoTrieWrite MachoTrieNodes
open bald_macho_trie_node (Terminal)
namespace MachoTrieSizes
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem bits {n : Nat} (bound : n < 2 ^ 64) :
    n < 2 ^ (7 * (uleb n).length) ∧ ((uleb n).length = 1 ∨ 2 ^ (7 * ((uleb n).length - 1)) ≤ n) ∧ 0 < (uleb n).length := by
  by_cases h : n < 128
  · simp [uleb_small h]; omega
  · have big : 128 ≤ n := by omega
    have ⟨a,b,c⟩ := bits (n := n/128) (by omega)
    rw [uleb_big big bound,List.length_cons,Nat.add_sub_cancel]
    refine ⟨?_,.inr ?_,by omega⟩
    · rw [Nat.mul_succ,Nat.pow_add]
      exact (Nat.div_lt_iff_lt_mul (by decide)).mp a
    · rcases b with b | b
      · rw [b]; exact big
      · have : 7 * (uleb (n/128)).length = 7 * ((uleb (n/128)).length - 1) + 7 := by omega
        rw [this,Nat.pow_add]
        exact (Nat.le_div_iff_mul_le (by decide)).mp b

theorem uleb_size (v : Std.U64) :
    ∃ z, bald_macho_trie_node.uleb_size v = ok z ∧ z.val = (uleb v.val).length := by
  have ⟨a,b,c⟩ := bits v.hBounds
  generalize (uleb v.val).length = L at *
  have odd : (v ||| 1#u64).val = v.val ||| 1 := by simp
  have half : (v.val ||| 1) / 2 = v.val / 2 := by
    rw [Nat.or_div_two]; simp
  have least : 1 ≤ v.val ||| 1 := Nat.right_le_or
  have most : v.val ||| 1 < 2 ^ 64 := by have := (v ||| 1#u64).hBounds; rw [odd] at this; exact this
  generalize e : Nat.log 2 (v.val ||| 1) = k at *
  have low : 2 ^ k ≤ v.val ||| 1 := e ▸ Nat.pow_log_le_self 2 (by omega)
  have high : v.val ||| 1 < 2 ^ (k+1) := e ▸ Nat.lt_pow_succ_log_self (by decide) _
  have small : k < 64 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt low most)
  have zeros : (core.num.U64.leading_zeros (v ||| 1#u64)).val = 63 - k := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros (v ||| 1#u64).bv)).toNat = _
    have some_ : (v ||| 1#u64).bv ≠ 0 := by
      intro h
      have : (v ||| 1#u64).val = 0 := congrArg BitVec.toNat h
      omega
    have is : (v ||| 1#u64).bv.toNat = v.val ||| 1 := odd
    have n : UScalarTy.U64.numBits = 64 := rfl
    rw [BitVec.leadingZeros,ite_eq_right some_,is,e,n,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have less : (∃ z, 64#u32 - core.num.U64.leading_zeros (v ||| 1#u64) = ok z ∧ z.val = k+1) ∧
      (Std.U32.wrapping_sub 64#u32 (core.num.U64.leading_zeros (v ||| 1#u64))).val = k+1 := by
    generalize core.num.U64.leading_zeros (v ||| 1#u64) = l at *
    constructor
    · obtain ⟨z,run,is⟩ := Straight.result (Std.U32.sub_spec (x := 64#u32) (y := l) (by simp; omega))
      exact ⟨z,run,by simp at is; omega⟩
    · rw [Std.U32.wrapping_sub_val_eq]; simp [UScalar.size_def]; omega
  have cast (z : Std.U32) (h : z.val = k+1) : (UScalar.cast .Usize z).val = k+1 := by
    rw [UScalar.cast_val_eq,h]
    apply Nat.mod_eq_of_lt
    have : 32 ≤ UScalarTy.Usize.numBits := by
      simp only [UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> omega
    exact Nat.lt_of_lt_of_le (by omega : k+1 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) this)
  have divide (x : Std.Usize) (h : x.val = k+1) : ∃ z, core.num.Usize.div_ceil x 7#usize = ok z ∧ z.val = L := by
    obtain ⟨z,run,lo,hi⟩ := Straight.result (core.num.Usize.div_ceil.spec_bounds x 7#usize (by simp))
    refine ⟨z,run,?_⟩
    simp only [h] at lo hi
    have lo : k+1 ≤ z.val*7 := by simpa using lo
    have hi : z.val*7 < k+1+7 := by simpa using hi
    have up : k < 7*L := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      apply Nat.lt_of_le_of_lt low
      have split : 7*L = 7*L-1+1 := by omega
      rw [split,Nat.pow_succ] at a ⊢
      omega
    have down : 7*(L-1) < k+1 := by
      rcases b with rfl | b
      · omega
      · apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        have : v.val ≤ v.val ||| 1 := Nat.left_le_or
        omega
    omega
  unfold bald_macho_trie_node.uleb_size
  simp only [lift,bind_ok]
  first
    | (obtain ⟨z,run,is⟩ := less.1
       simp only [run,bind_ok]
       exact divide _ (cast z is))
    | exact divide _ (cast _ less.2)

/-- What a name is exported as, in bytes. -/
def payload (t : Terminal) : List UInt8 :=
  uleb t.flags.val ++ (uleb t.value.val ++ match t.reexport with
    | none => []
    | some l => octets l.val ++ [0])

/-- A sum runs when it fits. -/
theorem sum_fits {x y : Std.Usize} {n : Nat} (h : x.val + y.val = n) (fit : n ≤ Std.Usize.max) :
    ∃ z : Std.Usize, z.val = n ∧ x + y = ok z ∧ Std.Usize.wrapping_add x y = z := by
  obtain ⟨z,e,a,b⟩ := plus (x := x) (y := y) (by omega)
  exact ⟨z,by omega,a,b⟩

theorem terminal_size (t : Terminal) (fit : (payload t).length ≤ Std.Usize.max) :
    ∃ z, bald_macho_trie_node.terminal_size t = ok z ∧ z.val = (payload t).length := by
  obtain ⟨a,a1,a2⟩ := uleb_size t.flags
  obtain ⟨b,b1,b2⟩ := uleb_size t.value
  unfold bald_macho_trie_node.terminal_size
  rcases t with ⟨f,v,_ | l⟩
  · simp only [payload,List.append_nil,List.length_append] at *
    obtain ⟨c,c1,c2,c3⟩ := sum_fits (x := a) (y := b) rfl (by omega)
    obtain ⟨d,d1,d2,d3⟩ := sum_fits (x := c) (y := 0#usize) rfl (by simp; omega)
    refine ⟨d,?_,by simp at d1; omega⟩
    first | (simp only [a1,b1,c2,d2,bind_ok]; done) | simp only [a1,b1,c3,d3,lift,bind_ok]
  · simp only [payload,List.length_append,List.length_map,List.length_singleton] at *
    obtain ⟨e,e1,e2,e3⟩ := sum_fits (x := l.len) (y := 1#usize) rfl (by simp; omega)
    obtain ⟨c,c1,c2,c3⟩ := sum_fits (x := a) (y := b) rfl (by omega)
    have e1 : e.val = l.val.length + 1 := by simpa using e1
    obtain ⟨d,d1,d2,d3⟩ := sum_fits (x := c) (y := e) rfl (by omega)
    refine ⟨d,?_,by omega⟩
    first | (simp only [a1,b1,c2,d2,e2,bind_ok]; done) | simp only [a1,b1,c3,d3,e3,lift,bind_ok]

private theorem labels_loop (s : Slice Edge) : ∀ (rest : List Edge) (n : Nat) (at_ : Std.Usize), s.val.drop n = rest →
    at_.val + (rest.map fun e => e.1.val.length + 1).sum ≤ Std.Usize.max →
    ∃ z, bald_macho_trie_node.labels_size_loop ⟨s,n⟩ at_ = ok z ∧
      z.val = at_.val + (rest.map fun e => e.1.val.length + 1).sum
  | [], n, at_, h, _ => by
    refine ⟨at_,?_,by simp⟩
    rw [bald_macho_trie_node.labels_size_loop,loop.eq_def]
    simp only [bald_macho_trie_node.labels_size_loop.body,next_none h,bind_ok,uncurry_apply_pair]
  | (l,p) :: rest, n, at_, h, fit => by
    have ⟨next,later⟩ := next_some h
    simp only [List.map_cons,List.sum_cons] at fit ⊢
    obtain ⟨e,e1,e2,e3⟩ := sum_fits (x := l.len) (y := 1#usize) rfl (by simp; omega)
    have e1 : e.val = l.val.length + 1 := by simpa using e1
    obtain ⟨d,d1,d2,d3⟩ := sum_fits (x := at_) (y := e) rfl (by omega)
    obtain ⟨z,run,is⟩ := labels_loop s rest (n+1) d later (by omega)
    refine ⟨z,?_,by omega⟩
    rw [bald_macho_trie_node.labels_size_loop,loop.eq_def]
    unfold bald_macho_trie_node.labels_size_loop at run
    first
      | simpa only [bald_macho_trie_node.labels_size_loop.body,next,bind_ok,uncurry_apply_pair,e2,d2] using run
      | simpa only [bald_macho_trie_node.labels_size_loop.body,next,bind_ok,uncurry_apply_pair,lift,e3,d3] using run

private theorem positions_loop (s : Slice Edge) (ps : Slice Std.Usize) : ∀ (rest : List Edge) (n : Nat) (at_ : Std.Usize),
    s.val.drop n = rest → (∀ e ∈ rest, e.2.val < ps.val.length) →
    at_.val + (rest.map fun e => (uleb (spot ps.val e.2.val)).length).sum ≤ Std.Usize.max →
    ∃ z, bald_macho_trie_node.positions_size_loop ⟨s,n⟩ ps at_ = ok z ∧
      z.val = at_.val + (rest.map fun e => (uleb (spot ps.val e.2.val)).length).sum
  | [], n, at_, h, _, _ => by
    refine ⟨at_,?_,by simp⟩
    rw [bald_macho_trie_node.positions_size_loop,loop.eq_def]
    simp only [bald_macho_trie_node.positions_size_loop.body,next_none h,bind_ok,uncurry_apply_pair]
  | (l,k) :: rest, n, at_, h, real, fit => by
    have ⟨next,later⟩ := next_some h
    obtain ⟨p,p1,p2⟩ := spot_ok (ps := ps) (i := k) (real (l,k) (List.mem_cons_self ..))
    simp only [List.map_cons,List.sum_cons] at fit ⊢
    obtain ⟨e,e2,e1⟩ := uleb_size (UScalar.cast .U64 p)
    rw [wide64,p2] at e1
    obtain ⟨d,d1,d2,d3⟩ := sum_fits (x := at_) (y := e) rfl (by omega)
    obtain ⟨z,run,is⟩ := positions_loop s ps rest (n+1) d later (fun e m => real e (List.mem_cons_of_mem _ m))
      (by omega)
    refine ⟨z,?_,by omega⟩
    rw [bald_macho_trie_node.positions_size_loop,loop.eq_def]
    unfold bald_macho_trie_node.positions_size_loop at run
    first
      | simpa only [bald_macho_trie_node.positions_size_loop.body,next,bind_ok,uncurry_apply_pair,lift,p1,e2,d2] using run
      | simpa only [bald_macho_trie_node.positions_size_loop.body,next,bind_ok,uncurry_apply_pair,lift,p1,e2,d3] using run

theorem labels_length (wide : Bool) (ps : List Std.Usize) (l : List Edge) : (labels wide (placed ps l)).length =
    (l.map fun e => e.1.val.length + 1).sum + (l.map fun e => (place wide (spot ps e.2.val)).length).sum := by
  induction l with
  | nil => rfl
  | cons e r ih =>
    simp only [placed,List.map_cons,labels,List.length_append,List.sum_cons,List.length_singleton,List.length_map] at ih ⊢
    omega

theorem positions_size {edges : Slice Edge} {ps : Slice Std.Usize} (real : ∀ e ∈ edges.val, e.2.val < ps.val.length)
    (fit : (edges.val.map fun e => (uleb (spot ps.val e.2.val)).length).sum ≤ Std.Usize.max) :
    ∃ z, bald_macho_trie_node.positions_size edges ps = ok z ∧
      z.val = (edges.val.map fun e => (uleb (spot ps.val e.2.val)).length).sum := by
  obtain ⟨z,run,is⟩ := positions_loop edges ps edges.val 0 0#usize rfl real (by change 0 + _ ≤ _; omega)
  exact ⟨z,by simpa [bald_macho_trie_node.positions_size,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    using run,by simpa using is⟩

theorem labels_size {edges : Slice Edge} (fit : 1 + (edges.val.map fun e => e.1.val.length + 1).sum ≤ Std.Usize.max) :
    ∃ z, bald_macho_trie_node.labels_size edges = ok z ∧ z.val = 1 + (edges.val.map fun e => e.1.val.length + 1).sum := by
  obtain ⟨z,run,is⟩ := labels_loop edges edges.val 0 1#usize rfl (by change 1 + _ ≤ _; omega)
  exact ⟨z,by simpa [bald_macho_trie_node.labels_size,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    using run,by simpa using is⟩

theorem wide_length (ps : List Std.Usize) (l : List Edge) :
    (l.map fun e => (place true (spot ps e.2.val)).length).sum = 5 * l.length := by
  induction l with
  | nil => rfl
  | cons e r ih =>
    simp only [place,padded_length,ite_true] at ih ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega

/-- The two sizes make up a node whose positions are as short as can be. -/
theorem sizes (t : Option Terminal) (edges : Slice Edge) (ps : Slice Std.Usize)
    (real : ∀ e ∈ edges.val, e.2.val < ps.val.length)
    (fit : (bytes false (t.map payload) (placed ps.val edges.val)).length ≤ Std.Usize.max) :
    ∃ a b, bald_macho_trie_node.fixed_size t edges = ok a ∧ bald_macho_trie_node.positions_size edges ps = ok b ∧
      a.val + b.val = (bytes false (t.map payload) (placed ps.val edges.val)).length ∧
      a.val + 5 * edges.val.length = (bytes true (t.map payload) (placed ps.val edges.val)).length := by
  have five := wide_length ps.val edges.val
  simp only [bytes,List.length_append,List.length_singleton,labels_length,five] at fit ⊢
  have short : (edges.val.map fun e => (place false (spot ps.val e.2.val)).length) = edges.val.map fun e => (uleb (spot ps.val e.2.val)).length := by
    simp [place]
  rw [short] at fit ⊢
  obtain ⟨b,b1,b2⟩ := positions_size real (by omega)
  obtain ⟨c,c1,c2⟩ := labels_size (edges := edges) (by omega)
  have size : ∃ z, (match t with | none => ok 0#usize | some t => bald_macho_trie_node.terminal_size t) = ok z ∧
      (leafBytes (t.map payload)).length = (uleb z.val).length + z.val := by
    cases t with
    | none => exact ⟨0#usize,rfl,by simp [leafBytes]⟩
    | some t =>
      simp only [Option.map_some,leafBytes,List.length_append] at fit ⊢
      obtain ⟨z,z1,z2⟩ := terminal_size t (by omega)
      exact ⟨z,z1,by rw [z2]⟩
  obtain ⟨z,z1,z2⟩ := size
  rw [z2] at fit ⊢
  obtain ⟨u,u1,u2⟩ := uleb_size (UScalar.cast .U64 z)
  rw [wide64] at u2
  obtain ⟨v,v1,v2,v3⟩ := sum_fits (x := u) (y := z) rfl (by omega)
  obtain ⟨w,w1,w2,w3⟩ := sum_fits (x := v) (y := c) rfl (by omega)
  refine ⟨w,b,?_,?_,by omega,by omega⟩
  · have all := c1
    unfold bald_macho_trie_node.fixed_size
    cases t <;> simp only at z1 ⊢ <;>
      first
        | (simp only [z1,lift,bind_ok,u1,all,v2,w2]; done)
        | simp only [z1,lift,bind_ok,u1,all,v3,w3]
  · exact b1

theorem put_node {out r : Slice Std.U8} {at_ q : Std.Usize} {t : Option Terminal} {edges : Slice Edge} {ps : Slice Std.Usize} {wide : Bool}
    (run : bald_macho_trie_node.put_node out at_ t edges ps wide = ok (q,r)) :
    Wrote out.val r.val at_.val q.val (bytes wide (t.map payload) (placed ps.val edges.val)) := by
  unfold bald_macho_trie_node.put_node at run
  cases t with
  | none =>
    simp only [lift,bind_ok] at run
    have := put_encoded run
    simpa [bytes,leafBytes,Array.to_slice,Std.Array.empty,octets] using this
  | some t =>
    simp only at run
    obtain ⟨z,h0,run⟩ := step run
    simp only [lift,bind_ok] at run
    obtain ⟨⟨a,o1⟩,h1,run⟩ := step run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨b,o2⟩,h2,run⟩ := step run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨c,o3⟩,h3,run⟩ := step run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨o4,d⟩,h4,run⟩ := step run
    simp only [uncurry_apply_pair] at run
    have w1 := put_uleb h1
    rw [wide64] at w1
    have w4 : Wrote o3.val o4.val c.val d.val (match t.reexport with | none => [] | some l => octets l.val ++ [0]) := by
      have := (put_uleb h3).room
      have same := (put_uleb h3).same
      split at h4
      · rename_i e
        obtain ⟨rfl,rfl⟩ : o3 = o4 ∧ c = d := by simpa using h4
        rw [e]; exact .none _ _ (by omega)
      · rename_i l e
        obtain ⟨⟨f,o5⟩,h5,h4⟩ := step h4
        simp only [uncurry_apply_pair] at h4
        obtain ⟨o6,h6,h4⟩ := step h4
        have w6 := Wrote.one h6
        have := w6.room
        have := o5.property
        obtain ⟨g,g1,g2,g3⟩ := plus (x := f) (y := 1#usize) (by simp; omega)
        have g1 : g.val = f.val+1 := by simpa using g1
        obtain ⟨rfl,rfl⟩ : o6 = o4 ∧ g = d := by first | simpa [g2] using h4 | simpa [g3,lift] using h4
        rw [e,g1]; exact (put_bytes h5).trans w6
    have last := put_edges run
    have w := (put_uleb h2).trans ((put_uleb h3).trans w4)
    have room := w.room
    have stop := w.stop
    have top := o1.property
    obtain ⟨z',h0',is⟩ := terminal_size t (by unfold payload; omega)
    obtain rfl : z' = z := by rw [h0] at h0'; simpa using h0'.symm
    rw [is] at w1
    have := w1.trans (w.trans last)
    simpa only [bytes,leafBytes,payload,Option.map_some,List.append_assoc] using this

#print axioms uleb_size
#print axioms sizes
#print axioms put_node

end MachoTrieSizes
