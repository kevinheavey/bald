import MachoTrieWrite

/-! The nodes that Bald writes in an export trie, as the reference reads them. -/
open Aeneas Aeneas.Std Result
open CoreLink (padded)
open MachoLink.Tables (uleb spare le Holds holds_append)
open MachoLink.Tables.Trie (leafBytes)
open MachoOctets (octet octets step next_some next_none)
open MachoTrieWrite
open bald_macho_trie_node (Terminal)
namespace MachoTrieNodes
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Edge := Slice Std.U8 × Std.Usize

/-- A position as Bald writes it. -/
def place (wide : Bool) (p : Nat) : List UInt8 := if wide then padded 5 p else uleb p

/-- A label and a position. -/
abbrev Label := List UInt8 × Nat

def labels (wide : Bool) : List Label → List UInt8
  | [] => []
  | e :: r => e.1 ++ ([0] ++ (place wide e.2 ++ labels wide r))

/-- A node with some nodes below it. -/
def bytes (wide : Bool) (t : Option (List UInt8)) (below : List Label) : List UInt8 :=
  leafBytes t ++ ([UInt8.ofNat below.length] ++ labels wide below)

/-- The position of a node, or zero for one that does not exist. -/
def spot (ps : List Std.Usize) (i : Nat) : Nat := (ps[i]?.map (·.val)).getD 0

/-- The nodes below with their positions. -/
def placed (ps : List Std.Usize) (l : List Edge) : List Label := l.map fun e => (octets e.1.val,spot ps e.2.val)

theorem spot_run {ps : Slice Std.Usize} {i p : Std.Usize} (h : Slice.index_usize ps i = ok p) : p.val = spot ps.val i.val := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i e
    obtain rfl := (by simpa using h : _ = p)
    have e : ps.val[i.val]? = some _ := e
    simp [spot,e]

theorem spot_ok {ps : Slice Std.Usize} {i : Std.Usize} (h : i.val < ps.val.length) :
    ∃ p, Slice.index_usize ps i = ok p ∧ p.val = spot ps.val i.val := by
  obtain ⟨p,run,_⟩ := Straight.result (Slice.index_usize_spec ps i (by simpa using h))
  exact ⟨p,run,spot_run run⟩

theorem wide64 (x : Std.Usize) : (UScalar.cast .U64 x).val = x.val := by
  have := x.hBounds
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have : UScalarTy.Usize.numBits ≤ 64 := by
    simp only [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> omega
  exact Nat.lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by decide) this)

theorem zero_wrote {o r : Slice Std.U8} {i : Std.Usize} {b : Std.U8 → Slice Std.U8} {x : Std.U8}
    (h : Slice.index_mut_usize o i = ok (x,b)) (e : b 0#u8 = r) : Wrote o.val r.val i.val (i.val+1) [0] := by
  apply Wrote.one (x := 0#u8) (out := o) (r := r) (i := i)
  unfold Slice.index_mut_usize at h
  obtain ⟨y,look,h⟩ := step h
  obtain ⟨rfl,rfl⟩ : _ = x ∧ _ = b := by simpa using h
  have less : i.val < o.length := by
    by_contra g
    have : o.val[i.val]? = none := List.getElem?_eq_none (Nat.not_lt.mp g)
    simp [Slice.index_usize,this] at look
  obtain ⟨z,run,is⟩ := Straight.result (Slice.update_spec o i 0#u8 less)
  rw [run,is,← e]

private theorem edges_loop (s : Slice Edge) (ps : Slice Std.Usize) (wide : Bool) : ∀ (rest : List Edge) (n : Nat) (out r : Slice Std.U8)
    (at_ q : Std.Usize), s.val.drop n = rest → at_.val ≤ out.val.length →
    bald_macho_trie_node.put_edges_loop ⟨s,n⟩ out ps wide at_ = ok (q,r) →
    Wrote out.val r.val at_.val q.val (labels wide (placed ps.val rest))
  | [], n, out, r, at_, q, h, room, run => by
    rw [bald_macho_trie_node.put_edges_loop,loop.eq_def] at run
    obtain ⟨c,turn,run⟩ := step run
    change bald_macho_trie_node.put_edges_loop.body ps wide ⟨s,n⟩ out at_ = _ at turn
    simp only [bald_macho_trie_node.put_edges_loop.body,next_none h,bind_ok,uncurry_apply_pair,ok.injEq] at turn
    subst turn
    obtain ⟨rfl,rfl⟩ : at_ = q ∧ out = r := by simpa using run
    exact .none _ _ room
  | (l,k) :: rest, n, out, r, at_, q, h, room, run => by
    have ⟨next,later⟩ := next_some h
    rw [bald_macho_trie_node.put_edges_loop,loop.eq_def] at run
    obtain ⟨c,turn,run⟩ := step run
    change bald_macho_trie_node.put_edges_loop.body ps wide ⟨s,n⟩ out at_ = _ at turn
    simp only [bald_macho_trie_node.put_edges_loop.body,next,bind_ok,uncurry_apply_pair] at turn
    obtain ⟨⟨a,o⟩,h1,turn⟩ := step turn
    simp only [uncurry_apply_pair] at turn
    obtain ⟨⟨x,back⟩,h2,turn⟩ := step turn
    simp only [uncurry_apply_pair] at turn
    obtain ⟨p,h0,turn⟩ := step turn
    have at_p := spot_run h0
    have w1 := put_bytes h1
    have w2 := zero_wrote h2 rfl
    have := w2.room
    have := o.property
    obtain ⟨j,j1,j2,j3⟩ := plus (x := a) (y := 1#usize) (by simp; omega)
    have j1 : j.val = a.val + 1 := by simpa using j1
    have put : ∃ o' q', Wrote (back 0#u8).val o'.val j.val q'.val (place wide p.val) ∧ .cont (⟨s,n+1⟩,o',q') = c := by
      cases wide
      · simp only [Bool.false_eq_true,ite_false,lift,bind_ok] at turn
        first | simp only [j2,bind_ok] at turn | simp only [j3,bind_ok] at turn
        obtain ⟨⟨q',o'⟩,h3,turn⟩ := step turn
        have w3 := put_uleb h3
        rw [wide64] at w3
        exact ⟨o',q',w3,by simpa using turn⟩
      · simp only [ite_true,lift,bind_ok] at turn
        first | simp only [j2,bind_ok] at turn | simp only [j3,bind_ok] at turn
        obtain ⟨⟨q',o'⟩,h3,turn⟩ := step turn
        have w3 := put_wide h3
        rw [wide64] at w3
        exact ⟨o',q',w3,by simpa using turn⟩
    obtain ⟨o',q',w3,rfl⟩ := put
    rw [j1] at w3
    have w4 := edges_loop s ps wide rest (n+1) o' r q' q later (by rw [w3.same]; exact w3.room) run
    rw [at_p] at w3
    exact w1.trans (w2.trans (w3.trans w4))

theorem put_edges {out r : Slice Std.U8} {at_ q : Std.Usize} {edges : Slice Edge} {ps : Slice Std.Usize} {wide : Bool}
    (run : bald_macho_trie_node.put_edges out at_ edges ps wide = ok (q,r)) :
    Wrote out.val r.val at_.val q.val ([UInt8.ofNat (placed ps.val edges.val).length] ++ labels wide (placed ps.val edges.val)) := by
  unfold bald_macho_trie_node.put_edges at run
  simp only [lift,bind_ok] at run
  obtain ⟨o,h1,run⟩ := step run
  have w1 := Wrote.one h1
  have := w1.room
  have := out.property
  obtain ⟨j,j1,j2,j3⟩ := plus (x := at_) (y := 1#usize) (by simp; omega)
  have j1 : j.val = at_.val + 1 := by simpa using j1
  first | simp only [j2,bind_ok] at run | simp only [j3,bind_ok] at run
  have w2 := edges_loop edges ps wide edges.val 0 o r j q rfl (by rw [w1.same,j1]; exact w1.room)
    (by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using run)
  rw [j1] at w2
  have : octet (UScalar.cast .U8 edges.len) = UInt8.ofNat (placed ps.val edges.val).length := by
    apply UInt8.toNat_inj.mp
    change (edges.len.bv.setWidth 8).toNat = _
    rw [BitVec.toNat_setWidth]; simp [placed]
  rw [this] at w1
  exact w1.trans w2

theorem put_encoded {out r t : Slice Std.U8} {at_ q : Std.Usize} {edges : Slice Edge} {ps : Slice Std.Usize} {wide : Bool}
    (run : bald_macho_trie_node.put_encoded out at_ t edges ps wide = ok (q,r)) :
    Wrote out.val r.val at_.val q.val (bytes wide (some (octets t.val)) (placed ps.val edges.val)) := by
  unfold bald_macho_trie_node.put_encoded at run
  simp only [lift,bind_ok] at run
  obtain ⟨⟨a,o⟩,h1,run⟩ := step run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨b,o2⟩,h2,run⟩ := step run
  simp only [uncurry_apply_pair] at run
  have w1 := put_uleb h1
  rw [wide64] at w1
  have := (w1.trans (put_bytes h2)).trans (put_edges run)
  simpa [bytes,leafBytes,octets] using this

#print axioms put_encoded

end MachoTrieNodes
