import DynHashLoops

open Aeneas Aeneas.Std Result ControlFlow bald_elf_hash
namespace Relr.Dynamic.Index.Extracted
open Mir

private theorem fourLittle (a b c d : BitVec 8) :
    BitVec.fromLEBytes [a,b,c,d] = d ++ c ++ b ++ a := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  rw [BitVec.fromLEBytes_getElem]
  change j < 32 at hj
  rw [← BitVec.getLsbD_eq_getElem (x := (d ++ c ++ b ++ a))]
  simp only [BitVec.getLsbD_append]
  split_ifs <;> first
  | simp [show j / 8 = 0 by omega, show j % 8 = j by omega]
  | simp [show j / 8 = 1 by omega, show j % 8 = j - 8 by omega]
  | simp [show j / 8 = 2 by omega, show j % 8 = j - 8 - 8 by omega]
  | simp [show j / 8 = 3 by omega, show j % 8 = j - 8 - 8 - 8 by omega]
  all_goals rfl

theorem wordBytes (q : Block) (a b c d : Std.U8) (eq : q.val = [a,b,c,d]) :
    (core.num.U32.from_le_bytes q).bv = d.bv ++ c.bv ++ b.bv ++ a.bv := by
  change (BitVec.fromLEBytes (q.val.map Std.U8.bv)).cast (by simp) = _
  have aux (xs : List Std.U8) (len : 8 * (xs.map Std.U8.bv).length = 32)
      (he : xs = [a,b,c,d]) :
      (BitVec.fromLEBytes (xs.map Std.U8.bv)).cast len = d.bv ++ c.bv ++ b.bv ++ a.bv := by
    subst xs
    exact fourLittle a.bv b.bv c.bv d.bv
  exact aux q.val (by simp) eq

def nul (q : Block) :=
  let w := core.num.U32.from_le_bytes q
  (core.num.U32.wrapping_sub w 16843009#u32 &&& ~~~w &&& 2155905152#u32) != 0#u32

theorem zeroTest (q : Block) (a b c d : Std.U8) (eq : q.val = [a,b,c,d]) :
    nul q = hasZero a.bv b.bv c.bv d.bv := by
  apply Bool.eq_iff_iff.mpr
  simp only [nul, hasZero, bne_iff_ne, ne_eq, Std.U32.eq_equiv_bv_eq]
  simp [wordBytes q a b c d eq]

theorem split4 (q : Block) : ∃ a b c d, q.val = [a,b,c,d] := by
  have len : q.val.length = 4 := by simp
  match h : q.val with
  | [] | [_] | [_,_] | [_,_,_] => simp [h] at len
  | a::b::c::d::xs =>
    simp [h] at len
    exact ⟨a,b,c,d,by rw [len]⟩

def stream (qs : List Block) (rest : Slice Std.U8) := bytes ((qs.flatMap (·.val)) ++ rest.val)

theorem ofChunks (s : Slice Std.U8) :
    ∃ (qs : Slice Block) (r : Slice Std.U8),
      core.slice.Slice.as_chunks 4#usize s = ok (qs, r) ∧ r.val.length < 4 ∧
      stream qs.val r = bytes s.val := by
  have pieces (n : Nat) (xs : List Std.U8) :
      (List.ofFn fun i : Fin n => (xs.drop (i.val*4)).take 4).flatten ++ xs.drop (n*4) = xs := by
    induction n generalizing xs with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ]
      have rest := ih (xs.drop 4)
      simp only [List.drop_drop, Nat.add_comm 4] at rest
      simp only [List.flatten_cons,List.append_assoc,
        Fin.val_succ, Nat.succ_mul, rest]
      exact List.take_append_drop _ _
  rw [core.slice.Slice.as_chunks, ite_eq_right (by decide)]
  dsimp only
  refine ⟨_, _, rfl, ?_, ?_⟩
  · simp; omega
  · simp [stream, List.flatMap_def, List.map_ofFn, Function.comp_def, pieces]

theorem short (xs : List Std.U8) (h : Nat) (lt : xs.length < 4) :
    direct h (bytes xs) = (bytes xs).foldl one h ∧ blocks h (bytes xs) = Mir.tail h (bytes xs) := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] => exact ⟨rfl,rfl⟩
  | _::_::_::_::_ => simp at lt; omega

theorem rawGroups (s : Slice Block) (i : Nat) (h : Std.U32) (qs : List Block)
    (eq : s.val.drop i = qs) (rest : Slice Std.U8) (lt : rest.val.length < 4) :
    gnu_hash_loop0 ⟨s,i⟩ h ⦃ r =>
      (bytes rest.val).foldl one r.val = direct h.val (stream qs rest) ⦄ := by
  induction qs generalizing i h with
  | nil =>
    unfold gnu_hash_loop0
    rw [loop.eq_1]
    simp [gnu_hash_loop0.body, exhausted s i eq, stream, (short _ _ lt).1]
  | cons q qs ih =>
    obtain ⟨a,b,c,d,hv⟩ := split4 q
    unfold gnu_hash_loop0
    rw [loop.eq_1]
    apply WP.spec_bind (quad s i q qs h a b c d eq hv)
    rintro _ ⟨y,rfl,ey⟩
    have more : s.val.drop (i+1) = qs := by rw [← List.drop_drop, eq]; rfl
    have step := ih (i+1) y more
    rw [ey] at step
    simp only [stream, List.flatMap_cons, hv, List.cons_append, List.nil_append,
      bytes, List.map_cons, direct]
    exact step

theorem plain (s : Slice Std.U8) :
    gnu_hash s ⦃ r => r.val = direct seed (bytes s.val) ⦄ := by
  obtain ⟨qs,r,split,lt,parts⟩ := ofChunks s
  unfold gnu_hash
  simp only [split, bind_ok, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  apply WP.spec_bind (rawGroups qs 0 5381#u32 qs.val rfl r lt)
  intro h full
  rw [parts] at full
  apply WP.spec_mono (plainTail r 0 h r.val rfl)
  intro result answer
  exact answer.trans full

theorem cGroups (s : Slice Block) (i : Nat) (h : Std.U32) (qs : List Block)
    (eq : s.val.drop i = qs) (rest : Slice Std.U8) (lt : rest.val.length < 4) :
    gnu_hash_blocks_loop ⟨s,i⟩ h rest ⦃ r => r.val = blocks h.val (stream qs rest) ⦄ := by
  induction qs generalizing i h with
  | nil =>
    unfold gnu_hash_blocks_loop
    rw [loop.eq_1]
    simp [gnu_hash_blocks_loop.body, exhausted s i eq, stream, (short _ _ lt).2]
    step with tailExact rest h
    exact r_post
  | cons q qs ih =>
    obtain ⟨a,b,c,d,hv⟩ := split4 q
    have next := nextItem s i q qs eq
    have more : s.val.drop (i+1) = qs := by rw [← List.drop_drop, eq]; rfl
    have model : blocks h.val (stream (q::qs) rest) =
        if nul q then Mir.tail h.val (bytes q.val)
        else blocks (four h.val a.bv b.bv c.bv d.bv) (stream qs rest) := by
      rw [zeroTest q a b c d hv]
      simp only [stream, List.flatMap_cons, hv, List.cons_append, List.nil_append,
        bytes, List.map_cons, List.map_nil, blocks]
    unfold gnu_hash_blocks_loop
    rw [loop.eq_1, model]
    cases hz : nul q with
    | false =>
      have body : gnu_hash_blocks_loop.body rest ⟨s,i⟩ h = gnu_hash_loop0.body ⟨s,i⟩ h := by
        simp [nul] at hz
        have e := congrArg UScalar.val hz
        simp at e
        simp [gnu_hash_blocks_loop.body, gnu_hash_loop0.body, next, lift, e]
      apply WP.spec_bind (body.symm ▸ quad s i q qs h a b c d eq hv)
      rintro _ ⟨y,rfl,ey⟩
      have step := ih (i+1) y more
      rw [ey] at step
      exact step
    | true =>
      simp [nul] at hz
      have body : gnu_hash_blocks_loop.body rest ⟨s,i⟩ h =
          (do let z ← gnu_hash_tail h q.to_slice; ok (done z)) := by
        simp [gnu_hash_blocks_loop.body, next, lift, hz]
      simp [body]
      step with tailExact q.to_slice h
      simpa [Array.to_slice] using r_post

theorem grouped (s : Slice Std.U8) (h : Std.U32) :
    gnu_hash_blocks h s ⦃ r => r.val = blocks h.val (bytes s.val) ⦄ := by
  obtain ⟨qs,r,split,lt,parts⟩ := ofChunks s
  unfold gnu_hash_blocks
  simp only [split, bind_ok, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rw [← parts]
  exact cGroups qs 0 h qs.val rfl r lt

#print axioms plain

end Relr.Dynamic.Index.Extracted
