import PatchJobs

/-! The relocation records that a patch blob keeps for its loaded sections, and the two tables that say where they are. -/
open Aeneas Aeneas.Std Result
namespace PatchSnapshots
open CacheImage CacheFields CacheWrites CacheEncode PatchRows PatchTables PatchWrite PatchSections bald_input_cache_fingerprint
set_option linter.unusedSimpArgs false

/-- A section's records are kept when it is one that a patch can place and is loaded. -/
def keeps (s : Section) : Bool := s.eligible && s.alloc
/-- Relocation records are a place in the object, or were decoded from its compact form. -/
def content (data : Bytes) : bald_input_fingerprint.RelaRecords → Bytes
  | .File span => part data span.offset.val span.len.val
  | .Decoded bytes => bytes.val
/-- The records to keep of a section, out of its object's bytes. -/
def kept (data : Slice Std.U8) (s : Section) : Option Bytes := if keeps s then s.rela.map (content data.val) else none
/-- The records are inside of the object. -/
def Readable (data : Slice Std.U8) (s : Section) : Prop := ∀ span, s.rela = some (.File span) → keeps s = true → span.offset.val + span.len.val ≤ data.val.length

theorem range_get (s : Slice Std.U8) (a b : Std.Usize) (order : a.val ≤ b.val) (room : b.val ≤ s.val.length) :
    ∃ t, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨a,b⟩ = ok (some t) ∧ t.val = part s.val a.val (b.val - a.val) := by
  obtain ⟨o,run,spec⟩ := get_exact s a b
  rw [ite_eq_left ⟨order,room⟩] at spec
  obtain ⟨t,rfl,tv⟩ := spec
  exact ⟨t,run,tv⟩
theorem content_ok (data : Slice Std.U8) (r : bald_input_fingerprint.RelaRecords) (can : ∀ span, r = .File span → span.offset.val + span.len.val ≤ data.val.length) :
    ∃ v, bald_input_fingerprint.RelaRecords.bytes r data = ok (some v) ∧ v.val = content data.val r := by
  cases r with
  | Decoded bytes => exact ⟨alloc.vec.Vec.deref bytes,rfl,by simp [content,alloc.vec.Vec.deref]⟩
  | File span =>
    have cap : data.val.length ≤ Std.Usize.max := data.property
    have room := can span rfl
    obtain ⟨m,sum,mv⟩ := add_ok span.offset span.len (by omega)
    have sum : lift (Std.Usize.checked_add span.offset span.len) = ok (some m) := congrArg ok sum
    obtain ⟨v,cut,vv⟩ := range_get data span.offset m (by omega) (by omega)
    refine ⟨v,?_,by rw [vv,mv,Nat.add_sub_cancel_left]; rfl⟩
    unfold bald_input_fingerprint.RelaRecords.bytes
    follow [↓known sum,↓known (some_try m)]
    exact cut

def word (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩
theorem word_val {n : Nat} (h : n ≤ Std.U32.max) : (word n).val = n := by
  change (BitVec.ofNat 32 n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by scalar_tac)
theorem word_cast (v : Std.Usize) (h : v.val ≤ Std.U32.max) : (UScalar.cast .U32 v : Std.U32) = word v.val :=
  UScalar.eq_of_val_eq (by rw [word_val h]; exact cast32 h)

/-- A place outside of the object gives none. -/
theorem outside (data : Slice Std.U8) (span : bald_input_fingerprint.FileSpan) (far : ¬ span.offset.val + span.len.val ≤ data.val.length) :
    bald_input_fingerprint.RelaRecords.bytes (.File span) data = ok none := by
  unfold bald_input_fingerprint.RelaRecords.bytes
  cases sum : Std.Usize.checked_add span.offset span.len with
  | none =>
    have sum : lift (Std.Usize.checked_add span.offset span.len) = ok none := congrArg ok sum
    follow [↓known sum]
  | some m =>
    have mv := Std.Usize.checked_add_bv_spec span.offset span.len
    rw [sum] at mv
    have mv := mv.2.1
    have sum : lift (Std.Usize.checked_add span.offset span.len) = ok (some m) := congrArg ok sum
    obtain ⟨o,run,spec⟩ := get_exact data span.offset m
    rw [ite_eq_right (by omega)] at spec
    subst spec
    follow [↓known sum,↓known (some_try m)]
    exact run

/-- Records from `p` on, each at a multiple of eight: the places, the lengths, the end, and that the bytes are there. -/
def starts : Nat → List (Option Bytes) → List Std.U32
  | _, [] => []
  | p, none :: l => word 0 :: starts p l
  | p, some x :: l => word p :: starts (up (p + x.length)) l
def lens : List (Option Bytes) → List Std.U32 := List.map fun x => word ((x.map List.length).getD 0)
def finish : Nat → List (Option Bytes) → Nat
  | p, [] => p
  | p, none :: l => finish p l
  | p, some x :: l => finish (up (p + x.length)) l
def Saved (d : Bytes) : Nat → List (Option Bytes) → Prop
  | _, [] => True
  | p, none :: l => Saved d p l
  | p, some x :: l => At d p x ∧ Saved d (up (p + x.length)) l

theorem starts_length : ∀ (l : List (Option Bytes)) (p : Nat), (starts p l).length = l.length
  | [], _ => rfl
  | none :: l, p => by simp only [starts,List.length_cons,starts_length l]
  | some x :: l, p => by simp only [starts,List.length_cons,starts_length l]
theorem lens_length (l : List (Option Bytes)) : (lens l).length = l.length := by simp [lens]
theorem finish_le : ∀ (l : List (Option Bytes)) (p : Nat), p ≤ finish p l
  | [], _ => Nat.le_refl _
  | none :: l, p => finish_le l p
  | some x :: l, p => by have := finish_le l (up (p + x.length)); have := up_le (p + x.length); simp only [finish]; omega
theorem Saved.still {P : Nat → Prop} {d e : Bytes} (x : Only P d e) : ∀ (l : List (Option Bytes)) (p : Nat), (∀ n, p ≤ n → n < finish p l → ¬ P n) → Saved d p l → Saved e p l
  | [], _, _, _ => trivial
  | none :: l, p, no, h => Saved.still x l p no h
  | some r :: l, p, no, h => by
    have a := finish_le l (up (p + r.length)); have b := up_le (p + r.length)
    exact ⟨x.at h.1 fun n lo hi => no n lo (by simp only [finish]; omega),Saved.still x l _ (fun n lo hi => no n (by omega) hi) h.2⟩

theorem up_ok (k : Std.Usize) (room : up k.val ≤ Std.Usize.max) : ∃ n, Std.Usize.checked_next_multiple_of k 8#usize = some n ∧ n.val = up k.val := by
  have spec := UScalar.checked_next_multiple_of_spec k 8#usize
  have same : UScalar.roundUp k.val (8#usize : Std.Usize).val = up k.val := by simp [UScalar.roundUp,up,Nat.mul_comm]
  rw [same] at spec
  cases e : UScalar.checked_next_multiple_of k 8#usize with
  | none =>
    rw [e] at spec
    rcases spec with spec | spec
    · simp at spec
    · have : UScalar.max .Usize = Std.Usize.max := by simp [UScalar.max,Std.Usize.max,Std.Usize.numBits]
      omega
  | some n =>
    rw [e] at spec
    exact ⟨n,e,spec.2⟩

theorem asked (s : Section) : snapshotted s = ok (keeps s) := by unfold snapshotted keeps; cases s.eligible <;> rfl

/-- The records of one section. -/
theorem snapshot_ok (data b : Slice Std.U8) (p : Std.Usize) (s : Section) (can : Readable data s) (small : finish p.val [kept data s] ≤ Std.U32.max) (room : finish p.val [kept data s] ≤ b.val.length) :
    ∃ e q o n, write_snapshot b p s data = ok (some (o,n),e,q) ∧ q.val = finish p.val [kept data s] ∧ [o] = starts p.val [kept data s] ∧ [n] = lens [kept data s] ∧
      Saved e.val p.val [kept data s] ∧ Only (fun n => p.val ≤ n ∧ n < finish p.val [kept data s]) b.val e.val := by
  have cap : b.val.length ≤ Std.Usize.max := b.property
  have zero : write_snapshot b p s data = ok (some (0#u32,0#u32),b,p) → write_snapshot b p s data = ok (some (word 0,word ((Option.map List.length (none : Option Bytes)).getD 0)),b,p) := id
  rcases r : s.rela with _ | r'
  · have k : kept data s = none := by unfold kept; rw [r]; split <;> rfl
    rw [k]
    exact ⟨b,p,_,_,zero (by unfold write_snapshot; simp only [r]),rfl,rfl,rfl,trivial,Only.refl _ _⟩
  · rcases c : keeps s with _ | _
    · have k : kept data s = none := by unfold kept; simp [c]
      rw [k]
      have ask := asked s
      rw [c] at ask
      exact ⟨b,p,_,_,zero (by unfold write_snapshot; follow [r,↓known ask,Bool.false_eq_true,↓reduceIte]),rfl,rfl,rfl,trivial,Only.refl _ _⟩
    · obtain ⟨v,got,vv⟩ := content_ok data r' fun span is => can span (r.trans (congrArg some is)) c
      have k : kept data s = some v.val := by unfold kept; rw [r]; simp [c,vv]
      rw [k] at small room ⊢
      have ask := asked s
      rw [c] at ask
      simp only [finish] at small room ⊢
      have rise := up_le (p.val + v.val.length)
      obtain ⟨e,m,run,mv,here,new⟩ := append_ok b p v (by omega)
      obtain ⟨q,next,qv⟩ := up_ok m (by rw [mv]; omega)
      have next : lift (Std.Usize.checked_next_multiple_of m 8#usize) = ok (some q) := congrArg ok next
      rw [mv] at qv
      refine ⟨e,q,UScalar.cast .U32 p,UScalar.cast .U32 v.len,?_,qv,?_,?_,⟨here,trivial⟩,new.more fun n => by omega⟩
      · unfold write_snapshot
        follow [r,↓known ask,↓reduceIte,↓known got,↓known (some_try v),↓known run,↓known (some_try ()),↓known next,↓known (some_try q)]
      · simp only [starts]; rw [word_cast p (by omega)]
      · simp only [lens,List.map_cons,List.map_nil,Option.map_some,Option.getD_some]
        rw [word_cast v.len (by simp only [Slice.len_val]; change v.val.length ≤ _; omega)]
        simp

theorem starts_cons (x : Option Bytes) (l : List (Option Bytes)) (p : Nat) : starts p (x :: l) = starts p [x] ++ starts (finish p [x]) l := by cases x <;> rfl
theorem finish_cons (x : Option Bytes) (l : List (Option Bytes)) (p : Nat) : finish p (x :: l) = finish (finish p [x]) l := by cases x <;> rfl
theorem saved_cons (d : Bytes) (x : Option Bytes) (l : List (Option Bytes)) (p : Nat) : Saved d p (x :: l) ↔ Saved d p [x] ∧ Saved d (finish p [x]) l := by
  cases x <;> simp [Saved,finish]
private theorem words4_append (a b : List Std.U32) : CacheGc.words4 (a ++ b) = CacheGc.words4 a ++ CacheGc.words4 b := by simp [CacheGc.words4]
private theorem words4_one (a : Std.U32) : CacheGc.words4 [a] = le32 a := by simp [CacheGc.words4]

open core.iter.traits.iterator in
theorem snapshots_loop_written (data : Slice Std.U8) {i : core.slice.iter.Iter Section} {l : List Section} (items : (IteratorSliceIter Section).Yields i l) :
    ∀ (b : Slice Std.U8) (p o n : Std.Usize), o.val + 4 * l.length ≤ n.val → n.val + 4 * l.length ≤ p.val → finish p.val (l.map (kept data)) ≤ b.val.length →
      finish p.val (l.map (kept data)) ≤ Std.U32.max → (∀ s ∈ l, Readable data s) →
      ∃ e q, write_snapshots_loop i b data p o n = ok (some q,e) ∧ q.val = finish p.val (l.map (kept data)) ∧ At e.val o.val (CacheGc.words4 (starts p.val (l.map (kept data)))) ∧
        At e.val n.val (CacheGc.words4 (lens (l.map (kept data)))) ∧ Saved e.val p.val (l.map (kept data)) ∧
        Only (fun k => (o.val ≤ k ∧ k < o.val + 4 * l.length) ∨ (n.val ≤ k ∧ k < n.val + 4 * l.length) ∨ (p.val ≤ k ∧ k < finish p.val (l.map (kept data)))) b.val e.val := by
  induction items with
  | nil stop =>
    intro b p o n r1 r2 r3 r4 can
    have stop : core.slice.iter.IteratorSliceIter.next _ = _ := stop
    simp only [List.map_nil,finish,List.length_nil] at r1 r2 r3 r4 ⊢
    refine ⟨b,p,?_,rfl,⟨by simp [starts,CacheGc.words4,part,Stub.field],by simp only [starts,CacheGc.words4,List.flatMap_nil,List.length_nil]; omega⟩,
      ⟨by simp [lens,CacheGc.words4,part,Stub.field],by simp only [lens,CacheGc.words4,List.map_nil,List.flatMap_nil,List.length_nil]; omega⟩,trivial,Only.refl _ _⟩
    rw [write_snapshots_loop,loop.eq_1]; unfold write_snapshots_loop.body; follow [↓known stop]
  | @cons i j x l step _ ih =>
    intro b p o n r1 r2 r3 r4 can
    have step : core.slice.iter.IteratorSliceIter.next i = ok (some x,j) := step
    simp only [List.map_cons,List.length_cons] at r1 r2 r3 r4 ⊢
    rw [finish_cons] at r3 r4 ⊢
    have g1 := finish_le [kept data x] p.val
    have g2 := finish_le (l.map (kept data)) (finish p.val [kept data x])
    obtain ⟨b1,p1,wo,wn,run1,pv,sv,nv,s1,o1⟩ := snapshot_ok data b p x (can x (List.mem_cons_self ..)) (by omega) (by omega)
    have l1 := o1.1
    have e1 : (Std.Array.to_slice (core.num.U32.to_le_bytes wo)).val = le32 wo := as_slice _
    obtain ⟨b2,o',run2,ov,h2,o2⟩ := append_ok b1 o (Std.Array.to_slice (core.num.U32.to_le_bytes wo)) (by rw [e1,le32_length]; omega)
    rw [e1] at ov h2 o2
    have l2 := o2.1
    have e2 : (Std.Array.to_slice (core.num.U32.to_le_bytes wn)).val = le32 wn := as_slice _
    obtain ⟨b3,n',run3,nv',h3,o3⟩ := append_ok b2 n (Std.Array.to_slice (core.num.U32.to_le_bytes wn)) (by rw [e2,le32_length]; omega)
    rw [e2] at nv' h3 o3
    have l3 := o3.1
    rw [le32_length] at ov nv' o2 o3
    rw [← pv] at r3 r4 g2 ⊢
    obtain ⟨e,q,run,qv,t1,t2,t3,o4⟩ := ih b3 p1 o' n' (by omega) (by omega) (by omega) (by omega) fun s mem => can s (List.mem_cons_of_mem _ mem)
    refine ⟨e,q,(round ?_).trans run,qv,?_,?_,?_,?_⟩
    · dsimp only
      unfold write_snapshots_loop.body
      follow [↓known step,↓known run1,↓known (some_try (wo,wn)),↓known run2,↓known run3,↓known (some_try ())]
    · rw [starts_cons,← sv,← pv,words4_append,words4_one,at_append,le32_length,← ov]
      refine ⟨o4.at (o3.at h2 ?_) ?_,t1⟩ <;> (intro k lo hi; rw [le32_length] at hi; omega)
    · have cut : lens (kept data x :: l.map (kept data)) = lens [kept data x] ++ lens (l.map (kept data)) := rfl
      rw [cut,← nv,words4_append,words4_one,at_append,le32_length,← nv']
      refine ⟨o4.at h3 ?_,t2⟩
      intro k lo hi; rw [le32_length] at hi; omega
    · rw [saved_cons,← pv]
      refine ⟨?_,t3⟩
      refine Saved.still o4 _ _ (fun k lo hi => ?_) (Saved.still o3 _ _ (fun k lo hi => ?_) (Saved.still o2 _ _ (fun k lo hi => ?_) s1)) <;> omega
    · exact (o1.more fun n => by omega).trans ((o2.more fun n => by omega).trans ((o3.more fun n => by omega).trans (o4.more fun n => by omega)))

#print axioms snapshots_loop_written
