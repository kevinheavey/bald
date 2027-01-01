import PatchWrite

/-! What a patch blob keeps of each section, and the writer's loop over the sections. -/
open Aeneas Aeneas.Std Result
namespace PatchSections
open CacheImage CacheFields CacheWrites CacheBytes CacheEncode PatchRows PatchTables PatchWrite bald_input_cache_fingerprint
set_option linter.unusedSimpArgs false

abbrev Section := bald_input_fingerprint.SecFp
abbrev Check := bald_input_fingerprint.SectionCheck

/-- Whether the size of a section with this check is stored. -/
def stores : Check → Bool | .Hashed => true | .Output => true | .Ignored => false | .Aggregate => false
def isHashed : Check → Bool | .Hashed => true | _ => false
def code : Check → Nat | .Hashed => 0 | .Output => 8 | .Ignored => 16 | .Aggregate => 32
def one (b : Bool) : Nat := if b then 1 else 0
/-- The flags of a section, before a job adds its marks. -/
def flagOf (s : Section) : Std.U8 := ⟨BitVec.ofNat 8 (one s.eligible + 2 * one s.pad + 4 * one s.relocated + code s.check)⟩

theorem flag_sized (s : Section) : sized (flagOf s) = stores s.check := by
  unfold flagOf; cases s.eligible <;> cases s.pad <;> cases s.relocated <;> cases s.check <;> rfl
theorem flag_hashed (s : Section) : hashed (flagOf s) = isHashed s.check := by
  unfold flagOf; cases s.eligible <;> cases s.pad <;> cases s.relocated <;> cases s.check <;> rfl
theorem flag_windowed (s : Section) : windowed (flagOf s) = s.relocated := by
  unfold flagOf; cases s.eligible <;> cases s.pad <;> cases h : s.relocated <;> cases s.check <;> rfl
theorem flag_known (s : Section) : Known (flagOf s) := by
  unfold flagOf Known
  cases s.eligible <;> cases s.pad <;> cases s.relocated <;> cases s.check <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr rfl))

def sizeOf (s : Section) : List Std.U32 := if stores s.check then [UScalar.cast .U32 s.body.len] else []
def hashOf (s : Section) : List Std.U64 := if isHashed s.check then [s.sechash] else []
def windowOf (s : Section) : List Std.U64 := if s.relocated then [s.winhash] else []

private theorem flag_run (s : Section) : ∃ x y z w : Std.U8, lift (UScalar.cast_fromBool .U8 s.eligible) = ok x ∧ UScalar.cast_fromBool .U8 s.pad <<< 1#i32 = ok y ∧
    lift (Std.U8.wrapping_shl (UScalar.cast_fromBool .U8 s.pad) (IScalar.hcast .U32 1#i32)) = ok y ∧ UScalar.cast_fromBool .U8 s.relocated <<< 2#i32 = ok z ∧
    lift (Std.U8.wrapping_shl (UScalar.cast_fromBool .U8 s.relocated) (IScalar.hcast .U32 2#i32)) = ok z ∧ check_bits s.check = ok w ∧ (x ||| y ||| z ||| w) = flagOf s := by
  unfold flagOf
  cases s.eligible <;> cases s.pad <;> cases s.relocated <;> cases s.check <;> exact ⟨_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem set_opt_some {α : Type} (x : α) : ∀ (l : List α) (i : Nat), l.set_opt i (some x) = l.set i x
  | [], _ => by simp
  | y :: l, 0 => by simp
  | y :: l, i + 1 => by simp [set_opt_some x l i]

/-- A byte in place. -/
theorem byte_mut (b : Slice Std.U8) (k : Std.Usize) (room : k.val < b.val.length) :
    ∃ v back, core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) b k = ok (some v,back) ∧ b.val[k.val]? = some v ∧
      ∀ x : Std.U8, (back (some x)).val = put b.val k.val [x] := by
  have lt : k.val < b.length := room
  refine ⟨b.val[k.val],b.set_opt k,?_,List.getElem?_eq_getElem room,fun x => ?_⟩
  · have at_ : b[k]? = some b.val[k.val] := List.getElem?_eq_getElem room
    simp only [core.slice.Slice.get_mut,core.slice.index.Usize.get_mut,at_]
  · obtain ⟨r,run,rv⟩ := set_byte b k x room
    obtain ⟨r',run',rv'⟩ := Straight.result (Slice.update_spec b k x room)
    have same : r = r' := by simpa using run.symm.trans run'
    rw [← rv,same,rv']
    apply List.ext_getElem?
    intro i
    simp only [Slice.set_opt_val_eq,Slice.set_val_eq]
    exact congrArg (·[i]?) (set_opt_some ..)

/-- A row that is there only for some sections. -/
theorem append_if (yes : Bool) (b : Slice Std.U8) (k : Std.Usize) (x : Slice Std.U8) (row : Bytes) (rv : row = if yes then x.val else []) (room : k.val + row.length ≤ b.val.length) :
    ∃ e m, (yes = true → append b k x = ok (.Ok (),e,m)) ∧ (yes = false → e = b ∧ m = k) ∧ m.val = k.val + row.length ∧ At e.val k.val row ∧
      Only (fun n => k.val ≤ n ∧ n < k.val + row.length) b.val e.val := by
  cases yes
  · simp only [Bool.false_eq_true,↓reduceIte] at rv
    subst rv
    exact ⟨b,k,by simp,fun _ => ⟨rfl,rfl⟩,by simp,⟨by simp [part,Stub.field],by simpa using room⟩,Only.refl _ _⟩
  · simp only [↓reduceIte] at rv
    subst rv
    obtain ⟨e,m,run,mv,here,new⟩ := append_ok b k x room
    exact ⟨e,m,fun _ => run,by simp,mv,here,new⟩

/-! ### The loop over the sections -/

def flagsOf (l : List Section) : Bytes := l.map flagOf
def sizesOf (l : List Section) : List Std.U32 := l.flatMap sizeOf
def hashesOf (l : List Section) : List Std.U64 := l.flatMap hashOf
def windowsOf (l : List Section) : List Std.U64 := l.flatMap windowOf

/-- The places of the four tables that this loop fills. -/
structure Spots where
  flag : Nat
  size : Nat
  hash : Nat
  window : Nat
def Filled (l : List Section) (p : Spots) (b e : Bytes) : Prop :=
  At e p.flag (flagsOf l) ∧ At e p.size (CacheGc.words4 (sizesOf l)) ∧ At e p.hash (CacheGc.words8 (hashesOf l)) ∧ At e p.window (CacheGc.words8 (windowsOf l)) ∧
    Only (fun n => (p.flag ≤ n ∧ n < p.flag + l.length) ∨ (p.size ≤ n ∧ n < p.size + 4 * (sizesOf l).length) ∨ (p.hash ≤ n ∧ n < p.hash + 8 * (hashesOf l).length) ∨
      (p.window ≤ n ∧ n < p.window + 8 * (windowsOf l).length)) b e

private theorem words4_append (a b : List Std.U32) : CacheGc.words4 (a ++ b) = CacheGc.words4 a ++ CacheGc.words4 b := by simp [CacheGc.words4]
private theorem words8_append (a b : List Std.U64) : CacheGc.words8 (a ++ b) = CacheGc.words8 a ++ CacheGc.words8 b := by simp [CacheGc.words8]

open core.iter.traits.iterator in
theorem sections_loop {i : core.slice.iter.Iter Section} {l : List Section} (items : (IteratorSliceIter Section).Yields i l) :
    ∀ (b : Slice Std.U8) (f s h w : Std.Usize), f.val + l.length ≤ s.val → s.val + 4 * (sizesOf l).length ≤ h.val → h.val + 8 * (hashesOf l).length ≤ w.val →
      w.val + 8 * (windowsOf l).length ≤ b.val.length →
      ∃ e, write_sections_loop i b f s h w = ok (.Ok (),e) ∧ Filled l ⟨f.val,s.val,h.val,w.val⟩ b.val e.val := by
  induction items with
  | nil stop =>
    intro b f s h w r1 r2 r3 r4
    have stop : core.slice.iter.IteratorSliceIter.next _ = _ := stop
    simp only [sizesOf,hashesOf,windowsOf,List.flatMap_nil,List.length_nil] at r1 r2 r3 r4
    refine ⟨b,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,Only.refl _ _⟩ <;> first
      | (simp [flagsOf,sizesOf,hashesOf,windowsOf,CacheGc.words4,CacheGc.words8,part,Stub.field]; done)
      | (simp only [flagsOf,sizesOf,hashesOf,windowsOf,CacheGc.words4,CacheGc.words8,List.flatMap_nil,List.map_nil,List.length_nil]; omega)
      | (rw [write_sections_loop,loop.eq_1]; unfold write_sections_loop.body; follow [↓known stop])
  | @cons i j x l step _ ih =>
    intro b f s h w r1 r2 r3 r4
    have step : core.slice.iter.IteratorSliceIter.next i = ok (some x,j) := step
    have ns : sizesOf (x :: l) = sizeOf x ++ sizesOf l := rfl
    have nh : hashesOf (x :: l) = hashOf x ++ hashesOf l := rfl
    have nw : windowsOf (x :: l) = windowOf x ++ windowsOf l := rfl
    have nf : flagsOf (x :: l) = [flagOf x] ++ flagsOf l := rfl
    have cap : b.val.length ≤ Std.Usize.max := b.property
    rw [ns,List.length_append] at r2; rw [nh,List.length_append] at r3; rw [nw,List.length_append] at r4; rw [List.length_cons] at r1
    obtain ⟨v,back,cut,_,set⟩ := byte_mut b f (by omega)
    obtain ⟨a1,a2,a3,a4,c1,c2,c2',c3,c3',c4,sum⟩ := flag_run x
    have b1v := set (flagOf x)
    generalize hb : back (some (flagOf x)) = b1 at b1v
    have f1 : At b1.val f.val [flagOf x] := by rw [b1v]; exact put_at _ _ _ (by simp only [List.length_singleton]; omega)
    have o1 : Only (fun n => f.val ≤ n ∧ n < f.val + 1) b.val b1.val := by rw [b1v]; exact put_only _ _ [flagOf x] (by simp only [List.length_singleton]; omega)
    have l1 := o1.1
    obtain ⟨f2,plus,wrap,fv⟩ := Straight.plusSize f 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have wrap : lift (Std.Usize.wrapping_add f 1#usize) = ok f2 := congrArg ok wrap
    simp only [UScalar.ofNatCore_val_eq] at fv
    obtain ⟨b2,s2,y2,n2,m2,h2,o2⟩ := append_if (stores x.check) b1 s (Std.Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 x.body.len))) (CacheGc.words4 (sizeOf x))
      (by unfold sizeOf; split <;> simp_all [CacheGc.words4,as_slice,le32]) (by rw [CacheGc.words4_length]; omega)
    have l2 := o2.1
    obtain ⟨b3,h3,y3,n3,m3,g3,o3⟩ := append_if (isHashed x.check) b2 h (Std.Array.to_slice (core.num.U64.to_le_bytes x.sechash)) (CacheGc.words8 (hashOf x))
      (by unfold hashOf; split <;> simp_all [CacheGc.words8,as_slice,le64]) (by rw [CacheGc.words8_length]; omega)
    have l3 := o3.1
    obtain ⟨b4,w4,y4,n4,m4,g4,o4⟩ := append_if x.relocated b3 w (Std.Array.to_slice (core.num.U64.to_le_bytes x.winhash)) (CacheGc.words8 (windowOf x))
      (by unfold windowOf; split <;> simp_all [CacheGc.words8,as_slice,le64]) (by rw [CacheGc.words8_length]; omega)
    have l4 := o4.1
    rw [CacheGc.words4_length] at m2 o2; rw [CacheGc.words8_length] at m3 o3 m4 o4
    obtain ⟨e,run,t1,t2,t3,t4,o5⟩ := ih b4 f2 s2 h3 w4 (by omega) (by omega) (by omega) (by omega)
    dsimp only at t1 t2 t3 t4 o5
    refine ⟨e,(round ?_).trans run,?_,?_,?_,?_,?_⟩
    · dsimp only
      unfold write_sections_loop.body
      have big : stores_size x.check = ok (stores x.check) := by cases x.check <;> rfl
      have same : bald_input_fingerprint.SectionCheck.Insts.CoreCmpPartialEqSectionCheck.eq x.check .Hashed = ok (isHashed x.check) := by
        unfold bald_input_fingerprint.SectionCheck.Insts.CoreCmpPartialEqSectionCheck.eq
        cases x.check <;> simp [isHashed,Discriminant.read_discriminant,bald_input_fingerprint.SectionCheck.read_discriminant]
      have skip : (ok () : Result Unit) = ok () := rfl
      rcases c : stores x.check with _ | _
      · obtain ⟨rfl,rfl⟩ := n2 c
        have z2 := skip
        rcases d : isHashed x.check with _ | _
        · obtain ⟨rfl,rfl⟩ := n3 d
          have z3 := skip
          rcases r : x.relocated with _ | _
          · obtain ⟨rfl,rfl⟩ := n4 r
            have z4 := skip
            simp only [c,d] at big same
            follow [↓known step,↓known c1,↓known c2,↓known c2',↓known c3,↓known c3',↓known c4,↓known cut,↓known (allow_some v),↓known (pass_ok v),sum,hb,↓known plus,↓known wrap,↓known big,↓known same,↓reduceIte,
              Bool.false_eq_true,r,↓known z2,↓known z3,↓known z4,↓known (some_try ())]
          · have z4 := y4 r
            simp only [c,d] at big same
            follow [↓known step,↓known c1,↓known c2,↓known c2',↓known c3,↓known c3',↓known c4,↓known cut,↓known (allow_some v),↓known (pass_ok v),sum,hb,↓known plus,↓known wrap,↓known big,↓known same,↓reduceIte,
              Bool.false_eq_true,r,↓known z2,↓known z3,↓known z4,↓known (some_try ())]
        · exfalso; revert c d; cases x.check <;> simp [stores,isHashed]
      · have z2 := y2 c
        rcases d : isHashed x.check with _ | _
        · obtain ⟨rfl,rfl⟩ := n3 d
          have z3 := skip
          rcases r : x.relocated with _ | _
          · obtain ⟨rfl,rfl⟩ := n4 r
            have z4 := skip
            simp only [c,d] at big same
            follow [↓known step,↓known c1,↓known c2,↓known c2',↓known c3,↓known c3',↓known c4,↓known cut,↓known (allow_some v),↓known (pass_ok v),sum,hb,↓known plus,↓known wrap,↓known big,↓known same,↓reduceIte,
              Bool.false_eq_true,r,↓known z2,↓known z3,↓known z4,↓known (some_try ())]
          · have z4 := y4 r
            simp only [c,d] at big same
            follow [↓known step,↓known c1,↓known c2,↓known c2',↓known c3,↓known c3',↓known c4,↓known cut,↓known (allow_some v),↓known (pass_ok v),sum,hb,↓known plus,↓known wrap,↓known big,↓known same,↓reduceIte,
              Bool.false_eq_true,r,↓known z2,↓known z3,↓known z4,↓known (some_try ())]
        · have z3 := y3 d
          rcases r : x.relocated with _ | _
          · obtain ⟨rfl,rfl⟩ := n4 r
            have z4 := skip
            simp only [c,d] at big same
            follow [↓known step,↓known c1,↓known c2,↓known c2',↓known c3,↓known c3',↓known c4,↓known cut,↓known (allow_some v),↓known (pass_ok v),sum,hb,↓known plus,↓known wrap,↓known big,↓known same,↓reduceIte,
              Bool.false_eq_true,r,↓known z2,↓known z3,↓known z4,↓known (some_try ())]
          · have z4 := y4 r
            simp only [c,d] at big same
            follow [↓known step,↓known c1,↓known c2,↓known c2',↓known c3,↓known c3',↓known c4,↓known cut,↓known (allow_some v),↓known (pass_ok v),sum,hb,↓known plus,↓known wrap,↓known big,↓known same,↓reduceIte,
              Bool.false_eq_true,r,↓known z2,↓known z3,↓known z4,↓known (some_try ())]
    · dsimp only; rw [nf,at_append]
      refine ⟨o5.at (o4.at (o3.at (o2.at f1 ?_) ?_) ?_) ?_,by rw [List.length_singleton,← fv]; exact t1⟩ <;> (intro n lo hi; simp only [List.length_singleton] at hi; omega)
    · dsimp only; rw [ns,words4_append,at_append,CacheGc.words4_length]
      refine ⟨o5.at (o4.at (o3.at h2 ?_) ?_) ?_,by rw [← m2]; exact t2⟩ <;> (intro n lo hi; rw [CacheGc.words4_length] at hi; omega)
    · dsimp only; rw [nh,words8_append,at_append,CacheGc.words8_length]
      refine ⟨o5.at (o4.at g3 ?_) ?_,by rw [← m3]; exact t3⟩ <;> (intro n lo hi; rw [CacheGc.words8_length] at hi; omega)
    · dsimp only; rw [nw,words8_append,at_append,CacheGc.words8_length]
      refine ⟨o5.at g4 ?_,by rw [← m4]; exact t4⟩
      intro n lo hi; rw [CacheGc.words8_length] at hi; omega
    · dsimp only
      rw [ns,nh,nw,List.length_append,List.length_append,List.length_append,List.length_cons]
      exact ((((o1.more fun n => by omega).trans (o2.more fun n => by omega)).trans (o3.more fun n => by omega)).trans (o4.more fun n => by omega)).trans (o5.more fun n => by omega)

#print axioms sections_loop
