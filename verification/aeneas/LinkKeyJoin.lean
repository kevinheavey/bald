import LinkKeyPrepare

/-! The original key order is partitioned on word boundaries. Joining
the two rebased slices from each shard restores every window at its
original offset, including empty windows. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
set_option maxHeartbeats 4000000

def Consecutive : Nat → List Shard → Prop
  | _, [] => True
  | start, s :: ss => s.origin = start ∧ Consecutive (start + s.groups.val.length) ss

def wordCount (ss : List Shard) := (ss.map (fun s => s.groups.val.length)).sum

def owning (r : ShardCounts) := r.2.2.shard

abbrev Arrays := List Std.U32 × List Std.U64

def prepend (p : Table) (a : Arrays) : Arrays := (p.bases.val ++ a.1,p.words.val ++ a.2)

def join : List ShardCounts → List Std.U32 → Result Arrays
  | [], [] => ok ([],[])
  | r :: rs, b :: bs => do
    let p ← finish r.2.2 b
    let a ← join rs bs
    ok (prepend p a)
  | _, _ => fail .panic

structure Segment (t : Table) (start : Nat) (a : Arrays) : Prop where
  bases : ∀ i, i < a.1.length → t.bases.val[start+i]? = a.1[i]?
  words : ∀ i, i < a.2.length → t.words.val[start+i]? = a.2[i]?

variable {t : Table} {p : Table} {start : Nat} {a : Arrays}

theorem Segment.head (v : Segment t start (prepend p a)) : Window t start p := by
  constructor
  · intro i lt
    rw [v.bases i (by simp [prepend]; omega)]
    exact List.getElem?_append_left lt
  · intro i lt
    rw [v.words i (by simp [prepend]; omega)]
    exact List.getElem?_append_left lt

theorem Segment.tail (v : Segment t start (prepend p a)) {n : Nat}
    (bl : p.bases.val.length = n) (wl : p.words.val.length = n) : Segment t (start+n) a := by
  constructor
  · intro i lt
    rw [Nat.add_assoc,← bl,v.bases _ (by simp [prepend,lt])]
    simp [prepend,List.getElem?_append_right]
  · intro i lt
    rw [Nat.add_assoc,← wl,v.words _ (by simp [prepend,lt])]
    simp [prepend,List.getElem?_append_right]

def Usable (rs : List ShardCounts) (bs : List Std.U32) :=
  ∀ (i : Nat) r b, rs[i]? = some r → bs[i]? = some b → Prepared r ∧ b.val + width r < 2^32

def InPlace (rs : List ShardCounts) (bs : List Std.U32) (t : Table) :=
  ∀ (i : Nat) r b, rs[i]? = some r → bs[i]? = some b → (owning r).Installed b t

theorem joined {rs : List ShardCounts} {bs : List Std.U32}
    (layout : Consecutive start (rs.map owning)) (len : bs.length = rs.length) (ready : Usable rs bs) :
    ∃ a, join rs bs = ok a ∧ a.1.length = wordCount (rs.map owning) ∧
      a.2.length = wordCount (rs.map owning) ∧
      ∀ t, Segment t start a → InPlace rs bs t := by
  induction rs generalizing start bs with
  | nil =>
    have empty : bs = [] := List.eq_nil_of_length_eq_zero len
    subst bs
    exact ⟨([],[]),rfl,rfl,rfl,by simp [InPlace]⟩
  | cons r rs ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      obtain ⟨built,fit⟩ := ready 0 r b rfl rfl
      obtain ⟨p,call,values⟩ := built.rebased b fit
      have bl : p.bases.val.length = (owning r).groups.val.length := values.bases
      have wl : p.words.val.length = (owning r).groups.val.length := values.words
      have good : Usable rs bs := fun i v k hi hk => ready (i+1) v k hi hk
      rw [List.map_cons,Consecutive] at layout
      obtain ⟨out,run,lb,lw,view⟩ := ih layout.2 (by simpa using len) good
      refine ⟨prepend p out,?_,?_,?_,?_⟩
      · rw [join,call,bind_ok,run,bind_ok]
      · change (p.bases.val ++ out.1).length = _
        rw [List.length_append,bl,lb]
        simp [wordCount]
      · change (p.words.val ++ out.2).length = _
        rw [List.length_append,wl,lw]
        simp [wordCount]
      · intro t all i v k hi hk
        cases i with
        | zero =>
          simp at hi hk
          subst v k
          rw [built.width_eq] at fit
          exact ⟨fit,p,values,by rw [layout.1]; exact all.head⟩
        | succ i => exact view t (all.tail bl wl) i v k hi hk

end LinkReference.Keys
