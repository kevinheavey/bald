import LinkScatterStore
import LinkKeyExtra

/-! Replay the cursor increment and write in the ordinary no-wrap
scatter. An advance uses the old u32 cursor as a host index. The
initial cursors are the array returned by Rust's offset loop. -/
open Aeneas Aeneas.Std Result KeyNumbers
namespace LinkReference.Scatter
set_option maxHeartbeats 3100000

variable {α : Type}

def Positioned (shard : α → Nat) (xs seen : List α) (c : List Std.U32) :=
  ∀ i < 16, ∃ p : Std.U32, c[i]? = some p ∧ p.val = cursor shard xs seen i

/-- Each step records the bounds checks, checked addition and freshness
of the overwritten slot. A row can only write to its shard's cursor. -/
inductive Writes (shard : α → Nat) : List α → List Std.U32 → List (Option α) →
    List Std.U32 → List (Option α) → Prop
  | empty (c buf) : Writes shard [] c buf c buf
  | put {x xs c buf tail out} {p next : Std.U32} :
      c[shard x]? = some p → p + 1#u32 = ok next →
      buf[(UScalar.cast .Usize p).val]? = some none →
      Writes shard xs (c.set (shard x) next) (buf.set (UScalar.cast .Usize p).val (some x)) tail out →
      Writes shard (x :: xs) c buf tail out

variable {shard : α → Nat} {xs seen rest : List α} {x : α} {c : List Std.U32}
    {buf : List (Option α)}

theorem Positioned.advance (pos : Positioned shard xs seen c)
    (fit : xs.length < 2^32) (split : xs = seen ++ x :: rest) (small : shard x < 16) :
    ∃ p next : Std.U32, c[shard x]? = some p ∧ p + 1#u32 = ok next ∧
      (UScalar.cast .Usize p).val = cursor shard xs seen (shard x) ∧
      Positioned shard xs (seen ++ [x]) (c.set (shard x) next) := by
  obtain ⟨p,read,eq⟩ := pos _ small
  have live := (List.getElem?_eq_some_iff.mp read).1
  have room : p.val < xs.length := by rw [eq]; exact inside (room shard split)
  let next := Keys.narrow (p.val+1)
  have hv : next.val = p.val+1 := Keys.narrow_val (by omega)
  refine ⟨p,next,read,Keys.add hv.symm,(Keys.wide p).trans eq,?_⟩
  intro i lt
  by_cases same : shard x = i
  · subst i
    refine ⟨next,List.getElem?_set_self live,?_⟩
    rw [hv,eq,cursor,cursor,append,List.length_append]
    simp [bucket,Nat.add_assoc]
  · rw [List.getElem?_set_ne same]
    obtain ⟨v,hv,vp⟩ := pos i lt
    refine ⟨v,hv,?_⟩
    simp [vp,cursor,bucket,same]

theorem fill (fit : xs.length < 2^32) (bound : Bounded shard xs) (split : xs = seen ++ rest)
    (pos : Positioned shard xs seen c) (data : Stored shard xs seen buf) :
    ∃ tail out, Writes shard rest c buf tail out ∧ Positioned shard xs xs tail ∧ Stored shard xs xs out := by
  induction rest generalizing seen c buf with
  | nil =>
    rw [List.append_nil] at split
    subst seen
    exact ⟨c,buf,.empty ..,pos,data⟩
  | cons x rest ih =>
    have small : shard x < 16 := bound _ (by rw [split]; simp)
    obtain ⟨p,next,read,inc,eq,after⟩ := pos.advance fit split small
    have more : xs = (seen ++ [x]) ++ rest := by simp [split]
    obtain ⟨tail,out,run,last,full⟩ := ih more after (data.put split)
    refine ⟨tail,out,.put read inc ?_ ?_,last,full⟩
    · rw [eq]; exact data.unwritten split
    · rw [eq]; exact run

structure Scattered (shard : α → Nat) (xs : List α) (off : Offsets)
    (tail : List Std.U32) (out : List (Option α)) : Prop where
  starts : shard_offsets (counts shard xs) = ok off
  ranges : Complete shard xs off
  writes : Writes shard xs off.val (List.replicate xs.length none) tail out
  stops : ∀ i < 16, tail[i]? = off.val[i+1]?
  data : Stored shard xs xs out
  full : ∀ k < out.length, ∃ x, out[k]? = some (some x)

theorem scatter (fit : xs.length < 2^32) (bound : Bounded shard xs) :
    ∃ off tail out, Scattered shard xs off tail out := by
  obtain ⟨off,call,ranges⟩ := offsets shard xs fit
  have pos : Positioned shard xs [] off.val := by
    intro i hi
    obtain ⟨v,h,eq⟩ := ranges i (by omega)
    exact ⟨v,h,by simp [eq,cursor,bucket]⟩
  obtain ⟨tail,out,writes,last,full⟩ := fill fit bound (List.nil_append xs).symm pos (empty shard xs)
  refine ⟨off,tail,out,call,ranges,writes,?_,full,full.full bound⟩
  intro i hi
  obtain ⟨p,hp,eq⟩ := last i hi
  obtain ⟨q,hq,eq'⟩ := ranges (i+1) (by omega)
  rw [hp,hq,Option.some.injEq]
  exact UScalar.eq_of_val_eq (eq.trans ((step ..).symm.trans eq'.symm))

end LinkReference.Scatter
