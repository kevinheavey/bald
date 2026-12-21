import LinkScatterWalk
import LinkScatterCounts

/-! Read the exact slice traversed by a shard in the next phase.
The bounds and initialization checks cannot fail, even on an empty
bucket or an empty file. -/
open Aeneas Aeneas.Std Result KeyNumbers
namespace LinkReference.Scatter
set_option maxHeartbeats 2900000

variable {α : Type}

structure File (α : Type) where
  off : Offsets
  tail : List Std.U32
  buf : List (Option α)

structure Sorted (shard : α → Nat) (xs : List α) (f : File α) : Prop extends
    Scattered shard xs f.off f.tail f.buf where
  counted : tally shard xs = ok (counts shard xs)

private def requireRow (x : Option α) : Result α :=
  match x with
  | some a => ok a
  | none => fail .panic

def File.range (f : File α) (i : Nat) : Result (List α) :=
  match f.off.val[i]?, f.off.val[i+1]? with
  | some a, some b =>
    let start := (UScalar.cast .Usize a).val
    let stop := (UScalar.cast .Usize b).val
    if start ≤ stop ∧ stop ≤ f.buf.length then
      ((f.buf.drop start).take (stop - start)).mapM requireRow
    else fail .arrayOutOfBounds
  | _, _ => fail .arrayOutOfBounds

variable {shard : α → Nat} {xs : List α} {f : File α} {i : Nat}

private theorem unwrap (xs : List α) :
    (xs.map some).mapM requireRow = ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons,requireRow,bind_tc_ok,ih,bind_tc_ok]
    rfl

theorem Sorted.range (h : Sorted shard xs f) (lt : i < 16) :
    f.range i = ok (bucket shard xs i) := by
  obtain ⟨a,left,lo⟩ := h.ranges i (by omega)
  obtain ⟨b,right,hi⟩ := h.ranges (i+1) (by omega)
  have le := ordered shard xs (show i ≤ i+1 by omega)
  have endAt := (offset_le shard xs (i+1)).trans_eq h.data.1.symm
  simp only [File.range,left,right,Keys.wide,lo,hi,ite_eq_left (And.intro le endAt),h.data.read,unwrap]

theorem sorted (fit : xs.length < 2^32) (bound : Bounded shard xs) :
    ∃ f, Sorted shard xs f := by
  obtain ⟨off,tail,out,h⟩ := scatter fit bound
  exact ⟨⟨off,tail,out⟩,h,tallied fit bound⟩

def gatherFiles (fs : List (File α)) (i : Nat) : Result (List α) := do
  let parts ← fs.mapM fun f => f.range i
  ok parts.flatten

theorem by_file (xss : List (List α))
    (fit : ∀ xs ∈ xss, xs.length < 2^32) (bound : Bounded shard xss.flatten) :
    ∃ fs, List.Forall₂ (Sorted shard) xss fs ∧
      ∀ i < 16, gatherFiles fs i = ok (bucket shard xss.flatten i) := by
  suffices ∃ fs, List.Forall₂ (Sorted shard) xss fs ∧
      ∀ i < 16, ∃ parts : List (List α), fs.mapM (fun f => f.range i) = ok parts ∧
        parts.flatten = bucket shard xss.flatten i by
    obtain ⟨fs,rows,read⟩ := this
    refine ⟨fs,rows,?_⟩
    intro i hi
    obtain ⟨parts,call,result⟩ := read i hi
    rw [gatherFiles,call,bind_ok,result]
  induction xss with
  | nil => exact ⟨[],.nil,fun _ _ => ⟨[],rfl,rfl⟩⟩
  | cons xs xss ih =>
    rw [List.flatten_cons] at bound
    obtain ⟨small,rest⟩ := List.forall_mem_cons.mp fit
    obtain ⟨head,more⟩ := List.forall_mem_append.mp bound
    obtain ⟨f,h⟩ := sorted small head
    obtain ⟨fs,hs,reads⟩ := ih rest more
    refine ⟨f :: fs,.cons h hs,?_⟩
    intro i lt
    obtain ⟨parts,call,result⟩ := reads i lt
    refine ⟨bucket shard xs i :: parts,?_,?_⟩
    · rw [List.mapM_cons,h.range lt,bind_tc_ok,call,bind_tc_ok]
      rfl
    · rw [List.flatten_cons,result,List.flatten_cons,append]

end LinkReference.Scatter
