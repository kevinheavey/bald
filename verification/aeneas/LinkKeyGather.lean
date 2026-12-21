import LinkKeyAccept
import LinkKeyIdentity

/-! Instantiate the generic occurrence lookup with cell identities.
The returned reference then names a concrete position in the byte
array, regardless of the value another worker might read there. -/
open Aeneas Aeneas.Std Result KeyNumbers
namespace LinkReference.Keys
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

structure Row where
  shard : Nat
  stamp : Stamp
  retained : Retained
  index : Std.Usize
  probe : Probe

def bank (n : Std.Usize) : Slice Nat :=
  Slice.from (List.range n.val) (by simp; scalar_tac)

def visit (n : Std.Usize) (r : Row) : Result (Option (Nat × Std.U32)) :=
  occurrence_key (BuiltinFnOnce ..) r.retained r.index (UScalar.cast .Usize r.stamp.length)
    (bank n) r.probe

def label (r : Row) (hit : Option (Nat × Std.U32)) : Label :=
  ⟨r.shard,match hit with
    | none => .extra r.stamp
    | some (_,k) => .key k⟩

def Label.cell (q : Label) : Option Nat :=
  match q.symbol with
  | .key k => some (k.val-1)
  | .extra _ => none

def Legal (n : Std.Usize) (q : Label) : Prop :=
  match q.symbol with
  | .key k => 0 < k.val ∧ k.val ≤ n.val ∧ k.val < 2^31
  | .extra _ => True

variable {r : Row} {n : Std.Usize} {i : Nat} {k : Std.U32}

theorem visited :
    visit n r = ok (some (i,k)) ↔
      0 < r.stamp.length.val ∧ candidate r.retained r.index r.probe = ok (UScalar.cast .Usize k) ∧
        0 < k.val ∧ k.val ≤ n.val ∧ k.val < 2^31 ∧ i = k.val-1 := by
  have values : (bank n).val = List.range n.val := by simp [bank]
  rw [visit,chosen,wide,values]
  constructor
  · rintro ⟨len,key,read,pos,small,atCell,same⟩
    have eq : key = UScalar.cast .Usize k := UScalar.eq_of_val_eq (by rw [wide,same])
    obtain ⟨inside,hit⟩ := List.getElem?_eq_some_iff.mp atCell
    change key.val - 1 < (List.range n.val).length at inside
    change (List.range n.val)[key.val-1] = i at hit
    rw [List.getElem_range] at hit
    rw [List.length_range] at inside
    exact ⟨len,by rw [read,eq],by omega,by omega,by omega,by omega⟩
  · rintro ⟨len,read,pos,inside,small,rfl⟩
    refine ⟨len,_,read,by rwa [wide],by rwa [wide],?_,(wide k).symm⟩
    rw [wide]
    exact List.getElem?_range (by omega)

def gather (n : Std.Usize) (xs : List Row) :=
  xs.mapM fun x => do
    let hit ← visit n x
    ok (label x hit)

theorem recorded {hit : Option (Nat × Std.U32)} (read : visit n r = ok hit) :
    (label r hit).cell = hit.map Prod.fst ∧ Legal n (label r hit) := by
  cases hit with
  | none => exact ⟨rfl,trivial⟩
  | some hit =>
    obtain ⟨i,k⟩ := hit
    obtain ⟨_,_,lo,hi,small,rfl⟩ := visited.mp read
    exact ⟨rfl,lo,hi,small⟩


/-- A successful collection consumes exactly one translated lookup per
row, in file order. The order in which workers mark cells is independent. -/
theorem gathered {xs : List Row} {qs : List Label} (read : gather n xs = ok qs) :
    qs.length = xs.length ∧ ∀ (i : Nat) x, xs[i]? = some x →
      ∃ hit, visit n x = ok hit ∧ qs[i]? = some (label x hit) := by
  induction xs generalizing qs with
  | nil =>
    have eq : [] = qs := Result.ok_injective read
    simp [← eq]
  | cons x xs ih =>
    simp only [gather,List.mapM_cons] at read
    cases call : visit n x with
    | vis _ _ => simp [call] at read
    | div => simp [call] at read
    | ret hit =>
      rw [call,bind_tc_ok,bind_tc_ok] at read
      rw [← gather] at read
      cases more : gather n xs with
      | vis _ _ => simp only [more,bind_tc_vis,vis_not_ok] at read
      | div => simp only [more,bind_tc_div,div_not_ok] at read
      | ret tail =>
        obtain ⟨len,rest⟩ := ih more
        rw [more,bind_tc_ok] at read
        have eq : label x hit :: tail = qs := Result.ok_injective read
        subst qs
        refine ⟨by simp [len],?_⟩
        intro i r atRow
        cases i with
        | zero =>
          cases Option.some.inj atRow
          exact ⟨hit,call,rfl⟩
        | succ j => exact rest j r atRow

theorem legal {xs : List Row} {qs : List Label} (read : gather n xs = ok qs) :
    ∀ q ∈ qs, Legal n q := by
  obtain ⟨len,rows⟩ := gathered read
  intro q h
  obtain ⟨j,pos,get⟩ := List.mem_iff_getElem.mp h
  have inside : j < xs.length := by omega
  obtain ⟨hit,visitOk,atLabel⟩ := rows j _ (List.getElem?_eq_getElem inside)
  rw [List.getElem?_eq_getElem pos,get] at atLabel
  rw [Option.some.inj atLabel]
  exact (recorded visitOk).2

end LinkReference.Keys
