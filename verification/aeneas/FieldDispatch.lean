import FieldPolicy

/-! A unique-start table can be represented by ordinary first-match
lookup. Only the bounded window needs to agree with the concrete map.
The indexed path is never needed when there are duplicate starts. -/
open Aeneas Aeneas.Std Result overlap
namespace Wasm.Overlap

def fetch (rs : List Row) (i : Std.Usize) : Option Std.Usize :=
  (rs.find? (fun r => decide (r.1 = i))).map Prod.snd

theorem exactMap (rs : List Row) (unique : (rs.map Prod.fst).Nodup) : indexes rs (fetch rs) := by
  intro i n
  unfold fetch
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨a,b⟩ := r
    rw [List.map_cons,List.nodup_cons] at unique
    by_cases hit : a = i
    · subst a
      have no : (i,n) ∉ rs := fun h => unique.1 (List.mem_map.mpr ⟨_,h,rfl⟩)
      simp [no,eq_comm]
    · have ne := Ne.symm hit
      simpa [hit,ne] using ih unique.2

def route {F : Type} (fn : core.ops.function.Fn F Std.Usize (Option Std.Usize)) (f : F)
    (rs : List Row) (start stop rows keys : Std.Usize) : Result Bool := do
  let use ← use_index rows keys
  if use then indexed_overlap fn start stop f
  else ok (rs.any (hits start stop))

theorem dispatch {F : Type} (fn : core.ops.function.Fn F Std.Usize (Option Std.Usize)) (f : F)
    (rs : List Row) (start stop rows keys : Std.Usize)
    (n : rows.val = rs.length) (k : keys.val = (rs.map Prod.fst).dedup.length)
    (wellFormed : valid rs)
    (call : 128 < rs.length → (rs.map Prod.fst).Nodup →
      ∀ i : Std.Usize, start.val ≤ i.val + 9 → i.val < stop.val → fn.call f i = ok (fetch rs i)) :
    route fn f rs start stop rows keys = ok (rs.any (hits start stop)) := by
  rw [route,policy rs rows keys n k,bind_ok]
  by_cases ready : 128 < rs.length ∧ (rs.map Prod.fst).Nodup
  · rw [ite_eq_left (decide_eq_true ready)]
    exact indexed rs start stop (fetch rs) wellFormed (exactMap rs ready.2) fn f (call ready.1 ready.2)
  · rw [ite_eq_right (fun h => ready (of_decide_eq_true h))]

#print axioms exactMap
#print axioms dispatch
end Wasm.Overlap
