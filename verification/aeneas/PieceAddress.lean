import PieceSearch
import OverflowMode

/-! The one-past-the-end byte still refers to the last string piece.
Targets may coincide. The selected target keeps the input displacement. -/
open Aeneas Aeneas.Std Result pieces alloc.vec
namespace Wasm.Piece

def relocate (base : Std.U64) (e : Entry) (q : Std.U64) :=
  base.val + e.2.val + (q.val - e.1.val)

def address (pool : Pool) (p : Pieces) (q : Std.U64) : Option Nat :=
  if q.val ≤ p.size.val then
    (pick p q).bind fun e => pool.base.map fun b => relocate b e q
  else none

def fits (pool : Pool) (p : Pieces) :=
  ∀ b, pool.base = some b → ∀ e ∈ p.offsets.val, relocate b e p.size ≤ U64.max

private theorem plus {x y z : Std.U64} (op : x + y = ok z) :
    x + y = ok z ∧ lift (Std.U64.wrapping_add x y) = ok z :=
  ⟨op,congrArg ok (OverflowMode.add64 op).2⟩

private theorem minus {x y z : Std.U64} (op : x - y = ok z) :
    x - y = ok z ∧ lift (Std.U64.wrapping_sub x y) = ok z :=
  ⟨op,congrArg ok (OverflowMode.sub64 op).2⟩

theorem miss (s : Strings) (key : Key) (q : Std.U64) (ne : key ≠ s.index.key) :
    s.address key q = ok none := by
  rw [Strings.address,locate,ite_eq_right ne]
  simp [core.option.Try.branch,core.option.FromResidual.from_residual]

theorem selected (s : Strings) (p : Pieces) (pool : Pool) (q : Std.U64)
    (get : s.pieces.val[s.index.id.val]? = some p)
    (placement : s.pools.val[p.pool.val]? = some pool)
    (order : sorted p) (room : fits pool p) :
    ∃ v, s.address s.index.key q = ok v ∧ v.map UScalar.val = address pool p q := by
  have first := read s.pieces s.index.id get
  have second := read s.pools p.pool placement
  simp only [Strings.address,locate,↓reduceIte,bind_ok,core.option.Try.branch,first]
  by_cases within : q.val ≤ p.size.val
  · have good : ¬q > p.size := Nat.not_lt_of_ge within
    obtain ⟨n,run,prev⟩ := search p q order
    rw [ite_eq_right good,run,bind_ok,lift,bind_ok]
    cases eq : Std.Usize.checked_sub n 1#usize with
    | none =>
      rw [eq] at prev
      refine ⟨none,by simp [core.option.FromResidual.from_residual],?_⟩
      simp [address,within,show pick p q = none from prev]
    | some i =>
      rw [eq] at prev
      obtain ⟨⟨start,target⟩,atI,chosen,on⟩ := prev
      have atIndex := read p.offsets i atI
      simp only [bind_ok,atIndex,uncurry,second]
      cases placed : pool.base with
      | none => exact ⟨none,by simp [core.option.FromResidual.from_residual],by simp [address,within,chosen,placed]⟩
      | some b =>
        have le : start.val ≤ q.val := of_decide_eq_true on
        have limit : b.val + target.val + (p.size.val - start.val) ≤ U64.max :=
          room b placed _ (List.mem_of_getElem? atI)
        obtain ⟨a,add,av⟩ := Cut.returned (Std.U64.add_spec (x := b) (y := target) (by omega))
        obtain ⟨d,sub,dv,_⟩ := Cut.returned (Std.U64.sub_spec (x := q) (y := start) le)
        obtain ⟨v,finish,rv⟩ := Cut.returned (Std.U64.add_spec (x := a) (y := d) (by omega))
        refine ⟨some v,?_,by simp [address,within,chosen,placed,relocate,rv,av,dv]⟩
        simp [plus add,minus sub,plus finish]
  · have over : q > p.size := Nat.lt_of_not_ge within
    rw [ite_eq_left over]
    exact ⟨none,rfl,by simp [address,within]⟩

#print axioms miss
#print axioms selected
end Wasm.Piece
