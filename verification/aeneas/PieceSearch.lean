import Pieces
import WasmPrevious

/-! Resolve an arbitrary pool and piece index. The hash or dense
lookup is an input to this check, just as it was in the Kani harness. -/
open Aeneas Aeneas.Std Result pieces alloc.vec
namespace Wasm.Piece

abbrev Key := Std.Usize × Std.Usize
abbrev Entry := Std.U64 × Std.U64
def before (q : Std.U64) (e : Entry) := decide (e.1.val ≤ q.val)
def sorted (p : Pieces) := p.offsets.val.Pairwise (fun x y => x.1.val ≤ y.1.val)
def pick (p : Pieces) (q : Std.U64) := Cut.latest (before q) p.offsets.val

abbrev predicate := Strings.address.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool

theorem locate (db : PieceIndex) (key : Key) :
    db.get key = ok (if key = db.key then some db.id else none) := by
  by_cases left : key.1 = db.key.1 <;> simp [PieceIndex.get,core.tuple.PartialEqPair.eq,left,
    core.bool.Bool.then_some,Prod.ext_iff]

theorem read {T : Type} (xs : Vec T) (i : Std.Usize) {x : T} (hit : xs.val[i.val]? = some x) :
    Vec.index (core.slice.index.SliceIndexUsizeSlice T) xs i = ok x := by
  obtain ⟨valid,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  obtain ⟨_,run,rfl⟩ := Cut.returned (Vec.index_usize_spec xs i valid)
  exact run

theorem ordered (p : Pieces) (q : Std.U64) (order : sorted p) :
    Cut.monotone (before q) p.offsets.val := by
  apply List.Pairwise.imp _ order
  intro x y le h
  exact decide_eq_true (le.trans (of_decide_eq_true h))

theorem search (p : Pieces) (q : Std.U64) (order : sorted p) :
    ∃ n, core.slice.Slice.partition_point predicate p.offsets.deref q = ok n ∧
      match Std.Usize.checked_sub n 1#usize with
      | none => pick p q = none
      | some k => ∃ x, p.offsets.val[k.val]? = some x ∧ pick p q = some x ∧ before q x = true := by
  have ord := ordered p q order
  have eval : ∀ e, predicate.call_mut q e = ok (before q e,q) := by
    rintro ⟨i,v⟩
    simp [Strings.address.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool.call_mut,before]
  have view : p.offsets.deref.val = p.offsets.val := by simp [Vec.deref]
  obtain ⟨n,run,pos⟩ := Cut.partition predicate q (before q) p.offsets.deref (by rw [view]; exact ord) eval
  rw [view] at pos
  exact ⟨n,run,Cut.prior ord n pos⟩

#print axioms locate
#print axioms read
#print axioms ordered
#print axioms search
end Wasm.Piece
