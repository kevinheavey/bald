import TraceMove

/-! What Bald writes for one row of an input reads as that row. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceTable TraceStore TraceRow TraceMove
open SystemLink (Machine)
namespace TraceWrite
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

/-- The same bytes in two sections. -/
structure Alike (x y : Reader) (a c n : Nat) : Prop where
  order : x.big_endian = y.big_endian
  left : a+n ≤ (file x).size
  right : c+n ≤ (file y).size
  bytes : Stub.field x.bytes.val a n = Stub.field y.bytes.val c n

theorem field_part {l : List Std.U8} {p n i k : Nat} (h : i+k ≤ n) : Stub.field l (p+i) k = Stub.field (Stub.field l p n) i k := by
  unfold Stub.field
  rw [List.drop_take,List.drop_drop,List.take_take,Nat.min_eq_left (by omega)]

namespace Alike
variable {x y : Reader} {a c n : Nat}

theorem num (h : Alike x y a c n) {i k : Nat} (fit : i+k ≤ n) : TraceRead.num x (a+i) k = TraceRead.num y (c+i) k := by
  have := h.left; have := h.right
  rw [num_value (by omega),num_value (by omega),field_part fit,field_part fit,h.bytes,h.order]

theorem byte (h : Alike x y a c n) {i : Nat} (fit : i < n) : Relr.Elf.bytes (file x) (a+i) = Relr.Elf.bytes (file y) (c+i) := by
  rw [← num_one,← num_one]; exact h.num (by omega)
end Alike

/-- A row says the same at another place with the same bytes. -/
theorem reads_move {m : Machine} {x y : Reader} (order : m.format.big = x.big_endian) {version p q to_ from_ size count length : Nat} {form : List Nat}
    (sizes : Alike x y (p+sizeAt version) (q+sizeAt version) 4) (more : version = 2 → Alike x y (p+12) (q+12) 8)
    (steps : Alike x y to_ from_ (length+if version = 3 then 5 else 0)) (reads : Reads m (file y) version q from_ size count form length) :
    Reads m (file x) version p to_ size count form length := by
  have order' : m.format.big = y.big_endian := order.trans sizes.order
  obtain ⟨a1,a2,a3,w,wide,walk⟩ := reads
  refine ⟨?_,fun e => ?_,fun e => ?_,w,wide,fun stop room => ?_⟩
  · rw [← a1,read_num order,read_num order']; exact sizes.num (i := 0) (k := 4) (by omega)
  · obtain ⟨c,f⟩ := a2 e
    have like := more e
    constructor
    · rw [← c,read_num order,read_num order']; exact like.num (i := 0) (by omega)
    · rw [f]
      exact congrArg₂ (fun a b => [a,b]) (like.byte (i := 4) (by omega)).symm (like.byte (i := 5) (by omega)).symm
  · obtain ⟨c,f⟩ := a3 e
    rw [ite_eq_left e] at steps
    constructor
    · rw [← c,read_num order,read_num order']; exact steps.num (i := 0) (by omega)
    · rw [f,steps.byte (i := 2) (by omega),steps.byte (i := 3) (by omega),steps.byte (i := 4) (by omega)]
  · have long := walk _ (Nat.le_refl _)
    have := (steps_move (b' := file x) (stop' := stop) count _ (to_+if version = 3 then 5 else 0) _ long (fun i lt => ?_) (by omega)).2
    · rw [this]; congr 1; omega
    · have := steps.byte (i := (if version = 3 then 5 else 0)+i) (by omega)
      rw [← Nat.add_assoc,← Nat.add_assoc] at this; exact this

end TraceWrite
