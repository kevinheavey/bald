import PeLinkTablesRead

/-! Write the exception directory, which leads from code to its unwind
records. -/
namespace PeLink.Tables
open CoreLink Memory

/-- Whether a row can be written. A packed ARM64 row states its own length. -/
def _root_.PeLink.Unwind.valid (machine : Machine) (r : Unwind) : Bool :=
  r.start < 2^32 && r.data < 2^32 && match machine with
  | .x64 => r.stop < 2^32 && r.data%4 = 0 && !r.packed
  | .arm64 =>
    if r.packed then
      (r.data%4 = 1 || r.data%4 = 2) && r.stop = r.start+r.data/4%2048*4
    else r.data%4 = 0
  | .i386 => false

def unwindBytes (machine : Machine) (r : Unwind) : List UInt8 :=
  match machine with
  | .arm64 => leBytes 4 r.start ++ leBytes 4 r.data
  | .i386 | .x64 => leBytes 4 r.start ++ leBytes 4 r.stop ++ leBytes 4 r.data

/-- Rows are in order of address. -/
def writeUnwind (machine : Machine) (address : Nat) (rows : List Unwind) : Result Table := do
  require (address%4 = 0) "exception directory is not aligned"
  each rows (·.valid machine) fun r => s!"cannot write unwind row for {r.start}"
  require (unwindOrdered rows) "unwind rows are out of order"
  let bytes := rows.flatMap (unwindBytes machine)
  return ⟨(address,bytes.length),[.ofList address bytes]⟩

/-- Whether each ARM64 record that a row points to covers the function.
The other machines state both ends in the row. -/
def _root_.PeLink.Unwind.Covered (machine : Machine) (m : Memory) (r : Unwind) : Prop :=
  machine = .arm64 → r.packed = false →
    ∃ word, m.number r.data 4 = .ok word ∧ r.stop = r.start+word%2^18*4

/-- Reading a written exception directory gives back its rows. -/
theorem read_unwind {machine : Machine} {address : Nat} {rows : List Unwind} {t : Table}
    {m : Memory} (ok : writeUnwind machine address rows = .ok t) (h : t.In m)
    (covered : ∀ r ∈ rows, r.Covered machine m) :
    m.unwind machine t.directory.1 t.directory.2 = .ok rows := by
  simp only [writeUnwind,bind,Except.bind] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i valid
  split at ok
  · cases ok
  rename_i order
  cases ok
  have order := require_ok.mp order
  have valid := each_ok valid
  have wide (r : Unwind) : (unwindBytes machine r).length = machine.unwindStride := by
    cases machine <;> simp [unwindBytes,Machine.unwindStride]
  have total : (rows.flatMap (unwindBytes machine)).length = machine.unwindStride*rows.length :=
    flatMap_length fun r _ => wide r
  have positive : 0 < machine.unwindStride := by cases machine <;> decide
  have := rows_ok (read := m.unwindRow machine) (fun r _ => wide r)
    (fun r hr a h => ?_) (Piece.ofList_in.mp (h _ List.mem_cons_self))
  · simp [unwind,total,Nat.mul_mod_right,Nat.mul_div_cancel_left _ positive,this,order,
      bind,Except.bind,pure,Except.pure,require]
  · have v := valid r hr
    have c := covered r hr
    obtain ⟨start,stop,data,packed⟩ := r
    cases machine with
    | i386 => simp [Unwind.valid] at v
    | x64 =>
      simp only [Unwind.valid,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at v
      simp only [unwindBytes,holds_append,List.length_append,leBytes_length] at h
      have e0 := number_leBytes h.1.1 (by omega)
      have e1 := number_leBytes h.1.2 (by omega)
      have e2 := number_leBytes (n := 4) h.2 (by omega)
      simp [unwindRow,e0,e1,e2,v.2.1.2,v.2.2,bind,Except.bind,pure,Except.pure,require]
    | arm64 =>
      simp only [Unwind.valid,Bool.and_eq_true,decide_eq_true_eq] at v
      simp only [unwindBytes,holds_append,leBytes_length] at h
      have e0 := number_leBytes h.1 (by omega)
      have e1 := number_leBytes h.2 (by omega)
      cases packed with
      | false =>
        obtain ⟨word,hw,hs⟩ := c rfl rfl
        simp only at hw hs
        have := v.2
        simp only [Bool.false_eq_true,ite_false,decide_eq_true_eq] at this
        simp [unwindRow,e0,e1,this,hw,hs,bind,Except.bind,pure,Except.pure]
      | true =>
        have := v.2
        simp only [ite_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at this
        simp [unwindRow,e0,e1,show data%4 ≠ 0 by omega,show data%4 ≠ 3 by omega,this.2,
          bind,Except.bind,pure,Except.pure,require]

end PeLink.Tables
