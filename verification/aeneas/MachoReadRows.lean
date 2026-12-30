import MachoReadBytes

/-! The headers of sections and the rows of a symbol table, one after another. -/
open Aeneas Aeneas.Std Result bald_macho_atoms LinkBytes ParseRun ControlFlow
open Stub (field unsigned)
namespace MachoInput
variable {σ : Type} [Foreign σ] [Calls σ]
-- Some steps are needed in only one of the two overflow modes.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-- The rows of the table, before the one at `i`. -/
structure RowsFrom (d : List Std.U8) (start n i : Nat) (it : core.iter.adapters.map.Map (core.ops.range.Range Std.Usize) bald_macho_read.symbols.closure) : Prop where
  room : start + 16*n ≤ d.length
  stop : it.iter.end.val = n
  begin_ : it.iter.start.val = i
  wide : it.f.1 = false
  data : it.f.2.1.val = d
  first : it.f.2.2.val = start

abbrev rows_next := core.iter.adapters.map.Map.next (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
  (bald_macho_read.symbols.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultNlist64Error (σ := σ))

theorem rows_next_ok (pods : Reads σ) {d : List Std.U8} {start n i : Nat} {it it' o} (at_ : RowsFrom d start n i it) (h : rows_next (σ := σ) it = ok (o,it')) :
    (o = none ∧ n ≤ i) ∨ i < n ∧ ((∃ e, o = some (.Err e)) ∨ ∃ y, o = some (.Ok y) ∧ RowOf (field d (start+16*i) 16) y ∧ RowsFrom d start n (i+1) it') := by
  obtain ⟨it,f1,f2,f3⟩ := it
  obtain ⟨room,stop,begin_,rfl,rfl,first⟩ := at_
  unfold rows_next core.iter.adapters.map.Map.next at h
  peel h with x go
  obtain ⟨y,it1⟩ := x
  rcases ParseRun.range_ok go with ⟨rfl,past⟩ | ⟨rfl,lt,stop1,next⟩
  · cases same h
    exact .inl ⟨rfl,by simp only at past stop begin_; omega⟩
  · simp only at lt stop1 next stop begin_ room first
    refine .inr ⟨by omega,?_⟩
    peel h with z run
    obtain ⟨r,f⟩ := z
    cases same h
    unfold bald_macho_read.symbols.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultNlist64Error.call_mut at run
    simp only [Bool.false_eq_true,ite_false] at run
    peel run with a times
    have times : a.val = it.start.val * 16 := by
      have : a.val = it.start.val * (16#usize : Std.Usize).val := by
        first
        | exact ParseRun.times times
        | exact ParseRun.scaled times (Nat.le_trans (by simp; omega) f2.property)
      simpa using this
    peel run with p sum
    have sum : p.val = f3.val + a.val := by sum sum under f2.len
    peel run with r1 read
    cases same run
    cases r with
    | Err e => exact .inl ⟨e,rfl⟩
    | Ok sc =>
      obtain ⟨_,is⟩ := read_ok pods.row read
      refine .inr ⟨sc,rfl,?_,room,by rw [stop1]; exact stop,by simp only; omega,rfl,rfl,first⟩
      rwa [show start+16*i = p.val by omega]

/-- The headers of a segment, before the one at `i`. -/
structure Headers (command : List Std.U8) (n i : Nat) (it : core.iter.adapters.map.Map (core.ops.range.Range Std.Usize) bald_macho_read.section_headers.closure) : Prop where
  room : 72 + 80*n ≤ command.length
  stop : it.iter.end.val = n
  start : it.iter.start.val = i
  first : it.f.1 = 72#usize
  stride : it.f.2.1 = 80#usize
  wide : it.f.2.2.1 = false
  bytes : it.f.2.2.2.val = command

abbrev headers_next := core.iter.adapters.map.Map.next (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
  (bald_macho_read.section_headers.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultSection64Error (σ := σ))

theorem headers_ok (pods : Reads σ) {command : List Std.U8} {n i : Nat} {it it' o} (at_ : Headers command n i it) (h : headers_next (σ := σ) it = ok (o,it')) :
    (o = none ∧ n ≤ i) ∨ i < n ∧ ((∃ e, o = some (.Err e)) ∨ ∃ sc, o = some (.Ok sc) ∧ SectionOf (field command (72+80*i) 80) sc ∧ Headers command n (i+1) it') := by
  obtain ⟨it,f1,f2,f3,f4⟩ := it
  obtain ⟨room,stop,start,rfl,rfl,rfl,rfl⟩ := at_
  unfold headers_next core.iter.adapters.map.Map.next at h
  peel h with x go
  obtain ⟨y,it1⟩ := x
  rcases ParseRun.range_ok go with ⟨rfl,past⟩ | ⟨rfl,lt,stop1,next⟩
  · cases same h
    exact .inl ⟨rfl,by simp only at past stop start; omega⟩
  · simp only at lt stop1 next stop start room
    refine .inr ⟨by omega,?_⟩
    peel h with z run
    obtain ⟨r,f⟩ := z
    cases same h
    unfold bald_macho_read.section_headers.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultSection64Error.call_mut at run
    dsimp only at run
    peel run with a times
    have times : a.val = it.start.val * 80 := by
      have : a.val = it.start.val * (80#usize : Std.Usize).val := by
        first
        | exact ParseRun.times times
        | exact ParseRun.scaled times (Nat.le_trans (by simp; omega) f4.property)
      simpa using this
    peel run with p sum
    have sum : p.val = 72 + a.val := by
      have : p.val = (72#usize : Std.Usize).val + a.val := by sum sum under f4.len
      simpa using this
    simp only [Bool.false_eq_true,ite_false] at run
    peel run with r1 read
    cases same run
    cases r with
    | Err e => exact .inl ⟨e,rfl⟩
    | Ok sc =>
      obtain ⟨_,is⟩ := read_ok pods.section_ read
      refine .inr ⟨sc,rfl,?_,room,by rw [stop1]; exact stop,by simp only; omega,rfl,rfl,rfl,rfl⟩
      rwa [show 72+80*i = p.val by omega]

/-- Bald starts at the first header. -/
theorem headers_open (pods : Reads σ) {command : Slice Std.U8} {it} (head : bald_macho_read.section_headers (σ := σ) command false = ok (.Ok it)) :
    72 + 80*num command.val 64 4 ≤ command.val.length ∧ Headers command.val (num command.val 64 4) 0 it := by
  unfold bald_macho_read.section_headers at head
  simp only [Bool.false_eq_true,ite_false] at head
  peel head with y read
  pass head with seg is
  subst is
  obtain ⟨_,count⟩ := read_ok pods.segment read
  rw [show (0#usize : Std.Usize).val = 0 from rfl,num_part _ _ _ _ _ (by decide)] at count
  peel head with c wide
  obtain rfl := same wide
  peel head with o size
  peel head with r1 fine
  pass head with bytes_ is
  subst is
  peel head with r2 bound
  pass head with e is
  subst is
  obtain ⟨sum,le⟩ := array_ok bound
  have product := Usize.checked_mul_bv_spec (UScalar.cast .Usize seg.nsects) 80#usize
  have size : Usize.checked_mul (UScalar.cast .Usize seg.nsects) 80#usize = some bytes_ := by
    rw [same size]
    cases o with
    | none => simp [core.option.Option.Insts.AnyhowContextTNever.context] at fine
    | some x => simpa [core.option.Option.Insts.AnyhowContextTNever.context] using fine
  rw [size] at product
  have product := product.2.1
  rw [widened,count] at product
  have room : 72 + 80*num command.val 64 4 ≤ command.val.length := by simp at sum product; omega
  refine ⟨room,?_⟩
  peel head with m map
  cases same head
  cases same map
  exact ⟨room,by rw [widened]; exact count,rfl,rfl,rfl,rfl,rfl⟩

/-- Bald starts at the first row. -/
theorem rows_open {d : Slice Std.U8} {start n : Std.Usize} {what : Str} {it} (open_ : bald_macho_read.symbols (σ := σ) d start n false what = ok (.Ok it)) :
    start.val + 16*n.val ≤ d.val.length ∧ RowsFrom d.val start.val n.val 0 it := by
  unfold bald_macho_read.symbols at open_
  simp only [Bool.false_eq_true,ite_false] at open_
  peel open_ with r2 bound
  pass open_ with e is
  subst is
  obtain ⟨sum,le⟩ := array_ok bound
  have room : start.val + 16*n.val ≤ d.val.length := by simp at sum; omega
  refine ⟨room,?_⟩
  peel open_ with m map
  cases same open_
  cases same map
  exact ⟨room,rfl,rfl,rfl,rfl,rfl⟩

#print axioms rows_next_ok
end MachoInput
