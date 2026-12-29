import WasmGcWalk
import PartialLoop

/-! What the walk queues for a live function or segment: each symbol that its relocations name. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
namespace WasmReach
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

abbrev Object := bald_wasm_object.object.Object
abbrev Symbol := bald_wasm_object.object.Symbol
abbrev Chunk := bald_wasm_object.object.Chunk
abbrev Reloc := bald_wasm_object.object.Reloc
/-- An object, and one of its symbols or definitions. -/
abbrev Ref := Std.Usize × Std.Usize
abbrev Queue := alloc.vec.Vec Ref

theorem bound {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (Bind.bind m f) = ok y) : ∃ x, m = ok x ∧ f x = ok y :=
  PartialLoop.bound h

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

/-- A record of either width, as `decode` returns it. -/
def wide (c : bald_wasm_object.object.relocations.Compact) : Reloc :=
  ⟨c.kind, UScalar.cast .Usize c.offset, c.index, core.convert.num.FromI64I32.from c.addend⟩

def records : bald_wasm_object.object.relocations.Records → List Reloc
  | .Compact v => v.val.map wide
  | .Wide v => v.val

/-- The relocations of a function, segment or global. -/
def relocsOf (o : Object) (c : Chunk) : List Reloc :=
  match (bald_wasm_object.object.Object.relocs o c).match with
  | .ok r => records r
  | _ => []

/-- The symbols that relocations name. A type (6) is none, and the offset of a section (9) keeps nothing. -/
def named (rs : List Reloc) : List Std.Usize :=
  rs.filterMap fun r => if r.kind.val = 9 ∨ r.kind.val = 6 then none else some (UScalar.cast .Usize r.index)

theorem split_ok {α : Type} {s : Slice α} {o} (h : core.slice.Slice.split_first s = ok o) :
    (o = none ∧ s.val = []) ∨ ∃ x rest, o = some (x, rest) ∧ s.val = x :: rest.val := by
  unfold core.slice.Slice.split_first at h
  split at h
  next e => exact .inl ⟨(ok_inj h).symm, e⟩
  next x xs e => exact .inr ⟨x, _, (ok_inj h).symm, by simpa using e⟩

theorem next_ok {it it' : bald_wasm_object.object.relocations.Records} {o : Option Reloc}
    (h : bald_wasm_object.object.relocations.Iter.Insts.CoreIterTraitsIteratorIteratorReloc.next it = ok (o, it')) :
    (o = none ∧ records it = []) ∨ ∃ r, o = some r ∧ records it = r :: records it' := by
  have clone (r : Reloc) : bald_wasm_object.object.Reloc.Insts.CoreCloneClone.clone r = ok r := by
    simp [bald_wasm_object.object.Reloc.Insts.CoreCloneClone.clone, lift]
  have decode (c) : bald_wasm_object.object.relocations.Compact.decode c = ok (wide c) := by
    simp [bald_wasm_object.object.relocations.Compact.decode, lift, wide]
  unfold bald_wasm_object.object.relocations.Iter.Insts.CoreIterTraitsIteratorIteratorReloc.next at h
  cases it with
  | Compact v =>
    obtain ⟨o', ho, h⟩ := bound h
    rcases split_ok ho with ⟨rfl, e⟩ | ⟨x, rest, rfl, e⟩
    · simp [core.option.Try.branch, core.option.FromResidual.from_residual] at h
      exact .inl ⟨h.1.symm, by simp [records, e]⟩
    · simp [core.option.Try.branch, decode] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨_, rfl, by simp [records, e]⟩
  | Wide v =>
    obtain ⟨o', ho, h⟩ := bound h
    rcases split_ok ho with ⟨rfl, e⟩ | ⟨x, rest, rfl, e⟩
    · simp [core.option.Try.branch, core.option.FromResidual.from_residual] at h
      exact .inl ⟨h.1.symm, by simp [records, e]⟩
    · simp [core.option.Try.branch, clone] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨_, rfl, by simp [records, e]⟩

theorem push_ok {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  split at h
  · rw [← ok_inj h]; simp
  · simp at h

theorem symbol_index_ok {r : Reloc} {o} (h : bald_wasm_object.object.Reloc.symbol_index r = ok o) :
    o = if r.kind.val = 6 then none else some r.index := by
  unfold bald_wasm_object.object.Reloc.symbol_index bald_wasm_object.object.Reloc.target at h
  split at h <;> rename_i six
  · have : r.kind.val = 6 := by rw [six]; rfl
    rw [ite_eq_left this]
    simpa using h.symm
  · have : r.kind.val ≠ 6 := fun e => six (UScalar.eq_of_val_eq (by rw [e]; rfl))
    rw [ite_eq_right this]
    simpa using h.symm

/-- **The relocations of a chunk are queued**, all that name a symbol. -/
theorem relocs_exact {q q' : Queue} {o : Object} {oi : Std.Usize} {c : Chunk} (run : reach.push_relocs q o oi c = ok q') :
    q'.val = q.val ++ (named (relocsOf o c)).map fun n => (oi, n) := by
  unfold reach.push_relocs at run
  obtain ⟨r, hr, run⟩ := bound run
  obtain ⟨it, hi, run⟩ := bound run
  have same : relocsOf o c = records it := by
    unfold bald_wasm_object.object.relocations.Relocs.Insts.CoreIterTraitsCollectIntoIteratorRelocIter.into_iter at hi
    rw [relocsOf, hr, ← ok_inj hi]
    simp
  rw [same]
  unfold reach.push_relocs_loop at run
  refine PartialLoop.returns (fun x : Queue × _ => x.1.val ++ (named (records x.2)).map (fun n => (oi, n)) =
    q.val ++ (named (records it)).map fun n => (oi, n)) (fun y => y.val = _) ?_ rfl run
  rintro ⟨q1, it1⟩ x inv step
  dsimp only at inv step
  unfold reach.push_relocs_loop.body at step
  obtain ⟨⟨o1, it2⟩, hn, step⟩ := bound step
  rcases next_ok hn with ⟨rfl, e⟩ | ⟨r1, rfl, e⟩
  · cases ok_inj step
    simpa [e, named] using inv
  · rw [e] at inv
    simp only [uncurry] at step
    split at step <;> rename_i nine
    · have nine : r1.kind.val ≠ 9 := fun e => by
        have : r1.kind = 9#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl)
        simp [this] at nine
      obtain ⟨i, hs, step⟩ := bound step
      have hi := symbol_index_ok hs
      by_cases six : r1.kind.val = 6
      · rw [ite_eq_left six] at hi
        subst hi
        cases ok_inj step
        simpa [named, six] using inv
      · rw [ite_eq_right six] at hi
        subst hi
        dsimp only [lift] at step
        simp only [bind_ok] at step
        obtain ⟨q2, hq, step⟩ := bound step
        cases ok_inj step
        dsimp only
        rw [push_ok hq, ← inv]
        simp [named, six, nine]
    · have nine : r1.kind.val = 9 := by simpa using nine
      cases ok_inj step
      dsimp only
      rw [← inv]
      simp only [named, List.filterMap_cons, nine, true_or, ite_true]

#print axioms relocs_exact
end WasmReach
