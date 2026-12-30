import WasmTables
import PartialLoop

/-! Old objects call through table 0 without a relocation. So a link in which that isn't the table of functions has no such object. -/
open Aeneas Aeneas.Std Result bald_wasm_tables PartialLoop core.slice.iter
namespace WasmTableOld
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Object := bald_wasm_object.object.Object (σ := σ)

theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

theorem step_ok {α β : Type} (x : α) (f : α → Result β) : (do let y ← ok x; f y) = f x := by simp

def table : Str := toStr "__indirect_function_table"

/-- An object that imports the table of functions and doesn't name a table by a symbol. -/
def Old (o : Object (σ := σ)) : Prop := (∃ t ∈ o.tables.val, t.name = table) ∧ ∀ s ∈ o.symbols.val, s.kind ≠ 5#u8

theorem name_eq (s : Str) : core.str.traits.PartialEqStr.eq s bald_wasm_types.table_type.INDIRECT = ok (decide (s = table)) := by
  rw [bald_wasm_types.table_type.INDIRECT]
  by_cases e : s = table <;> simp_all [core.str.traits.PartialEqStr.eq, table]

theorem not_ok {b c : Bool} (h : anyhow.__private.not Bool.Insts.Anyhow__privateNotBool b = ok c) : c = !b := by
  simpa [anyhow.__private.not, Bool.Insts.Anyhow__privateNotBool, Bool.Insts.Anyhow__privateNotBool.not, eq_comm] using h

/-- Bald takes the table of such an object to be table 0. -/
theorem old_pins {o : Object (σ := σ)} (old : Old o) : tables.pins_indirect o = ok (.Ok true) := by
  obtain ⟨⟨t, mem, named⟩, none_⟩ := old
  have has : (o.tables.val.any fun t => decide (t.name = table)) = true := List.any_eq_true.mpr ⟨t, mem, by simpa using named⟩
  have first : (o.symbols.val.find? fun s => decide (s.kind = 5#u8 ∧ s.name = table)) = none := by
    refine List.find?_eq_none.mpr fun s mem => ?_
    simp [none_ s mem]
  have no : (o.symbols.val.any fun s => decide (s.kind = 5#u8)) = false := by
    refine List.any_eq_false.mpr fun s mem => ?_
    simp [none_ s mem]
  have keeps : tables.keeps_indirect o = ok true := by
    unfold tables.keeps_indirect
    simp only [core.slice.Slice.iter, step_ok]
    rw [IteratorSliceIter.any_eq _ () (fun t => decide (t.name = table)) (fun t => by
      show tables.keeps_indirect.closure.Insts.CoreOpsFunctionFnMutTupleShared2ImportBool.call_mut () t = _
      rw [tables.keeps_indirect.closure.Insts.CoreOpsFunctionFnMutTupleShared2ImportBool.call_mut, name_eq, step_ok])]
    simp only [step_ok, List.drop_zero, alloc.vec.Vec.deref, Slice.from_val, has, ↓reduceIte]
    unfold IteratorSliceIter.find
    rw [IteratorSliceIter.find_eq _ () (fun s => decide (s.kind = 5#u8 ∧ s.name = table)) (fun s => by
      show tables.keeps_indirect.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared2SymbolBool.call_mut () s = _
      rw [tables.keeps_indirect.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared2SymbolBool.call_mut, name_eq]
      by_cases e : s.kind = 5#u8 <;> simp [e]) _ _ _ rfl]
    simp only [step_ok, List.drop_zero, Slice.from_val, first]
    rfl
  unfold tables.pins_indirect
  rw [keeps]
  simp only [step_ok, ↓reduceIte, core.slice.Slice.iter]
  rw [IteratorSliceIter.any_eq _ () (fun s => decide (s.kind = 5#u8)) (fun s => rfl)]
  simp only [step_ok, List.drop_zero, alloc.vec.Vec.deref, Slice.from_val, no]
  rfl

/-- **If the table of functions has another number than 0, no object of the link is old.** -/
theorem old_ok (objects : Slice (Object (σ := σ))) (active : Slice Bool) (indirect : Option Std.U32) :
    Gives (tables.check_old objects active indirect) fun r => r = .Ok () → ∀ n, indirect = some n → n.val ≠ 0 →
      ∀ (i : Nat) o, objects.val[i]? = some o → active.val[i]? = some true → ¬ Old o := by
  unfold tables.check_old
  refine Gives.step fun n chosen => ?_
  split
  next zero =>
    refine Gives.ret fun _ m is ne => ?_
    subst is
    have := ok_inj chosen
    simp only [core.option.Option.unwrap_or] at this
    exact absurd (by rw [this, zero]; rfl) ne
  next other =>
    refine Gives.step fun it iter => Gives.step fun e enum => ?_
    cases ok_inj iter
    cases ok_inj enum
    refine Gives.step fun ⟨r, b⟩ walked => ?_
    have all : r = .Ok () → ∀ (i : Nat) o, objects.val[i]? = some o → active.val[i]? = some true → ¬ Old o := by
      unfold tables.check_old_loop at walked
      refine Gives.loops (inv := fun x => x.iter.slice = objects ∧ x.count.val = x.iter.i ∧
          ∀ (i : Nat) o, i < x.iter.i → objects.val[i]? = some o → active.val[i]? = some true → ¬ Old o)
        (post := fun r : core.result.Result Unit anyhow.Error × Bool => r.1 = .Ok () →
          ∀ (i : Nat) o, objects.val[i]? = some o → active.val[i]? = some true → ¬ Old o) ?_ ⟨rfl, rfl, by simp⟩ _ walked
      rintro e ⟨slice, counted, before⟩
      unfold tables.check_old_loop.body
      refine Gives.step fun ⟨o, e1⟩ next => ?_
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next at next
      obtain ⟨⟨o', it⟩, step, next⟩ := bound next
      obtain ⟨slice', ends, more⟩ := next_element _ step
      cases o' with
      | none =>
        cases ok_inj next
        refine Gives.ret fun _ i o at_ => before i o ?_ at_
        have := (ends rfl).1
        rw [slice] at this
        exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 this
      | some ob =>
        obtain ⟨here, moved⟩ := more _ rfl
        obtain ⟨c, plus, next⟩ := bound next
        cases ok_inj next
        have c_ : c.val = it.i := by
          have := UScalar.add_equiv e.count 1#usize
          rw [plus] at this
          have := this.2.1
          simp at this moved
          omega
        rw [slice] at here
        have go : (active.val[e.iter.i]? = some true → ¬ Old ob) → it.slice = objects ∧ c.val = it.i ∧
            ∀ (i : Nat) o, i < it.i → objects.val[i]? = some o → active.val[i]? = some true → ¬ Old o := by
          intro this_
          refine ⟨slice'.trans slice, c_, fun i o lt at_ live => ?_⟩
          simp only at moved
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (moved ▸ lt)) with l | l
          · exact before i o l at_ live
          · subst l
            cases at_.symm.trans here
            exact this_ live
        refine Gives.step fun live asked => ?_
        have asked : active.val[e.iter.i]? = some live := by
          unfold Slice.index_usize at asked
          split at asked
          · simp at asked
          next z h => rw [← ok_inj asked, ← counted]; simpa using h
        cases live with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Gives.step fun b not_ => ?_
          cases not_ok not_
          exact Gives.ret (go fun live => by rw [asked] at live; cases live)
        | true =>
          simp only [↓reduceIte]
          refine Gives.step fun t pins => Gives.step fun cf branch => ?_
          cases t with
          | Err e =>
            cases ok_inj branch
            exact Gives.step fun r2 bad => Gives.ret fun eq => by
              simp only at eq
              subst eq
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at bad
          | Ok v =>
            cases ok_inj branch
            refine Gives.step fun b not_ => ?_
            have not_ := not_ok not_
            cases b with
            | true =>
              simp only [↓reduceIte]
              repeat refine Gives.step fun _ _ => ?_
              exact Gives.ret (by nofun)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine Gives.ret (go fun _ old => ?_)
              have := ok_inj (pins.symm.trans (old_pins old))
              cases this
              simp at not_
    cases b <;> exact Gives.ret fun ok_ _ _ _ => all ok_

#print axioms old_pins
#print axioms old_ok
end WasmTableOld
