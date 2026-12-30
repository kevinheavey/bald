import WasmChosenSaid
import WasmTabled

/-! What the parser returns stands for the file with the reference that Bald adds. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds
open WasmLink (ObjectFile WellFormed)
open WasmLink.Plain (Says SaysSymbol Unsymboled)
open WasmChosen (placeOf Owned Stands Read Spelled SameFlags)
open WasmReplay (isGlobal isDefinition groupsOf)
open WasmReplay.Tabled (reference Adds)
namespace WasmTabledSaid

open Classical in
/-- The file with the reference, if Bald adds one. -/
noncomputable def completed (file : ObjectFile) : ObjectFile :=
  if h : ∃ i, Unsymboled file i then {file with symbols := file.symbols.push (reference (((WasmLink.importsIn file.module .table)[h.choose]?).getD 0))} else file

theorem adds : Adds completed := by
  intro o
  unfold completed
  split
  · exact .inr ⟨_,rfl⟩
  · exact .inl rfl

/-- **Bald's object stands for the completed file.** `when` is for the parser: it adds the reference to each file that lacks it. -/
theorem completed_said {σ : Type} [Foreign σ] [Calls σ] {file : ObjectFile} {o : WasmWinner.Object} {numbers} (good : WellFormed file) (h : Says file (WasmChosenSaid.said o) numbers)
    (names : (file.comdats.map (·.name)).Nodup) (unrejected : WasmGroups.Unrejected o.rejected_comdats)
    (when : (∃ i, Unsymboled file i) → o.symbols.val.length ≠ file.symbols.size) : Stands (completed file) o ∧ Read (completed file) o := by
  have stands := WasmChosenSaid.stands_said good h names unrejected
  by_cases some_ : ∃ i, Unsymboled file i
  swap
  · have e : completed file = file := by unfold completed; rw [dite_eq_right some_]
    rw [e]
    exact ⟨stands,WasmChosenSaid.read_said good h fun i u => some_ ⟨i,u⟩⟩
  obtain ⟨k,e⟩ : ∃ k, completed file = {file with symbols := file.symbols.push (reference k)} := by unfold completed; rw [dite_eq_left some_]; exact ⟨_,rfl⟩
  obtain ⟨own,added,all,same_,rfl | ⟨i,rfl,_⟩⟩ := h.symbols
  · exfalso
    refine when some_ ?_
    have := congrArg List.length all
    rw [List.append_nil,same_.1] at this
    simpa [WasmChosenSaid.said] using this
  have size : own.length = file.symbols.size := by rw [same_.1]; simp
  have long : o.symbols.val.length = file.symbols.size+1 := by
    have := congrArg List.length all
    simpa [WasmChosenSaid.said,size] using this
  -- The last symbol.
  obtain ⟨s,hs⟩ : ∃ s, o.symbols.val[file.symbols.size]? = some s := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  have plain : WasmChosenSaid.plainSymbol s = ⟨some .table,0x90,i,0,0,"__indirect_function_table"⟩ := by
    have := congrArg (·[file.symbols.size]?) all
    simp only [WasmChosenSaid.said,List.getElem?_map,hs,Option.map_some] at this
    rw [List.getElem?_append_right (by omega),size,Nat.sub_self] at this
    exact Option.some.inj this
  have flags : s.flags.val = 0x90 := congrArg (·.flags) plain
  have name_ : WasmChosenSaid.nameOf s.«name» = "__indirect_function_table" := congrArg (·.name) plain
  have kind : s.kind.val = WasmChosenSaid.numberOf .table := WasmChosenSaid.kind_number (congrArg (·.kind) plain)
  have place : placeOf o s = none := by unfold placeOf; rw [flags]; rfl
  have both : ∀ {j : Nat} {x : WasmLink.Symbol}, (file.symbols.push (reference k))[j]? = some x → file.symbols[j]? = some x ∨ j = file.symbols.size ∧ x = reference k := by
    intro j x hx
    rw [_root_.Array.getElem?_push] at hx
    split at hx
    · exact .inr ⟨‹_›,(Option.some.inj hx).symm⟩
    · exact .inl hx
  obtain ⟨kinds,tags,fresh⟩ := WasmChosenSaid.most_said good h
  rw [e]
  refine ⟨⟨stands.tidy,fun j x hx => ?_,stands.groups,fun j x s' hx hs' seen def_ z => ?_⟩,⟨by rw [long]; simp,fun j x s' hx hs' => ?_,fun j x s' hx hs' k4 => ?_,fresh⟩⟩
  · rcases both hx with hx | ⟨rfl,rfl⟩
    · exact stands.symbol j x hx
    · exact ⟨s,hs,fun _ => WasmChosenSaid.spelled.mpr name_,by rw [flags]; exact fun _ _ => rfl,
        ⟨fun h => absurd h (by simp [place]),fun h => absurd h (by simp [place]),fun h => absurd h (by simp [place]),fun p h => absurd h (by simp [place])⟩⟩
  · rcases both hx with hx | ⟨rfl,rfl⟩
    · exact stands.member j x s' hx hs' seen def_ z
    · cases def_
  · rcases both hx with hx | ⟨rfl,rfl⟩
    · exact kinds j x s' hx hs'
    · cases hs.symm.trans hs'
      refine ⟨by rw [kind]; simp [WasmChosenSaid.numberOf,reference],by unfold WasmRows.undefined; rw [flags]; simp [reference],fun _ => by simp [isGlobal,reference,WasmLink.Meaning.Symbol.isLocal]⟩
  · rcases both hx with hx | ⟨rfl,rfl⟩
    · exact tags j x s' hx hs' k4
    · rfl

#print axioms completed_said
end WasmTabledSaid
