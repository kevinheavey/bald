import WasmGlobalSpace
import WasmLinkTidy

/-! The typing rules for the globals and segments that Bald makes itself (`Tidy`). -/
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList WasmFramed WasmTail WasmElementSection WasmTableEntries
open WasmLink.Meaning (word)
open WasmLink (ConstExpr)
open WasmLink.Tables (functionType functionRef nullableFunctionType)
namespace WasmSectionTidy
variable {σ : Type} [Foreign σ] [Calls σ]

theorem number_same (wide : Bool) (n : Nat) : number wide n = WasmLink.Meaning.addressed wide n := rfl

omit [Foreign σ] [Calls σ] in
/-- **A global that holds an address is well typed.** -/
theorem holds_valid {a : exports.Addresses} {address : Nat} {mutable : Bool} {g : Global} (h : Holds a address mutable g) (C : WasmLink.Context) (i : Nat)
    (pointer : a.pointer_type.val = if a.memory64 then 0x7e else 0x7f) (small : address < 2^64) :
    WasmLink.Global.Valid C i ⟨WasmValues.global g.1,bytes g.2.val⟩ := by
  have kind : WasmValues.value g.1 = word a.memory64 := by
    have type := h.type
    rw [pointer] at type
    unfold WasmValues.value
    cases wide : a.memory64 <;> cases mutable <;> simp only [wide,Bool.false_eq_true,ite_true,ite_false] at type <;> rw [type] <;> rfl
  refine ⟨?_,?_⟩
  · show WasmLink.ValType.within _ (WasmValues.value g.1) = true
    rw [kind]
    unfold word
    split <;> rfl
  · show ConstExpr C i (bytes g.2.val) (WasmValues.value g.1)
    rw [kind,h.init,number_same]
    refine WasmLink.Meaning.addressed_constant ?_
    cases wide : a.memory64 with
    | true => simpa using small
    | false => simpa using h.small wide

/-- **All globals that `make_globals` makes itself are well typed.** `k` is the place of one, before or behind those of the inputs. -/
theorem made_valid {x : Input} {a : exports.Addresses} {gs : alloc.vec.Vec Global} (run : make_globals x a = ok (.Ok gs))
    (pointer : a.pointer_type.val = if a.memory64 then 0x7e else 0x7f) (C : WasmLink.Context) (i : Nat) {k g} (at_ : gs.val[k]? = some g)
    (own : k < x.synthetic_globals.val.length ∨ x.synthetic_globals.val.length+x.live_globals.val.length ≤ k) :
    WasmLink.Global.Valid C i ⟨WasmValues.global g.1,bytes g.2.val⟩ := by
  obtain ⟨before,live,rest,is,length,copied,holds⟩ := WasmGlobalSpace.make_exact run
  have mem : g ∈ before ++ rest := by
    rw [is] at at_
    have := copied.length_eq
    rcases own with h | h
    · rw [List.getElem?_append_left (by omega)] at at_
      exact List.mem_append_left _ (List.mem_of_getElem? at_)
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at at_
      exact List.mem_append_right _ (List.mem_of_getElem? at_)
  obtain ⟨address,mutable,small,h⟩ := holds g mem
  exact holds_valid h C i pointer small

/-- What the function table has to be for the segment that fills it. `C` is what the module offers to its code. -/
structure Fits (C : WasmLink.Context) (e : elements.Elements) (imports : List Import) : Prop where
  table : ∀ t, e.table = some t → ∃ T, C.tables[t.val]? = some T ∧ T.element = nullableFunctionType ∧ T.limits.wide = e.table64
  /-- A loader's base is a constant as wide as the table's entries. -/
  base : ∀ i ∈ imports, isBase (e.memory64 && !e.table64) i = true → WasmValues.global i.ty = ⟨word e.table64,false⟩

omit [Calls σ] in
/-- **The segment that fills the table is well typed**, if its functions are in range. -/
theorem taken_valid {m : WasmLink.Module} {counted : Bool} {e : elements.Elements} {imports : Slice Import} {patcher : bald_wasm_patch.Patcher}
    {a : List WasmLink.Element} (taken : Taken e imports patcher a) (there : ∀ x ∈ a, x ∈ m.elements) (few : imports.val.length < 2^32)
    (globals : Imported m imports.val) (inside : ∀ f ∈ e.functions.val, f.val < (m.context counted).funcs.size) (fits : Fits (m.context counted) e imports.val) :
    ∀ x ∈ a, x.Valid (m.context counted) := by
  rcases taken with ⟨_,rfl⟩ | ⟨_,t,v,table,off,small,rfl⟩
  · nofun
  · intro x mem
    obtain rfl := List.mem_singleton.mp mem
    have here := there _ mem
    have items : (e.functions.val.map fun f => functionRef f.val) = (e.functions.val.map (·.val)).map functionRef := by simp
    unfold active at here ⊢
    rw [items] at here ⊢
    refine WasmLink.Meaning.listed_valid here (fun n hn => ?_) fun t' o same_ => ?_
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hn
      exact ⟨inside f hf,small f hf⟩
    · cases same_
      obtain ⟨T,at_,type,wide⟩ := fits.table t table
      refine ⟨T,at_,type,?_⟩
      have address : T.limits.address = word e.table64 := by simp [WasmLink.Limits.address,word,wide]
      rw [address]
      obtain ⟨pic,_,based,low,is⟩ := offset_exact few off
      rw [is]
      unfold base
      cases pic with
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        rw [number_same]
        refine WasmLink.Meaning.addressed_constant ?_
        cases kind : e.table64 with
        | true => simp only [ite_true]; scalar_tac
        | false => simpa using low rfl kind
      | true =>
        simp only [ite_true]
        have lt := List.findIdx_lt_length.mpr (based rfl)
        have found := List.findIdx_getElem (w := lt)
        have type_ := fits.base _ (List.getElem_mem lt) found
        generalize imports.val.findIdx (isBase (e.memory64 && !e.table64)) = n at lt type_
        have global : (m.context counted).globals[n]? = some ⟨word e.table64,false⟩ := by
          refine WasmLink.Meaning.space_import (f := WasmLink.Meaning.globalOf) WasmLink.Meaning.global_test
            (i := ⟨WasmBytes.named imports.val[n].module,WasmBytes.named imports.val[n].name,.global (WasmValues.global imports.val[n].ty)⟩) ?_ ?_
          · rw [show WasmLink.Meaning.importsOf m WasmLink.Meaning.isGlobal = _ from globals]
            simp [lt]
          · show some (WasmValues.global imports.val[n].ty) = _
            rw [type_]
        have size : n < (m.context counted).globals.size := (Array.getElem?_eq_some_iff.mp global).1
        exact WasmLink.Meaning.global_constant (by omega) size global rfl (by unfold word; split <;> rfl)

/-- **The segment that declares functions is well typed**, if there are as many as it says. -/
theorem declared_valid {m : WasmLink.Module} {counted : Bool} {total : Nat} (there : declared total ∈ m.elements)
    (inside : total ≤ (m.context counted).funcs.size) (small : total ≤ 2^32) : (declared total).Valid (m.context counted) := by
  refine WasmLink.Meaning.listed_valid there (fun n hn => ?_) nofun
  have := List.mem_range.mp hn
  omega

#print axioms holds_valid
#print axioms made_valid
#print axioms taken_valid
#print axioms declared_valid
end WasmSectionTidy
