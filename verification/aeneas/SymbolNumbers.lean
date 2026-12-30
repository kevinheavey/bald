import WantedVersions

/-! What the number of each symbol says to the claim's reader: the library and the version for a symbol of a library, and none for any other. -/
open Aeneas Aeneas.Std
open bald_layout_dyn_strings
open bald_input_types (DsoId GlobalId)
open LoadedVersions (letters Solid)
open ProvidedVersions (Provided ownNumber)
open SymbolVersions (Finds Versioned Asks Bare heeded)
open WantedVersions (Loaded)
namespace SymbolNumbers

variable {σ : Type} [Foreign σ] [Calls σ]
  {table : List Std.U8} {dsos : Slice (bald_dynamic.SharedObject (σ := σ))} {s : symbols.Symbols (σ := σ)} {inputs : versions.RequirementInputs}
  {out : versions.Requirements} {read : List (Nat × List Nat × List Nat)} {optional : List Nat}

theorem small (is : Versioned table dsos s inputs out) {n : Std.U16} {d : DsoId} {v : Slice Std.U8} (finds : Finds table dsos.val out.needed.val n d v) :
    max 1 inputs.verdefs.val.length < n.val ∧ n.val < 0x8000 := by
  obtain ⟨need,hn,r,hr,rfl,-⟩ := finds
  obtain ⟨a,b,-⟩ := is.single need hn r hr
  exact ⟨a,b⟩

/-- The reader finds the library and the version of a symbol that a library provides. -/
theorem provided (is : Versioned table dsos s inputs out) (loaded : Loaded dsos.val s inputs table out read optional) {i : Nat} {g : GlobalId} {d : DsoId} {v : Slice Std.U8}
    {library : bald_dynamic.SharedObject (σ := σ)} (at_ : inputs.dynsyms.val[i]? = some g) (here : Provided s g d v) (solid : Solid v) (of : dsos.val[d.val]? = some library) :
    ∃ n, out.symbols.val[i+1]? = some n ∧ n.val < 0x8000 ∧ read.lookup n.val = some (letters library.soname.slice,letters v) := by
  obtain ⟨n,at_n,-,finds,-⟩ := is.provided i g d v at_ here
  exact ⟨n,at_n,(small is finds).2,loaded.found n d v library solid finds of⟩

/-- The same for another name of a copied variable. -/
theorem copied (is : Versioned table dsos s inputs out) (loaded : Loaded dsos.val s inputs table out read optional) {i : Nat} {o : SymbolVersions.Wanted} {d : DsoId} {v : Slice Std.U8}
    {library : bald_dynamic.SharedObject (σ := σ)} (at_ : inputs.aliases.versions.val[i]? = some o) (here : heeded dsos.val inputs.lld o = some (d,v)) (solid : Solid v)
    (of : dsos.val[d.val]? = some library) :
    ∃ n, out.symbols.val[1+inputs.dynsyms.val.length+i]? = some n ∧ n.val < 0x8000 ∧ read.lookup n.val = some (letters library.soname.slice,letters v) := by
  obtain ⟨n,at_n,right⟩ := is.copied i o at_ (.inr (by rw [here]; rfl))
  rw [here] at right
  exact ⟨n,at_n,(small is right.2.1).2,loaded.found n d v library solid right.2.1 of⟩

/-- No version of a library has one of these numbers. -/
theorem none_ (is : Versioned table dsos s inputs out) (loaded : Loaded dsos.val s inputs table out read optional) {n : Nat} (own : n ≤ max 1 inputs.verdefs.val.length ∨ 0x8000 ≤ n) :
    read.lookup n = none := by
  refine LoadedVersions.lookup_none fun y mem => ?_
  obtain ⟨m,d,v,library,eq,finds,-⟩ := loaded.only_ _ mem
  obtain rfl : n = m.val := congrArg Prod.fst eq
  have := small is finds
  omega

/-- Any other symbol has no version of a library: its number is that of a definition of the file, or 1. -/
theorem own_ (is : Versioned table dsos s inputs out) (loaded : Loaded dsos.val s inputs table out read optional)
    {script : Option (bald_version_script.VersionScript (σ := σ))} {base : Slice Std.U8} {explicit : DefinedVersions.Versions} {undeclared : Bool} {own_table : List Std.U8}
    (own : DefinedVersions.Defined script base explicit undeclared own_table s.definitions) (same : inputs.verdefs.val.length = s.definitions.records.val.length)
    (some_ : ¬Bare inputs out) {i : Nat} {g : GlobalId} (at_ : inputs.dynsyms.val[i]? = some g) (no : ∀ d v, ¬Provided s g d v) :
    ∃ n, out.symbols.val[i+1]? = some n ∧ n = (if s.lld = true ∧ ProvidedVersions.chosen s g = some 0#u32 then 0#u16 else ownNumber s g) ∧ read.lookup n.val = none := by
  refine ⟨_,is.own i g at_ no some_,rfl,none_ is loaded ?_⟩
  split
  · exact .inl (Nat.zero_le _)
  have belongs {v : Std.U16} {text : Slice Std.U8} (h : OwnVersions.Belongs s.definitions.records.val own_table v text) : v.val ≤ inputs.verdefs.val.length := by
    obtain ⟨k,r,at_r,-,num,-⟩ := h
    have := (List.getElem?_eq_some_iff.1 at_r).1
    omega
  unfold ownNumber
  split
  swap
  · exact .inl (by simp)
  unfold ProvidedVersions.mapped
  cases look_ : MapLooks.look s.definitions.explicit_versions g with
  | some v =>
    obtain ⟨text,default,-,bound⟩ := own.explicit_ g v look_
    rw [Option.getD_some]
    unfold DefinedVersions.Bound at bound
    split at bound
    · rw [bound.2]; exact .inr (by decide)
    · obtain ⟨n,here,rfl⟩ := bound
      have low := belongs here
      have := own.few
      cases default with
      | true => simp only [ite_true]; omega
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        rw [LoadedVersions.hidden_val n (by omega)]; omega
  | none =>
    rw [Option.getD_none]
    cases node : (((s.nodes.nodes.val[g.val]?).filter (· ≠ core.num.U32.MAX)).bind fun n => s.definitions.node_versions.val[n.val]?) with
    | none => exact .inl (by simp)
    | some v =>
      rw [Option.getD_some]
      obtain ⟨k,-,at_k⟩ := Option.bind_eq_some_iff.1 node
      rcases WantedVersions.node_belongs own _ v at_k with rfl | ⟨text,-,here⟩
      · exact .inl (by simp)
      · have := belongs here; omega

#print axioms own_
#print axioms provided
#print axioms copied
#print axioms none_
end SymbolNumbers
