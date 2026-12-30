import PeBindRows
import PeLinkAlternate

/-! Of the alternate names that Bald reads, the collector's table keeps all that lead to something that is defined. This is what
`Lookup.Hears.kept` in `PeLinkAlternate` asks of it. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc
open PeNameChains (Bytes Map Leads)
open PeBindSearch (inNames Tables imp spelled_imp imp_spelled)
open PeBindRows
open PeParts (spelled)
open PeLink.Meaning (Lookup)
namespace PeAlternateRows
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
/-- What a map has for a name with one entry. -/
theorem look_mem {V : Type} {m : Map Bytes V} {n : Bytes} {v : V} (mem : (n, v) ∈ m.entries) (one : ∀ v', (n, v') ∈ m.entries → v' = v) : look m n = some v := by
  unfold look
  cases h : m.entries.find? fun e => decide (n = e.1) with
  | none => simp at h; exact absurd rfl (h n v mem)
  | some e =>
    obtain ⟨n', v'⟩ := e
    have is : n = n' := by simpa using List.find?_some h
    subst is
    exact congrArg some (one v' (List.mem_of_find?_eq_some h))

omit [Foreign σ] [Calls σ] in
theorem one_value {m : Map Bytes Bytes} (keys : (m.entries.map Prod.fst).Nodup) {n v v' : Bytes} (h : (n, v) ∈ m.entries) (h' : (n, v') ∈ m.entries) : v' = v := by
  have := List.inj_on_of_nodup_map keys h' h rfl
  exact congrArg Prod.snd this

omit [Foreign σ] [Calls σ] in
/-- The lookup in a map, which always returns. -/
theorem in_names {V : Type} (m : Map Bytes V) (n : Bytes) : inNames m n = ok (look m n) :=
  std.collections.hash.map.HashMap.get.spec (Shared0T.Insts.CoreBorrowBorrow Bytes) (Slice.Insts.CoreCmpEq core.cmp.EqU8) m n id (fun _ _ => rfl) (compares n)

variable {b : bald_pe_gc_bindings.Bindings (σ := σ)} {T : Lookup} {I : Type} {inst : core.ops.function.Fn I Bytes Bool} {known : I}

/-- The walk's tables define a name only if it counts as known. -/
theorem known_right (tables : Tables b T) (names : ∀ n, ∃ o, bald_pe_names.names.NameMap.get bald_pe_gc_definitions.Definition.Insts.CoreMarkerCopy b.definitions.names n = ok o ∧
      bald_pe_names.names.NameMap.contains_key bald_pe_gc_definitions.Definition.Insts.CoreMarkerCopy b.definitions.names n = ok o.isSome)
    {n : Bytes} {r : Bool} (run : bald_pe_gc_bindings.is_known n b.definitions b.weak b.imports = ok r) (no : ¬T.Open (spelled n.val)) : r = true := by
  refine (known_exact run).mpr ?_
  obtain ⟨o, got, has⟩ := names n
  cases o with
  | some d => exact .inl has
  | none =>
    have weak := tables.weak n _ (in_names _ _)
    cases w : look b.weak n with
    | some v => exact .inr (.inl rfl)
    | none =>
      rw [w] at weak
      refine .inr (.inr ?_)
      have some_ : T.imported (spelled n.val) = true := by
        cases i : T.imported (spelled n.val) with
        | true => rfl
        | false => exact absurd ⟨tables.definition n none got, weak, i⟩ no
      by_cases points : ∃ p : Bytes, n.val = imp ++ p.val
      · obtain ⟨p, is⟩ := points
        exact ⟨p, .inl is, by rw [← tables.pointer p n _ is (in_names _ _)]; exact some_⟩
      · have code := tables.code n _ (fun p is => points ⟨p, is⟩) (in_names _ _)
        rw [some_] at code
        have : look b.imports n = some true := by simpa using code.symm
        refine ⟨n, .inr ⟨rfl, fun ⟨p, is⟩ => points ?_⟩, by rw [this]; rfl⟩
        have small : p.length ≤ Std.Usize.max := by have := n.length_ineq; rw [is] at this; simp at this; omega
        exact ⟨.from p small, by rw [Slice.from_val]; exact is⟩

/-- **The table of alternate names keeps each pair that leads to something that is defined.** `all` are the pairs that Bald has read, and `pairs` are they as text.
`known` is the test that the collector passes along: `is_known` for its tables. -/
theorem keeps_pairs (tables : Tables b T) (names : ∀ n, ∃ o, bald_pe_names.names.NameMap.get bald_pe_gc_definitions.Definition.Insts.CoreMarkerCopy b.definitions.names n = ok o ∧
      bald_pe_names.names.NameMap.contains_key bald_pe_gc_definitions.Definition.Insts.CoreMarkerCopy b.definitions.names n = ok o.isSome)
    {all : Map Bytes Bytes} (keys : (all.entries.map Prod.fst).Nodup) (run : bald_pe_gc_bindings.drop_dead_pointers inst all known = ok b.alternate)
    (asks : ∀ n, ∃ r, inst.call known n = ok r ∧ bald_pe_gc_bindings.is_known n b.definitions b.weak b.imports = ok r) {pairs : String → Option String}
    (reads : ∀ N m, pairs N = some m → ∃ n v, (n, v) ∈ all.entries ∧ spelled n.val = N ∧ spelled v.val = m) :
    ∀ N m, pairs N = some m → T.Ends pairs m → T.alternate N = some m := by
  have leads : ∀ m, T.Ends pairs m → ∀ v : Bytes, spelled v.val = m → ∃ i, Leads (step inst known all) i v true := by
    intro m ends
    induction ends with
    | here no =>
      rintro v rfl
      obtain ⟨r, call, is⟩ := asks v
      cases known_right tables names is no
      exact ⟨0, .stop (by simp [step, bald_pe_gc_bindings.drop_dead_pointers.closure.Insts.CoreOpsFunctionFnTupleShared1SliceU8ResultShared2SliceU8Bool.call, call])⟩
    | on is _ ih =>
      rintro v rfl
      obtain ⟨r, call, _⟩ := asks v
      cases r with
      | true => exact ⟨0, .stop (by simp [step, bald_pe_gc_bindings.drop_dead_pointers.closure.Insts.CoreOpsFunctionFnTupleShared1SliceU8ResultShared2SliceU8Bool.call, call])⟩
      | false =>
        obtain ⟨n, t, mem, same, to_⟩ := reads _ _ is
        obtain rfl : n = v := (Slice.eq_iff _ _).mpr (SpelledOrder.spelled_inj same)
        obtain ⟨i, rest⟩ := ih t to_
        have got : inNames all n = ok (some t) := (in_names all n).trans (congrArg ok (look_mem mem fun _ => one_value keys mem))
        unfold inNames at got
        exact ⟨i+1, .go (by
          simp [step, bald_pe_gc_bindings.drop_dead_pointers.closure.Insts.CoreOpsFunctionFnTupleShared1SliceU8ResultShared2SliceU8Bool.call, call, got]) rest⟩
  intro N m is ends
  obtain ⟨n, v, mem, rfl, rfl⟩ := reads N m is
  have exact_ := drop_exact keys run
  have stays := (exact_ (n, v)).mpr ⟨mem, fun _ => leads _ ends v rfl⟩
  rw [tables.alternate n _ (in_names _ _), look_mem stays fun v' h => one_value keys mem ((exact_ (n, v')).mp h).1]
  rfl

#print axioms keeps_pairs
end PeAlternateRows
