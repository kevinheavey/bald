import PeNameChains
import SpelledOrder
import PeLinkLookup

/-! `Bindings::resolve` does the search of `Lookup.Finds` in the collector's tables. Each table is what its lookup returns, so nothing here depends
on how it is stored. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc bald_pe_gc_bindings
open PartialLoop (bound)
open PeParts (spelled)
open PeNameChains (Bytes)
open PeLink.Meaning (Lookup)
namespace PeBindSearch
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Ref := bald_pe_write_types.InputSectionRef
abbrev Names := std.collections.hash.map.HashMap Bytes

/-- The section by its object and number. -/
def place (r : Ref) : Nat × Nat := (r.object.val, r.section.val)

def inNames {V : Type} (m : Names V) (n : Bytes) : Result (Option V) :=
  std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow Bytes) (Slice.Insts.CoreCmpEq core.cmp.EqU8) m n

/-- **The tables `T` are those of the bindings.** -/
structure Tables (b : Bindings (σ := σ)) (T : Lookup) : Prop where
  definition : ∀ n o, bald_pe_names.names.NameMap.get bald_pe_gc_definitions.Definition.Insts.CoreMarkerCopy b.definitions.names n = ok o →
    match o with
    | none => T.definition (spelled n.val) = none
    | some d => ∀ r, bald_pe_gc_definitions.Definitions.section b.definitions d = ok r → T.definition (spelled n.val) = some (r.map place)
  weak : ∀ n o, inNames b.weak n = ok o → T.weak (spelled n.val) = o.map (spelled ·.val)
  alternate : ∀ n o, inNames b.alternate n = ok o → T.alternate (spelled n.val) = o.map (spelled ·.val)
  /-- An import record defines `__imp_NAME`. -/
  pointer : ∀ p n : Bytes, ∀ o, n.val = [95#u8, 95#u8, 105#u8, 109#u8, 112#u8, 95#u8] ++ p.val → inNames b.imports p = ok o → T.imported (spelled n.val) = o.isSome
  /-- One of code defines `NAME` as well. -/
  code : ∀ n o, (∀ p : Bytes, n.val ≠ [95#u8, 95#u8, 105#u8, 109#u8, 112#u8, 95#u8] ++ p.val) → inNames b.imports n = ok o →
    T.imported (spelled n.val) = (o == some true)

abbrev imp : List Std.U8 := [95#u8, 95#u8, 105#u8, 109#u8, 112#u8, 95#u8]

omit [Foreign σ] [Calls σ] in
theorem spelled_imp {n p : Bytes} (h : n.val = imp ++ p.val) : spelled n.val = "__imp_" ++ spelled p.val := by
  rw [h]
  unfold spelled
  rw [List.map_append, String.ofList_append]
  rfl

omit [Foreign σ] [Calls σ] in
theorem imp_spelled {n : Bytes} {x : String} (h : spelled n.val = "__imp_" ++ x) : ∃ p : Bytes, n.val = imp ++ p.val := by
  have h := congrArg String.toList h
  simp only [spelled, String.toList_ofList, String.toList_append] at h
  obtain ⟨a, r, e, one, _⟩ := List.map_eq_append_iff.mp h
  have small : r.length ≤ Std.Usize.max := by have := n.length_ineq; rw [e] at this; simp at this; omega
  have : a = imp := by
    refine List.map_injective_iff.mpr (fun _ _ => SpelledOrder.byte_same) (one.trans ?_)
    decide
  exact ⟨.from r small, by rw [e, this, Slice.from_val]⟩

omit [Foreign σ] [Calls σ] in
/-- What `strip_prefix` says about `__imp_`. -/
theorem strip {n : Bytes} {o : Option Bytes} (h : core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 6#usize)
    core.cmp.PartialEqU8 n (Array.make 6#usize [95#u8, 95#u8, 105#u8, 109#u8, 112#u8, 95#u8]) = ok o) : match o with
    | some p => n.val = imp ++ p.val
    | none => ∀ p : Bytes, n.val ≠ imp ++ p.val := by
  rw [core.slice.Slice.strip_prefix_u8 _ _ _ (Array.make 6#usize [95#u8, 95#u8, 105#u8, 109#u8, 112#u8, 95#u8]).to_slice rfl] at h
  have six : (Array.make 6#usize [95#u8, 95#u8, 105#u8, 109#u8, 112#u8, 95#u8]).to_slice.val = imp := by simp [Array.make]
  have len : (Array.make 6#usize [95#u8, 95#u8, 105#u8, 109#u8, 112#u8, 95#u8]).to_slice.length = 6 := by simp
  rw [six, len] at h
  have h := ok_injective h
  by_cases take : n.val.take 6 = imp
  · rw [ite_eq_left take] at h
    subst h
    show n.val = _
    rw [← take]
    simp [Slice.cutAt]
  · rw [ite_eq_right take] at h
    subst h
    intro p hp
    exact take (by rw [hp]; simp)

/-- **One step says what the tables say.** -/
theorem step_says {b : Bindings (σ := σ)} {T : Lookup} (t : Tables b T) {n : Bytes} {r} (run : Bindings.step b n = ok r) :
    T.Says (spelled n.val) (match r with | .Ok m => .inl (spelled m.val) | .Err o => .inr (o.map place)) := by
  unfold Bindings.step at run
  obtain ⟨o, look, run⟩ := bound run
  have defined := t.definition n o look
  cases o with
  | some d =>
    obtain ⟨r1, at_, run⟩ := bound run
    cases ok_injective run
    exact .definition (defined r1 at_)
  | none =>
    obtain ⟨o1, look, run⟩ := bound run
    have weak := t.weak n o1 look
    cases o1 with
    | some m => cases ok_injective run; exact .weak defined weak
    | none =>
      obtain ⟨o2, cut, run⟩ := bound run
      have cut := strip cut
      obtain ⟨imported, asked, run⟩ := bound run
      have imported_is : T.imported (spelled n.val) = imported := by
        cases o2 with
        | some p =>
          obtain ⟨found, look, asked⟩ := bound asked
          cases ok_injective asked
          exact t.pointer p n found cut look
        | none =>
          obtain ⟨o3, look, asked⟩ := bound asked
          rw [t.code n o3 cut look]
          rcases o3 with _ | _ | _ <;> exact ok_injective asked
      cases imported with
      | true => cases ok_injective run; exact .imported defined weak imported_is
      | false =>
        have open_ : T.Open (spelled n.val) := ⟨defined, weak, imported_is⟩
        simp only [Bool.false_eq_true, ite_false] at run
        obtain ⟨o3, look, run⟩ := bound run
        have alternate := t.alternate n o3 look
        obtain ⟨o4, copy, run⟩ := bound run
        cases ok_injective copy
        cases o3 with
        | some m =>
          obtain ⟨o5, same, run⟩ := bound run
          cases ok_injective same
          cases ok_injective run
          exact .alternate open_ alternate
        | none =>
          obtain ⟨o5, cut, run⟩ := bound run
          have cut := strip cut
          cases o5 with
          | some p =>
            cases ok_injective run
            rw [spelled_imp cut] at open_ alternate ⊢
            exact .pointer open_ alternate
          | none =>
            cases ok_injective run
            exact .nothing open_ alternate fun p h => by obtain ⟨p, h⟩ := imp_spelled h; exact cut p h

/-- **`resolve` does the search.** -/
theorem resolve_finds {b : Bindings (σ := σ)} {T : Lookup} (t : Tables b T) {n : Bytes} {r : Option Ref} (run : Bindings.resolve b n = ok r) :
    T.Finds (spelled n.val) (r.map place) := by
  unfold Bindings.resolve at run
  have reach : ∀ {a c : Bytes}, PeNameChains.Reach (Bindings.step b) a c → T.Reach (spelled a.val) (spelled c.val) := by
    intro a c h
    induction h with
    | one next => exact .one (step_says t next)
    | more next _ ih => exact .more (step_says t next) ih
  rcases PeNameChains.chain_follow run with ⟨i, leads⟩ | ⟨rfl, c, to_, again⟩
  · refine .inl ⟨i, ?_⟩
    clear run
    induction leads with
    | stop last => exact .stop (step_says t last)
    | go next _ ih => exact .go (step_says t next) ih
  · exact .inr ⟨rfl, _, to_.imp (fun e => e ▸ rfl) reach, reach again⟩

/-- **`resolve_at` does it by the ID of the name**, if the definition with that ID is the name's own (`known`). A name without one is looked up. -/
theorem resolve_at_finds {F : Type} {inst : core.ops.function.Fn F Unit Bytes} {b : Bindings (σ := σ)} {T : Lookup} (t : Tables b T) {n : Bytes} {f : F}
    (spells : ∀ m, inst.call f () = ok m → m = n) {id : Option Std.Usize}
    (known : ∀ d, core.option.Option.and_then (Bindings.resolve_at.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared3Definition inst) id b = ok (some d) →
      bald_pe_names.names.NameMap.get bald_pe_gc_definitions.Definition.Insts.CoreMarkerCopy b.definitions.names n = ok (some d))
    {r : Option Ref} (run : Bindings.resolve_at inst b id f = ok r) : T.Finds (spelled n.val) (r.map place) := by
  unfold Bindings.resolve_at at run
  obtain ⟨o, look, run⟩ := bound run
  cases o with
  | some d => exact .inl ⟨0, .stop (.definition (t.definition n _ (known d look) r run))⟩
  | none =>
    obtain ⟨m, name_, run⟩ := bound run
    cases spells m name_
    exact resolve_finds t run

#print axioms step_says
#print axioms resolve_finds
#print axioms resolve_at_finds
end PeBindSearch
