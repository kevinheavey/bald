import SameLibrary
import KeptLibraries

/-! The library of an import, from the names that the objects leave open to the import after `--as-needed`. This joins how Bald binds names (`bound_library`) with
how it settles imports (`settles`). -/
open Aeneas Aeneas.Std Result
open SystemLink (SharedFile Outlook)
namespace ImportedLibraries
open _root_.bald_dynamic (Looks Marks Of letters doubled)
open _root_.bald_resolve_bind_undefined (Lib Found Open_)
open _root_.bald_dso_selection_policy (place Bound Lacks Idle Searches)
open _root_.bald_dso_selection_policy.bald_input_types (DsoId)
set_option maxRecDepth 8192

abbrev Before (τ : Type) [_root_.bald_resolve_bind_undefined.Foreign τ] := _root_.bald_resolve_bind_undefined.bald_resolve_types.Global (σ := τ)
abbrev After (μ : Type) [_root_.bald_dso_selection_policy.Foreign μ] := _root_.bald_dso_selection_policy.bald_resolve_types.Global (σ := μ)

/-- The global that `bind_all` leaves is the one that `settled_metadata` reads. Rust has one type for both, which each entry translates for itself. Only the name and an
undefined or imported definition matter here. -/
structure SameGlobal {τ μ : Type} [_root_.bald_resolve_bind_undefined.Foreign τ] [_root_.bald_resolve_bind_undefined.Calls τ]
    [_root_.bald_dso_selection_policy.Foreign μ] [_root_.bald_dso_selection_policy.Calls μ] (g : Before τ) (h : After μ) : Prop where
  «name» : ∀ n, _root_.bald_resolve_bind_undefined.bald_resolve_types.Global.impl.name g = ok n → _root_.bald_dso_selection_policy.bald_resolve_types.Global.impl.name h = ok n
  weak : g.def = .WeakUndef → h.def = .WeakUndef
  deferred : g.def = .DeferredUndef → h.def = .DeferredUndef
  import_ : ∀ source kind size weak, g.def = .Dynamic source kind size weak → h.def = .Dynamic source kind size weak

variable {τ μ σ : Type} [_root_.bald_resolve_bind_undefined.Foreign τ] [_root_.bald_resolve_bind_undefined.Calls τ]
  [_root_.bald_dso_selection_policy.Foreign μ] [_root_.bald_dso_selection_policy.Calls μ] [_root_.bald_dynamic.Foreign σ] [_root_.bald_dynamic.Calls σ]

private theorem same_type (d : Found) : _root_.bald_resolve_bind_undefined.importType (_root_.bald_resolve_bind_undefined.record d) =
    _root_.bald_dso_selection_policy.importType (KeptLibraries.record d) := by
  simp [_root_.bald_resolve_bind_undefined.importType,_root_.bald_dso_selection_policy.importType,_root_.bald_resolve_bind_undefined.record,KeptLibraries.record,
    _root_.bald_resolve_bind_undefined.bald_elf_types.STT_GNU_IFUNC,_root_.bald_resolve_bind_undefined.bald_elf_types.STT_FUNC,
    _root_.bald_dso_selection_policy.bald_elf_types.STT_GNU_IFUNC,_root_.bald_dso_selection_policy.bald_elf_types.STT_FUNC]

/-- What Bald has bound a name to (`bound_library`), by what the libraries define. -/
def BoundTo (libs : List (Lib σ)) (n : Slice Std.U8) (g : Before τ) : Prop :=
  ((∀ u ∈ libs, u.definition n = ok none) ∧ (g.def = .WeakUndef ∨ g.def = .DeferredUndef ∨
      ∃ kind size weak, g.def = .Dynamic _root_.bald_resolve_bind_undefined.bald_resolve_types.DynamicSource.UNRESOLVED kind size weak)) ∨
  ∃ (k : Nat) (u : Lib σ) (d : Found) (source : Std.U32) (weak : Bool), libs[k]? = some u ∧ u.definition n = ok (some d) ∧ (∀ v ∈ libs.take k, v.definition n = ok none) ∧
    g.def = .Dynamic source (_root_.bald_resolve_bind_undefined.importType (_root_.bald_resolve_bind_undefined.record d)) d.size weak ∧ source.val = k+1

omit [_root_.bald_resolve_bind_undefined.Calls τ] in
/-- An open name stays undefined, or it is an import from no library. -/
theorem bound_to {library : _root_.bald_resolve_bind_undefined.bald_dynamic.SharedObject (σ := τ) → Lib σ} {dsos : List (_root_.bald_resolve_bind_undefined.bald_dynamic.SharedObject (σ := τ))}
    {n} {rules : _root_.bald_resolve_bind_undefined.bind.Rules} {g g' : Before τ} (was : g.def = .WeakUndef ∨ g.def = .DeferredUndef)
    (is : ((∀ u ∈ dsos, (library u).definition n = ok none) ∧ Open_ rules g g'.def) ∨
      ∃ (k : Nat) (u : _root_.bald_resolve_bind_undefined.bald_dynamic.SharedObject (σ := τ)) (d : Found) (source : Std.U32), dsos[k]? = some u ∧ (library u).definition n = ok (some d) ∧
        (∀ v ∈ dsos.take k, (library v).definition n = ok none) ∧
        g'.def = .Dynamic source (_root_.bald_resolve_bind_undefined.importType (_root_.bald_resolve_bind_undefined.record d)) d.size (decide (g.strong = 0#u32)) ∧ source.val = k+1) :
    BoundTo (dsos.map library) n g' := by
  rcases is with ⟨none_,open_⟩ | ⟨k,u,d,source,lib,own,before,is,number⟩
  · refine .inl ⟨fun u mem => ?_,?_⟩
    · obtain ⟨v,at_,rfl⟩ := List.mem_map.mp mem
      exact none_ v at_
    · generalize g'.def = now at open_
      cases open_ with
      | stays => exact was.imp id .inl
      | deferred _ => exact .inr (.inl rfl)
      | loader _ => exact .inr (.inr ⟨_,_,_,rfl⟩)
  · refine .inr ⟨k,library u,d,source,_,by rw [List.getElem?_map,lib]; rfl,own,fun v mem => ?_,is,number⟩
    rw [← List.map_take] at mem
    obtain ⟨w,at_,rfl⟩ := List.mem_map.mp mem
    exact before w at_

/-- **The library of an import in the finished link.** Bald has bound the name to the first library that defines it, or left it open. After `--as-needed`, the import has
the first library that is left and supplies the name, as the reference reads them, and its record is about the symbol that the reference takes. If none of them supplies the
name, the import has no library. `skipped` in [MentionedLibraries](MentionedLibraries.lean) gives `Idle`. -/
theorem imported_library {library : _root_.bald_dso_selection_policy.bald_dynamic.SharedObject (σ := μ) → Lib σ}
    {has} {n : Slice Std.U8} (answers : KeptLibraries.Answers library has n) {dsos : Slice (_root_.bald_dso_selection_policy.bald_dynamic.SharedObject (σ := μ))}
    (search : Searches dsos.val n has) (few : dsos.val.length + 1 < 2^32)
    {g : Before τ} {h : After μ} (same : SameGlobal g h) (named : _root_.bald_resolve_bind_undefined.bald_resolve_types.Global.impl.name g = ok n)
    (bound : BoundTo (dsos.val.map library) n g)
    {retained : Slice DsoId} {reordered : Bool} {skipped : Std.Usize} {files : List SharedFile}
    (looks : List.Forall₂ (fun id file => ∃ u, dsos.val[place id]? = some u ∧ Looks (library u) file) retained.val files)
    (short : skipped.val ≤ retained.val.length) (idle : Idle dsos n has (retained.val.take skipped.val) (retained.val.drop skipped.val))
    (order : reordered = false → retained.val.Pairwise fun a b => place a < place b)
    (clean : 0#u8 ∉ n.val) (single : doubled n.val = none) {o : Outlook} (free : letters n.val ∉ o.supplied) {out}
    (ran : _root_.bald_dso_selection_policy.settled_metadata dsos h (retained,reordered) skipped false = ok out) :
    ((show Std.U32 from out.1).val = 0 ∧ ∀ file ∈ files, file.supplier o (letters n.val) = none) ∨
      ∃ (k : Nat) (id : DsoId) (u : _) (file : SharedFile) (d : Found), retained.val[k]? = some id ∧ dsos.val[place id]? = some u ∧ files[k]? = some file ∧
        (∀ file' ∈ files.take k, file'.supplier o (letters n.val) = none) ∧ (show Std.U32 from out.1).val = place id + 1 ∧
        out.2 = (_root_.bald_dso_selection_policy.importType (KeptLibraries.record d),d.size) ∧
        (Marks file d (letters n.val) ∨ ∃ s, file.supplier o (letters n.val) = some s ∧ Of (library u) file d s) := by
  have inside : ∀ id ∈ retained.val, place id < dsos.val.length := by
    intro id mem
    obtain ⟨k,low,rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨u,lib,_⟩ := (List.forall₂_iff_get.mp looks).2 k low (by rw [← looks.length_eq]; exact low)
    exact (List.getElem?_eq_some_iff.mp lib).1
  have named' := same.«name» n named
  refine KeptLibraries.kept_library answers looks clean single free ?_
  rcases bound with ⟨_,open_⟩ | ⟨k,u,d,source,weak,lib,own,before,is,number⟩
  · refine _root_.bald_dso_selection_policy.settles_open inside (by omega) ?_ named' search short idle ran
    rcases open_ with is | is | ⟨kind,size,weak,is⟩
    · exact .inl (same.weak is)
    · exact .inr (.inl (same.deferred is))
    · refine .inr (.inr ⟨_,_,_,_,same.import_ _ _ _ _ is,fun id yes => ?_⟩)
      unfold Bound at yes
      have zero : (show Std.U32 from _root_.bald_resolve_bind_undefined.bald_resolve_types.DynamicSource.UNRESOLVED).val = 0 := by
        simp [_root_.bald_resolve_bind_undefined.bald_resolve_types.DynamicSource.UNRESOLVED]
      exact absurd (zero.symm.trans yes) (by omega)
  · rw [List.getElem?_map] at lib
    obtain ⟨v,at_,rfl⟩ := Option.map_eq_some_iff.mp lib
    have low := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨id,here_⟩ : ∃ id : DsoId, place id = k := by
      refine ⟨(⟨BitVec.ofNat _ k⟩ : Std.U32),?_⟩
      show (BitVec.ofNat 32 k).toNat = k
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine _root_.bald_dso_selection_policy.settles inside (by omega) (same.import_ _ _ _ _ is) named' search short idle order
      ⟨id,v,KeptLibraries.record d,by unfold Bound; rw [here_]; exact number,by rw [here_]; exact at_,answers v _ own,by rw [same_type]; rfl,fun x less w lib' => ?_⟩ ran
    rw [answers w _ (before (library w) (by
      rw [← List.map_take]
      refine List.mem_map_of_mem (List.mem_of_getElem? (i := place x) ?_)
      rw [List.getElem?_take,ite_eq_left (by omega)]; exact lib'))]
    rfl

#print axioms bound_to
#print axioms imported_library
end ImportedLibraries
