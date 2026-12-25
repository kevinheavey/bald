import ImportedLibraries
import LinkWitness
import RetainedWitness

/-! An example for `imported_library` and `kept_library`, so that their assumptions can hold together. Of three libraries, the first and the last have `f`. Bald binds `f` to
the first one, which `--as-needed` then leaves out, and skips the second one, which hasn't the name. So the import goes to the last one, as in the reference. -/
open Aeneas Aeneas.Std Result
open SystemLink (SharedFile)
namespace ImportedLibraries
open _root_.bald_dynamic (Looks Marks Of letters doubled)
open _root_.bald_resolve_bind_undefined (Lib Found)
open _root_.bald_dso_selection_policy (place Takes)
namespace Example
open _root_.bald_dynamic.ByHand (f symbol looks)
open _root_.bald_dso_selection_policy.Example (libraries left x)
attribute [local instance] _root_.bald_resolve_bind_undefined.Example.kinds _root_.bald_resolve_bind_undefined.Example.calls
  _root_.bald_dso_selection_policy.Example.kinds _root_.bald_dso_selection_policy.Example.calls

abbrev Binds := _root_.bald_resolve_bind_undefined.Example.World
abbrev Settles := _root_.bald_dso_selection_policy.Example.World

/-- The same library in the translation of the parser. -/
def library (u : _root_.bald_dso_selection_policy.bald_dynamic.SharedObject (σ := Settles)) : Lib _root_.bald_dynamic.World :=
  _root_.bald_dynamic.ByHand.library (if u.has_version_definitions then [(f,symbol)] else [])

/-- A library without symbols, as the reference reads it. -/
def bare : SharedFile := {_root_.bald_dynamic.sampleFile with symbols := #[]}

private theorem bare_looks : Looks (_root_.bald_dynamic.ByHand.library []) bare := by
  intro k _ single
  refine .inl ⟨by rw [_root_.bald_dynamic.ByHand.defines _ _ single]; simp [_root_.bald_dynamic.bald_dso_definitions.look],?_⟩
  rw [SystemLink.Stages.firsts_get]; rfl

/-- What Bald made of the open name `f`: an import from the first library. -/
def bound : Before Binds := ⟨f,1#u32,.Dynamic 1#u32 1#u8 4#u64 false,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

private theorem text : f.val = [102#u8] := Slice.from_val _ _
private theorem clean : 0#u8 ∉ f.val := by rw [text]; decide
private theorem single : doubled f.val = none := by rw [text]; decide
private theorem all : libraries.val = [_root_.bald_dso_selection_policy.Example.library true,_root_.bald_dso_selection_policy.Example.library false,
    _root_.bald_dso_selection_policy.Example.library true] := Slice.from_val _ _
private theorem rest : left.val = [1#u32,2#u32] := Slice.from_val _ _

private theorem has_ : library (_root_.bald_dso_selection_policy.Example.library true) = _root_.bald_dynamic.ByHand.library [(f,symbol)] := rfl
private theorem hasnt : library (_root_.bald_dso_selection_policy.Example.library false) = _root_.bald_dynamic.ByHand.library [] := rfl

/-- What the search says is what the lookup in the other translation answers. -/
private theorem answers : KeptLibraries.Answers library _root_.bald_dso_selection_policy.Example.has f := by
  intro u o ran
  unfold library at ran
  rw [_root_.bald_dynamic.ByHand.defines _ _ single] at ran
  obtain rfl := ParseRun.same ran
  unfold _root_.bald_dso_selection_policy.Example.has
  cases u.has_version_definitions
  · simp [_root_.bald_dynamic.bald_dso_definitions.look]
  · simp [_root_.bald_dynamic.bald_dso_definitions.look]; rfl

private theorem read : List.Forall₂ (fun id file => ∃ u, libraries.val[place id]? = some u ∧ Looks (library u) file) left.val [bare,_root_.bald_dynamic.sampleFile] := by
  rw [all,rest]
  exact .cons ⟨_,rfl,bare_looks⟩ (.cons ⟨_,rfl,looks⟩ .nil)

/-- **The assumptions of `imported_library` hold together**, and the import has the third library. -/
theorem imported_holds : ∃ (id : _root_.bald_dso_selection_policy.bald_input_types.DsoId) (out : _) (d : Found),
    _root_.bald_dso_selection_policy.settled_metadata libraries _root_.bald_dso_selection_policy.Example.wanted (left,false) 1#usize false = ok out ∧ left.val[1]? = some id ∧
      (show Std.U32 from out.1).val = 3 ∧ Of (_root_.bald_dynamic.ByHand.library [(f,symbol)]) _root_.bald_dynamic.sampleFile d 0 := by
  obtain ⟨out,ran,_,third⟩ := _root_.bald_dso_selection_policy.Example.settles_holds
  have same : SameGlobal bound _root_.bald_dso_selection_policy.Example.wanted := ⟨fun _ h => h,fun h => (by cases h),fun h => (by cases h),fun _ _ _ _ h => by cases h; rfl⟩
  have own : (library (_root_.bald_dso_selection_policy.Example.library true)).definition f = ok (some symbol) := by
    rw [has_,_root_.bald_dynamic.ByHand.defines _ _ single]; simp [_root_.bald_dynamic.bald_dso_definitions.look]
  have to_ : BoundTo (libraries.val.map library) f bound :=
    .inr ⟨0,_,symbol,1#u32,false,by rw [all]; rfl,own,fun _ mem => by simp at mem,by
      simp [bound,symbol,_root_.bald_resolve_bind_undefined.importType,_root_.bald_resolve_bind_undefined.record,
        _root_.bald_resolve_bind_undefined.bald_elf_types.STT_GNU_IFUNC],rfl⟩
  have key := imported_library answers (_root_.bald_dso_selection_policy.Example.searches _) (by rw [all]; decide) same rfl to_ read (by rw [rest]; decide)
    _root_.bald_dso_selection_policy.Example.idle (fun _ => by rw [rest]; simp [place]) clean single (o := {}) (by simp) ran
  rcases key with ⟨zero,_⟩ | ⟨k,id,u,file,d,at_,lib,there,_,source,_,what⟩
  · rw [third] at zero; cases zero
  · rw [third] at source
    have two : place id = 2 := by omega
    rw [two,all] at lib
    obtain rfl := Option.some.inj lib
    have name_ : letters f.val = "f" := by rw [text]; decide +kernel
    obtain ⟨supplies,unmarked⟩ := _root_.bald_dynamic.sample_supplies name_
    match k with
    | 0 =>
      rw [rest] at at_
      obtain rfl := Option.some.inj at_
      cases two
    | 1 =>
      obtain rfl := Option.some.inj there
      rcases what with mark | ⟨s,yes,of_⟩
      · exact absurd mark.defined_ unmarked
      · obtain rfl := Option.some.inj (yes.symm.trans supplies)
        exact ⟨id,out,d,ran,at_,third,of_⟩
    | k+2 => cases there

#print axioms imported_holds
end Example
end ImportedLibraries
