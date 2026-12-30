import PeWeakGnu
import PeWeakClaimExample
import RunForward

/-! The files of `PeWeakExample` in a link called `ld`. The first weak definition of `n`, an anti-dependency for `a`, counts there, and no later one replaces it. An import
record of code defines `f`. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_weak
open PeLink PeLink.Meaning
open PeWeakRust PeWeakExample
open PeLinkChosenExample.Twice (first second)
namespace PeWeakGnuExample
set_option linter.unusedSimpArgs false

def begin : bald_pe_weak.Selection := { start with msvc := false, gnu_ld := true }

theorem no_name {h h'} : @Eq (Slice Std.U8) (.from [] h) (toStr "<auto-import>" h') ↔ False := by
  refine ⟨fun e => ?_,False.elim⟩
  have := congrArg (fun s : Slice Std.U8 => s.val.length) e
  rw [Slice.from_val] at this
  have long : (toStr "<auto-import>" h' : Slice Std.U8).val.length ≠ 0 := by unfold toStr; rw [Slice.from_val,List.length_map]; decide +kernel
  exact long this.symm
theorem no_name' {h h'} : @Eq Str (.from [] h) (toStr "<auto-import>" h') ↔ False := no_name

set_option maxRecDepth 100000 in
theorem loads : bald_pe_weak.Selection.load_auto_imports false begin objects false = ok {begin with auto_imports_loaded := true} := by
  forward [begin, start, objects, object, no_name, no_name']

def done : bald_pe_weak.Selection :=
  { begin with names := ⟨[(m1.name,m1.fallback),(n1.name,n1.fallback)]⟩, «local» := .from [m1] (by scalar_tac), auto_imports_loaded := true }

theorem made : (bald_pe_weak.Selection.is_imported.closure.Insts.CoreOpsFunctionFnOnceTupleHashMapVecU8BoolFxBuildHasherGlobal (σ := Unit)).call_once records () = ok PeWeakExample.code := code_is

set_option maxRecDepth 100000 in
theorem runs_ (par : bald_par.Par) : bald_pe_weak.Selection.insert_groups false begin par objects groups false records = ok done := by
  forward [begin, start, objects, object, groups, n1, n2, f1, m1, bytes, no_name, no_name', ↓made, PeWeakExample.code, done, symbol_at, symbol, bald_coff_types.SymbolId.index,
    bald_coff_types.IMAGE_SYM_ABSOLUTE, bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL, bald_coff_types.IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY, std.collections.hash.map.HashMap.len,
    std.collections.hash.map.HashMap.entry, std.collections.hash.map.place, std.collections.hash.map.Entry.or_insert, std.collections.hash.map.Entry.entries]

theorem short : ∀ a ∈ flat, a.name.val.length = 1 ∧ a.fallback.val.length = 1 ∧ a.object.val < 2 := by
  intro a ma
  simp only [flat,List.mem_cons,List.not_mem_nil,or_false] at ma
  rcases ma with rfl | rfl | rfl | rfl <;> simp [n1,n2,f1,m1,bytes]

theorem usual : ∀ a ∈ (groups.val.map (·.val)).flatten, Usual objects a := by
  rw [flat_is]
  intro a ma
  obtain ⟨_,b,c⟩ := short a ma
  refine ⟨fun co at_ => ?_,fun h => ?_⟩
  · cases ok_injective ((indexed c).symm.trans at_); rfl
  · rw [no_prefix (by omega)] at h; cases ok_injective h

theorem gnu : Gnu (σ := Unit) objects begin PeWeakExample.code := ⟨rfl,rfl,rfl,rfl,.inl rfl,fun _ h => by cases h⟩

theorem apart : Apart objects := by
  intro o mem b h
  have : o = object := by simpa [objects] using mem
  subst this
  have run : (do
      let s ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref object.name
      bald_coff_types.SyntheticObject.is .AutoImport s) = ok false := by forward [object, no_name, no_name']
  exact (ok_injective (run.symm.trans h)).symm

theorem not_f : f1.name ≠ n1.name := fun e => by have := congrArg (fun s : Bytes => s.val) e; simp [f1,n1,bytes] at this

theorem both : named n1.name (groups.val.map (·.val)).flatten = [n1,n2] := by
  have nm : m1.name ≠ n1.name := fun e => by have := congrArg (fun s : Bytes => s.val) e; simp [m1,n1,bytes] at this
  rw [flat_is]
  simp [named,flat,not_f,nm,show n2.name = n1.name from rfl]

/-- No import record has the name `n`. -/
theorem no_import : coded PeWeakExample.code n1.name = none := by
  have : ¬n1.name = f1.name := fun e => not_f e.symm
  have same_ : (alloc.vec.Vec.from [102#u8] (by scalar_tac)).deref = f1.name := (Slice.eq_iff _ _).mpr (by simp [alloc.vec.Vec.deref,f1,bytes])
  simp [coded,PeWeakExample.code,same_,this]

/-- Bald hears both definitions of `n`. -/
theorem heard : named n1.name (kept_gnu objects PeWeakExample.code (groups.val.map (·.val)).flatten) = [n1,n2] := by
  have same : ∀ l, named n1.name (kept_gnu objects PeWeakExample.code l) = kept_gnu objects PeWeakExample.code (named n1.name l) := fun l => by
    simp only [named,kept_gnu,List.filter_filter,Bool.and_comm]
  rw [same,both]
  have no1 : ¬Imported objects PeWeakExample.code n1 := fun ⟨_,h,_⟩ => by rw [no_import] at h; cases h
  have no2 : ¬Imported objects PeWeakExample.code n2 := fun ⟨_,h,_⟩ => by rw [show n2.name = n1.name from rfl,no_import] at h; cases h
  simp [kept_gnu,no1,no2]

/-- **Bald's row for `n` is the first definition's**, as in the link. -/
theorem counts_gnu (par : bald_par.Par) : ∃ (r : Resolved) (s : bald_pe_weak.Selection), bald_pe_weak.Selection.insert_groups false begin par objects groups false records = ok s ∧
    find s.names n1.name = some n1.fallback ∧ ∃ f k o y z w, Weakly r "n" "a" f k o y z w := by
  obtain ⟨r1,r,ran1,ran,files,own,lax,weaks,chosen⟩ := PeLinkChosenExample.Twice.loaded_first
  have row : find done.names n1.name = some n1.fallback := by
    have := insert_groups_gnu code_is gnu rfl apart usual (runs_ par) n1.name
    rwa [heard] at this
  let T : Lookup := ⟨fun _ => none,fun m => if m = "n" then some "a" else none,fun _ => false,fun _ => none⟩
  have built : r.Built := .load (.load (.start false .first) ran1) ran
  have rows := weak_table_gnu (r := r) (known := (· = "n")) (T := T) (seen := seen) code_is gnu rfl apart usual (runs_ par) weaks PeWeakClaimExample.spelt_ built lax
    (fun N m h => by
      simp only [T] at h
      split at h
      · next e => subst e; cases h; exact ⟨n1.name,n1.fallback,PeWeakClaimExample.spelled_n,row,by simp only [n1,bytes,Slice.from_val]; decide⟩
      · cases h)
    (fun k v _ _ is => by
      have same : k = n1.name := (Slice.eq_iff _ _).mpr (SpelledOrder.spelled_inj (is.trans PeWeakClaimExample.spelled_n.symm))
      subst same
      exact ⟨by rw [PeWeakClaimExample.spelled_n]; exact PeWeakClaimExample.silent files own,
        by rw [heard,PeWeakClaimExample.spelled_n]; exact PeWeakClaimExample.told files,_,"a",false,4,by rw [PeWeakClaimExample.spelled_n]; exact chosen,rfl⟩)
  obtain ⟨f,k,o,y,z,w,h⟩ := rows "n" "a" rfl rfl rfl
  exact ⟨r,done,runs_ par,row,f,k,o,y,z,w,h⟩

#print axioms counts_gnu
end PeWeakGnuExample
