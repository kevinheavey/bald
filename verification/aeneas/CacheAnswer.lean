import CacheLookup
import ParseRun

/-! What `lookup` answers: the parser of a link gets tables from the cache only if the cache has an entry for the path, and everything that `belongs`, the bounds of the
names and the checksum of the tables ask for holds of that entry. What it gets are the tables of that entry. -/
open Aeneas Aeneas.Std Result
open ParseRun (same)
namespace CacheAnswer
open bald_input_cache_store
open bald_input_cache_format (Key CachedTables EntryView Loaded)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- **An answer comes from the entry for this path, and only if that is about the object that the link read.** A key whose file could still change (`racy`) gets none. `place`
says where a symbol's name is. -/
theorem lookup_exact {T F : Type} (fn : core.ops.function.Fn F T Std.U32) (f : F) (place : T → Std.U32) {cache : bald_input_cache_state.CacheRead (σ := σ)} {key : Key}
    {size : Std.U64} {symbols : Slice T} {first : Std.Usize} {names probe : Std.U64} {tables : CachedTables} (call : ∀ s ∈ symbols.val, fn.call f s = ok (place s))
    (run : lookup fn cache key size symbols first (names,f) probe = ok (some tables)) :
    key.racy = false ∧ ∃ (l : Loaded (σ := σ)) (path : Slice Std.U8) (e : EntryView (σ := σ)), cache.loaded = ok (some l) ∧ core.str.Str.as_bytes key.path = ok path ∧
      bald_input_cache_index.Index.get (core.convert.AsRefSlice Std.U8) l.index path = ok (some e) ∧ tables = e.tables ∧
      (e.size = size ∧ e.mtime_ns = key.mtime_ns ∧ e.stamp = key.stamp ∧ e.nsyms.val = symbols.val.length ∧ e.first_global.val = first.val ∧
        e.strtab_len = names ∧ e.symtab_hash = probe) ∧
      (tables.globals.val.length = (symbols.val.drop first.val).length ∧
        ∀ p ∈ tables.globals.val.zip (symbols.val.drop first.val), CacheLookup.Inside (UScalar.cast .Usize names) (place p.2).val p.1.len) ∧
      e.tables_intact l.key_check = ok true := by
  unfold lookup at run
  dsimp only at run
  split at run
  · cases same run
  rename_i calm
  obtain ⟨o,loaded,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨cf,went,run⟩ := ParseRun.bind_ok.mp run
  cases o with
  | none => cases same went; simp [core.option.FromResidual.from_residual] at run
  | some l =>
  cases same went
  obtain ⟨path,bytes,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨o,found,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨cf,went,run⟩ := ParseRun.bind_ok.mp run
  cases o with
  | none => cases same went; simp [core.option.FromResidual.from_residual] at run
  | some e =>
  cases same went
  obtain ⟨o,cut,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨cf,went,run⟩ := ParseRun.bind_ok.mp run
  cases o with
  | none => cases same went; simp [core.option.FromResidual.from_residual] at run
  | some globals =>
  cases same went
  have tail : globals.val = symbols.val.drop first.val := by
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get] at cut
    split at cut
    · have := same cut; cases this; simp
    · cases same cut
  obtain ⟨b,belongs_,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨b',is,mean⟩ := CacheLookup.belongs_exact e key { size, count := Slice.len symbols, first_global := first, strtab_len := names, symtab_hash := probe }
  cases same (belongs_.symm.trans is)
  obtain ⟨all,checks,last⟩ := ParseRun.bind_ok.mp run
  cases all with
  | false => simp [core.bool.Bool.then] at last
  | true =>
  cases b with
  | false => simp at checks
  | true =>
  rw [ite_eq_left rfl] at checks
  obtain ⟨t,kept,checks⟩ := ParseRun.bind_ok.mp checks
  obtain rfl : e.tables = t := same kept
  obtain ⟨n,wide,checks⟩ := ParseRun.bind_ok.mp checks
  cases same wide
  obtain ⟨inside,bounds,checks⟩ := ParseRun.bind_ok.mp checks
  obtain ⟨b',is,means⟩ := CacheLookup.bounds_exact fn f place e.tables.globals globals (UScalar.cast .Usize names) fun s mem => call s (by
    rw [tail] at mem; exact List.mem_of_mem_drop mem)
  cases same (bounds.symm.trans is)
  cases inside with
  | false => simp at checks
  | true =>
  rw [ite_eq_left rfl] at checks
  have answer : tables = e.tables := by
    unfold core.bool.Bool.then at last
    rw [ite_eq_left rfl] at last
    obtain ⟨t,made,last⟩ := ParseRun.bind_ok.mp last
    cases same last
    unfold lookup.closure.Insts.CoreOpsFunctionFnOnceTupleCachedTables lookup.closure.Insts.CoreOpsFunctionFnOnceTupleCachedTables.call_once at made
    obtain ⟨_,_,made⟩ := ParseRun.bind_ok.mp made
    exact (same made).symm
  subst answer
  have means := means.mp rfl
  rw [tail] at means
  exact ⟨by simpa using calm,l,path,e,loaded,bytes,found,rfl,by simpa using mean.mp rfl,means,checks⟩

#print axioms lookup_exact
end CacheAnswer
