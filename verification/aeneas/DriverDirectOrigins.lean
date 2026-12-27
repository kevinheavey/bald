import ParseRun
import InputParse

/-! The origin at the return of the ELF parser. The caller in
bald-input-expansion-units still has to set the scan rank. In particular
an ordinary file can already have a nonzero archive_name_len word. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_input_parse.DriverDirectOrigins
open bald_input_origin (Origin)

/-- Only the native-name bit can be set before the caller attaches a rank. -/
def initial (native : Bool) : Origin :=
  ⟨if native then 2147483648#u32 else 0#u32, 0#u32, 0#u32⟩

theorem initial_exact (native : Bool) :
    (do
      let empty ← Origin.Insts.CoreDefaultDefault.default
      Origin.with_native empty native) = ok (initial native) := by
  cases native <;>
    simp only [Origin.Insts.CoreDefaultDefault.default,Origin.with_native,lift,Aeneas.Std.bind_ok,
      ite_true,Bool.false_eq_true,ite_false] <;> rfl

variable {σ : Type} [Foreign σ] [Calls σ]

private theorem initialized {storage nm empty native origin}
    (set : Origin.with_native empty native = ok origin)
    (defaulted : Origin.Insts.CoreDefaultDefault.default = ok empty)
    (query : bald_input_storage.native_names.LinkStorage.has_native_name (σ := σ) storage nm = ok native) :
    ∃ b, bald_input_storage.native_names.LinkStorage.has_native_name storage nm = ok b ∧ origin = initial b := by
  have init := initial_exact native
  rw [defaulted,Aeneas.Std.bind_ok,set] at init
  exact ⟨native,query,same init⟩

/-- Recover the actual storage query, including its argument, from the
successful Some branch. No assumptions on the native-name registry, ELF
layout, cache hits or symbol tables are needed. -/
theorem object_origin {par storage options} {nm : Str} {d : Slice Std.U8} {u}
    (h : object_file (σ := σ) par storage nm d options = ok (.Ok (some u))) :
    u.name = nm ∧ u.storage = storage ∧
      ∃ native, bald_input_storage.native_names.LinkStorage.has_native_name storage nm = ok native ∧ u.origin = initial native := by
  unfold object_file at h
  peel h with b _b
  skip h with _b
  peel h with owner _owner
  peel h with hashing _hash
  peel h with keys _keys
  peel h with r _parse
  pass h with hs e
  subst e
  peel h with probe _probe
  peel h with r _scan
  obtain ⟨r,hs'⟩ := r
  pass h with walk e
  subst e
  cases walk with
  | Lto => cases same h
  | Unaligned => cases same h
  | Object scan =>
    -- LLD can also ask for a missing-symbol-table diagnostic.
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    case' inl => obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    all_goals
      -- Eliminate the error exits of each remaining question mark and
      -- retain the successful calls to default, has_native_name and with_native.
      repeat (first | pass h with value eq | peel h with arg step)
      cases same h
      refine ⟨rfl,rfl,?_⟩
      apply initialized <;> assumption

#print axioms initial_exact
#print axioms object_origin

end bald_input_parse.DriverDirectOrigins
