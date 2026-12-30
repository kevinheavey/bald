import ArgsPeCompat
import CliText
import LiteralText
import Straight

/-! Plugin options of a MinGW link: which are for the driver alone, which go to the backend and which are refused. -/
open Aeneas Aeneas.Std Result bald_args_pe_compat
open CliText
namespace PePluginOption
variable {σ : Type} [Foreign σ]
set_option linter.unusedSimpArgs false

/-- Options without a value, and those with one after an equals sign. -/
def plain : List Str := [toStr "emit-asm",toStr "emit-llvm",toStr "disable-verify",toStr "save-temps",toStr "thinlto",
  toStr "cs-profile-generate"]

def valued : List Str := [toStr "mcpu",toStr "jobs",toStr "cache-dir",toStr "cache-policy",toStr "lto-partitions",
  toStr "lto-wrapper",toStr "cs-profile-path",toStr "dwo_dir"]

/-- Backend options start with a dash, `O` gives a level, and GCC's wrapper is a path. -/
def known (wrapper : Bool) (option : Str) (parts : Str × Option Str) : Bool :=
  (bytes option).head? = some 45#u8 || (bytes option).head? = some 79#u8 || wrapper ||
    match parts.2 with
    | none => decide (parts.1 ∈ plain)
    | some _ => decide (parts.1 ∈ valued)

private theorem starts_byte (s : Str) (c : Char) (b : Std.U8) (byte : core.str.pattern.character c = [b]) :
    core.str.Str.starts_with core.str.pattern.PatternChar s c = ok (decide ((bytes s).head? = some b)) := by
  rw [startsChar,byte]
  congr 1
  cases bytes s with
  | nil => rfl
  | cons x xs =>
    rw [List.isPrefixOf,List.isPrefixOf,Bool.and_true,Bool.beq_eq_decide_eq]
    simp [eq_comm]

private theorem pick {p : Prop} {_ : Decidable p} {x : Result Bool} {b : Bool} (h : x = ok b) :
    (if p then ok true else x) = ok (decide p || b) := by
  subst h; by_cases k : p <;> simp [k]

private theorem never {p : Prop} {_ : Decidable p} {x : Result Bool} {b : Bool} (h : x = ok b) :
    (if p then ok false else x) = ok (!decide p && b) := by
  subst h; by_cases k : p <;> simp [k]

/-- A raw request for an index is dropped with any list after it, for lists of any bytes. -/
theorem index_dropped (option : Str)
    (h : option = toStr "thinlto-index-only" ∨ bytes (toStr "thinlto-index-only=") <+: bytes option) :
    ignore_mingw_plugin_option option = ok (.Ok true) := by
  unfold ignore_mingw_plugin_option
  rcases h with rfl | h
  · simp
  · by_cases e : option = toStr "thinlto-index-only"
    · subst e; simp
    · simp [e,starts,List.isPrefixOf_iff_prefix.mpr h]

/-- Every other known option goes on, and an unknown one is an error. -/
theorem plugin_exact (option : Str) (wrapper : Bool) (parts : Str × Option Str)
    (no : ¬(option = toStr "thinlto-index-only" ∨ bytes (toStr "thinlto-index-only=") <+: bytes option))
    (gcc : bald_args_state.is_gcc_lto_wrapper option = ok wrapper) (split : bald_args_pe.split_value option '=' = ok parts) :
    ignore_mingw_plugin_option option = ok (if known wrapper option parts then .Ok false else .Err ()) := by
  have dash := starts_byte option '-' 45#u8 (by decide +kernel)
  have level := starts_byte option 'O' 79#u8 (by decide +kernel)
  have all : known_plugin_option option = ok (known wrapper option parts) := by
    obtain ⟨head,value⟩ := parts
    unfold known_plugin_option
    simp only [dash,level,gcc,split,core.str.traits.PartialEqStr.eq,bind_ok]
    cases value with
    | none =>
      refine Eq.trans (pick (pick (pick (pick (pick (pick (pick (pick (pick (never (never (never (never (never (never (never (never rfl))))))))))))))))) ?_
      simp [known,plain,Bool.or_assoc]
    | some v =>
      refine Eq.trans (pick (pick (pick (never (never (never (never (never (never (pick (pick (pick (pick (pick (pick (pick (pick rfl))))))))))))))))) ?_
      by_cases h : head ∈ valued
      · simp only [valued,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h | h | h | h | h | h | h <;> subst h <;> simp [known,valued,LiteralText.toStr_inj]
      · simp only [known,h]
        simp only [valued,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
        simp [h,Bool.or_assoc]
  rw [not_or] at no
  have start : (bytes (toStr "thinlto-index-only=")).isPrefixOf (bytes option) = false :=
    Bool.eq_false_iff.mpr fun h => no.2 (List.isPrefixOf_iff_prefix.mp h)
  unfold ignore_mingw_plugin_option
  simp only [core.str.traits.PartialEqStr.eq,no.1,decide_false,starts,start,all,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  split
  · rfl
  · exact (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))

theorem dropped_example : ignore_mingw_plugin_option (toStr "thinlto-index-only=list") = ok (.Ok true) :=
  index_dropped (σ := σ) _ (.inr (List.isPrefixOf_iff_prefix.mp (by decide +kernel)))

end PePluginOption

-- Outside of the variables above.
namespace PePluginOption

/-- Nothing is GCC's wrapper. -/
local instance : Foreign Unit where
  function0 _ := ok false

theorem split_example : bald_args_pe.split_value (toStr "jobs=4") '=' = ok (toStr "jobs",some (toStr "4")) := by
  obtain ⟨v,run,is⟩ := CliText.split (toStr "jobs=4") '=' 61#u8 (by decide +kernel)
  have parts : partition 61#u8 (bytes (toStr "jobs=4")) = some (bytes (toStr "jobs"),bytes (toStr "4")) := by decide +kernel
  rw [parts] at is
  obtain ⟨⟨a,b⟩,rfl,eq⟩ := Option.map_eq_some_iff.mp is
  simp only [Prod.mk.injEq] at eq
  unfold bald_args_pe.split_value
  refine (Straight.pass run _).trans ?_
  rw [CliText.same.mpr eq.1,CliText.same.mpr eq.2]
  rfl

theorem plugin_example : ignore_mingw_plugin_option (toStr "jobs=4") = ok (.Ok false) := by
  rw [plugin_exact (toStr "jobs=4") false _ ?_ rfl split_example]
  · congr 1
    rw [ite_eq_left (by decide +kernel)]
  · rw [← List.isPrefixOf_iff_prefix]
    decide +kernel

#print axioms index_dropped
#print axioms plugin_exact
#print axioms dropped_example
#print axioms plugin_example
end PePluginOption
