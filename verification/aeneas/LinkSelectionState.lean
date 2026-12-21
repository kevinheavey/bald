import DynArchiveState
import LinkResolveArchive

/-! Single-writer publication in the archive definition table. The
translated promotion decides whether to store and decoding reads the
stored byte back. The model has one slot per interned input name. -/
open Aeneas Aeneas.Std Result LinkResolve
open bald_resolve_lazy_table Relr.Dynamic.Archive.Extracted
namespace LinkReference.Selection
set_option maxHeartbeats 2000000

def publish (old next : Definition) : Result Definition := do
  let before : Std.U8 := Discriminant.read_discriminant old
  let store ← next.promotion before
  Definition.decode (store.getD before)

theorem published (old next : Definition) :
    ∃ after, publish old next = ok after ∧ byte after = max (byte old) (byte next) := by
  cases old <;> cases next <;>
    simp [publish,Definition.promotion,Definition.decode,byte,
      Discriminant.read_discriminant,Definition.read_discriminant,lift,core.bool.Bool.then_some] <;> exact ⟨_,rfl,rfl⟩

def covers (strength : Nat) (upgrade : Bool) := decide ((if upgrade then 3 else 1) ≤ strength)

theorem pending (state : Definition) (upgrade : Bool) :
    state.needs_provider upgrade = ok (!covers (byte state) upgrade) := by
  cases state <;> cases upgrade <;>
    simp [Definition.needs_provider,defined,core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default,Definition.Insts.CoreCmpPartialEqDefinition.eq,
      byte,Discriminant.read_discriminant,Definition.read_discriminant,covers]

def strength (x : Defn) : Definition :=
  if x.common.isSome then .Common else if x.weak then .Weak else .Real

theorem answers_iff (x : Defn) (d : Demand) :
    answers d x = (x.key == d.ref.key && covers (byte (strength x)) d.upgrade) := by
  cases h : x.common <;> cases w : x.weak <;> cases u : d.upgrade <;>
    simp [answers,strength,h,w,u,covers,byte,Discriminant.read_discriminant,
      Definition.read_discriminant]

end LinkReference.Selection
