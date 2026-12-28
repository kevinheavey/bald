import DriverCacheOpenEntry
import DriverCacheOpenCases

namespace DriverCacheOpen.Controls
open Aeneas Aeneas.Std Result bald_input_cache_state
section
open DriverCacheOpenCases

#guard CacheOpenRead == some (1,some 42,false,true)
#guard CacheOpenFlag == some (1,some 42,true,true)
#guard inspect .Disabled 4 false == none
#guard inspect .Default 0 true == none
#guard inspect (.Path (2 : Nat)) 4 false == none
#guard inspect (.Path (3 : Nat)) 4 false == some (3,none,false,true)

/-- Swapping a readable default for a named file still opens a session,
but the record from path 1 cannot come from path 3. -/
theorem swapped :
    bald_input_cache_format.load (σ := Nat) () (1 : Nat) ≠
      bald_input_cache_format.load (σ := Nat) () (3 : Nat) := by
  intro h
  cases Result.ok_injective (a₁ := some (42 : Nat)) (a₂ := none) h

end
open LinkReference.Equivalence

local instance : bald_input_cache_store.Foreign Bool :=
  ⟨fun _ => Unit,fun _ _ => Bool,Nat,Bool,Unit,Unit,Unit,Unit,fun _ => Unit,Unit,Unit,
    Option,Unit,Std.U32,Unit,Unit,fun _ => Unit,Unit⟩

local instance : bald_input_cache_store.Calls Bool :=
  ⟨fun flag _ => ok flag,fun _ _ _ => ok (),fun _ => ok none,fun _ _ => ok false,
    fun _ _ _ => ok none⟩

local instance : Extra Bool := ⟨DriverCacheOpenCases.types Bool⟩
local instance : Foreign Bool := shared (σ := Bool)

abbrev Row := bald_input_cache_store.bald_input_cache_format.Loaded (σ := Bool)

abbrev callbacks (row : Option Row) : Calls Bool :=
  ⟨ok,fun _ _ => ok false,ok,ok,ok,fun _ => ok none,fun _ => ok (),
    fun _ _ _ => ok false,ok (),ok (),fun _ => ok (),ok (),
    fun _ => ok (some (1 : Nat)),fun _ _ => ok (),
    fun _ p => ok (if Nat.beq p 1 then row else none),ok (),
    fun _ _ => ok (some true),ok (),fun _ => ok (),ok ⟨alloc.vec.Vec.new _⟩,
    fun _ => ok (),fun _ => ok (),fun _ => ok ()⟩

private theorem nextCall {α β : Type} {m : Result α} {f : α → Result (Option β)}
    {v : α} {P : β → Prop} (hm : m = ok v)
    (h : ∃ y, f v = ok (some y) ∧ P y) :
    ∃ y, (m >>= f) = ok (some y) ∧ P y := by
  rw [hm,bind_tc_ok]
  exact h

theorem acquired (row : Option Row) :
    letI := callbacks row
    ∃ c, open_for_output (σ := Bool) () .Default (4 : Nat) 5#u64 7#u64 9#u64 false =
      ok (some c) ∧ c.configuration.loaded = row ∧ c.configuration.incremental = false ∧
      c.status.inputs_only = false := by
  simp only [open_for_output,CacheSession.new,bald_cache_session_config.Configuration.new,
    Std.bind_assoc]
  repeat' refine nextCall rfl ?_
  exact ⟨_,rfl,rfl,rfl,rfl⟩

def disk (bytes : ByteArray) : CoreLink.Files :=
  { read := fun p => if p = "/cache/out" then some bytes else none }

def osPath (p : Nat) : String := if Nat.beq p 1 then "/cache/out" else "/other"

/-- A preexisting, accepted file is still polled in non-incremental
mode. A different path has no bytes. The decoder is a willing callback. -/
theorem warm (row : Row) (bytes : ByteArray) (s : DriverFreshExits.State) :
    letI := callbacks (some row)
    ∃ c, open_for_output (σ := Bool) () .Default (4 : Nat) 5#u64 7#u64 9#u64 false =
        ok (some c) ∧
      DriverPollFresh.Source (disk bytes) {s with cache := some "/cache/out", decode := fun _ => true}
        (some (project (fun _ => ()) c)) ∧
      ¬ DriverPollFresh.Source (disk bytes) {s with cache := some "/other", decode := fun _ => true}
        (some (project (fun _ => ()) c)) ∧
      (project (fun _ => ()) c).configuration.incremental = false ∧
      bald_input_cache_store.bald_input_cache_state.CacheRead.loaded
        (some (project (fun _ => ()) c)) = ok (some row) := by
  let _ := callbacks (some row)
  obtain ⟨c,run,loaded,inc,flag⟩ := acquired (some row)
  refine ⟨c,run,?_,?_,inc,?_⟩
  · refine (fromOpen (disk bytes) {s with cache := some "/cache/out"} (fun _ => some row)
      (fun _ => ()) run osPath ?_ ?_ ?_).1
    · intro buf path sel view
      have h : some (1 : Nat) = some buf := Result.ok_injective sel
      cases Option.some.inj h
      cases Result.ok_injective view
      rfl
    · intro path r h
      cases Result.ok_injective h
      change (if Nat.beq path 1 then some row else none) = _
      simp [disk,osPath]
      split <;> rfl
    · intro x hx
      cases hx
      exact ⟨_,none,rfl,rfl⟩
  · intro wrong
    obtain ⟨_,_,eqPath,file,_⟩ := wrong.origin _ rfl row loaded
    cases Option.some.inj eqPath
    cases file
  · rw [DriverPollFresh.poll _ (flag := false) (recovery := none) _ rfl]
    · exact congrArg ok loaded
    · exact congrArg ok flag

#print axioms swapped
#print axioms acquired
#print axioms warm
end DriverCacheOpen.Controls
