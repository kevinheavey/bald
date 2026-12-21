import KindPolicy
import KindNames

/-! The three independent checks are all performed before diagnostics
are assembled. The explicit table conflict is still a valid configuration. -/
open Aeneas Aeneas.Std Result kind kind.policy_input
namespace Wasm.Kind

def threads (x : ThreadRequests) : Option Threading :=
  match x.shared_memory,x.cooperative with
  | false,false => some .Single
  | true,false => some .SharedMemory
  | false,true => some .Cooperative
  | true,true => none

theorem threading (x : ThreadRequests) :
    ThreadRequests.resolve x = ok (threads x) := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> rfl

def faults (q : Requests) (m : memory.Requests) (t : table.Requests)
    (f : ThreadRequests) : InterfaceConflicts :=
  ⟨if invalid t q then some (conflicts t q) else none,
   q.shared && m.export.isSome, f.shared_memory && f.cooperative⟩

def join (q : Requests) (m : memory.Requests) (t : table.Requests) (f : ThreadRequests) :
    core.result.Result Interfaces InterfaceConflicts :=
  match binding m q, configured t q f.cooperative, threads f with
  | some a,.Ok b,some c => .Ok ⟨a,b,c⟩
  | _,_,_ => .Err (faults q m t f)

theorem interfaces (q : Requests) (m : memory.Requests) (t : table.Requests)
    (f : ThreadRequests) :
    connection q m t f = ok (join q m t f) := by
  have ts := configure t q f.cooperative
  unfold setup at ts
  have missing : (binding m q).isNone = (q.shared && m.export.isSome) := by
    unfold binding
    split <;> rename_i h
    · simp [h]
    simp only [h]
    split <;> simp
    cases m.import <;> simp
    split <;> rfl
  have noThreads : (threads f).isNone = (f.shared_memory && f.cooperative) := by
    obtain ⟨a,b⟩ := f
    cases a <;> cases b <;> rfl
  simp only [connection, Requests.interfaces, memoryKind, ts, threading, bind_ok,
    join,faults,← missing,← noThreads]
  cases binding m q <;> cases threads f <;> unfold configured <;>
    cases invalid t q <;> cases t.export && t.import <;>
    simp [core.result.Result.err]

#print axioms threading
#print axioms interfaces
end Wasm.Kind
