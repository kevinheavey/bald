import WasmQueue
import WasmQueueCases

/-! The run of [WasmQueueCases] meets the hypotheses of the theorem about the queue. -/
open Aeneas Aeneas.Std Result bald_wasm_input_queue ParseRun WasmArrivals WasmQueueCases
namespace WasmQueueExample

theorem reads : WasmQueue.Reads twice (fun a b => b = 2*a) (fun a b => b = 2*a) := by
  intro p e l o m p' e' l' o' m' run
  have all : ∀ l : List Nat, List.Forall₂ (fun a b => b = 2*a) l (l.map (2*·)) := fun l => by
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons rfl ih
  simp only [twice] at run
  split at run
  · cases same run
    exact ⟨rfl,rfl,⟨_,by simp,all _⟩,_,by simp,all _⟩
  · exact absurd run (by simp)

theorem must_ok {α : Type} {r : Result (core.result.Result Unit Unit × α × Unit)} {q} (h : must r = ok q) : r = ok (.Ok (),q,()) := by
  obtain ⟨⟨x,q',⟨⟩⟩,run,h⟩ := bind_ok.mp h
  cases x with
  | Ok u => cases same h; exact run
  | Err e => exact absurd h (by simp)

theorem linked {os ms ps} (run : link = ok (os,ms,ps)) :
    Read (fun a b => b = 2*a) (fun a b => b = 2*a) [.waits 10,.object 0,.object 1,.waits 11,.waits 12,.object 2,.member 7] 0 os.val (ms.val.zip (ps.val.map (·.val))) := by
  unfold link at run
  obtain ⟨_,a,run⟩ := bind_ok.mp run
  obtain ⟨_,b,run⟩ := bind_ok.mp run
  obtain ⟨_,c,run⟩ := bind_ok.mp run
  obtain ⟨_,d,run⟩ := bind_ok.mp run
  obtain ⟨_,e,run⟩ := bind_ok.mp run
  obtain ⟨_,f,run⟩ := bind_ok.mp run
  obtain ⟨_,g,run⟩ := bind_ok.mp run
  obtain ⟨_,h,run⟩ := bind_ok.mp run
  have := (WasmQueue.queue_exact reads (.member (.object (.archive (.object (.object (.archive (.new a) b) (must_ok c)) (must_ok d)) e) (must_ok f)) (must_ok g)) (must_ok h) run).2
  simpa [vec] using this

#guard (match link.match with | .ok (os,ms,ps) => os.val == [0,2,4] && ms.val == [20,22,24,7] && ps.val.map (·.val) == [0,2,2,3] | _ => false)
#print axioms linked
end WasmQueueExample
