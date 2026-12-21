import WrapRequest

/-! Symbol availability can change between requests. A reply constrains
the callback only on that request, permitting unrelated names and
subsequent lookups to give different answers. Observe every intermediate
selection and the final names after consuming all the requests. -/
open Aeneas Aeneas.Std Result Wasm.Text wrap
namespace Wasm.Wrap
variable {T : Type}

structure Reply (T : Type) where
  request : String
  arg : T
  present : Bool

def decisions (v : List String) : List (Reply T) → List String
  | [] => v
  | h :: t => decisions (consider v h.request h.present) t

def snapshots (v : List String) : List (Reply T) → List (List String)
  | [] => []
  | h :: t =>
    let w := consider v h.request h.present
    w :: snapshots w t

variable (cb : core.ops.function.FnOnce T Str Bool)

def answers (h : Reply T) : Prop :=
  (owned h.request).length ≤ Std.Usize.max ∧
  ∀ q, bytes q = owned h.request → cb.call_once h.arg q = ok h.present

def poll (state : WrapResolution) : List T → Result (List (List String) × WrapResolution)
  | [] => ok ([],state)
  | p :: ps => do
    let step ← WrapResolution.next cb state p
    if step.1 then
      let s ← WrapResolution.names step.2
      let rest ← poll step.2 ps
      ok (s.val :: rest.1,rest.2)
    else fail .panic

theorem replay (s : Slice String) (events : List (Reply T)) (i : Nat) (v : ResolvedWraps)
    (requests : s.val.drop i = events.map Reply.request)
    (room : v.val.length + events.length ≤ Std.Usize.max)
    (valid : ∀ h ∈ events, answers cb h) :
    ∃ w, poll cb (cursor s i v) (events.map Reply.arg) =
      ok (snapshots v.val events,cursor s (i+events.length) w) ∧
      w.val = decisions v.val events := by
  induction events generalizing v i with
  | nil => exact ⟨v,rfl,rfl⟩
  | cons h events ih =>
    obtain ⟨fit,response⟩ := valid h (by simp)
    obtain ⟨q,read,eq⟩ := view h.request fit
    rw [List.length_cons] at room
    rw [List.map_cons] at requests
    obtain ⟨w,run,change⟩ := answer cb s i v requests q read h.arg h.present
      (response q eq) (by omega)
    have space : w.val.length + events.length ≤ Std.Usize.max := by
      rw [change,consider]
      split
      · simp only [List.length_append,List.length_cons,List.length_nil]; omega
      · omega
    obtain ⟨endVec,go,final⟩ := ih (i+1) w (move s i requests).2 space
      (fun e he => valid e (List.mem_cons_of_mem _ he))
    obtain ⟨names,readNames,denote,_⟩ := observe (cursor s (i+1) w)
    change names.val = w.val at denote
    refine ⟨endVec,?_,by rw [decisions,← change]; exact final⟩
    simp only [List.map_cons,poll,run,bind_ok,↓reduceIte,readNames,go,denote,
      snapshots,change,List.length_cons]
    rw [show i + 1 + events.length = i + (events.length + 1) by omega]

theorem history (r : WrapNames) (events : List (Reply T))
    (requests : r.order.val = events.map Reply.request)
    (valid : ∀ h ∈ events, answers cb h) :
    ∃ init last names done, WrapNames.resolve r = ok init ∧
      poll cb init (events.map Reply.arg) = ok (snapshots [] events,last) ∧
      (∀ p, WrapResolution.next cb last p = ok (false,last)) ∧
      WrapResolution.finish last = ok done ∧ ResolvedWraps.names done = ok names ∧
      names.val = decisions [] events := by
  have size : r.order.val.length = events.length := by rw [requests,List.length_map]
  have bound := r.order.property
  let s := r.order.deref
  have read : s.val = r.order.val := Slice.from_val ..
  have eq : s.val.drop 0 = events.map Reply.request := by simp [read,requests]
  let empty : ResolvedWraps := alloc.vec.Vec.from [] (by simp)
  have blank : empty.val = [] := Slice.from_val ..
  obtain ⟨w,run,final⟩ := replay cb s events 0 empty eq
    (by rw [blank]; simp; omega) valid
  rw [blank] at run final
  have noMore : s.val.drop (0+events.length) = [] := by simp [read,requests]
  obtain ⟨names,_,denote,finish,published⟩ := observe (cursor s (0+events.length) w)
  refine ⟨cursor s 0 empty,_,names,w,?_,run,stop cb s _ w noMore,finish,published,denote.trans final⟩
  simp only [WrapNames.resolve,core.slice.Slice.iter,bind_ok]
  rfl

#print axioms replay
#print axioms history
end Wasm.Wrap
