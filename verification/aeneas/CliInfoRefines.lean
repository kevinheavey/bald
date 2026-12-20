import CliInfo
import CliInputs
import CliByteBoundary
import IteratorStream

/-! Run the extracted handler over normalized heads in order, stopping
at the driver's first immediate reply. Check short version separately
on the actual input records that reach that decision. -/
open Aeneas Aeneas.Std Result bald_args_state bald_args_state.bald_args_common
open CliNumeric core.iter.traits.iterator
namespace CliInfo.Extracted

variable {σ : Type} [Payloads σ]

def request : Notice → PrintRequest
  | .help => .Help
  | .version => .Version

def response (s : Pending) (f : Flag) : Decision → ParseAction × Bool × Option PrintRequest
  | .inl n => (.Print (request n), s.short, s.long.map request)
  | .inr next => (if f = .other then .Unrecognized else .Handled, next.short, next.long.map request)

theorem recognized (w : String) (h : w.toByteArray.size ≤ Std.U32.max) (lld : Bool) (s : Pending) :
    information.ParseAction.information (toStr w h) lld s.short (s.long.map request) =
      ok (response s (flag w) (step lld s (flag w))) := by
  simp only [information.ParseAction.information, core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq,
    identical, flag]
  split_ifs <;> simp_all
  all_goals cases lld <;> cases hs : s.long <;> simp_all [step, response, request]

theorem declined (w : String) (h : w.toByteArray.size ≤ Std.U32.max) (lld b : Bool)
    (deferred : Option PrintRequest) (other : flag w = .other) :
    information.ParseAction.information (toStr w h) lld b deferred = ok (.Unrecognized, b, deferred) := by
  unfold flag at other
  simp only [information.ParseAction.information, core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq, identical]
  split_ifs at * <;> simp_all

abbrev Reply := Sum PrintRequest (Bool × Option PrintRequest)

def run (lld : Bool) (short : Bool) (deferred : Option PrintRequest) : List Str → Result Reply
  | [] => ok (.inr (short, deferred))
  | w :: ws => do
    let (action, b, r) ← information.ParseAction.information w lld short deferred
    match action with
    | .Print n => ok (.inl n)
    | _ => run lld b r ws

def finish : Decision → Reply
  | .inl n => .inl (request n)
  | .inr s => .inr (s.short, s.long.map request)

theorem history (lld : Bool) (s : Pending) (word : String → Str) (ws : List String)
    (valid : ∀ w ∈ ws, ∃ h, word w = toStr w h) :
    run lld s.short (s.long.map request) (ws.map word) = ok (finish (expected lld s (ws.map flag))) := by
  rw [← CliInfo.history]
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨h, eq⟩ := valid w (by simp)
    have next := fun s => ih s (fun w h => valid w (List.mem_cons_of_mem _ h))
    rw [List.map_cons, eq, run, recognized, bind_ok, List.map_cons, scan]
    cases step lld s (flag w) with
    | inl n => rfl
    | inr t =>
      cases flag w <;> exact next t

theorem heads (lld : Bool) (s : Pending) (word : String → Str) (arity : CliGroups.Arity)
    (ws : List String) (valid : ∀ w ∈ ws, ∃ h, word w = toStr w h) :
    run lld s.short (s.long.map request) ((CliGroups.split arity ws).options.map (fun g => word g.head)) =
      ok (finish (expected lld s (flags arity ws))) := by
  have all : ∀ w ∈ (CliGroups.split arity ws).options.map CliGroups.Group.head,
      ∃ h, word w = toStr w h := by
    intro w mem
    apply valid
    obtain ⟨g, h, rfl⟩ := List.mem_map.mp mem
    have original := CliGroups.partition arity ws
    rw [← original]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, h, by simp⟩)
  simpa only [flags, List.map_map, Function.comp_def] using history lld s word _ all

def action : Banner → ShortVersion
  | .silent => .Silent
  | .stderr => .Stderr
  | .stop => .Stop
  | .proceed => .Continue

open ShortVersion.select.closure.Insts in
theorem short (requested ld64 elfLld : Bool) (inputs : Slice Input) :
    ShortVersion.select requested ld64 elfLld inputs =
      ok (action (banner requested ld64 elfLld (inputs.val.map Input.direct))) := by
  obtain ⟨j, found⟩ := IteratorStream.any (IteratorSliceIter Input) CoreOpsFunctionFnMutTupleShared2InputBool
    () Input.direct (fun _ => rfl) (IteratorStream.slice inputs)
  cases requested <;> cases ld64 <;> cases elfLld <;>
    simp [ShortVersion.select, banner, action, core.slice.Slice.iter, core.slice.iter.IteratorSliceIter.any,
      found, core.slice.Slice.is_empty]
  all_goals split_ifs <;> simp_all

end CliInfo.Extracted
