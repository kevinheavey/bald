import LinkBindingCommon
import LinkSelectionReplay

/-! Feed raw surviving definitions of one name to the two translated
selectors. The returned Global and cache become the next call's inputs.
The reference collects tentative declarations separately. -/
open Aeneas Aeneas.Std Result
open bald_resolve_binding bald_resolve_binding.bald_resolve_types
open LinkResolve LinkBinding.Common
namespace LinkReference.Stream
open Extracted Selector
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Acc := State × Sections

def push (p : Inputs) (i : Std.Usize) (state : Acc) (d : Defn) : Result Acc := do
  if d.common.isSome then
    let (next,s) ← LinkBinding.Common.run state.1.2 (word d.size) d.value
      (⟨BitVec.ofNat _ d.kind⟩) state.2 i (fun _ => ok ())
    ok ((state.1.1,next),s)
  else
    let next ← step p state.1 d
    ok (next,state.2)

def scan (p : Inputs) (i : Std.Usize) (s : Sections) (ds : List Defn) : Result Acc :=
  ds.foldlM (push p i) ((false,start p.initial),s)

/-- Interpret the replay's sticky clear flag as the actual contents of
the cache. A write to a missing slot is a no-op. -/
def project (i : Std.Usize) (s : Sections) (cur : Interleaved.Cursor) : Acc :=
  (cur.2,if cur.1 then s.set i 0#u32 else s)

def snapshot (p : Inputs) (i : Std.Usize) (s : Sections) (x : Summary) (took : Bool) : Acc :=
  project i s (Interleaved.represent p x took)

private theorem twice (i : Std.Usize) (s : Sections) :
    (s.set i 0#u32).set i 0#u32 = s.set i 0#u32 := by
  apply Slice.ext
  simp [List.set_set]

open Relr.Extracted.Reader in
theorem transition (p : Inputs) (i : Std.Usize) (s : Sections)
    (cur : Interleaved.Cursor) (d : Defn) :
    push p i (project i s cur) d = (do
      let next ← Interleaved.update p cur d
      ok (project i s next)) := by
  cases h : d.common.isSome with
  | false => simp [push,Interleaved.update,h,project]
  | true =>
    simp only [push,h,ite_true,cached,Interleaved.update,project,word,scalar,Std.bind_assoc]
    congr 1
    funext pair
    obtain ⟨clear,next⟩ := pair
    cases clear <;> cases cur.1 <;> simp [twice]

theorem projected_replay (p : Inputs) (i : Std.Usize) (s : Sections)
    (k : Nat) (ds : List Defn) (cur : Interleaved.Cursor) :
    (rows ds k).foldlM (push p i) (project i s cur) = (do
      let next ← Interleaved.replay p k ds cur
      ok (project i s next)) := by
  induction ds generalizing cur with
  | nil => simp [rows,Interleaved.replay,pure_tc_eq]
  | cons d ds ih =>
    by_cases h : d.key = k
    · have kept : rows (d :: ds) k = d :: rows ds k := by simp [rows,h]
      rw [kept,List.foldlM_cons,transition,Interleaved.replay,ite_eq_left h]
      simp only [bind_tc_eq,Std.bind_assoc,bind_ok,ih]
    · have skipped : rows (d :: ds) k = rows ds k := by simp [rows,h]
      rw [skipped,Interleaved.replay,ite_eq_right h,bind_ok,ih]

theorem scan_rows (p : Inputs) (i : Std.Usize) (s : Sections) (ds : List Defn) (k : Nat)
    (fit : ∀ x ∈ rows ds k, Fits x) :
    scan p i s (rows ds k) = ok (snapshot p i s (summary ds k) (installed ds k)) := by
  have replay := projected_replay p i s k ds (false,false,start p.initial)
  rw [Interleaved.replay_ok _ _ _ fit,bind_ok] at replay
  exact replay

open LinkObjects in
theorem scan_input {r : Request} {j : Job} (ok : prepare r = .ok j) (p : Inputs)
    (i : Std.Usize) (s : Sections) (k : Nat) :
    let ds := unmasked j.source.input
    let x := summary ds k
    scan p i s (rows ds k) = Result.ok (snapshot p i s x (installed ds k)) ∧
    x.effective k = spec (candidates j.source.input k) := by
  obtain ⟨_,_,parsed⟩ := prepared_inputs ok
  exact ⟨scan_rows _ _ _ _ _ (inputs ok),effective _ (parsed_plan parsed).sound k⟩

end LinkReference.Stream
