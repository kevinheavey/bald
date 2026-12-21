import CliSeparator

/-! A specification on lists for the two ways of treating the tail.
There is a single pass over transport slots, even when files are discarded.
A decoding error leaves exactly the words after the bad slot unread. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator IteratorStream
open Aeneas.Std.alloc.vec

namespace CliTail

variable {σ : Type} [Platform σ]

structure Report where
  error : Option String
  decoder : Platform.Decoder
  files : List File
  remaining : List Str

def answer (r : Report) : core.result.Result Bool String :=
  match r.error with
  | some e => .Err e
  | none => .Ok true

def scan (s : State) (p : Platform.Decoder) : List Str → Report
  | [] => ⟨none, p, [], []⟩
  | w :: ws =>
    match Platform.decode p w with
    | (.Err e, q) => ⟨some e, q, [], ws⟩
    | (.Ok path, q) =>
      let r := scan s q ws
      { r with files := file s w path :: r.files }

theorem partition (s : State) (p : Platform.Decoder) (xs : List Str) :
    let r := scan s p xs
    match r.error with
    | none => r.files.length = xs.length ∧ r.remaining = []
    | some _ => r.files.length + 1 + r.remaining.length = xs.length := by
  induction xs generalizing p with
  | nil => simp [scan]
  | cons w ws ih =>
    rw [scan]
    rcases h : Platform.decode p w with ⟨_ | path, q⟩
    · have step := ih q
      cases h' : (scan s q ws).error <;> simp [h'] at step ⊢ <;> omega
    · simp [Nat.add_comm]

variable {I : Type} (it : Iterator I Str)

/-- Advance exactly n times. Count the first None or failed slot as well. -/
inductive Calls (next : I → Result (Option Str × I)) : I → Nat → I → Prop
  | zero {i} : Calls next i 0 i
  | step {i j k n w} (read : next i = ok (w,j)) (later : Calls next j n k) :
      Calls next i (n+1) k

def reached (i j : I) (r : Report) :=
  Calls it.next i (r.files.length+1) j ∧
    (r.error.isSome → Reads it.next j r.remaining)

private theorem step {i j k : I} {w : Str} (read : it.next i = ok (some w,j))
    (r : Report) (f : File) (endAt : reached it j k r) :
    reached it i k {r with files := f :: r.files} :=
  ⟨.step read endAt.1, endAt.2⟩

/-- No capacity assumption is needed in the discard grammar. -/
theorem drain_eq (s : State) (keep : Bool) (p : Platform.Decoder) (v : Vec File)
    (i : I) (xs : List Str) (input : Reads it.next i xs)
    (room : keep → v.val.length + xs.length ≤ Std.Usize.max) :
    let r := scan s p xs
    ∃ j u, drain it s keep i p v = stop s (answer r) j r.decoder u ∧
      u.val = v.val ++ (if keep then r.files else []) ∧ reached it i j r := by
  induction input generalizing p v with
  | @nil i j read =>
    refine ⟨j, v, finished it s keep i j p v read, ?_, .step read .zero, ?_⟩ <;>
      simp [scan]
  | @cons i j w ws read rest ih =>
    rw [scan]
    rcases h : Platform.decode p w with ⟨path | e, q⟩
    · cases keep with
      | false =>
        obtain ⟨k, u, run, files, endAt⟩ := ih q v (by simp)
        refine ⟨k, u, (discard it s i j p q v w path read h).trans run, files,
          step it read _ _ endAt⟩
      | true =>
        specialize room rfl
        rw [List.length_cons] at room
        obtain ⟨v', added, kept⟩ := literal s q v w path (by omega)
        obtain ⟨k, u, run, files, endAt⟩ := ih q v' (by
          intro _
          rw [added, List.length_append, List.length_singleton]
          omega)
        refine ⟨k, u, (append it s i j p q v v' w path read h kept).trans run, ?_,
          step it read _ _ endAt⟩
        simp [files, added]
    · exact ⟨j, v, invalid it s keep i j p q v w e read h, by simp,
        .step read .zero, fun _ => rest⟩

theorem separator (s : State) (keep : Bool) (i : I) (xs : List Str)
    (input : Reads it.next i xs)
    (room : keep → s.inputs.val.length + xs.length ≤ Std.Usize.max) :
    let r := scan s s.native_argv xs
    ∃ j u, joined.separator it (toStr "--") i s keep =
        ok (answer r, state s r.decoder u, j) ∧
      u.val = s.inputs.val ++ (if keep then r.files else []) ∧ reached it i j r := by
  obtain ⟨j, u, run, files, endAt⟩ := drain_eq it s keep s.native_argv s.inputs i xs input room
  refine ⟨j, u, ?_, files, endAt⟩
  unfold drain stop at run
  simp [joined.separator, core.cmp.impls.PartialEqShared.ne,
    core.str.traits.PartialEqStr.eq, run, state]

end CliTail
