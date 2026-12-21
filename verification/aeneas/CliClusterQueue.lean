import CliClusterRun
import CliHeadRefines

/-! The pending work stack is read from the back. The optional valued
word retains its original source. Older work and the argument cursor
are preserved, including an operand restored by lookahead. -/
open Aeneas Aeneas.Std Result alloc.vec CliHead.Extracted
open bald_args_spelling core.iter.traits.iterator IteratorStream CliWords.Extracted
namespace CliCluster
set_option maxHeartbeats 1200000
variable {T : Type}

private theorem pushFlags (shorts : Vec (Head T)) (flags : Vec Str)
    (space : shorts.val.length + flags.val.length ≤ Usize.max) :
    ∃ next, enqueue_loop flags shorts = ok next ∧
      next.val.reverse = flags.val.map (none, ·) ++ shorts.val.reverse := by
  generalize rev : flags.val.reverse = xs
  induction xs generalizing flags shorts with
  | nil =>
    have empty : flags.val = [] := by simpa using rev
    unfold enqueue_loop
    rw [loop.eq_def]
    simp [enqueue_loop.body, Vec.pop_empty flags empty, empty]
  | cons h xs ih =>
    have top : flags.val = xs.reverse ++ [h] := by
      simpa using congrArg List.reverse rev
    have size := flags.property
    rw [top, List.length_append] at size space
    let below : Vec Str := .from xs.reverse (by omega)
    have rest : below.val = xs.reverse := by simp [below]
    obtain ⟨p, pushed, data⟩ := CliTrie.returned (Vec.push_spec shorts (none,h) (by simp at space; omega))
    obtain ⟨next, run, order⟩ := ih p below (by simp [data,rest]; simp at space; omega)
      (by simp [rest])
    refine ⟨next, ?_, by simp [order, data, top, rest]⟩
    unfold enqueue_loop at run ⊢
    rw [loop.eq_def]
    simpa [enqueue_loop.body, Vec.pop_last below h flags (by rw [rest,top]), pushed] using run

def joined (tail : Option T) (source : Str) : List (Head T) :=
  tail.toList.map fun w => (some w, source)

theorem enqueued (shorts : Vec (Head T)) (flags : Vec Str) (tail : Option T) (source : Str)
    (space : shorts.val.length + tail.toList.length + flags.val.length ≤ Usize.max) :
    ∃ next, enqueue shorts flags tail source = ok next ∧
      next.val.reverse = flags.val.map (none, ·) ++ joined tail source ++ shorts.val.reverse := by
  cases tail with
  | none => simpa [enqueue, joined] using pushFlags shorts flags (by simpa using space)
  | some w =>
    simp at space
    obtain ⟨p, pushed, data⟩ := CliTrie.returned (Vec.push_spec shorts (some w,source) (by omega))
    obtain ⟨next, run, order⟩ := pushFlags p flags (by simpa [data] using space)
    exact ⟨next, by simp [enqueue,pushed,run], by simp [order,data,joined]⟩

/-- Read the queued cluster in command-line order, followed by all
earlier pending work. Applies until a handler changes the queue. -/
theorem scheduled {I : Type} (it : Iterator I Str) (shorts : Vec (Head T))
    (flags : Vec Str) (tail : Option T) (source : Str) (c : ArgumentCursor I)
    (ws : List Str) (input : Reads it.next c.rest ws)
    (space : shorts.val.length + tail.toList.length + flags.val.length ≤ Usize.max) :
    ∃ next, enqueue shorts flags tail source = ok next ∧
      Reads (take (cursor it)) (none, next, c)
        (flags.val.map (none, ·) ++ joined tail source ++ shorts.val.reverse ++
         (c.value.toList ++ ws).map (none, ·)) := by
  obtain ⟨next,run,eq⟩ := enqueued shorts flags tail source space
  exact ⟨next, run, by simpa only [Option.toList_none, List.nil_append, eq] using
    CliHead.Extracted.order it none next c ws input⟩

/-- From a successful command word through the warning decision and
the actual work stack to the next-option iterator. The caller supplies
the constructor used to format a valued option at the proved index. -/
theorem fromWord {I : Type} (it : Iterator I Str) (shorts : Vec (Head T))
    (w source : Str) (quiet : Bool) (letters : List Std.U8) (tail : Option Nat)
    (make : Nat → T) (c : ArgumentCursor I) (ws : List Str)
    (input : Reads it.next c.rest ws)
    (found : expected w quiet = .Ok (some (letters,tail)))
    (space : shorts.val.length + tail.toList.length + letters.length ≤ Usize.max) :
    ∃ s offset flags next, parse w quiet = ok (.Ok (some (s,offset))) ∧
      offset.map UScalar.val = tail ∧ spell s = ok flags ∧
      warn flags.slice offset.isSome = ok (warning (letters.map short) tail.isSome) ∧
      enqueue shorts flags (offset.map (make ∘ UScalar.val)) source = ok next ∧
      Reads (take (cursor it)) (none, next, c)
        ((letters.map short).map (none, ·) ++ joined (tail.map make) source ++
         shorts.val.reverse ++ (c.value.toList ++ ws).map (none, ·)) := by
  obtain ⟨r,run,eq⟩ := parse_eq w quiet
  rw [found] at eq
  rcases r with (_ | ⟨s,offset⟩) | e
  · simp [view] at eq
  · simp only [view, Option.map_some, core.result.Result.Ok.injEq,
      Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨flags,spellRun,names⟩ := commands s (success _ _ _ _ found).2.1
    have data : Slice.val flags.slice = s.val.map short := names
    obtain ⟨next,step,reads⟩ := scheduled it shorts flags
      ((offset.map UScalar.val).map make) source c ws input (by cases offset <;> simpa [names] using space)
    rw [names] at reads
    refine ⟨s,offset,flags,next,run,rfl,spellRun,?_,?_,reads⟩
    · simp [grouped, data]
    · simpa only [Option.map_map] using step
  · simp [view] at eq

end CliCluster
