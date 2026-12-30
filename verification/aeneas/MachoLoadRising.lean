import MachoLoads

/-! Names that `Rising` registers in the order of their numbers, as `follow` needs them. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
open IteratorStream (Reads)
open CoreLink (Pool)
namespace MachoLoadRising
open MachoLoading (World Task mark asks_start)
open MachoLoadNames MachoLoads
-- Some rewrites below are used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

variable {w : World} {names members : Nat} {s : MachoLoading.State} {left : Pool Task}

abbrev names_ : bald_macho_driver_selection.Names Rising := Rising.Insts.Bald_macho_driver_selectionNames

theorem _root_.MachoLoadNames.Waiting.started {v : alloc.vec.Vec Std.U64} {r : Nat} (h : Waiting w names s left v r) (m : Nat) :
    Waiting w names (w.step s (.start m)).1 left v r :=
  ⟨h.1,fun i lt le want => (h.2 i lt le want).imp_right fun d a ha => d a (asks_start m i a ha)⟩

theorem _root_.MachoLoadNames.Waiting.finished {v : alloc.vec.Vec Std.U64} {r : Nat} (h : Waiting w names s left v r) (m : Nat) :
    Waiting w names (w.step s (.finish m)).1 left v r := h

/-- A name that is registered already is settled by its own request. -/
theorem _root_.MachoLoadNames.Waiting.referred {v : alloc.vec.Vec Std.U64} {r : Nat} (h : Waiting w names s left v r) (i : Nat) :
    Waiting w names (w.step s (.refer i)).1 (left.take (w.asks s i)).1 v r := by
  refine ⟨fun j on => ?_,fun j lt le want => ?_⟩
  · obtain ⟨a,b,c⟩ := h.1 j on
    exact ⟨a,b,by simp [World.step,mark,c]⟩
  · by_cases e : j = i
    · subst e; exact .inr (settled_self (w := w) (s := s) (left := left) j)
    · exact (h.2 j lt le (by simpa [World.step,mark,e] using want)).imp_right fun d => d.taken

theorem _root_.MachoLoadNames.Waiting.waited {v v' : alloc.vec.Vec Std.U64} {r : Nat} (h : Waiting w names s left v r) {i : Nat} (lt : i < names) (le : r ≤ i)
    (now : ∀ j, waits v' j = (decide (j = i) || waits v j)) : Waiting w names (w.step s (.refer i)).1 left v' r := by
  refine ⟨fun j on => ?_,fun j lj lej want => ?_⟩
  · rw [now,Bool.or_eq_true,decide_eq_true_eq] at on
    rcases on with rfl | on
    · exact ⟨lt,le,by simp [World.step,mark]⟩
    · obtain ⟨a,b,c⟩ := h.1 j on
      exact ⟨a,b,by simp [World.step,mark,c]⟩
  · by_cases e : j = i
    · exact .inl (by rw [now]; simp [e])
    · refine (h.2 j lj lej (by simpa [World.step,mark,e] using want)).imp_left fun on => ?_
      rw [now,on,Bool.or_true]

/-- `refer` is the walk's step for a reference. -/
theorem refer_is {n : Rising} {id : Std.Usize} {r : Nat} (h : Holds w names members s left n.known) (room : names ≤ 64*n.pending.val.length) (wait : Waiting w names s left n.pending r)
    (low : r ≤ n.last.val+1) (known : s.registered id.val = decide (id.val ≤ n.last.val)) (lt : id.val < names) :
    ∃ o n', names_.refer n id = ok (o,n') ∧ n'.last = n.last ∧ n'.pending.val.length = n.pending.val.length ∧
      Holds w names members (w.step s (.refer id.val)).1 (left.take (w.step s (.refer id.val)).2).1 n'.known ∧
      Waiting w names (w.step s (.refer id.val)).1 (left.take (w.step s (.refer id.val)).2).1 n'.pending r ∧
      match o with
      | none => left.take (w.step s (.refer id.val)).2 = (left,[])
      | some m => m.val < members ∧ (left.take (w.step s (.refer id.val)).2).2 = w.work m.val ∧ left.work? m.val = some (w.work m.val) ∧
          (left.take (w.step s (.refer id.val)).2).1.work? m.val = none := by
  have asked : (w.step s (.refer id.val)).2 = if id.val ≤ n.last.val then w.asks s id.val else [] := by simp only [World.step,known,decide_eq_true_eq]
  simp only [Rising.Insts.Bald_macho_driver_selectionNames.refer]
  by_cases le : id.val ≤ n.last.val
  · have le' : id ≤ n.last := le
    rw [asked,ite_eq_left le,ite_eq_left le']
    obtain ⟨o,n',run,hold,found⟩ := pull_is h lt
    refine ⟨o,{ n with known := n' },by simp only [run,lift,bind_ok,bind_tc_ok,uncurry],rfl,rfl,hold.frame fun _ => rfl,wait.referred id.val,?_⟩
    match o with
    | none => exact found.1
    | some m =>
      obtain ⟨small,asks,there⟩ := found
      refine ⟨small,?_,there,?_⟩
      · rw [asks,CoreLink.Pool.take]; simp only [there]; simp [CoreLink.Pool.take]
      · rw [asks,CoreLink.Pool.take]; simp only [there]; simp [CoreLink.Pool.take,CoreLink.Pool.work?_taken]
  · have le' : ¬ id ≤ n.last := le
    rw [asked,ite_eq_right le,ite_eq_right le']
    obtain ⟨v,run,size,now⟩ := wait_is n (id := id) (by omega)
    refine ⟨none,{ n with pending := v },by simp only [run,lift,bind_ok,bind_tc_ok],rfl,size,h.frame fun _ => rfl,?_,rfl⟩
    exact wait.waited lt (by omega) now

/-- The names stand for `s`, with those up to `top` registered. Those from `r` on can still wait. -/
structure Means (w : World) (names members : Nat) (top : Std.Usize) (r : Nat) (n : Rising) (s : MachoLoading.State) (left : Pool Task) : Prop where
  holds : Holds w names members s left n.known
  room : names ≤ 64*n.pending.val.length
  waiting : Waiting w names s left n.pending r
  last : n.last = top
  known : ∀ i < names, s.registered i = decide (i ≤ top.val)

theorem lawful {top : Std.Usize} {r : Nat} (low : r ≤ top.val+1) : Lawful names_ w names members (Means w names members top r) where
  define {T J} many {n s left} m {t it ids} h into read are small := by
    obtain ⟨v,go,flags⟩ := define_loop_is (many := many) read h.holds.defined small
    refine ⟨{ n with known := { n.known with defined := v } },?_,⟨h.holds.count,h.holds.definers,h.holds.able,?_,h.holds.pulled,h.holds.work⟩,h.room,
      h.waiting.started m,h.last,h.known⟩
    · simp only [Rising.Insts.Bald_macho_driver_selectionNames.define,Known.define,into,go,lift,bind_ok,bind_tc_ok]
    · exact flags.same fun i _ => by simp only [World.step,are]
  refer {n s left id} h lt := by
    obtain ⟨o,n',run,last,size,hold,wait,found⟩ := refer_is h.holds h.room h.waiting (by rw [h.last]; exact low) (by rw [h.last]; exact h.known _ lt) lt
    exact ⟨o,n',run,⟨hold,by rw [size]; exact h.room,wait,last.trans h.last,h.known⟩,found⟩
  finish m h := ⟨h.holds.frame fun _ => rfl,h.room,h.waiting.finished m,h.last,h.known⟩

#print axioms refer_is
end MachoLoadRising
