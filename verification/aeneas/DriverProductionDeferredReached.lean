import DriverProductionDeferred

/-! Reaching the offending row. A previous TLS pair advances by two,
so a row's presence in the table alone would not suffice. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
namespace DriverProductionDeferred
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {σ L : Type} [Foreign σ] [ForeignCalls σ]

/-- The next index of each successful turn must be the index at which
the rest begins. In particular 'done' requires equality, not overshoot. -/
inductive Before (p : Part σ L) (s : Section (σ := σ))
    (atRow : Std.Usize) (state : L) (discarded : Bool) (bytes : Slice Std.U8) :
    Std.Usize → L → Bool → Slice Std.U8 → Prop where
  | done : Before p s atRow state discarded bytes atRow state discarded bytes
  | step {i j l l' d d' dst dst' ps} (lt : i.val < p.stop.val)
      (turn : Apply.Turn false false false p.look s p.relas i j l l' d d' dst dst' ps)
      (rest : Before p s atRow state discarded bytes j l' d' dst') :
      Before p s atRow state discarded bytes i l d dst

variable {p : Part σ L} {s : Section (σ := σ)} {pos i : Std.Usize}
  {l st : L} {d b : Bool} {u dst : Slice Std.U8}

theorem Before.size (h : Before p s pos st b u i l d dst) : u.val.length = dst.val.length := by
  induction h with
  | done => rfl
  | step _ turn _ ih =>
    obtain ⟨_,_,store,_⟩ := turn
    exact ih.trans store.size

/-- No assumption about range-error reporting is needed on this path.
The exact state and slice at the error are returned by the section loop. -/
theorem Before.refuses {r : bald_elf_abi.Rela} {n : Std.U32} {k : Std.Usize}
    (h : Before p s pos st b u i l d dst) (lt : pos.val < p.stop.val)
    (read : p.relas.at pos = ok r) (room : k.val ≤ u.val.length)
    (same : s.values.val.length = s.symbol_flags.val.length)
    (row : Apply.Deferred p.look st s r 2#u32 n k) :
    ∃ e, run_loop false false false p.look s s.base s.shared_dyn s.branch_routes s.weak_calls
      s.unallocated s.tombstone s.tls_offsets s.debug s.dtp s.deletions s.jump_flip s.first_edit
      s.direct_words l dst p.relas p.stop d i = ok (.Err e,st,u) := by
  induction h with
  | done =>
    have top : p.stop.val ≤ Std.Usize.max := by scalar_tac
    obtain ⟨_,add,wrap,_⟩ := Straight.plusSize pos 1#usize (by simp; omega)
    have less : pos < p.stop := by simp [UScalar.lt_equiv]; omega
    obtain ⟨slow,e,bad⟩ := Apply.row_deferred (M := false) false false b same row room
    refine ⟨e,?_⟩
    rw [run_loop,loop.eq_def]
    stops [run_loop.body,less,read,add,wrap,slow,bad,uncurry]
  | step bound turn _ ih =>
    obtain ⟨e,ran⟩ := ih
    refine ⟨e,?_⟩
    rw [run_loop,loop.eq_def]
    simp only [turn.body bound,bind_ok]
    exact ran

variable {a : Assignment} {n : Std.U32} {r : bald_elf_abi.Rela}
  {id : Slots.bald_input_types.GlobalId} {g : Slots.bald_resolve_types.Global}

structure Reached (p : Part σ L) (pos : Std.Usize) (r : bald_elf_abi.Rela) : Prop where
  inside : pos.val < p.stop.val
  read : p.relas.at pos = ok r
  prior : ∀ s, p.make = ok s → ∃ st b u, Before p s pos st b u p.first p.state false p.dst

theorem first (lt : p.first.val < p.stop.val) (read : p.relas.at p.first = ok r) :
    Reached p p.first r :=
  ⟨lt,read,fun _ _ => ⟨_,_,_,.done⟩⟩

theorem reached (m : Mapped a n id g) (absent : g.def = .DeferredUndef) (h : Input p a n r)
    (at_ : Reached p pos r) :
    ∃ e st u, p.execute = ok (.Err e,st,u) ∧ u.val.length = p.dst.val.length := by
  obtain ⟨s,made,settled,_,inside,all⟩ := prepare m absent h
  obtain ⟨st,b,u,prior⟩ := at_.prior s made
  obtain ⟨e,ran⟩ := prior.refuses at_.inside at_.read
    (by rw [prior.size]; exact le_trans (Nat.le_add_right _ _) inside) settled.guard (all st)
  refine ⟨e,st,u,?_,prior.size⟩
  simp only [Part.execute,made,bind_tc_ok]
  exact ran

#print axioms Before.refuses
#print axioms first
#print axioms reached
end DriverProductionDeferred
