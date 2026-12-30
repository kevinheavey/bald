import PeScanEntry

/-! The first entry of the queue of Bald's walk for GNU ld, which stands at the end of the list or at the top of the heap. -/
open Aeneas Aeneas.Std Result bald_pe_extract_scan
namespace PeScanRust
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]
variable {F S D C R A : Type} {li : core.ops.function.FnMut F ((Std.Usize × Std.U64) × Std.Usize × bald_archive_extract.Frontier) (core.result.Result S anyhow.Error)}
  {si : bald_archive_extract.SymbolIds S} {di : core.ops.function.FnMut D Std.Usize (Option (Std.Usize × Std.U64))}
  {ci : core.ops.function.FnMut C ((Std.Usize × Std.U64) × Std.Usize) Std.U64} {ri : core.ops.function.FnMut R (Std.Usize × (Std.Usize × Std.U64)) (Option (Std.Usize × Std.U64))}
  {ai : core.ops.function.FnMut A (Std.Usize × (Std.Usize × Std.U64)) (Option (Std.Usize × Std.U64))}

abbrev partly : core.cmp.PartialOrd Entry Entry := TupleXWVUT.Insts.CoreCmpPartialOrdTupleXWVUT core.cmp.PartialOrdU64 core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize core.cmp.PartialOrdU64 core.cmp.PartialOrdUsize

theorem part_u64 (a b : Std.U64) : core.cmp.impls.PartialOrdU64.partial_cmp a b = some (compare a.val b.val) := rfl
theorem part_usize (a b : Std.Usize) : core.cmp.impls.PartialOrdUsize.partial_cmp a b = some (compare a.val b.val) := rfl

theorem le_is (a b : Entry) : partly.le a b = ok (decide (¬Below b a)) := by
  show TupleXWVUT.Insts.CoreCmpPartialOrdTupleXWVUT.le _ _ _ _ _ a b = _
  unfold TupleXWVUT.Insts.CoreCmpPartialOrdTupleXWVUT.le Below
  simp only [part_u64,part_usize,Std.bind_ok,Option.some.injEq,Nat.compare_eq_eq,Nat.compare_eq_lt]
  (repeat' split) <;> simp only [ok.injEq,decide_eq_decide] <;> omega

/-- The next entry is the least one. -/
theorem pop_ok {m : bald_archive_extract.member_order.ScheduledMembers} (good : Good m) {b : Bool} {g : List Entry} {v : alloc.vec.Vec Entry} {o : Option Entry}
    (which : core.option.Option.is_some_and (bald_archive_extract.member_order.ScheduledMembers.step_with_retry.closure.Insts.CoreOpsFunctionFnOnceTupleShared5TupleU64UsizeUsizeU64UsizeBool si di li ci ri ai)
      (alloc.vec.Vec.deref m.roots).val.getLast? m.queue = ok b)
    (h : (if b then do
        let (next,w) ← alloc.vec.Vec.pop m.roots
        ok (m.queue,w,next)
      else do
        let (o4,g) ← alloc.collections.binary_heap.BinaryHeap.pop rev m.queue
        let next ← core.option.Option.map (bald_archive_extract.member_order.ScheduledMembers.step_with_retry.closure_1.Insts.CoreOpsFunctionFnOnceTupleReverseTupleU64UsizeUsizeU64UsizeTupleU64UsizeUsizeU64Usize si di li ci ri ai) o4 ()
        ok (g,m.roots,next)) = ok (g,v,o)) (p : bald_archive_extract.member_order.ScheduledMembers) (pq : p.queue = g) (pr : p.roots = v) :
    (o = none → waits m = [] ∧ waits p = []) ∧ ∀ e, o = some e → (waits m).Perm (e :: waits p) ∧ Good p ∧ ∀ e' ∈ waits p, ¬Below e' e := by
  obtain ⟨q,rs,pe,pl⟩ := p
  cases pq; cases pr
  have rootsEq : (alloc.vec.Vec.deref m.roots).val = m.roots.val := by simp [alloc.vec.Vec.deref]
  rw [rootsEq] at which
  have heap (y : Entry) (l) (e : (m.queue : List Entry) = y::l) : (∀ e ∈ l, ¬Below e y) ∧ Up l := by
    have up := good.heap
    rw [e] at up; exact up.first
  have list (y : Entry) (l) (e : m.roots.val = l ++ [y]) : (∀ e ∈ l, ¬Below e y) ∧ Up l.reverse := by
    have up := good.roots
    rw [e,List.reverse_append] at up
    have := Up.first (l := l.reverse) (by simpa using up)
    exact ⟨fun e m => this.1 e (by simpa using m),this.2⟩
  obtain ⟨rn,rs_⟩ := last_ok m.roots.val
  unfold waits
  -- Taking from the heap.
  have fromHeap (b0 : b = false) (low : ∀ y l, (m.queue : List Entry) = y::l → ∀ z ∈ m.roots.val, ¬Below z y) (none_ : (m.queue : List Entry) = [] → m.roots.val = []) :
      (o = none → (m.queue : List Entry) ++ m.roots.val = [] ∧ (q : List Entry) ++ rs.val = []) ∧ ∀ e, o = some e → ((m.queue : List Entry) ++ m.roots.val).Perm (e :: ((q : List Entry) ++ rs.val)) ∧ Good ⟨q,rs,pe,pl⟩ ∧ ∀ e' ∈ (q : List Entry) ++ rs.val, ¬Below e' e := by
    subst b0
    obtain ⟨⟨o4,g'⟩,pop,h⟩ := bind_ok.mp h
    cases same pop
    obtain ⟨o5,map,h⟩ := bind_ok.mp h
    cases same h
    cases eq : (m.queue : List Entry) with
    | nil =>
      rw [eq] at map; cases same map
      exact ⟨fun _ => by rw [none_ eq]; exact ⟨rfl,rfl⟩,nofun⟩
    | cons y l =>
      rw [eq] at map
      obtain ⟨_,a,map⟩ := bind_ok.mp map
      cases same a; cases same map
      refine ⟨nofun,fun e i => ?_⟩
      cases i
      obtain ⟨a,b⟩ := heap y l eq
      refine ⟨.refl _,⟨b,good.roots⟩,fun e' m' => ?_⟩
      rcases List.mem_append.mp m' with m' | m'
      · exact a e' m'
      · exact low y l eq e' m'
  cases a : m.roots.val.getLast? with
  | none =>
    rw [a] at which; cases same which
    exact fromHeap rfl (by rw [rn a]; simp) (fun _ => rn a)
  | some z =>
    obtain ⟨l,ez⟩ := rs_ z a
    obtain ⟨lz,uz⟩ := list z l ez
    have low_all : ∀ e ∈ m.roots.val, ¬Below e z := by
      rw [ez]; intro e m'
      rcases List.mem_append.mp m' with m' | m'
      · exact lz e m'
      · cases List.mem_singleton.mp m'; exact Below.irrefl _
    rw [a] at which
    obtain ⟨o6,peek,which⟩ := bind_ok.mp which
    cases same peek
    -- Taking from the list.
    have fromList (b1 : b = true) (low : ∀ e ∈ (m.queue : List Entry), ¬Below e z) :
        (o = none → (m.queue : List Entry) ++ m.roots.val = [] ∧ (q : List Entry) ++ rs.val = []) ∧ ∀ e, o = some e → ((m.queue : List Entry) ++ m.roots.val).Perm (e :: ((q : List Entry) ++ rs.val)) ∧ Good ⟨q,rs,pe,pl⟩ ∧ ∀ e' ∈ (q : List Entry) ++ rs.val, ¬Below e' e := by
      subst b1
      obtain ⟨⟨o4,w⟩,pop,h⟩ := bind_ok.mp h
      cases same h
      obtain ⟨r,run,ra,rb⟩ := Straight.result (alloc.vec.Vec.pop_spec m.roots)
      cases same (run.symm.trans pop)
      dsimp only at ra rb
      rw [a] at ra
      subst ra
      have less : rs.val = l := by rw [rb,ez]; simp
      refine ⟨nofun,fun e i => ?_⟩
      cases i
      refine ⟨?_,⟨good.heap,by rw [less]; exact uz⟩,fun e' m' => ?_⟩
      · rw [less,ez]
        exact (List.perm_append_comm (l₁ := (m.queue : List Entry) ++ l) (l₂ := [z])).trans (.refl _) |> fun p => by simpa using p
      · rw [less] at m'
        rcases List.mem_append.mp m' with m' | m'
        · exact low e' m'
        · exact lz e' m'
    obtain eq | ⟨y,t,eq⟩ : (m.queue : List Entry) = [] ∨ ∃ y t, (m.queue : List Entry) = y::t := by
      cases (m.queue : List Entry) <;> simp
    · rw [eq] at which; cases same which; exact fromList rfl (by rw [eq]; simp)
    · rw [eq] at which
      have which : b = decide (¬Below y z) := (same ((le_is z y).symm.trans which)).symm
      by_cases lt : Below y z
      · refine fromHeap (by simpa [lt] using which) (fun y' l' e' x mx => ?_) (fun e' => by rw [eq] at e'; cases e')
        rw [eq] at e'; cases e'
        exact Below.trans lt.not (low_all x mx)
      · refine fromList (by simpa [lt] using which) (fun x mx => ?_)
        rw [eq] at mx
        rcases List.mem_cons.mp mx with rfl | mx
        · exact lt
        · exact Below.trans lt ((heap y t eq).1 x mx)

end PeScanRust
