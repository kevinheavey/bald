import PeKeepNames
import PeWalkRows

/-! What the walk starts with. `sections` gives the sections of an object that stay without a reference, `fixed` the names that every link asks
for, and `queue` adds the sections that names lead to. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc PeWalkStep PeWalkExpand
open PartialLoop (bound pushed)
open PeParts (spelled)
namespace PeWalkStart
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- **Each section that selection kept is asked whether it stays**, and is in the list if so. -/
theorem sections_exact {F : Type} {inst : core.ops.function.Fn F Std.Usize Bool} {also : F} {oi : Std.Usize} {object : bald_coff.CoffObject (σ := σ)}
    {kept : Slice Bool} {roles : Slice (Option (bald_pe_comdat.Comdat (σ := σ)))} {gnu : Option Bool} {out : alloc.vec.Vec Ref}
    (run : start.sections inst oi object kept roles gnu also = ok out) {i : Nat} {role} (at_ : roles.val[i]? = some role) (chosen : kept.val[i]? = some true) :
    ∃ (si : Std.Usize) (b : Bool), si.val = i ∧ start.stays object si role gnu = ok b ∧
      (b = true → ∃ m ∈ out.val, bald_pe_write_types.InputSectionRef.from_indices_unchecked oi si = ok m) := by
  let Has (out : List Ref) (i : Nat) := ∀ role, roles.val[i]? = some role → kept.val[i]? = some true →
    ∃ (si : Std.Usize) (b : Bool), si.val = i ∧ start.stays object si role gnu = ok b ∧
      (b = true → ∃ m ∈ out, bald_pe_write_types.InputSectionRef.from_indices_unchecked oi si = ok m)
  have more {l l' : List Ref} {i : Nat} (sub : ∀ m ∈ l, m ∈ l') (h : Has l i) : Has l' i := fun role at_ chosen => by
    obtain ⟨si, b, e, run, h⟩ := h role at_ chosen
    exact ⟨si, b, e, run, fun yes => (h yes).imp fun m h => ⟨sub m h.1, h.2⟩⟩
  suffices all : ∀ i < roles.val.length, Has out.val i from all i (List.getElem?_eq_some_iff.mp at_).1 role at_ chosen
  unfold start.sections at run
  obtain ⟨it, hit, run⟩ := bound run
  obtain ⟨en, hen, run⟩ := bound run
  unfold start.sections_loop at run
  let Next (r : ControlFlow (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter _) × alloc.vec.Vec Ref) (alloc.vec.Vec Ref)) : Prop := match r with
    | ControlFlow.cont x => x.1.iter.slice = roles ∧ x.1.count.val = x.1.iter.i ∧ ∀ i < x.1.iter.i, Has x.2.val i
    | ControlFlow.done out => ∀ i < roles.val.length, Has out.val i
  refine PartialLoop.returns (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter _) × alloc.vec.Vec Ref =>
      x.1.iter.slice = roles ∧ x.1.count.val = x.1.iter.i ∧ ∀ i < x.1.iter.i, Has x.2.val i)
    (fun out => ∀ i < roles.val.length, Has out.val i) ?_ ?_ run
  · rintro ⟨⟨⟨s, n⟩, count⟩, found⟩ r ⟨is, same, has⟩ step
    dsimp only at is same has
    have is := is.symm
    subst is
    suffices Next r by cases r <;> exact this
    unfold start.sections_loop.body at step
    obtain ⟨⟨o, it'⟩, next, step⟩ := bound step
    rcases PeWalkRows.next_ok next with ⟨role, at_, rfl, h1, h2, h3⟩ | ⟨far, rfl⟩
    · obtain ⟨b, hb, step⟩ := bound step
      have hb := index_ok hb
      rw [same] at hb
      -- The sections before this one stay in the list, and this one is as `now` says.
      have go : ∀ {found' : alloc.vec.Vec Ref}, (∀ m ∈ found.val, m ∈ found'.val) → Has found'.val n → r = ControlFlow.cont (it', found') → Next r := by
        rintro found' sub now rfl
        refine ⟨h1, by rw [h3, h2, same], fun i lt => ?_⟩
        rw [h2] at lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
        · exact more sub (has i lt)
        · exact now
      cases b with
      | false => exact go (fun _ h => h) (fun _ _ yes => by rw [hb] at yes; cases yes) (ok_injective step).symm
      | true =>
        simp only [ite_true] at step
        obtain ⟨b1, asked, step⟩ := bound step
        have add : (do
            let isr ← bald_pe_write_types.InputSectionRef.from_indices_unchecked oi count
            let roots1 ← alloc.vec.Vec.push found isr
            ok (ControlFlow.cont (it', roots1))) = ok r → Next r := fun step => by
          obtain ⟨m, ref, step⟩ := bound step
          obtain ⟨found', push, step⟩ := bound step
          have push := pushed _ push
          refine go (found' := found') (by rw [push]; simp_all) (fun role' at' _ => ?_) (ok_injective step).symm
          cases at_.symm.trans at'
          exact ⟨count, b1, same, asked, fun _ => ⟨m, by rw [push]; simp, ref⟩⟩
        cases b1 with
        | true => exact add step
        | false =>
          simp only [Bool.false_eq_true, ite_false] at step
          obtain ⟨b2, _, step⟩ := bound step
          cases b2 with
          | true => exact add step
          | false =>
            refine go (fun _ h => h) (fun role' at' _ => ?_) (ok_injective step).symm
            cases at_.symm.trans at'
            exact ⟨count, false, same, asked, by simp⟩
    · cases ok_injective step
      exact fun i lt => has i (Nat.lt_of_lt_of_le lt far)
  · cases ok_injective hit
    cases ok_injective hen
    exact ⟨rfl, rfl, by simp⟩

omit [Foreign σ] [Calls σ] in
/-- The names that every link asks for, spelled as on its machine. -/
theorem fixed_exact {entry : Slice Std.U8} {m : PeLink.Machine} {out : Std.Array (Slice Std.U8) 3#usize} (run : start.fixed entry (m == .i386) = ok out) :
    out.val.map (fun n => spelled n.val) = [spelled entry.val, m.decorate "_tls_used", m.decorate "_load_config_used"] := by
  unfold start.fixed at run
  by_cases h : m = .i386
  · subst h
    simp only [beq_self_eq_true, ite_true, lift, bind_ok] at run
    cases ok_injective run
    exact congrArg (spelled entry.val :: ·) (by decide)
  · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ite_false, lift, bind_ok] at run
    cases ok_injective run
    simp only [PeLink.Machine.decorate, h, ite_false]
    exact congrArg (spelled entry.val :: ·) (by decide)

/-- **`queue` adds the section of each name**, or somebody had reached it, and then it was there. `set` says what `reach` has marked. -/
theorem queue_exact {I R : Type} {inst : core.iter.traits.iterator.Iterator I (Slice Std.U8)} {reach : core.ops.function.FnMut R Ref Bool}
    {set : R → Ref → Prop} (honest : ∀ r t b r', reach.call_mut r t = ok (b, r') → (b = false → set r t) ∧ ∀ u, set r' u → set r u ∨ u = t)
    {iter : I} {names : List (Slice Std.U8)} (yields : Yields inst iter names) {bindings : bald_pe_gc_bindings.Bindings (σ := σ)} {r : R} {work out : alloc.vec.Vec Ref}
    (before : ∀ u, set r u → u ∈ work.val) (run : start.queue inst reach iter bindings r work = ok out) :
    (∀ u ∈ work.val, u ∈ out.val) ∧ ∀ n ∈ names, ∃ o, bald_pe_gc_bindings.Bindings.resolve bindings n = ok o ∧ ∀ t, o = some t → t ∈ out.val := by
  unfold start.queue start.queue_loop at run
  refine PartialLoop.returns (fun x : I × R × alloc.vec.Vec Ref => ∃ did rest, names = did ++ rest ∧ Yields inst x.1 rest ∧
      (∀ u, set x.2.1 u → u ∈ x.2.2.val) ∧ (∀ u ∈ work.val, u ∈ x.2.2.val) ∧ ∀ n ∈ did, ∃ o, bald_pe_gc_bindings.Bindings.resolve bindings n = ok o ∧ ∀ t, o = some t → t ∈ x.2.2.val)
    (fun out => (∀ u ∈ work.val, u ∈ out.val) ∧ ∀ n ∈ names, ∃ o, bald_pe_gc_bindings.Bindings.resolve bindings n = ok o ∧ ∀ t, o = some t → t ∈ out.val)
    ?_ ⟨[], names, rfl, yields, before, fun _ h => h, by simp⟩ run
  rintro ⟨it, r1, st⟩ res ⟨did, rest, whole, yields, marked, sub, has⟩ step
  dsimp only at yields marked sub has step
  unfold start.queue_loop.body at step
  cases yields with
  | nil next =>
    rw [next, bind_ok] at step
    cases ok_injective step
    rw [whole, List.append_nil]
    exact ⟨sub, has⟩
  | @cons _ a' n ns next rest =>
    rw [next] at step
    simp only [bind_ok] at step
    obtain ⟨o, found, step⟩ := bound step
    have found : bald_pe_gc_bindings.Bindings.resolve bindings n = ok o := found
    -- One more name is done, with what it leads to in the list.
    have go : ∀ {r2 : R} {st' : alloc.vec.Vec Ref}, (∀ u, set r2 u → u ∈ st'.val) → (∀ u ∈ st.val, u ∈ st'.val) → (∀ t, o = some t → t ∈ st'.val) →
        ∃ did rest, names = did ++ rest ∧ Yields inst a' rest ∧ (∀ u, set r2 u → u ∈ st'.val) ∧ (∀ u ∈ work.val, u ∈ st'.val) ∧
          ∀ n ∈ did, ∃ o, bald_pe_gc_bindings.Bindings.resolve bindings n = ok o ∧ ∀ t, o = some t → t ∈ st'.val := by
      intro r2 st' marked' sub' now
      refine ⟨did ++ [n], ns, by simp [whole], rest, marked', fun u h => sub' u (sub u h), fun k mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨o, h, there⟩ := has k mem
        exact ⟨o, h, fun t e => sub' t (there t e)⟩
      · rw [List.mem_singleton.mp mem]
        exact ⟨o, found, now⟩
    cases o with
    | none => cases ok_injective step; exact go marked (fun _ h => h) (by simp)
    | some t =>
      obtain ⟨⟨b, r2⟩, asked, step⟩ := bound step
      obtain ⟨old, set'⟩ := honest _ _ _ _ asked
      cases b with
      | true =>
        obtain ⟨st', push, step⟩ := bound (show (alloc.vec.Vec.push st t >>= _) = _ from step)
        have push := pushed _ push
        cases ok_injective step
        exact go (fun u h => by rw [push]; rcases set' u h with h | rfl <;> simp_all) (by rw [push]; simp_all) (by rw [push]; simp_all)
      | false =>
        cases ok_injective step
        have there := marked _ (old rfl)
        exact go (fun u h => (set' u h).elim (marked u) (by rintro rfl; exact there)) (fun _ h => h) (by rintro _ ⟨⟩; exact there)

#print axioms sections_exact
#print axioms fixed_exact
#print axioms queue_exact
end PeWalkStart
