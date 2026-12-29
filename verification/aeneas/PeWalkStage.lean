import PeWalkRun
import PeWalkRows
import PeLinkWalked

/-! The walk of Bald's Rust is closed in the sense of the claim (`Walked.Closed`), from which the stage `Keeps` follows. `Reads` says how its
objects, symbols and names are read as those of the claim. That is for the readers of objects and for selection to prove. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc PeWalkStep PeWalkExpand PeWalkRun
open PeLink.Meaning (Selected Walked)
namespace PeWalkStage
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The section with these numbers. -/
def At (m : Ref) (o n : Nat) : Prop := (object m).val = o ∧ (number m).val = n

/-- Row `i` of an object's symbols, as Bald counts them, is the symbol `y` of the claim. -/
structure Row {I : Type} (g : Setting σ I) (w : Walked) (o : Std.Usize) (i : Std.Usize) (y : PeLink.Symbol) : Prop where
  known : ∃ object y' r, g.graph.objects.val[o.val]? = some object ∧ walk.symbol object i = ok (some y') ∧ walk.id (idsOf g.graph o) i = ok r ∧
    /- Others can see it: it has an ID, or its class or its place says so. -/
    (y.isGlobal = true → r = none → y'.storage_class.val = 2 ∨ y'.section_number.val ≤ 0) ∧
    (y.isGlobal = false → r = none ∧ y'.storage_class.val ≠ 2 ∧ ∀ t : Nat, y.location = .inside t → y'.section_number.val = t+1)
  /-- Its name leads to the same section. -/
  leads : y.isGlobal = true → ∀ k, Edge g.graph o i (.name k) → ∀ r, w.name y.name = some r → ∃ m, g.leads k = some m ∧ At m r.1 r.2

/-- **How the Rust's tables are read.** -/
structure Reads {I : Type} (g : Setting σ I) (x : Selected) (w : Walked) : Prop where
  /-- Each relocation is for the symbol that the claim's is for. -/
  fields : ∀ (m : Ref) (o n : Nat) (b : PeLink.ObjectFile) (s : PeLink.Section) (y : PeLink.Symbol), At m o n → x.file o = some b → b.sections[n]? = some s →
    ∀ q ∈ s.fixups.toList, b.symbols[q.target]? = some y → ∃ i ∈ g.indices m, Row g w (object m) i y
  /-- The sections that selection kept. -/
  chosen : ∀ (o : Std.Usize) (t : Nat), w.chosen o.val t = true → ∃ kept, g.graph.kept.val[o.val]? = some kept ∧ kept.val[t]? = some true
  /-- The role of a section says what it goes with. -/
  parents : ∀ (o : Std.Usize) (n p : Nat), w.chosen o.val n = true → w.parent o.val n = some p → n < 2^32 ∧ ∃ roles role p', g.graph.roles.val[o.val]? = some roles ∧
    roles.val[n]? = some role ∧ PeWalkRows.parent? role = some p' ∧ p'.val = p
  /-- `Walk::new` lists those sections once for each object. -/
  built : ∀ (o : Std.Usize) kept roles, g.graph.kept.val[o.val]? = some kept → g.graph.roles.val[o.val]? = some roles →
    ∃ rows, walk.children kept.deref roles.deref = ok rows ∧ g.rows o = rows.deref

/-- `children` lists each section that goes with another. -/
theorem Reads.children {I : Type} {g : Setting σ I} {x : Selected} {w : Walked} (h : Reads g x w) (o : Std.Usize) (n p : Nat)
    (chosen : w.chosen o.val n = true) (parent : w.parent o.val n = some p) : ∃ p' c : Std.U32, (p', c) ∈ (g.rows o).val ∧ p'.val = p ∧ c.val = n := by
  obtain ⟨kept, hk, stays⟩ := h.chosen o n chosen
  obtain ⟨small, roles, role, p', hr, at_, goes, same⟩ := h.parents o n p chosen parent
  obtain ⟨rows, run, is⟩ := h.built o kept roles hk hr
  obtain ⟨c, mem, number⟩ := (PeWalkRows.rows_exact run).2 n role p' (by simpa [alloc.vec.Vec.deref] using at_) goes
    (by simpa [alloc.vec.Vec.deref] using stays) small
  exact ⟨p', c, by rw [is]; simpa [alloc.vec.Vec.deref] using mem, same, number⟩

omit [Foreign σ] [Calls σ] in
/-- Numbers of 32 bits give the section that they are the numbers of. -/
theorem ref_ok {o t : Std.Usize} (ho : o.val < 2^32) (ht : t.val < 2^32) :
    ∃ m, bald_pe_write_types.InputSectionRef.from_indices_unchecked o t = ok m ∧ At m o.val t.val := by
  have top : U32.rMax = 2^32-1 := by simp [U32.rMax]
  have wide : 2^32 ≤ 2^System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> rw [e] ; decide
  have low {a : Std.Usize} (h : a.val < 2^32) : (UScalar.cast .Usize (UScalar.cast .U32 a : Std.U32) : Std.Usize).val = a.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h wide)]
  refine ⟨⟨UScalar.cast .U32 o, UScalar.cast .U32 t⟩, ?_, low ho, low ht⟩
  have ho' : o.val ≤ U32.rMax := by omega
  have ht' : t.val ≤ U32.rMax := by omega
  simp [bald_pe_write_types.InputSectionRef.from_indices_unchecked, bald_pe_write_types.ObjectId.from_usize_unchecked,
    bald_pe_write_types.InputSectionId.from_usize_unchecked, bald_pe_write_types.InputSectionRef.new, lift, massert, ho', ht']

omit [Foreign σ] [Calls σ] in
theorem object_lt (m : Ref) : (object m).val < 2^32 := by
  have := m.object.hBounds
  simp [object]; scalar_tac

variable {I S : Type} {g : Setting σ I} {marks : Std.Usize → walk.Marks S} {log : S → Asked} {notes : S → List (Std.Usize × Std.Usize)}
  {start : List Ref} {jobs : List (Job S)} {x : Selected} {w : Walked}

/-- **Bald's walk is closed.** The scope has to start with the roots and with the sections of the names that are asked for. -/
theorem walk_closed (good : g.Good) (l : ∀ o, Logged (marks o) o log notes) (scope : Scope g marks log start jobs) (reads : Reads g x w)
    (reached : ∀ o n, w.reached o n = true ↔ ∃ m, At m o n ∧ Reached log start jobs m)
    (roots : ∀ o n, w.chosen o n = true → w.root o n = true → ∃ m ∈ start, At m o n)
    (names : ∀ «name» ∈ w.asked, ∀ r, w.name «name» = some r → ∃ m ∈ start, At m r.1 r.2) : w.Closed x where
  roots o n chosen root := by
    obtain ⟨m, mem, at_⟩ := roots o n chosen root
    exact (reached o n).mpr ⟨m, at_, .inl mem⟩
  names n mem r to_ := by
    obtain ⟨m, mem, at_⟩ := names n mem r to_
    exact (reached _ _).mpr ⟨m, at_, .inl mem⟩
  children o n p chosen parent stays := by
    obtain ⟨m, ⟨rfl, hp⟩, there⟩ := (reached o p).mp stays
    obtain ⟨p', c, mem, same, rfl⟩ := reads.children (object m) n p chosen parent
    obtain ⟨u, ref, at_⟩ := ref_ok (o := object m) (t := UScalar.cast .Usize c) (object_lt m) (by have := c.hBounds; simp; scalar_tac)
    have at_ : At u (object m).val c.val := by simpa using at_
    exact (reached _ _).mpr ⟨u, at_, (scope_exact good l scope there).1 u (.child mem (same.trans hp.symm) ref)⟩
  shared o b n s y hb hs stays q mem hy others r to_ := by
    obtain ⟨m, at_, there⟩ := (reached o n).mp stays
    obtain ⟨i, hi, row⟩ := reads.fields m o n b s y at_ hb hs q mem hy
    obtain ⟨object_, y', k, ho, hy', hk, global, _⟩ := row.known
    have closed := scope_exact good l scope there
    have edge : ∃ k, Edge g.graph (object m) i (.name k) := by
      cases k with
      | some k => exact ⟨_, .id rfl hk⟩
      | none => exact ⟨_, .shared rfl hk ho hy' (global others rfl)⟩
    obtain ⟨k, edge⟩ := edge
    obtain ⟨u, leads, at'⟩ := row.leads others k edge r to_
    exact (reached _ _).mpr ⟨u, at', closed.2.1 k (.relocation hi edge) u leads⟩
  local_ o b n s y t hb hs stays q mem hy own inside chosen := by
    obtain ⟨m, at_, there⟩ := (reached o n).mp stays
    obtain ⟨i, hi, row⟩ := reads.fields m o n b s y at_ hb hs q mem hy
    obtain ⟨object_, y', k, ho, hy', hk, _, alone⟩ := row.known
    obtain ⟨rfl, class_, place⟩ := alone own
    have place := place t inside
    obtain ⟨kept, hkept, here⟩ := reads.chosen (object m) t (at_.1 ▸ chosen)
    have small : t < 2^31 := by have := y'.section_number.hBounds; scalar_tac
    have fits : t ≤ Std.Usize.max := by scalar_tac
    let t' : Std.Usize := UScalar.ofNatCore t (by scalar_tac)
    have same : t'.val = t := by simp [t']
    obtain ⟨u, ref, at'⟩ := ref_ok (o := object m) (t := t') (object_lt m) (by omega)
    refine (reached _ _).mpr ⟨u, by rw [← at_.1, ← same]; exact at', (scope_exact good l scope there).1 u (.relocation hi ?_)⟩
    exact .own rfl hk ho hy' class_ (by rw [same]; exact place) hkept (by rw [same]; exact here) ref

open PeLink.Meaning in
/-- **The stage `Keeps` for Bald's walk.** What stays is what the roots lead to (`Walked.least`), and Bald has reached all of it. `counts` leaves out
roots that nothing needs, such as call frame records. The other assumptions are for the streams that read files, choose names and plan slots. -/
theorem walk_keeps (good : g.Good) (l : ∀ o, Logged (marks o) o log notes) (scope : Scope g marks log start jobs) (reads : Reads g x w)
    (reached : ∀ o n, w.reached o n = true ↔ ∃ m, At m o n ∧ Reached log start jobs m)
    (roots : ∀ o n, w.chosen o n = true → w.root o n = true → ∃ m ∈ start, At m o n)
    (names : ∀ «name» ∈ w.asked, ∀ r, w.name «name» = some r → ∃ m ∈ start, At m r.1 r.2)
    {counts : Nat → Nat → Bool} {link : PeLink.Meaning.Link} {kept : Thing → Bool} {m : Marked}
    (agrees : (w.least x counts).Agrees x) (whole : (w.least x counts).Whole x) (planned : m.Planned x (w.least x counts) link.options.machine)
    (hx : x.Fits link) (hm : m.Fits x link kept) (knows : (w.least x counts).Knows x link kept)
    (plain : ∀ «name» ∈ link.wanted, ∀ h, x.names «name» = some h → h.filled link.options.machine = false)
    (ends : ∀ o n s, link.Needed kept 0 o n s → link.Used kept (tableName link.options.job s.name) → m.own n = true)
    (known : link.Known x) (apart : link.Apart) (means : link.Means kept) (rowed : link.Rowed) :
    Keeps link kept ∧ ∀ o n, (w.least x counts).reached o n = true → w.reached o n = true :=
  ⟨(w.least_closed x counts).keeps agrees whole planned hx hm knows plain ends known apart means rowed,
    fun _ _ h => (walk_closed good l scope reads reached roots names).least counts h⟩

#print axioms walk_closed
#print axioms walk_keeps
end PeWalkStage
