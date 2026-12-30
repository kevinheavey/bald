import PeWalkRun
import PeWalkStart
import PeWalkRoles
import PeBindSearch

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
structure Row {I : Type} (g : Setting σ I) (o : Std.Usize) (i : Std.Usize) (y : PeLink.Symbol) : Prop where
  known : ∃ object y' r, g.graph.objects.val[o.val]? = some object ∧ walk.symbol object i = ok (some y') ∧ walk.id (idsOf g.graph o) i = ok r ∧
    /- Others can see it: it has an ID, or its class or its place says so. -/
    (y.isGlobal = true → r = none → y'.storage_class.val = 2 ∨ y'.section_number.val ≤ 0) ∧
    (y.isGlobal = false → r = none ∧ y'.storage_class.val ≠ 2 ∧ ∀ t : Nat, y.location = .inside t → y'.section_number.val = t+1)
  /-- The walk follows its name, by its ID as well. -/
  leads : y.isGlobal = true → ∀ k, Edge g.graph o i (.name k) → ∃ n, PeParts.spelled n.val = y.name ∧
    bald_pe_gc_bindings.Bindings.resolve g.graph.bindings n = ok (g.leads k)

/-- **What the walk's search finds is what the model says**, if both read the same tables. -/
theorem found {b : bald_pe_gc_bindings.Bindings (σ := σ)} {T : PeLink.Meaning.Lookup} (tables : PeBindSearch.Tables b T) {w : Walked}
    (names : ∀ n, T.Finds n (w.name n)) {n : Slice Std.U8} {o : Option Ref} (run : bald_pe_gc_bindings.Bindings.resolve b n = ok o) {r : Nat × Nat}
    (is : w.name (PeParts.spelled n.val) = some r) : ∃ m, o = some m ∧ m.object.val = r.1 ∧ m.section.val = r.2 := by
  have same := (PeBindSearch.resolve_finds tables run).unique (names _)
  rw [is] at same
  obtain ⟨m, rfl, rfl⟩ := Option.map_eq_some_iff.mp same
  exact ⟨m, rfl, rfl, rfl⟩

/-- **How the Rust's tables are read.** -/
structure Reads {I : Type} (g : Setting σ I) (x : Selected) (w : Walked) : Prop where
  /-- Each relocation is for the symbol that the claim's is for. -/
  fields : ∀ (m : Ref) (o n : Nat) (b : PeLink.ObjectFile) (s : PeLink.Section) (y : PeLink.Symbol), At m o n → x.file o = some b → b.sections[n]? = some s →
    ∀ q ∈ s.fixups.toList, b.symbols[q.target]? = some y → ∃ i ∈ g.indices m, Row g (object m) i y
  /-- The sections that selection kept. -/
  chosen : ∀ (o : Std.Usize) (t : Nat), w.chosen o.val t = true → ∃ kept, g.graph.kept.val[o.val]? = some kept ∧ kept.val[t]? = some true
  small : ∀ o n, w.chosen o n = true → n < 2^32
  /-- The role of a section says what it goes with. -/
  parents : ∀ (o : Std.Usize) (n : Nat), w.parent o.val n =
    ((g.graph.roles.val[o.val]?.bind fun roles => roles.val[n]?).bind PeWalkRows.parent?).map (·.val)
  /-- `Walk::new` lists those sections once for each object. -/
  built : ∀ (o : Std.Usize) kept roles, g.graph.kept.val[o.val]? = some kept → g.graph.roles.val[o.val]? = some roles →
    ∃ rows, walk.children kept.deref roles.deref = ok rows ∧ g.rows o = rows.deref

/-- `children` lists each section that goes with another. -/
theorem Reads.children {I : Type} {g : Setting σ I} {x : Selected} {w : Walked} (h : Reads g x w) (o : Std.Usize) (n p : Nat)
    (chosen : w.chosen o.val n = true) (parent : w.parent o.val n = some p) : ∃ p' c : Std.U32, (p', c) ∈ (g.rows o).val ∧ p'.val = p ∧ c.val = n := by
  obtain ⟨kept, hk, stays⟩ := h.chosen o n chosen
  have small := h.small o.val n chosen
  rw [h.parents] at parent
  obtain ⟨p', goes, same⟩ := Option.map_eq_some_iff.mp parent
  obtain ⟨role, at_, goes⟩ := Option.bind_eq_some_iff.mp goes
  obtain ⟨roles, hr, at_⟩ := Option.bind_eq_some_iff.mp at_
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

omit [Foreign σ] [Calls σ] in
theorem at_numbers {m : Ref} {o n : Nat} (ho : m.object.val = o) (hn : m.section.val = n) : At m o n := by
  have wide : 2^32 ≤ 2^System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> rw [e] ; decide
  have low (a : Std.U32) : (UScalar.cast .Usize a : Std.Usize).val = a.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by have := a.hBounds; scalar_tac) wide)
  exact ⟨(low _).trans ho, (low _).trans hn⟩

variable {I S : Type} {g : Setting σ I} {marks : Std.Usize → walk.Marks S} {log : S → Asked} {notes : S → List (Std.Usize × Std.Usize)}
  {start : List Ref} {jobs : List (Job S)} {x : Selected} {w : Walked}

/-- **Bald's walk is closed.** The scope has to start with the roots and with the sections of the names that are asked for. -/
theorem walk_closed (good : g.Good) (l : ∀ o, Logged (marks o) o log notes) (scope : Scope g marks log start jobs) (reads : Reads g x w)
    {T : PeLink.Meaning.Lookup} (tables : PeBindSearch.Tables g.graph.bindings T) (finds : ∀ n, T.Finds n (w.name n))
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
    obtain ⟨t, spells, run⟩ := row.leads others k edge
    obtain ⟨u, leads, ho, hn⟩ := found tables finds run (by rw [spells]; exact to_)
    exact (reached _ _).mpr ⟨u, at_numbers ho hn, closed.2.1 k (.relocation hi edge) u leads⟩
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

/-- **The walk notes each symbol that a section it reached refers to.** The plan of imports reads those notes (`Referred`) in place of the
relocations. -/
theorem walk_refers (good : g.Good) (l : ∀ o, Logged (marks o) o log notes) (scope : Scope g marks log start jobs) (reads : Reads g x w)
    (reached : ∀ o n, w.reached o n = true ↔ ∃ m, At m o n ∧ Reached log start jobs m) {o n : Nat} {b : PeLink.ObjectFile} {s : PeLink.Section}
    (file : x.file o = some b) (section_ : b.sections[n]? = some s) (stays : w.reached o n = true) {q} (mem : q ∈ s.fixups.toList) {y : PeLink.Symbol}
    (symbol : b.symbols[q.target]? = some y) : ∃ (o' i : Std.Usize), o'.val = o ∧ Row g o' i y ∧ ∃ j ∈ jobs, (o', i) ∈ notes j.last := by
  obtain ⟨m, at_, there⟩ := (reached o n).mp stays
  obtain ⟨i, hi, row⟩ := reads.fields m o n b s y at_ file section_ q mem symbol
  obtain ⟨j, hj, all⟩ := (scope_exact good l scope there).2.2
  exact ⟨object m, i, at_.1, row, j, hj, all i hi⟩

/-! ## The start -/

/-- **How `retain_reachable` starts the walk**: with the roots of each object, then with the sections of the names that it asks for. `gnu` is
what it passes on about GNU `ld`, and `asked` all of the names, in one chain. -/
structure Began {I : Type} (g : Setting σ I) (gnu : Option Bool) (asked : List (Slice Std.U8)) (begun : List Ref) : Prop where
  ran : ∃ first last : alloc.vec.Vec Ref, last.val = begun ∧
    (∀ (o : Std.Usize) object kept roles, g.graph.objects.val[o.val]? = some object → g.graph.kept.val[o.val]? = some kept → g.graph.roles.val[o.val]? = some roles →
      ∃ (F : Type) (inst : core.ops.function.Fn F Std.Usize Bool) (also : F) (out : alloc.vec.Vec Ref),
        bald_pe_section_gc.start.sections inst o object kept.deref roles.deref gnu also = ok out ∧ ∀ m ∈ out.val, m ∈ first.val) ∧
    /- `reach` marks as `Walk::reach` does, and before the names only the roots are marked. -/
    ∃ (N R : Type) (inst : core.iter.traits.iterator.Iterator N (Slice Std.U8)) (reach : core.ops.function.FnMut R Ref Bool) (set : R → Ref → Prop)
      (names : N) (r : R), (∀ r t b r', reach.call_mut r t = ok (b, r') → (b = false → set r t) ∧ ∀ u, set r' u → set r u ∨ u = t) ∧
        Yields inst names asked ∧ (∀ u, set r u → u ∈ first.val) ∧ bald_pe_section_gc.start.queue inst reach names g.graph.bindings r first = ok last

/-- The walk starts with the section of each name. -/
theorem Began.names {I : Type} {g : Setting σ I} {gnu : Option Bool} {asked : List (Slice Std.U8)} {begun : List Ref} (h : Began g gnu asked begun)
    {n : Slice Std.U8} (mem : n ∈ asked) : ∃ o, bald_pe_gc_bindings.Bindings.resolve g.graph.bindings n = ok o ∧ ∀ t, o = some t → t ∈ begun := by
  obtain ⟨first, last, rfl, _, N, R, inst, reach, set, names, r, honest, yields, before, run⟩ := h.ran
  exact (PeWalkStart.queue_exact honest yields before run).2 n mem

/-- The walk starts with a section that selection kept if it has no role, or a name that GNU ld's scripts keep. -/
theorem Began.section {I : Type} {g : Setting σ I} {gnu : Option Bool} {asked : List (Slice Std.U8)} {begun : List Ref} (h : Began g gnu asked begun)
    {o : Std.Usize} {n : Nat} {object} {kept roles} (ho : g.graph.objects.val[o.val]? = some object) (hk : g.graph.kept.val[o.val]? = some kept)
    (hr : g.graph.roles.val[o.val]? = some roles) {role} (chosen : kept.val[n]? = some true) (at_ : roles.val[n]? = some role)
    (stays : gnu = none ∧ role = none ∨ gnu = some false ∧ ∀ (si : Std.Usize) t, si.val = n → bald_coff.CoffObject.section_name_at object si = ok t →
      PeLink.Meaning.scriptKeeps (PeParts.spelled t.val) = true) (small : o.val < 2^32 ∧ n < 2^32) : ∃ m ∈ begun, At m o.val n := by
  obtain ⟨first, last, rfl, roots, N, R, inst, reach, set, names, r, honest, yields, before, run⟩ := h.ran
  obtain ⟨F, inst', also, out, ran, sub⟩ := roots o object kept roles ho hk hr
  obtain ⟨si, b, rfl, asks, there⟩ := PeWalkStart.sections_exact ran (i := n) (role := role) (by simp only [alloc.vec.Vec.deref, Slice.from_val]; exact at_)
    (by simp only [alloc.vec.Vec.deref, Slice.from_val]; exact chosen)
  have yes : b = true := by
    unfold bald_pe_section_gc.start.stays at asks
    rcases stays with ⟨rfl, rfl⟩ | ⟨rfl, named⟩
    · exact (ok_injective asks).symm
    · obtain ⟨t, ht, asks⟩ := PartialLoop.bound asks
      exact PeKeepNames.keeps asks (named si t rfl ht)
  obtain ⟨m, mem, ref⟩ := there yes
  obtain ⟨m', ref', at'⟩ := ref_ok small.1 small.2
  cases ok_injective (ref.symm.trans ref')
  exact ⟨m, (PeWalkStart.queue_exact honest yields before run).1 m (sub m mem), at'⟩

/-- The role that selection leaves to a section with this one. A copy that lost to another has one of its own kind, but goes with the same section. -/
structure Leaves (role role' : Option bald_pe_comdat.Comdat) : Prop where
  plain : role = none → role' = none
  parent : PeWalkRows.parent? role' = PeWalkRows.parent? role

open PeLink.Meaning in
/-- **Where the roles of the walk come from**: `bald_pe_comdat::roles` gives them to each object alone, and then selection chooses among copies. -/
structure Graded {I : Type} (g : Setting σ I) (w : Walked) (x : Selected) (l : PeLink.Meaning.Link) (stays : Thing → Bool) : Prop where
  object : ∀ f i o n s, l.Bare x stays f i o n s → w.chosen i n = true → ∃ (o' : Std.Usize) (object : _) (kept : _) (roles : _) (b : PeLink.ObjectFile),
    o'.val = i ∧ i < 2^32 ∧ g.graph.objects.val[i]? = some object ∧ g.graph.kept.val[i]? = some kept ∧ g.graph.roles.val[i]? = some roles ∧
    kept.val[n]? = some true ∧ kept.val.length = roles.val.length ∧ x.file i = some b ∧ b.leaders = o.leaders ∧ Suffixed b ∧
    ∃ (T : Type) (inst : core.ops.function.FnMut T (Std.Usize × Std.Usize) Unit) (note : T) (noted : Slice PeWalkRoles.Definition) (own : alloc.vec.Vec _),
      bald_pe_comdat.roles inst object noted note = ok (.Ok own) ∧ PeWalkRoles.Read object noted.val b ∧ own.val.length = roles.val.length ∧
      ∀ (k : Nat) role role', own.val[k]? = some role → roles.val[k]? = some role' → Leaves role role'

open PeLink.Meaning in
/-- What the walk knows of a section that stays without a reference. -/
structure Roles {I : Type} (g : Setting σ I) (w : Walked) (x : Selected) (l : PeLink.Meaning.Link) (stays : Thing → Bool) : Prop where
  /-- Bald has the object, with a role for each section. One that is in no group has none. -/
  role : ∀ f i o n s, l.Bare x stays f i o n s → w.chosen i n = true → ∃ (o' : Std.Usize) (object : _) (kept : _) (roles : _) (role : _), o'.val = i ∧ i < 2^32 ∧ n < 2^32 ∧
    g.graph.objects.val[i]? = some object ∧ g.graph.kept.val[i]? = some kept ∧ g.graph.roles.val[i]? = some roles ∧ kept.val[n]? = some true ∧
    roles.val[n]? = some role ∧ (s.flags &&& 0x1000 = 0 → role = none) ∧
    (∀ (si : Std.Usize) t, si.val = n → bald_coff.CoffObject.section_name_at object si = ok t → PeParts.spelled t.val = s.name) ∧
    /- What it goes with in the claim, it goes with here. -/
    ∀ p, s.parent o.leaders = some p → (PeWalkRows.parent? role).map (·.val) = some p ∧ ∀ b, x.file i = some b → p < b.sections.size

open PeLink.Meaning in
/-- **The roles are right**, since `bald_pe_comdat::roles` returned them. -/
theorem Graded.roles {I : Type} {g : Setting σ I} {w : Walked} {x : Selected} {l : PeLink.Meaning.Link} {stays : Thing → Bool} (h : Graded g w x l stays)
    (hx : x.Fits l) : Roles g w x l stays where
  role f i o n s bare chosen := by
    obtain ⟨o', object, kept, roles, b, rfl, small, ho, hk, hr, here, sizes, hb, leaders, named, T, inst, note, noted, own, run, read, sizes', leaves⟩ :=
      h.object f i o n s bare chosen
    obtain ⟨⟨k, hk', len⟩, right⟩ := PeWalkRoles.roles_exact read.lto (fun k h => read.count k h ▸ read.small) read.final run
    have len := len.trans (read.count k hk')
    have inside := (List.getElem?_eq_some_iff.mp here).1
    have lt : n < b.sections.size := by omega
    have hs : b.sections[n]? = some s := by
      obtain ⟨b', p, hb', hp, same⟩ := hx.same f _ bare.is
      cases hb.symm.trans hb'
      cases bare.object.symm.trans hp
      exact (same.sections n lt).symm.trans bare.section_
    obtain ⟨si, rfl⟩ := read.section_ lt
    have at_ : roles.val[si.val]? = some (roles.val[si.val]'(by omega)) := List.getElem?_eq_getElem _
    refine ⟨o', object, kept, roles, _, rfl, small, by have := read.small; omega, ho, hk, hr, here, at_, fun no => ?_, fun si' t e ht => ?_, fun p goes => ?_⟩
    · exact (leaves _ _ _ (right.none_ read len hs no) at_).plain rfl
    · obtain ⟨t', ht', called⟩ := read.names si s hs
      cases UScalar.eq_of_val_eq e
      cases ok_injective (ht.symm.trans ht')
      exact called
    · obtain ⟨top, q, own_, e⟩ := right.parent read len named hs (leaders ▸ goes)
      refine ⟨?_, fun b' hb' => by cases hb.symm.trans hb'; exact top⟩
      rw [(leaves _ _ _ own_ at_).parent]
      exact congrArg some e

open PeLink.Meaning in
/-- **Whatever has to stay without a reference in the claim is in the start.** The walk runs only with `/opt:ref` or `--gc-sections`. -/
theorem fixed_starts {I : Type} {g : Setting σ I} {w : Walked} {x : Selected} {l : PeLink.Meaning.Link} {asked : List (Slice Std.U8)} {begun : List Ref}
    (h : Began g (if l.options.bfd then some false else none) asked begun) {stays : Thing → Bool} (roles : Roles g w x l stays) (collect : l.options.job.collect = true)
    {f i o n s} (bare : l.Bare x stays f i o n s) (chosen : w.chosen i n = true) (fixed : l.fixed s = true) : ∃ m ∈ begun, At m i n := by
  obtain ⟨o', object, kept, roles, role, rfl, small, small', ho, hk, hr, here, at_, plain, called, _⟩ := roles.role f i o n s bare chosen
  simp only [Link.fixed, collect, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at fixed
  refine h.section ho hk hr here at_ ?_ ⟨small, small'⟩
  cases bfd : l.options.bfd with
  | false => exact .inl ⟨by simp, plain fixed.1⟩
  | true =>
    refine .inr ⟨by simp, fun si t e ht => ?_⟩
    rw [called si t e ht]
    simpa [bfd] using fixed.2

/-- **The names that `retain_reachable` asks for** have those of `fixed`, the exports, and those of `/include`, where the driver puts the function
that loads a DLL late. -/
structure Asks (l : PeLink.Meaning.Link) (asked : List (Slice Std.U8)) : Prop where
  fixed : ∃ entry names, bald_pe_section_gc.start.fixed entry (l.options.machine == .i386) = ok names ∧ (∀ n ∈ names.val, n ∈ asked) ∧
    ∀ «name», l.entry = some «name» → PeParts.spelled entry.val = «name»
  exports : ∀ a ∈ l.asked, ∀ «name», a.target = .inr «name» → ∃ n ∈ asked, PeParts.spelled n.val = «name»
  helper : l.options.delayed ≠ [] → ∃ n ∈ asked, PeParts.spelled n.val = l.options.helper

open PeLink.Meaning in
/-- The names that a command asks for in the claim are among them. -/
theorem Asks.wanted {l : PeLink.Meaning.Link} {asked : List (Slice Std.U8)} (h : Asks l asked) :
    ∀ «name» ∈ l.wanted, «name» ∈ asked.map fun n => PeParts.spelled n.val := by
  obtain ⟨entry, fixed, run, first, at_⟩ := h.fixed
  have names := PeWalkStart.fixed_exact run
  have three : ∀ «name» ∈ [PeParts.spelled entry.val, l.threads, l.config], «name» ∈ asked.map fun n => PeParts.spelled n.val := by
    intro n mem
    rw [show [PeParts.spelled entry.val, l.threads, l.config] = _ from names.symm] at mem
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
    exact List.mem_map_of_mem (first k hk)
  intro n mem
  simp only [Link.wanted, List.mem_append, Option.mem_toList, List.mem_filterMap] at mem
  rcases mem with ((mem | ⟨a, ha, e⟩) | mem) | mem
  · exact three n (by simp [at_ n mem])
  · obtain ⟨k, hk, rfl⟩ := h.exports a ha n (by cases h : a.target <;> simp_all)
    exact List.mem_map_of_mem hk
  · refine three n ?_
    unfold Link.directories at mem
    split at mem <;> simp_all
  · split at mem
    · cases mem
    · rename_i some_
      obtain ⟨k, hk, e⟩ := h.helper (by simpa using some_)
      rw [List.mem_singleton.mp mem, ← e]
      exact List.mem_map_of_mem hk

open PeLink.Meaning in
/-- **The stage `Keeps` for Bald's walk.** What stays is what the roots lead to (`Walked.least`), and Bald has reached all of it. `counts` leaves out
roots that nothing needs, such as call frame records. The other assumptions are for the streams that read files, choose names and plan slots. -/
theorem walk_keeps (good : g.Good) (l : ∀ o, Logged (marks o) o log notes) (scope : Scope g marks log start jobs) (reads : Reads g x w)
    {counts : Nat → Nat → Bool} {link : PeLink.Meaning.Link} {kept : Thing → Bool} {m : Marked} {asked : List (Slice Std.U8)}
    (began : Began g (if link.options.bfd then some false else none) asked start) (asks : Asks link asked)
    /- What the parts of the model are: the sections reached, those that the walk starts with, and the names that it asks for. -/
    (reached : ∀ o n, w.reached o n = true ↔ ∃ m, At m o n ∧ Reached log start jobs m)
    (roots : ∀ o n, w.root o n = true ↔ ∃ m ∈ start, At m o n) (names : w.asked = asked.map fun n => PeParts.spelled n.val)
    /- What its tables of names have, and what the rows mean. -/
    {T : PeLink.Meaning.Lookup} (tables : PeBindSearch.Tables g.graph.bindings T) (finds : ∀ n, T.Finds n (w.name n))
    (rows : T.Fits x link fun r => (w.least x counts).chosen r.1 r.2 = true ∧ (w.least x counts).root r.1 r.2 = true ∨ w.spared r.1 r.2 = true)
    (real : ∀ n h r, (w.least x counts).Uses x n → x.names n = some h → x.within h = some r → ∃ p, link.named n = .ok p ∧ h.Is x link p)
    (graded : Graded g w x link kept) (collect : link.options.job.collect = true)
    /- Selection chose the same copies, and no pointer that Bald leaves out (`spared`) has company. Exception rows go with their functions. -/
    (chosen : ∀ f i o n s, link.Bare x kept f i o n s → w.chosen i n = true)
    (company : ∀ f i o n s p, link.Bare x kept f i o n s → s.parent o.leaders = some p → (w.least x counts).root i n = true ∨ w.spared i p = false)
    (functions : ∀ f i o n s p q, x.object f = some i → link.Row kept f o n s p q → w.chosen i n = true ∧
      ((w.least x counts).root i n = true ∨ ∃ p, w.parent i n = some p ∧ (w.least x counts).reached i p = true))
    (counted : ∀ f i o n s, link.Bare x kept f i o n s → link.fixed s = true → counts i n = true)
    (whole : (w.least x counts).Whole x) (planned : m.Planned x (w.least x counts) link.options.machine)
    (hx : x.Fits link) (hm : m.Fits x link kept)
    (plain : ∀ «name» ∈ link.wanted, ∀ h, x.names «name» = some h → h.filled link.options.machine = false)
    (ends : ∀ o n s, link.Needed kept 0 o n s → link.Used kept (tableName link.options.job s.name) → m.own n = true)
    (known : link.Known x) (apart : link.Apart) (means : link.Means kept) (rowed : link.Rowed) :
    Keeps link kept ∧ ∀ o n, (w.least x counts).reached o n = true → w.reached o n = true := by
  have roles := graded.roles hx
  have sees : (w.least x counts).Sees x link kept := by
    refine ⟨chosen, fun f i o n s p bare goes => (company f i o n s p bare goes).imp_right fun no => ⟨?_, no, ?_⟩, functions⟩
    all_goals obtain ⟨o', _, _, roles, role, rfl, _, _, _, _, hr, _, at_, _, _, same⟩ := roles.role f i o n s bare (chosen f i o n s bare)
    · show w.parent o'.val n = some p
      rw [reads.parents, hr, Option.bind_some, at_]
      exact (same p goes).1
    · exact (same p goes).2
  have knows : (w.least x counts).Knows x link kept := sees.knows hx hm planned (by rw [show (w.least x counts).asked = _ from names]; exact asks.wanted)
    fun f i o n s bare fixed => by
      have there := (roots i n).mpr (fixed_starts began roles collect bare (sees.chosen f i o n s bare) fixed)
      simp [Walked.least, there, counted f i o n s bare fixed]
  refine ⟨(w.least_closed x counts).keeps (Lookup.agrees finds rows real) whole planned hx hm knows plain ends known apart means rowed, fun _ _ h => (walk_closed good l scope reads tables finds
    reached (fun o n _ root => (roots o n).mp root) (fun n mem r to_ => ?_)).least counts h⟩
  rw [names] at mem
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
  obtain ⟨o, run, there⟩ := began.names hk
  obtain ⟨t, e, ho, hn⟩ := found tables finds run to_
  exact ⟨t, there t e, at_numbers ho hn⟩

#print axioms walk_closed
#print axioms walk_refers
#print axioms Began.section
#print axioms Graded.roles
#print axioms fixed_starts
#print axioms Asks.wanted
#print axioms walk_keeps
end PeWalkStage
