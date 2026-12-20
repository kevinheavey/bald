import RelrSourceEditDelta

/-!
Minimality among successful relocation-only patches. A competitor
may have extra rows, duplicate records, a different retirement predicate,
a different table placement and an arbitrary order. It must provide at
least the requested relocations with their intended representation.
-/
namespace Relr.SourceEdit.Delta

open History Refinement

/-- Packed records require both the site and the right underlying word.
An explicit row includes its own addend. -/
def resident (p : Dual.Plan) (r : Record) : Prop :=
  if packed r then r.site ∈ canonical p.relr.sites ∧ p.relr.words r.site = r.addend % modulus 8
  else (r.site, r.addend % modulus 8) ∈ p.rela

def satisfies (q : Dual.Plan) (x : Request) := ∀ r ∈ x.records, resident q r

variable {p : Dual.Plan} {d : Dual.Layouts} {x : Request}

private theorem in_packed {r : Record} (hr : r ∈ x.records) (h : packed r) :
    r.site ∈ x.sites := List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr,h⟩, rfl⟩

private theorem in_residual {r : Record} (hr : r ∈ x.records) (h : ¬packed r) :
    (r.site, r.addend % modulus 8) ∈ x.rows :=
  List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simpa using h⟩, rfl⟩

theorem achieved (v : Dual.Valid d p) (ok : Suitable d x)
    (pass : (Dual.predict d p (edit p x)).2.ok) :
    satisfies (Dual.predict d p (edit p x)).1 x := by
  rw [admission v ok] at pass ⊢
  change (x.report p).ok at pass
  rw [ite_eq_left pass]
  intro r hr
  unfold resident
  split
  · rename_i h
    constructor
    · change r.site ∈ canonical (sites p x)
      rw [same_sites v ok, canonical_mem]
      exact in_packed hr h
    · simp [proposal, Request.proposal, latest_packed (records_distinct ok) hr h]
  · rename_i h
    exact (same_rows v ok).mem_iff.mpr (in_residual hr h)

/-- Correct existing rows and only those rows are omitted from the
incoming stream. The old-image test uses the raw, pre-load word. -/
theorem incoming_exact (ok : Suitable d x) (present : p.relr.present) (r : Record) :
    r ∈ incoming p x ↔ r ∈ x.records ∧ ¬resident p r := by
  rw [incoming, List.mem_filter]
  by_cases hr : r ∈ x.records
  · have same : keep p x r.site ↔ resident p r := by
      simp only [keep, present, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.any_eq_true, beq_iff_eq, resident]
      split
      · rename_i h
        have mem := in_packed hr h
        have no : ¬∃ s ∈ p.rela, s.1 = r.site ∧ s ∈ x.rows := by
          rintro ⟨s, _, eq, hs⟩
          exact (List.pairwise_append.mp (unique_sites ok)).2.2 r.site
            ((canonical_mem _ _).mpr mem) s.1 (List.mem_map_of_mem hs) eq.symm
        simp only [mem, no, latest_packed (records_distinct ok) hr h, or_false, and_true,
          Option.some.injEq]
        simp only [eq_comm]
      · rename_i h
        have row := in_residual hr h
        have no : r.site ∉ x.sites := fun mem =>
          (List.pairwise_append.mp (unique_sites ok)).2.2 r.site
            ((canonical_mem _ _).mpr mem) _ (List.mem_map_of_mem row) rfl
        simp only [no, and_false, false_and, false_or]
        constructor
        · rintro ⟨s, hs, eq, new⟩
          have nd : (x.rows.map Prod.fst).Nodup := (List.pairwise_append.mp (unique_sites ok)).2.1
          exact unique_at nd new row eq ▸ hs
        · intro mem
          exact ⟨_, mem, rfl, row⟩
    rw [← same]
    simp
  · simp [hr]

/-- The command under comparison can use any source and destination
addresses. Its explicit-only list also counts as incoming records. -/
structure Alternative where
  destination : Nat
  gone : Nat → Bool
  records : List Record
  mapped : Nat → Bool
  capacity : Nat
  address : Nat
  otherCapacity : Nat
  explicitRows : Dual.Rows

def Alternative.edit (e : Alternative) : Dual.Edit :=
  ⟨⟨e.destination, .patch e.gone e.records e.mapped e.capacity⟩, e.address,
    e.otherCapacity, e.explicitRows⟩

def Alternative.sites (e : Alternative) :=
  e.records.map Record.site ++ e.explicitRows.map Prod.fst

private theorem exact_patch (e : Alternative) (pass : (Dual.predict d p e.edit).2.ok) :
    p.relr.present ∧
    (Dual.predict d p e.edit).1.relr.sites =
      (canonical p.relr.sites).filter (fun a => !e.gone a) ++ targets e.records ∧
    (Dual.predict d p e.edit).1.relr.words =
      (fun a => (latest 8 a e.records).getD (p.relr.words a)) ∧
    (Dual.predict d p e.edit).1.rela = e.edit.next p.rela := by
  change (Dual.assess d e.edit (Dual.candidate d p e.edit)).ok at pass
  rw [Dual.predict, ite_eq_left pass]
  have published : ∃ n, (Dual.candidate d p e.edit).2 = .published n := by
    unfold Dual.assess Dual.verdict at pass
    split at pass
    · exact ⟨_, by assumption⟩
    · contradiction
  obtain ⟨n, h⟩ := published
  simp only [Dual.candidate, Alternative.edit, FileHistory.command, Decisions.predict, and_self,
    ite_true, Decisions.patch] at h ⊢
  repeat' split at h
  all_goals simp_all only [ite_true, and_true, reduceCtorEq]

private theorem length_bound {xs ys : List Nat} (nd : xs.Nodup)
    (sub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨notin, rest⟩ := List.nodup_cons.mp nd
    obtain ⟨mem, sub⟩ := List.forall_mem_cons.mp sub
    have lower : xs.length ≤ (ys.erase a).length := ih rest (fun b hb =>
      (List.mem_erase_of_ne (fun eq : b = a => notin (eq ▸ hb))).mpr (sub b hb))
    rw [List.length_erase_of_mem mem] at lower
    have pos := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

theorem required (ok : Suitable d x) (e : Alternative)
    (pass : (Dual.predict d p e.edit).2.ok)
    (goal : satisfies (Dual.predict d p e.edit).1 x)
    {r : Record} (mem : r ∈ incoming p x) :
    if packed r then r.site ∈ targets e.records
    else r.site ∈ (e.records.filter (fun t => !packed t)).map Record.site ++
      e.explicitRows.map Prod.fst := by
  obtain ⟨present, sites, words, rows⟩ := exact_patch e pass
  obtain ⟨hr, changed⟩ := (incoming_exact ok present r).mp mem
  have wanted := goal r hr
  unfold resident at wanted changed
  split
  · rename_i packedR
    rw [ite_eq_left packedR, words, sites, canonical_mem] at wanted
    rw [ite_eq_left packedR] at changed
    rcases List.mem_append.mp wanted.1 with kept | added
    · apply Classical.byContradiction
      intro missing
      exact changed ⟨(List.mem_filter.mp kept).1, by simpa [no_packed missing] using wanted.2⟩
    · exact added
  · rename_i notPacked
    rw [ite_eq_right notPacked, rows, Alternative.edit, Dual.Edit.next] at wanted
    rw [ite_eq_right notPacked] at changed
    rcases List.mem_append.mp wanted with first | last
    · rcases List.mem_append.mp first with kept | added
      · exact False.elim (changed (List.mem_filter.mp kept).1)
      · obtain ⟨s, hs, eq⟩ := List.mem_map.mp added
        exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨s, hs, congrArg Prod.fst eq⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map_of_mem last))

private theorem packed_count (d : Dual.Layouts) (rs : List Record) :
    (FileHistory.addends 8 false d.left rs).length = (targets rs).length := by
  simp only [FileHistory.addends, targets, List.length_map]

/-- Every correct successful replacement needs at least as many incoming
records, and at least as many addend stores, as the delta. These are
independent lower bounds. The second measures actual queue elements
before appending the packed payload and the dynamic tag updates. -/
theorem minimal (ok : Suitable d x) (e : Alternative)
    (pass : (Dual.predict d p e.edit).2.ok)
    (goal : satisfies (Dual.predict d p e.edit).1 x) :
    (incoming p x).length ≤ e.records.length + e.explicitRows.length ∧
    (FileHistory.addends 8 false d.left (incoming p x)).length ≤
      (FileHistory.addends 8 false d.left e.records).length := by
  have nd : ((incoming p x).map Record.site).Nodup :=
    (records_distinct ok).sublist (List.filter_sublist.map Record.site)
  constructor
  · have sub : ∀ a ∈ (incoming p x).map Record.site, a ∈ e.sites := by
      intro a ha
      obtain ⟨r, mem, rfl⟩ := List.mem_map.mp ha
      have must := required ok e pass goal mem
      apply List.mem_append.mpr
      split at must
      · obtain ⟨s, hs, eq⟩ := List.mem_map.mp must
        exact .inl (List.mem_map.mpr ⟨s, (List.mem_filter.mp hs).1, eq⟩)
      · rcases List.mem_append.mp must with added | last
        · obtain ⟨s, hs, eq⟩ := List.mem_map.mp added
          exact .inl (List.mem_map.mpr ⟨s, (List.mem_filter.mp hs).1, eq⟩)
        · exact .inr last
    simpa [Alternative.sites] using length_bound nd sub
  · rw [packed_count d, packed_count d]
    apply length_bound (nd.sublist (List.filter_sublist.map Record.site))
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    obtain ⟨mem, h⟩ := List.mem_filter.mp hr
    exact (ite_eq_left h).mp (required ok e pass goal mem)

end Relr.SourceEdit.Delta

namespace Relr.SourceEdit

open Mixed

/-- Compatibility is necessary as well as sufficient. A relocation-only
request cannot synthesize new constant bytes, even if both tables fit. -/
theorem signature_iff {d : Dual.Layouts} {p : Dual.Plan} {x : Request}
    (ok : Suitable d x) (pass : (Dual.predict d p x.edit).2.ok) (anchor : Nat) :
    (x.fields.map Field.site).map (Pipeline.expected (Dual.predict d p x.edit).1 anchor) =
      Elf.signature 8 anchor x.fields ↔ Compatible p x := by
  refine ⟨?_, fun fixed => signature ok fixed pass anchor⟩
  rw [accepted ok pass, List.map_map, Elf.signature, List.map_inj_left]
  intro eq f mem fixed
  have value := eq f mem
  simpa only [Function.comp_apply, at_field ok p anchor mem, ite_eq_left fixed,
    Prod.mk.injEq, true_and] using value

theorem Delta.signature_iff {d : Dual.Layouts} {p : Dual.Plan} {x : Request}
    (v : Dual.Valid d p) (ok : Suitable d x)
    (pass : (Dual.predict d p (Delta.edit p x)).2.ok) (anchor : Nat) :
    (x.fields.map Field.site).map (Pipeline.expected (Dual.predict d p (Delta.edit p x)).1 anchor) =
      Elf.signature 8 anchor x.fields ↔ Compatible p x := by
  rw [Delta.expected_perm (Delta.valid v x.edit) (Delta.actions v ok) (Delta.same v ok).1]
  apply SourceEdit.signature_iff ok
  rw [SourceEdit.admission ok p]
  rwa [Delta.decision v ok] at pass

end Relr.SourceEdit
