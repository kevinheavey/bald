import RelrSourceEdit

/-!
Generate a source-level delta instead of dropping all old records.
One removal predicate is shared by the packed and explicit tables.
The comparison is made against the current logical state, so an
earlier refused update cannot make a stale source look current.
-/
namespace Relr.SourceEdit.Delta

open Mixed History

def keep (p : Dual.Plan) (x : Request) (a : Nat) : Bool :=
  p.relr.present && ((decide (a ∈ canonical p.relr.sites) && decide (a ∈ x.sites) &&
    (latest 8 a x.records == some (p.relr.words a))) ||
  p.rela.any (fun r => r.1 == a && decide (r ∈ x.rows)))

def incoming (p : Dual.Plan) (x : Request) :=
  x.records.filter (fun r => !keep p x r.site)

def edit (p : Dual.Plan) (x : Request) : Dual.Edit :=
  ⟨⟨x.relrAddress, .patch (fun a => !keep p x a) (incoming p x) (fun _ => true) x.relrCapacity⟩,
   x.relaAddress, x.relaCapacity, []⟩

variable {p : Dual.Plan} {d : Dual.Layouts} {x : Request}

private theorem retained (p : Dual.Plan) (x : Request) (a : Nat) :
    keep p x a →
    (a ∈ canonical p.relr.sites ∧ a ∈ x.sites ∧ latest 8 a x.records = some (p.relr.words a)) ∨
    ∃ r ∈ p.rela, r.1 = a ∧ r ∈ x.rows := by
  intro h
  unfold keep at h
  rw [Bool.and_eq_true] at h
  simpa [List.any_eq_true, and_assoc] using h.2

private theorem disjoint {a : Nat} (v : Dual.Valid d p)
    (h : a ∈ canonical p.relr.sites) {r : Nat × Nat} (old : r ∈ p.rela) : a ≠ r.1 :=
  (List.pairwise_append.mp v.unique).2.2 _ h _ (List.mem_map_of_mem _ old)

private theorem apart {a : Nat} (ok : Suitable d x)
    (h : a ∈ x.sites) {r : Nat × Nat} (new : r ∈ x.rows) : a ≠ r.1 :=
  (List.pairwise_append.mp (unique_sites ok)).2.2 _ ((canonical_mem _ _).mpr h) _
    (List.mem_map_of_mem _ new)

private theorem interchange {α : Type} (a b : α → Bool) (xs : List α) :
    (xs.filter a).filter b = (xs.filter b).filter a := by
  simp only [List.filter_filter, and_comm]

theorem incoming_sites (p : Dual.Plan) (x : Request) :
    targets (incoming p x) = x.sites.filter (fun a => !keep p x a) := by
  rw [Request.sites, targets, incoming, interchange, targets, List.filter_map]
  rfl

theorem feasible (ok : Suitable d x) (p : Dual.Plan) : RustEdit.Feasible d (edit p x) := by
  obtain ⟨bounded, len⟩ := SourceEdit.feasible ok
  change (∀ a ∈ targets (incoming p x), a < 2^64) ∧ d.left.fields.length + (incoming p x).length < 2^61
  rw [incoming_sites]
  exact ⟨fun a h => bounded a (List.mem_filter.mp h).1,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (List.length_filter_le _ _) _) len⟩

theorem allowed (d : Dual.Layouts) (p : Dual.Plan) (x : Request) :
    Dual.Allowed d (edit p x) ↔ Dual.Allowed d x.edit := by
  constructor <;> intro h <;> exact ⟨h.left,h.right,h.stays,h.outside,h.separate⟩

def sites (p : Dual.Plan) (x : Request) :=
  (canonical p.relr.sites).filter (keep p x) ++ targets (incoming p x)

theorem same_sites (v : Dual.Valid d p) (ok : Suitable d x) :
    canonical (sites p x) = canonical x.sites := by
  apply canonical_ext
  intro a
  rw [sites, incoming_sites, List.mem_append, List.mem_filter, List.mem_filter]
  constructor
  · rintro (⟨old, same⟩ | ⟨new, _⟩)
    · rcases retained _ _ _ same with h | ⟨r, hr, eq, _⟩
      · exact h.2.1
      · exact False.elim (disjoint v old hr eq.symm)
    · exact new
  · intro new
    cases hk : keep p x a with
    | false => exact .inr ⟨new, rfl⟩
    | true =>
      rcases retained _ _ _ hk with h | ⟨r, _, eq, hr⟩
      · exact .inl ⟨h.1, rfl⟩
      · exact False.elim (apart ok new hr eq.symm)

private theorem once {α : Type} [DecidableEq α] {key : α → Nat} {xs : List α} (nd : (xs.map key).Nodup) (a : α) :
    xs.count a = if a ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    by_cases eq : r = a
    · subst r
      have no : a ∉ xs := fun mem => nd.1 (List.mem_map_of_mem _ mem)
      simp [List.count_cons, ih nd.2, no]
    · simp [List.count_cons, ih nd.2, eq, Ne.symm eq]

private theorem survivors (v : Dual.Valid d p) (ok : Suitable d x) :
    (p.rela.filter (fun r => keep p x r.1)).Perm (x.rows.filter (fun r => keep p x r.1)) := by
  have old : (p.rela.map Prod.fst).Nodup := (List.pairwise_append.mp v.unique).2.1
  have new : (x.rows.map Prod.fst).Nodup := (List.pairwise_append.mp (unique_sites ok)).2.1
  apply List.perm_iff_count.mpr
  intro row
  rw [once (old.sublist ((List.filter_sublist _).map Prod.fst)),
    once (new.sublist ((List.filter_sublist _).map Prod.fst))]
  suffices eq : (row ∈ p.rela ∧ keep p x row.1) ↔ (row ∈ x.rows ∧ keep p x row.1) by
    simp only [List.mem_filter, eq]
  constructor
  · rintro ⟨hr, hk⟩
    refine ⟨?_, hk⟩
    rcases retained _ _ _ hk with h | ⟨s, hs, eq, mem⟩
    · exact False.elim (disjoint v h.1 hr rfl)
    · exact unique_at old hs hr eq ▸ mem
  · rintro ⟨hr, hk⟩
    refine ⟨?_, hk⟩
    rcases retained _ _ _ hk with h | ⟨s, mem, eq, hs⟩
    · exact False.elim (apart ok h.2.1 hr rfl)
    · exact unique_at new hs hr eq ▸ mem

theorem same_rows (v : Dual.Valid d p) (ok : Suitable d x) :
    ((edit p x).next p.rela).Perm x.rows := by
  have split := List.filter_append_perm (fun r : Nat × Nat => keep p x r.1) x.rows
  apply List.Perm.trans _ split
  simp only [edit, Dual.Edit.next, Bool.not_not, List.append_nil]
  have rest :
      ((incoming p x).filter (fun r => !packed r)).map (fun r => (r.site, r.addend % modulus 8)) =
      x.rows.filter (fun r => !keep p x r.1) := by
    rw [Request.rows, incoming, interchange, List.filter_map]
    rfl
  rw [rest]
  exact (survivors v ok).append_right _

private theorem last_filter (k : Nat → Bool) (a : Nat) (rs : List Record) :
    latest 8 a (rs.filter (fun r => !k r.site)) = if k a then none else latest 8 a rs := by
  induction rs with
  | nil => simp [latest]
  | cons r rs ih =>
    cases hk : k r.site <;> cases ha : k a
    · simp [List.filter_cons, hk, latest, ih, ha]
    · have ne : r.site ≠ a := by intro eq; rw [eq, ha] at hk; contradiction
      simp [List.filter_cons, hk, latest, ih, ha, ne]
    · have ne : r.site ≠ a := by intro eq; rw [eq, ha] at hk; contradiction
      simp [List.filter_cons, hk, latest, ih, ha, ne]
      cases latest 8 a rs <;> simp [ne]
    · simp [List.filter_cons, hk, ih, ha]

theorem no_packed {a : Nat} {rs : List Record} (missing : a ∉ targets rs) :
    latest 8 a rs = none := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have rest : a ∉ targets rs := by
      intro mem
      apply missing
      cases hp : packed r <;> simp [targets, hp, show a ∈ (rs.filter packed).map Record.site from mem]
    rw [latest, ih rest]
    simp only
    split
    · rename_i yes
      have packedR : packed r := by simp [packed, yes]
      exact False.elim (missing (List.mem_map.mpr
        ⟨r, List.mem_filter.mpr ⟨List.mem_cons_self .., packedR⟩, yes.1⟩))
    · rfl

theorem same_words (ok : Suitable d x) (p : Dual.Plan) (a : Nat) :
    (latest 8 a (incoming p x)).getD (p.relr.words a) = (x.proposal p).relr.words a := by
  rw [incoming, last_filter]
  cases h : keep p x a with
  | false => rfl
  | true =>
    rcases retained _ _ _ h with stable | ⟨row, _, eq, hr⟩
    · simp [Request.proposal, stable.2.2]
    · have absent : a ∉ x.sites := fun mem => apart ok mem hr eq.symm
      simp [Request.proposal, no_packed (rs := x.records) absent]

def proposal (p : Dual.Plan) (x : Request) : Dual.Plan :=
  ⟨⟨sites p x, 0, (x.proposal p).relr.words, true⟩, (edit p x).next p.rela⟩

private theorem screen (v : Dual.Valid d p) (ok : Suitable d x) :
    Dual.screen d (edit p x) (canonical (sites p x)) ((edit p x).next p.rela) =
      decide (x.explicitSize ≤ x.relaCapacity) := by
  rw [← screening ok, same_sites v ok]
  have perm := same_rows v ok
  have both := (perm.map Prod.fst).append_left (canonical x.sites)
  have relative : (edit p x).relative = x.edit.relative := by
    simp only [edit, Request.edit, Dual.Edit.relative, incoming]
    suffices h : ∀ r ∈ x.records, r.relative ∧ r.symbol = 0 by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun _ => h, fun _ r hr => h r (List.mem_filter.mp hr).1⟩
    intro r hr
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨rfl, rfl⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Dual.screen, relative, perm.length_eq, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, perm.mem_iff, both.mem_iff, both.nodup_iff]
  rfl

theorem valid (v : Dual.Valid d p) (e : Dual.Edit) : Dual.Valid d (Dual.predict d p e).1 := by
  have good := (Dual.predict_correct v e).2
  simp only [Dual.predict]
  split
  · rename_i pass
    unfold Dual.assess Dual.verdict at pass
    split at pass
    · split at pass
      · rename_i screen
        exact (Dual.screened good screen).1
      · contradiction
    · contradiction
  · exact v

private theorem candidate (v : Dual.Valid d p) (ok : Suitable d x) :
    Dual.candidate d p (edit p x) =
      if p.relr.present then
        if readable none (Decisions.entries 8 p.relr) then
          if x.packedSize ≤ x.relrCapacity
          then (proposal p x, .published x.packedSize)
          else (⟨p.relr, (edit p x).next p.rela⟩, .tooLarge)
        else (⟨p.relr, (edit p x).next p.rela⟩, .unreadable)
      else (⟨p.relr, (edit p x).next p.rela⟩,
        if x.sites.isEmpty then .unchanged else .missingTable) := by
  have fit : (targets (incoming p x)).all (fun a => decide (a < 256^8)) := by
    rw [List.all_eq_true]
    exact fun a ha => decide_eq_true ((feasible ok p).1 a ha)
  have mapped : (targets (incoming p x)).all (fun a => true && decide (a ∈ d.left.fields)) := by
    rw [incoming_sites, List.all_eq_true]
    intro a ha
    simp only [Bool.true_and, decide_eq_true_eq]
    exact all_sites ok a (List.mem_append.mpr (.inl ((canonical_mem _ _).mpr (List.mem_filter.mp ha).1)))
  have capacity : (encode 8 (canonical x.sites)).length ≤ x.relrCapacity / 8 ↔
      x.packedSize ≤ x.relrCapacity := by unfold Request.packedSize; omega
  have canon :
      canonical ((canonical p.relr.sites).filter (fun a => !(!keep p x a)) ++ targets (incoming p x))
        = canonical x.sites := by
    simp only [Bool.not_not]
    exact same_sites v ok
  have word :
      (fun a => (latest 8 a (incoming p x)).getD (p.relr.words a)) = (x.proposal p).relr.words :=
    funext (same_words ok p)
  rw [Dual.candidate]
  simp only [edit, FileHistory.command, Decisions.predict, and_self, if_true, Decisions.patch,
    fit, mapped, canon, capacity, word]
  split
  · split
    · split
      · simp only [Bool.not_not]; rfl
      · rfl
    · rfl
  · rename_i absent
    have all : targets (incoming p x) = x.sites := by
      rw [incoming_sites, List.filter_eq_self]
      intro a _
      simp [keep, absent]
    rw [all]
    split <;> rfl

theorem admission (v : Dual.Valid d p) (ok : Suitable d x) :
    Dual.predict d p (edit p x) =
      (if (x.report p).ok then proposal p x else p, x.report p) := by
  rw [Dual.predict, candidate v ok, Request.report]
  split
  · split
    · split
      · simp only [Dual.assess, Dual.verdict, proposal, screen v ok, decide_eq_true_eq,
          (same_rows v ok).length_eq]
        split <;> rfl
      · rfl
    · rfl
  · split <;> rfl

theorem decision (v : Dual.Valid d p) (ok : Suitable d x) :
    (Dual.predict d p (edit p x)).2 = x.report p := by rw [admission v ok]

theorem refused (d : Dual.Layouts) (p : Dual.Plan) (x : Request)
    (fail : (Dual.predict d p (edit p x)).2.ok = false) :
    (Dual.predict d p (edit p x)).1 = p := by
  simp only [Dual.predict] at fail ⊢
  rw [fail, if_neg (by decide)]

theorem same (v : Dual.Valid d p) (ok : Suitable d x) :
    (Dual.predict d p (edit p x)).1.relr.words = (Dual.predict d p x.edit).1.relr.words ∧
    Decisions.entries 8 (Dual.predict d p (edit p x)).1.relr =
      Decisions.entries 8 (Dual.predict d p x.edit).1.relr ∧
    (Dual.predict d p (edit p x)).1.relr.present = (Dual.predict d p x.edit).1.relr.present := by
  rw [admission v ok, SourceEdit.admission ok p]
  split
  · refine ⟨rfl, ?_, rfl⟩
    simp only [Decisions.entries, proposal, Request.proposal, Refinement.canonicalEncoder, same_sites v ok]
  · exact ⟨rfl,rfl,rfl⟩

theorem actions (v : Dual.Valid d p) (ok : Suitable d x) :
    (Dual.predict d p (edit p x)).1.actions.Perm (Dual.predict d p x.edit).1.actions := by
  rw [admission v ok, SourceEdit.admission ok p]
  split
  · simp only [Dual.Plan.actions, proposal, Request.proposal, same_sites v ok]
    exact ((same_rows v ok).map _).append_left _
  · exact .refl _

theorem expected_perm {s t : Dual.Plan} (v : Dual.Valid d t)
    (perm : s.actions.Perm t.actions) (eq : s.relr.words = t.relr.words) (anchor : Nat) :
    Pipeline.expected s anchor = Pipeline.expected t anchor := by
  funext a
  have same : s.actions.find? (fun r => r.site == a) = t.actions.find? (fun r => r.site == a) := by
    cases h : s.actions.find? (fun r => r.site == a) with
    | none =>
      exact (List.find?_eq_none.mpr (fun r hr =>
        List.find?_eq_none.mp h r (perm.mem_iff.mpr hr))).symm
    | some r =>
      have mem := perm.mem_iff.mp (List.mem_of_find?_eq_some h)
      have site : r.site = a := by simpa using List.find?_some h
      cases k : t.actions.find? (fun r => r.site == a) with
      | none => exact False.elim (List.find?_eq_none.mp k r mem ((beq_iff_eq _ _).mpr site))
      | some u =>
        have other : u.site = a := by simpa using List.find?_some k
        have nd : (t.actions.map Action.site).Nodup := by rw [Dual.action_sites]; exact v.unique
        exact congrArg some (unique_at nd mem (List.mem_of_find?_eq_some k) (site.trans other.symm))
  simp only [Pipeline.expected, same, eq]

theorem signature (v : Dual.Valid d p) (ok : Suitable d x) (fixed : Compatible p x)
    (pass : (Dual.predict d p (edit p x)).2.ok) (anchor : Nat) :
    (x.fields.map Field.site).map (Pipeline.expected (Dual.predict d p (edit p x)).1 anchor) =
      Elf.signature 8 anchor x.fields := by
  rw [expected_perm (valid v x.edit) (actions v ok) (same v ok).1]
  apply SourceEdit.signature ok fixed
  rw [SourceEdit.admission ok p]
  rwa [decision v ok] at pass

end Relr.SourceEdit.Delta
