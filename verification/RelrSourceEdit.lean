import RelrObservations

/-!
Generate a mixed patch from the desired fields in source order.
All previous relative relocations are retired. Each new pointer
becomes one incoming record. The Rust routing rule, rather than the
source's original packing choice, selects the destination table.
-/
namespace Relr.SourceEdit

open Mixed History

structure Request where
  fields : List Field
  relrAddress : Nat
  relrCapacity : Nat
  relaAddress : Nat
  relaCapacity : Nat

def Request.records (x : Request) : List Record :=
  (x.fields.filter (fun f => decide (f.kind ≠ .fixed))).map fun f =>
    ⟨f.site, f.addend, true, 0⟩

def Request.edit (x : Request) : Dual.Edit :=
  ⟨⟨x.relrAddress, .patch (fun _ => true) x.records (fun _ => true) x.relrCapacity⟩,
    x.relaAddress, x.relaCapacity, []⟩

/-- Explicit rows are the residual records, in source order. -/
def Request.rows (x : Request) : Dual.Rows :=
  (x.records.filter (fun r => !packed r)).map fun r => (r.site, r.addend % modulus 8)

def Request.sites (x : Request) := targets x.records

def Request.packedSize (x : Request) := 8 * (encode 8 (canonical x.sites)).length

def Request.explicitSize (x : Request) := 24 * x.rows.length

/-- No old sites or residual rows occur in this specification. Only the
underlying words at addresses without an implicit addend can survive. -/
def Request.proposal (x : Request) (p : Dual.Plan) : Dual.Plan :=
  ⟨⟨x.sites, 0, fun a => (latest 8 a x.records).getD (p.relr.words a), true⟩, x.rows⟩

structure Suitable (d : Dual.Layouts) (x : Request) : Prop where
  distinct : (x.fields.map Field.site).Nodup
  covered : ∀ f ∈ x.fields, f.site ∈ d.relr.fields
  bounds : ∀ f ∈ x.fields, f.site < 2^64 ∧ f.addend < 2^64
  size : d.relr.fields.length + x.fields.length < 2^61

/-- A relocation-only edit does not overwrite fixed payload words. -/
def Compatible (p : Dual.Plan) (x : Request) : Prop :=
  ∀ f ∈ x.fields, f.kind = .fixed → p.relr.words f.site = f.addend

variable {d : Dual.Layouts} {p : Dual.Plan} {x : Request}

private theorem record_of {r : Record} (member : r ∈ x.records) :
    ∃ f ∈ x.fields, f.kind ≠ .fixed ∧ (⟨f.site, f.addend, true, 0⟩ : Record) = r := by
  obtain ⟨f, hm, eq⟩ := List.mem_map.mp member
  obtain ⟨mem, notfixed⟩ := List.mem_filter.mp hm
  exact ⟨f, mem, of_decide_eq_true notfixed, eq⟩

private theorem make_record {f : Field} (member : f ∈ x.fields) (ptr : f.kind ≠ .fixed) :
    (⟨f.site, f.addend, true, 0⟩ : Record) ∈ x.records := by
  exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨member, decide_eq_true ptr⟩, rfl⟩

theorem records_distinct (ok : Suitable d x) : (x.records.map Record.site).Nodup := by
  rw [Request.records, List.map_map]
  exact ok.distinct.sublist (List.filter_sublist.map Field.site)

theorem target {a : Nat} (mem : a ∈ x.sites) :
    ∃ r ∈ x.records, packed r ∧ r.site = a := by
  obtain ⟨r, hr, site⟩ := List.mem_map.mp mem
  exact ⟨r, (List.mem_filter.mp hr).1, (List.mem_filter.mp hr).2, site⟩

private theorem residual {row : Nat × Nat} (mem : row ∈ x.rows) :
    ∃ r ∈ x.records, packed r = false ∧ (r.site, r.addend % modulus 8) = row := by
  obtain ⟨r, hr, eq⟩ := List.mem_map.mp mem
  exact ⟨r, (List.mem_filter.mp hr).1, by simpa using (List.mem_filter.mp hr).2, eq⟩

theorem feasible (ok : Suitable d x) : RustEdit.Feasible d x.edit := by
  change (∀ q ∈ x.sites, q < 2^64) ∧ d.relr.fields.length + x.records.length < 2^61
  constructor
  · intro q hq
    obtain ⟨r, hr, _, rfl⟩ := target hq
    obtain ⟨f, hf, _, rfl⟩ := record_of hr
    exact (ok.bounds f hf).1
  · rw [Request.records, List.length_map]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (List.length_filter_le _ _) _) ok.size

theorem all_sites (ok : Suitable d x) :
    ∀ q ∈ canonical x.sites ++ x.rows.map Prod.fst, q ∈ d.relr.fields := by
  intro q hq
  rcases List.mem_append.mp hq with packedSite | residualSite
  · obtain ⟨r, hr, _, rfl⟩ := target ((canonical_mem _ _).mp packedSite)
    obtain ⟨f, hf, _, rfl⟩ := record_of hr
    exact ok.covered f hf
  · obtain ⟨row, mem, rfl⟩ := List.mem_map.mp residualSite
    obtain ⟨r, hr, _, rfl⟩ := residual mem
    obtain ⟨f, hf, _, rfl⟩ := record_of hr
    exact ok.covered f hf

theorem unique_at {α : Type} {key : α → Nat} {xs : List α}
    (unique : (xs.map key).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs)
    (eq : key a = key b) : a = b := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp ha with rfl | hmA <;> rcases List.mem_cons.mp hb with rfl | hmB
    · rfl
    · exact False.elim (unique.1 (List.mem_map.mpr ⟨_, hmB, eq.symm⟩))
    · exact False.elim (unique.1 (List.mem_map.mpr ⟨_, hmA, eq⟩))
    · exact ih unique.2 hmA hmB

theorem unique_sites (ok : Suitable d x) :
    (canonical x.sites ++ x.rows.map Prod.fst).Nodup := by
  refine List.pairwise_append.mpr ⟨(canonical_sorted _).imp (fun h => Nat.ne_of_lt h), ?_, ?_⟩
  · rw [Request.rows, List.map_map]
    exact (records_distinct ok).sublist (List.filter_sublist.map Record.site)
  · intro a ha b hb eq
    obtain ⟨r, hr, pack, rfl⟩ := target ((canonical_mem _ _).mp ha)
    obtain ⟨row, mem, rfl⟩ := List.mem_map.mp hb
    obtain ⟨s, hs, unpk, rfl⟩ := residual mem
    have same := unique_at (records_distinct ok) hr hs eq
    rw [same, unpk] at pack
    contradiction

theorem screening (ok : Suitable d x) :
    Dual.screen d x.edit (canonical x.sites) x.rows = decide (x.explicitSize ≤ x.relaCapacity) := by
  have relative : x.edit.relative = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨f, _, _, rfl⟩ := record_of (x := x) hr
    rfl
  have bounds : Dual.Representable x.rows := by
    intro row h
    obtain ⟨r, hr, _, rfl⟩ := residual h
    obtain ⟨f, hf, _, rfl⟩ := record_of hr
    exact ⟨(ok.bounds f hf).1, Nat.mod_lt _ (by decide : 0 < modulus 8)⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Dual.screen, relative, Bool.true_and, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h => h.1.1.1, fun h => ⟨⟨⟨h, bounds⟩, all_sites ok⟩, unique_sites ok⟩⟩

/-- A sizing oracle. It reads neither existing table bytes nor any
previous outcome. A reserved, readable packed table may have zero rows. -/
def Request.report (x : Request) (p : Dual.Plan) : Dual.Report :=
  if p.relr.present then
    if readable none (Decisions.entries 8 p.relr) then
      if x.packedSize ≤ x.relrCapacity then
        if x.explicitSize ≤ x.relaCapacity then .both x.packedSize x.explicitSize
        else .rightRefused
      else .leftRefused .tooLarge
    else .leftRefused .unreadable
  else .leftRefused (if x.sites.isEmpty then .unchanged else .missingTable)

def Fits (p : Dual.Plan) (x : Request) :=
  p.relr.present ∧ readable none (Decisions.entries 8 p.relr) ∧
    x.packedSize ≤ x.relrCapacity ∧ x.explicitSize ≤ x.relaCapacity

theorem candidate (ok : Suitable d x) (p : Dual.Plan) :
    Dual.candidate d p x.edit =
      if p.relr.present then
        if readable none (Decisions.entries 8 p.relr) then
          if x.packedSize ≤ x.relrCapacity
          then (x.proposal p, .published x.packedSize)
          else (⟨p.relr, x.rows⟩, .tooLarge)
        else (⟨p.relr, x.rows⟩, .unreadable)
      else (⟨p.relr, x.rows⟩, if x.sites.isEmpty then .unchanged else .missingTable) := by
  have fit : x.sites.all (fun a => decide (a < 256^8)) := by
    rw [List.all_eq_true]
    exact fun a ha => decide_eq_true ((feasible ok).1 a ha)
  have mapped : x.sites.all (fun a => true && decide (a ∈ d.left.fields)) := by
    rw [List.all_eq_true]
    intro a ha
    simp only [Bool.true_and, decide_eq_true_eq]
    exact all_sites ok a (List.mem_append.mpr (.inl ((canonical_mem _ _).mpr ha)))
  have capacity : (encode 8 (canonical x.sites)).length ≤ x.relrCapacity / 8 ↔
      x.packedSize ≤ x.relrCapacity := by unfold Request.packedSize; omega
  have next : x.edit.next p.rela = x.rows := by
    simp [Request.edit, Dual.Edit.next, Request.rows]
  rw [Dual.candidate, next]
  simp only [Request.edit, FileHistory.command, Decisions.predict, and_self, ite_true, Decisions.patch,
    show targets x.records = x.sites from rfl, fit, mapped,
    show (canonical p.relr.sites).filter (fun _ => !true) = [] by simp, List.nil_append, capacity]
  split
  · split
    · split <;> rfl
    · rfl
  · split <;> rfl

theorem admission (ok : Suitable d x) (p : Dual.Plan) :
    Dual.predict d p x.edit =
      (if (x.report p).ok then x.proposal p else p, x.report p) := by
  rw [Dual.predict, candidate ok p, Request.report]
  split
  · split
    · split
      · simp only [Dual.assess, Dual.verdict, Request.proposal, screening ok, decide_eq_true_eq]
        split <;> rfl
      · rfl
    · rfl
  · split <;> rfl

theorem success (ok : Suitable d x) (p : Dual.Plan) :
    (Dual.predict d p x.edit).2.ok ↔ Fits p x := by
  rw [admission ok p]
  simp only [Request.report, Fits]
  repeat' split
  all_goals simp_all only [Dual.Report.ok, Bool.false_eq_true, true_and, false_and]

theorem accepted (ok : Suitable d x) (pass : (Dual.predict d p x.edit).2.ok) :
    (Dual.predict d p x.edit).1 = x.proposal p := by
  rw [admission ok p] at pass ⊢
  exact ite_eq_left pass

theorem refused (ok : Suitable d x) (fail : (Dual.predict d p x.edit).2.ok = false) :
    (Dual.predict d p x.edit).1 = p := by
  rw [admission ok p] at fail ⊢
  exact ite_eq_right (by change (x.report p).ok = false at fail; simp [fail])

theorem latest_absent {rs : List Record} (a : Nat)
    (absent : a ∉ rs.map Record.site) : latest 8 a rs = none := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    simp [latest, ih absent.2, Ne.symm absent.1]

theorem latest_packed {rs : List Record} (distinct : (rs.map Record.site).Nodup)
    {r : Record} (mem : r ∈ rs) (packed : History.packed r) :
    latest 8 r.site rs = some (r.addend % modulus 8) := by
  induction rs with
  | nil => contradiction
  | cons i rs ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with rfl | rest
    · simp [History.packed] at packed
      simp [latest, latest_absent _ distinct.1, packed]
    · simp only [latest, ih distinct.2 rest]

private theorem action_record {a : Action} (mem : a ∈ (x.proposal p).actions) :
    ∃ r ∈ x.records, r.site = a.site ∧
      a.explicitValue = if packed r then none else some (r.addend % modulus 8) := by
  rcases List.mem_append.mp mem with left | right
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp left
    obtain ⟨r, hr, h, eq⟩ := target (x := x) ((canonical_mem _ _).mp hv)
    exact ⟨r, hr, eq, by rw [ite_eq_left h]⟩
  · obtain ⟨row, member, rfl⟩ := List.mem_map.mp right
    obtain ⟨r, hr, h, rfl⟩ := residual (x := x) member
    exact ⟨r, hr, rfl, by simp [h]⟩

private theorem record_action {r : Record} (hr : r ∈ x.records) (p : Dual.Plan) :
    ∃ a ∈ (x.proposal p).actions, a.site = r.site := by
  cases h : packed r with
  | true =>
    have mem : r.site ∈ x.sites := List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, h⟩, rfl⟩
    exact ⟨⟨r.site, none⟩, List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨r.site, (canonical_mem _ _).mpr mem, rfl⟩)), rfl⟩
  | false =>
    have mem : (r.site, r.addend % modulus 8) ∈ x.rows := List.mem_map.mpr
      ⟨r, List.mem_filter.mpr ⟨hr, by simp [h]⟩, rfl⟩
    exact ⟨⟨r.site, some (r.addend % modulus 8)⟩, List.mem_append.mpr (.inr (List.mem_map.mpr
      ⟨_, mem, rfl⟩)), rfl⟩

theorem fixed_word (ok : Suitable d x) (p : Dual.Plan) {f : Field} (hf : f ∈ x.fields)
    (fixed : f.kind = .fixed) : (x.proposal p).relr.words f.site = p.relr.words f.site := by
  have absent : f.site ∉ x.records.map Record.site := by
    intro h
    obtain ⟨r, hr, eq⟩ := List.mem_map.mp h
    obtain ⟨g, hg, ptr, rfl⟩ := record_of hr
    have same := unique_at ok.distinct hg hf eq
    exact ptr (same.symm ▸ fixed)
  simp [Request.proposal, latest_absent _ absent]

/-- The fixed case compares the original raw word, not its last
post-load value. Odd addresses take their addends from explicit rows. -/
theorem at_field (ok : Suitable d x) (p : Dual.Plan) (anchor : Nat)
    {f : Field} (hf : f ∈ x.fields) :
    Pipeline.expected (x.proposal p) anchor f.site =
      if f.kind = .fixed then (0, p.relr.words f.site)
      else (1, (f.addend + modulus 8 - anchor % modulus 8) % modulus 8) := by
  unfold Pipeline.expected
  cases h : (x.proposal p).actions.find? (fun a => a.site == f.site) with
  | none =>
    have fixed : f.kind = .fixed := by
      apply Classical.byContradiction
      intro ptr
      obtain ⟨a, ha, eq⟩ := record_action (make_record hf ptr) p
      exact List.find?_eq_none.mp h a ha (beq_iff_eq.mpr eq)
    rw [ite_eq_left fixed, fixed_word ok p hf fixed]
  | some a =>
    have eq : a.site = f.site := by simpa using List.find?_some h
    obtain ⟨r, hr, same, src⟩ := action_record (x := x) (p := p) (List.mem_of_find?_eq_some h)
    obtain ⟨g, hg, ptr, rfl⟩ := record_of hr
    have unique : g = f := unique_at ok.distinct hg hf (same.trans eq)
    subst g
    have val : f.addend % modulus 8 = f.addend := Nat.mod_eq_of_lt (ok.bounds f hf).2
    simp only [ite_eq_right ptr, eq, src]
    split
    · rename_i packed
      have last := latest_packed (records_distinct ok) hr packed
      change latest 8 f.site x.records = some (f.addend % modulus 8) at last
      simp [Request.proposal, last, val]
    · simp [val]

theorem signature (ok : Suitable d x) (fixed : Compatible p x)
    (pass : (Dual.predict d p x.edit).2.ok) (anchor : Nat) :
    (x.fields.map Field.site).map (Pipeline.expected (Dual.predict d p x.edit).1 anchor) =
      Elf.signature 8 anchor x.fields := by
  rw [accepted ok pass, List.map_map, Elf.signature]
  refine List.map_congr_left ?_
  intro f hf
  rw [Function.comp_apply, at_field ok p anchor hf]
  split
  · rename_i isFixed
    rw [fixed f hf isFixed]
  · rfl

end Relr.SourceEdit
