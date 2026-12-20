import RelrPlannerSpans
import RelrSourceEditOptimal

/-!
The Rust replace planner retires whole previous contributions. This can
issue more records than SourceEdit.Delta. Check a proposed decomposition
of the source into rebuilt and surviving contributions before trusting it.
The check uses no merged index, edit, destination table or loader result.
-/
namespace Relr.Planner
open SourceEdit Mixed History

deriving instance DecidableEq for Relr.History.Record

structure Object where
  old : Old
  /-- Resolved fields in the live sections being written by apply. -/
  fields : List Field

def incoming (os : List Object) : List Record :=
  os.flatMap fun o => (o.fields.filter (fun f => decide (f.kind ≠ .fixed))).map fun f =>
    dynamic f.site f.addend

def gone (os : List Object) : Nat → Bool := contains (index (os.map Object.old))

def plan (os : List Object) (x : Request) : Dual.Edit :=
  ⟨⟨x.relrAddress, .patch (gone os) (incoming os) (fun _ => true) x.relrCapacity⟩,
    x.relaAddress, x.relaCapacity, []⟩

/-- An independent linear specification of ownership, with mathematical
exclusive ends and no sorting, endpoint saturation or binary search. -/
def retire (os : List Object) (a : Nat) :=
  (os.map Object.old).any fun o => !o.present &&
    o.ranges.any fun r => decide (r.start ≤ a ∧ a < r.start + r.size)

def rebuilt (os : List Object) (a : Nat) :=
  os.any fun o => o.fields.any fun f => f.site == a

def survivors (os : List Object) (x : Request) := x.sites.filter (fun a => !rebuilt os a)

def certify (os : List Object) (p : Dual.Plan) (x : Request) : Bool :=
  p.relr.present &&
  (os.map Object.old).all (fun o => o.ranges.all fun r => decide (r.start < 2^64)) &&
  decide ((incoming os).Perm (x.records.filter fun r => rebuilt os r.site)) &&
  decide (((canonical p.relr.sites).filter (fun a => !retire os a)).Perm (survivors os x)) &&
  decide ((p.rela.filter (fun r => !retire os r.1)).Perm
    (x.rows.filter (fun r => !rebuilt os r.1))) &&
  (survivors os x).all fun a => latest 8 a x.records == some (p.relr.words a)

structure Checked (os : List Object) (p : Dual.Plan) (x : Request) : Prop where
  present : p.relr.present
  bounds : ∀ o ∈ os.map Object.old, ∀ r ∈ o.ranges, r.start < 2^64
  issued : (incoming os).Perm (x.records.filter fun r => rebuilt os r.site)
  implicit : ((canonical p.relr.sites).filter (fun a => !retire os a)).Perm (survivors os x)
  explicit : (p.rela.filter (fun r => !retire os r.1)).Perm
    (x.rows.filter (fun r => !rebuilt os r.1))
  stable : ∀ a ∈ survivors os x, latest 8 a x.records = some (p.relr.words a)

variable {os : List Object} {p : Dual.Plan} {d : Dual.Layouts} {x : Request}

theorem certify_exact : certify os p x ↔ Checked os p x := by
  simp only [certify, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,g⟩
    exact ⟨a,b,c,e,f,g⟩
  · rintro ⟨a,b,c,e,f,g⟩
    exact ⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,g⟩

theorem gone_exact (h : Checked os p x) {a : Nat} (bound : a < 2^64) :
    gone os a = retire os a := by
  apply Bool.eq_iff_iff.mpr
  rw [gone, retirement _ _ bound h.bounds]
  simp only [retire, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]

theorem targets_exact (h : Checked os p x) :
    (targets (incoming os)).Perm (x.sites.filter (rebuilt os)) := by
  have perm := (h.issued.filter packed).map Record.site
  rw [Request.sites, targets, targets, List.filter_map]
  simp only [List.filter_filter,Function.comp_def] at perm ⊢
  simpa only [targets, Bool.and_comm] using perm

theorem feasible (ok : Suitable d x) (h : Checked os p x) :
    RustEdit.Feasible d (plan os x) := by
  obtain ⟨bounded, len⟩ := SourceEdit.feasible ok
  change (∀ a ∈ targets (incoming os), a < 2^64) ∧ d.left.fields.length + (incoming os).length < 2^61
  rw [h.issued.length_eq]
  exact ⟨fun a ha => bounded a (List.mem_filter.mp ((targets_exact h).mem_iff.mp ha)).1,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (List.length_filter_le _ _) _) len⟩

theorem allowed (d : Dual.Layouts) (os : List Object) (x : Request) :
    Dual.Allowed d (plan os x) ↔ Dual.Allowed d x.edit := by
  constructor <;> intro h <;> exact ⟨h.left,h.right,h.stays,h.outside,h.separate⟩

def sites (os : List Object) (p : Dual.Plan) :=
  (canonical p.relr.sites).filter (fun a => !gone os a) ++ targets (incoming os)

theorem same_sites (v : Dual.Valid d p) (h : Checked os p x) :
    canonical (sites os p) = canonical x.sites := by
  have old : ((canonical p.relr.sites).filter (fun a => !gone os a)).Perm (survivors os x) := by
    have eq : (canonical p.relr.sites).filter (fun a => !gone os a) =
        (canonical p.relr.sites).filter (fun a => !retire os a) := by
      apply List.filter_congr
      intro a ha
      rw [gone_exact h (v.packed a ((canonical_mem _ _).mp ha)).2]
    rw [eq]
    exact h.implicit
  have all := List.filter_append_perm (fun a => !rebuilt os a) x.sites
  simp only [Bool.not_not] at all
  apply canonical_ext
  exact fun _ => ((old.append (targets_exact h)).trans all).mem_iff

theorem same_rows (v : Dual.Valid d p) (h : Checked os p x) :
    ((plan os x).next p.rela).Perm x.rows := by
  have eq : p.rela.filter (fun r => !gone os r.1) =
      p.rela.filter (fun r => !retire os r.1) := by
    apply List.filter_congr
    intro r hr
    rw [gone_exact h (v.bounded r hr).1]
  have all := List.filter_append_perm (fun r : Nat × Nat => !rebuilt os r.1) x.rows
  simp only [Bool.not_not] at all
  apply List.Perm.trans _ all
  simp only [plan,Dual.Edit.next,List.append_nil,eq]
  apply h.explicit.append
  have rows := (h.issued.filter (fun r => !packed r)).map (fun r => (r.site,r.addend % modulus 8))
  rw [Request.rows, List.filter_map]
  simp only [List.filter_filter, Function.comp_def] at rows ⊢
  simpa only [Bool.and_comm] using rows

theorem same_words (ok : Suitable d x) (h : Checked os p x) (a : Nat) :
    (latest 8 a (incoming os)).getD (p.relr.words a) = (x.proposal p).relr.words a := by
  by_cases mem : a ∈ targets (incoming os)
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    obtain ⟨inc,hp⟩ := List.mem_filter.mp hr
    have nd := (h.issued.map Record.site).nodup_iff.mpr
      ((records_distinct ok).sublist (List.filter_sublist.map Record.site))
    have fresh := (List.mem_filter.mp (h.issued.mem_iff.mp inc)).1
    simp only [Request.proposal, latest_packed nd inc hp, latest_packed (records_distinct ok) fresh hp]
  · rw [Delta.no_packed mem]
    by_cases present : a ∈ x.sites
    · have stable := h.stable a (List.mem_filter.mpr ⟨present, by
        cases key : rebuilt os a with
        | false => rfl
        | true => exact False.elim (mem ((targets_exact h).mem_iff.mpr (List.mem_filter.mpr ⟨present,key⟩)))⟩)
      simp [Request.proposal,stable]
    · simp [Request.proposal,Delta.no_packed (rs:=x.records) present]

def proposal (os : List Object) (p : Dual.Plan) (x : Request) : Dual.Plan :=
  ⟨⟨sites os p, 0, (x.proposal p).relr.words, true⟩, (plan os x).next p.rela⟩

private theorem screen (v : Dual.Valid d p) (ok : Suitable d x) (h : Checked os p x) :
    Dual.screen d (plan os x) (canonical (sites os p)) ((plan os x).next p.rela) =
      decide (x.explicitSize ≤ x.relaCapacity) := by
  rw [← screening ok, same_sites v h]
  have perm := same_rows v h
  have both := (perm.map Prod.fst).append_left (canonical x.sites)
  have relative : (plan os x).relative = x.edit.relative := by
    simp only [plan,Request.edit,Dual.Edit.relative]
    suffices good : ∀ r ∈ x.records, r.relative ∧ r.symbol = 0 by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun _ => good, fun _ r hr => good r (List.mem_filter.mp (h.issued.mem_iff.mp hr)).1⟩
    intro r hr
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨rfl, rfl⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Dual.screen, relative, perm.length_eq, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, perm.mem_iff, both.mem_iff, both.nodup_iff]
  rfl

private theorem candidate (v : Dual.Valid d p) (ok : Suitable d x) (h : Checked os p x) :
    Dual.candidate d p (plan os x) =
      if readable none (Decisions.entries 8 p.relr) then
        if x.packedSize ≤ x.relrCapacity
        then (proposal os p x, .published x.packedSize)
        else (⟨p.relr, (plan os x).next p.rela⟩, .tooLarge)
      else (⟨p.relr, (plan os x).next p.rela⟩, .unreadable) := by
  have fit : (targets (incoming os)).all (fun a => decide (a < 256^8)) := by
    rw [List.all_eq_true]
    exact fun a ha => decide_eq_true ((feasible ok h).1 a ha)
  have mapped : (targets (incoming os)).all (fun a => true && decide (a ∈ d.left.fields)) := by
    rw [List.all_eq_true]
    intro a ha
    simp only [Bool.true_and, decide_eq_true_eq]
    exact all_sites ok a (List.mem_append.mpr (.inl ((canonical_mem _ _).mpr
      (List.mem_filter.mp ((targets_exact h).mem_iff.mp ha)).1)))
  have capacity : (encode 8 (canonical x.sites)).length ≤ x.relrCapacity / 8 ↔
      x.packedSize ≤ x.relrCapacity := by unfold Request.packedSize; omega
  have canon := same_sites v h
  unfold sites at canon
  have word :
      (fun a => (latest 8 a (incoming os)).getD (p.relr.words a)) = (x.proposal p).relr.words :=
    funext (same_words ok h)
  simp only [Dual.candidate, plan, FileHistory.command, Decisions.predict, and_self, ite_true,
    Decisions.patch, h.present, fit, mapped, canon, capacity, word]
  split
  · split <;> rfl
  · rfl

theorem admission (v : Dual.Valid d p) (ok : Suitable d x) (h : Checked os p x) :
    Dual.predict d p (plan os x) =
      (if (x.report p).ok then proposal os p x else p, x.report p) := by
  rw [Dual.predict, candidate v ok h, Request.report, ite_eq_left h.present]
  split
  · split
    · simp only [Dual.assess, Dual.verdict, proposal, screen v ok h, decide_eq_true_eq,
        (same_rows v h).length_eq]
      split <;> rfl
    · rfl
  · rfl

theorem decision (v : Dual.Valid d p) (ok : Suitable d x) (h : Checked os p x) :
    (Dual.predict d p (plan os x)).2 = x.report p := by rw [admission v ok h]

theorem refused (d : Dual.Layouts) (os : List Object) (p : Dual.Plan) (x : Request)
    (fail : (Dual.predict d p (plan os x)).2.ok = false) :
    (Dual.predict d p (plan os x)).1 = p := by
  simp only [Dual.predict] at fail ⊢
  rw [fail, ite_eq_right (by decide)]

theorem signature (v : Dual.Valid d p) (ok : Suitable d x) (fixed : Compatible p x)
    (h : Checked os p x) (pass : (Dual.predict d p (plan os x)).2.ok) (anchor : Nat) :
    (x.fields.map Field.site).map (Pipeline.expected (Dual.predict d p (plan os x)).1 anchor) =
      Elf.signature 8 anchor x.fields := by
  have good : (x.report p).ok := by rwa [decision v ok h] at pass
  have equal : (Dual.predict d p (plan os x)).1.actions.Perm (Dual.predict d p x.edit).1.actions := by
    rw [admission v ok h, SourceEdit.admission ok p, ite_eq_left good, ite_eq_left good]
    simp only [Dual.Plan.actions, proposal, Request.proposal, same_sites v h]
    exact ((same_rows v h).map _).append_left _
  have words : (Dual.predict d p (plan os x)).1.relr.words = (Dual.predict d p x.edit).1.relr.words := by
    rw [admission v ok h, SourceEdit.admission ok p, ite_eq_left good, ite_eq_left good]
    rfl
  rw [Delta.expected_perm (Delta.valid v x.edit) equal words]
  apply SourceEdit.signature ok fixed
  rw [SourceEdit.admission ok p]
  exact good

/-- Every required delta record must be emitted, even when rebuilding an
entire contribution would ultimately exceed one of the reservations. -/
theorem required (ok : Suitable d x) (h : Checked os p x) {r : Record}
    (need : r ∈ Delta.incoming p x) : r ∈ incoming os := by
  obtain ⟨mem,changed⟩ := (Delta.incoming_exact ok h.present r).mp need
  apply h.issued.mem_iff.mpr
  apply List.mem_filter.mpr
  refine ⟨mem,?_⟩
  cases e : rebuilt os r.site with
  | true => rfl
  | false =>
    apply False.elim
    apply changed
    unfold Delta.resident
    split
    · rename_i hp
      have still : r.site ∈ survivors os x := List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨mem,hp⟩,rfl⟩, by simp [e]⟩
      have word := h.stable _ still
      rw [latest_packed (records_distinct ok) mem hp] at word
      exact ⟨(List.mem_filter.mp (h.implicit.mem_iff.mpr still)).1, (Option.some.inj word).symm⟩
    · rename_i hn
      have row : (r.site,r.addend % modulus 8) ∈ x.rows :=
        List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨mem,by simpa using hn⟩,rfl⟩
      exact (List.mem_filter.mp (h.explicit.mem_iff.mpr (List.mem_filter.mpr
        ⟨row,by simp [e]⟩))).1

theorem stale (ok : Suitable d x) {r : Record}
    (need : r ∈ Delta.incoming p x) (missing : r ∉ incoming os) :
    certify os p x = false := by
  cases g : certify os p x with
  | false => rfl
  | true => exact False.elim (missing (required ok (certify_exact.mp g) need))

/-- Exact extra work of an object rebuild over the minimal delta. Each
additional emitted row is already resident in the requested representation. -/
def redundant (os : List Object) (p : Dual.Plan) (x : Request) :=
  (incoming os).filter (fun r => Delta.keep p x r.site)

theorem excess (ok : Suitable d x) (h : Checked os p x) :
    (incoming os).Perm (redundant os p x ++ Delta.incoming p x) ∧
    (∀ r ∈ redundant os p x, Delta.resident p r) := by
  have sub : (x.records.filter (fun r => !Delta.keep p x r.site)).filter
      (fun r => rebuilt os r.site) = Delta.incoming p x := by
    apply List.filter_eq_self.mpr
    intro r hr
    exact (List.mem_filter.mp (h.issued.mem_iff.mp (required ok h hr))).2
  constructor
  · have tail := h.issued.filter (fun r => !Delta.keep p x r.site)
    rw [List.filter_filter] at sub
    rw [List.filter_filter] at tail
    have same : ((incoming os).filter (fun r => !Delta.keep p x r.site)).Perm
        (Delta.incoming p x) := by
      rw [← sub]
      simpa only [Bool.and_comm] using tail
    exact (List.filter_append_perm (fun r : Record => Delta.keep p x r.site) (incoming os)).symm.trans
      ((List.Perm.refl _).append same)
  · intro r hr
    obtain ⟨emitted,keep⟩ := List.mem_filter.mp hr
    have inSource := (List.mem_filter.mp (h.issued.mem_iff.mp emitted)).1
    apply Classical.byContradiction
    intro absent
    have need := (Delta.incoming_exact ok h.present r).mpr ⟨inSource,absent⟩
    have := (List.mem_filter.mp need).2
    simp [keep] at this

end Relr.Planner
