import MachoUnwindEdges
import MachoLinkHandlers

/-! From the edges of `add_compact_unwind_edges` to those of the claim (`Edged`). -/
open Aeneas Aeneas.Std Result bald_macho_unwind_graph MachoUnwindEdges
open MachoLink.Bald (Parts Edged)
namespace MachoUnwindEdged
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A record as `Record.decode` reads it. -/
def recordOf (r : Info) : MachoLink.Reloc.Record :=
  ⟨r.r_address.val.toNat, r.r_info.val % 2^24, r.r_info.val/2^24 % 2 == 1, r.r_info.val/2^25 % 4, r.r_info.val/2^27 % 2 == 1, r.r_info.val/2^28⟩

/-- **What Bald has read of an object, after the cut**, as far as compact records need it. -/
structure Shows (x : Object (σ := σ)) (q : Parts) : Prop where
  wide : x.cputype.val ≠ 12
  tables : ∀ n s rs, q.Compact n s rs → ∃ t, x.sections.val[n]? = some t ∧ bald_macho_input.MachoSection.is_section t .CompactUnwind = ok true ∧ s.size ≤ t.size.val ∧
    rs = t.relocs.val.map recordOf ∧ ∀ r ∈ t.relocs.val, 0 ≤ r.r_address.val
  rows : ∀ (r : Nat) (y : MachoLink.Read.Row), q.held.rows[r]? = some y → ∃ z, x.symbols.val[r]? = some z ∧ y.type = z.n_type.val
  home : q.home = x.sym_sect.val.map (UScalar.val ·)
  /-- The test for the name of a section returns. -/
  tests : ∀ t ∈ x.sections.val, ∃ b, bald_macho_input.MachoSection.is_section t .CompactUnwind = ok b

omit [Calls σ] in
theorem leads {x : Object (σ := σ)} {q : Parts} (rows : ∀ (r : Nat) (y : MachoLink.Read.Row), q.held.rows[r]? = some y → ∃ z, x.symbols.val[r]? = some z ∧ y.type = z.n_type.val)
    (home : q.home = x.sym_sect.val.map (UScalar.val ·)) {r : Info} {n : Nat} (h : q.Leads (recordOf r) n) : Leads x r n := by
  unfold Parts.Leads at h
  unfold Leads
  show if (recordOf r).external = true then _ else _
  split at h
  · next ext =>
    rw [ite_eq_left ext]
    obtain ⟨y, hy, kind, hn⟩ := h
    obtain ⟨z, hz, type⟩ := rows _ y hy
    rw [home, List.getElem?_map] at hn
    obtain ⟨t, ht, is⟩ := Option.map_eq_some_iff.mp hn
    refine ⟨z, t, hz, ?_, ht, is⟩
    unfold inside; rw [← type]
    unfold MachoLink.Read.Row.kind at kind
    rw [kind]; rfl
  · next ext => rw [ite_eq_right ext]; exact h

/-- Small addresses are the same number for Bald's comparison. -/
theorem addr_is {r : Info} (h : 0 ≤ r.r_address.val) : addr r = (recordOf r).offset := by
  have top := r.r_address.hBounds
  show (IScalar.hcast .U64 r.r_address : Std.U64).val = r.r_address.val.toNat
  have := IScalar.hcast_val_eq .U64 r.r_address
  zify
  rw [this]
  simp at top ⊢
  omega

/-- The only record at a place is the first there. -/
theorem only_one {l : List Info} (pos : ∀ r ∈ l, 0 ≤ r.r_address.val) (once : (l.map recordOf).Pairwise fun r r' => r.offset ≠ r'.offset) {r : Info} (mem : r ∈ l) {a : Nat}
    (at_ : (recordOf r).offset = a) : at? l a = some r := by
  unfold at?
  induction l with
  | nil => cases mem
  | cons b l ih =>
    rw [List.map_cons, List.pairwise_cons] at once
    rw [List.find?_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [show (addr r == a) = true by rw [addr_is (pos r List.mem_cons_self), at_]; simp]
    · rw [show (addr b == a) = false by
        rw [addr_is (pos b List.mem_cons_self), beq_eq_false_iff_ne, ← at_]; exact once.1 _ (List.mem_map_of_mem mem)]
      exact ih (fun r m => pos r (List.mem_cons_of_mem _ m)) once.2 mem

/-- **Bald makes the edges of the claim** (`Edged`), if `add_compact_unwind_edges` ran for every object and the rows only grew after that. -/
theorem edged {parts : Nat → Option Parts} {edge : Nat → Nat → Nat → Prop} (orders : Orders σ)
    (ran : ∀ o q, parts o = some q → ∃ (id : bald_macho_ids.ObjectId) (look : bald_macho_atom_lookup.AtomLookup (σ := σ)) (x : Object (σ := σ)) (row row' : Rows), UScalar.val id = o ∧
      bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look = ok x ∧ Shows x q ∧ add_compact_unwind_edges look id row = ok row' ∧
      ∀ n m, Edge row' id n m → edge o n m) : Edged parts edge := by
  intro o q n s rs known table j room f mf at_ m lead r mr place t lead'
  obtain ⟨id, look, x, row, row', rfl, deref, shows_, run, grown⟩ := ran o q known
  obtain ⟨u, hu, yes, size, rfl, pos⟩ := shows_.tables n s rs table
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp mf
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mr
  classical
  let compact (t : bald_macho_input.MachoSection (σ := σ)) : Bool := decide (bald_macho_input.MachoSection.is_section t .CompactUnwind = ok true)
  have kinds : ∀ t ∈ x.sections.val, bald_macho_input.MachoSection.is_section t .CompactUnwind = ok (compact t) := fun t mem => by
    obtain ⟨b, h⟩ := shows_.tests t mem
    show _ = ok (decide _)
    rw [h]; cases b <;> simp
  obtain ⟨_, all⟩ := edges_exact deref shows_.wide orders kinds run
  obtain ⟨table_, person⟩ := all u (List.mem_of_getElem? hu) (decide_eq_true yes) j (by omega) f m
    (only_one pos table.once hf (by rw [at_]; omega)) (leads shows_.rows shows_.home lead)
  refine grown m t ?_
  rcases place with place | ⟨place, own⟩
  · exact table_ r t (only_one pos table.once hr (by rw [place]; omega)) (leads shows_.rows shows_.home lead')
  · refine person r t (only_one pos table.once hr (by rw [place]; omega)) (fun symbolic_ => ?_) (leads shows_.rows shows_.home lead')
    unfold Parts.Leads at lead'
    rw [ite_eq_left (show (recordOf r).external = true from symbolic_)] at lead'
    obtain ⟨y, hy, _⟩ := lead'
    obtain ⟨z, hz, type⟩ := shows_.rows _ y hy
    refine ⟨z, hz, ?_⟩
    have := own symbolic_ y hy
    unfold external; rw [← type]; exact this

#print axioms edged
end MachoUnwindEdged
