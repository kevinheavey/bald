import DynTlsLoop

open Aeneas Aeneas.Std Result bald_layout_segments
open core.iter.traits.iterator IteratorStream bald_layout_merge_types
namespace Relr.Dynamic.TlsLayout.Extracted

private theorem invert (x : Std.U64) :
    (~~~ x).val = (Mir.limit - 1) ^^^ x.val := by
  change (~~~ x.bv).toNat = _
  rw [← BitVec.allOnes_xor, BitVec.toNat_xor, BitVec.toNat_allOnes]
  rfl

-- A build without overflow checks wraps instead, and has no debug assertion.
set_option linter.unusedSimpArgs false in
theorem align (x a : Std.U64) (ha : a.val.isPowerOfTwo) :
    bald_arithmetic.align_up_pow2 x a ⦃ r => r.val = Mir.roundUp x.val a.val ⦄ := by
  have pos := Nat.pos_of_isPowerOfTwo ha
  obtain ⟨m,sub,wrap,mv⟩ := Straight.minus64 a 1#u64 pos
  have mv : m.val = a.val - 1 := mv
  have top : (core.num.U64.wrapping_add x m).val = (x.val + m.val) % 2^64 := by
    simp [core.num.U64.wrapping_add_val_eq,Std.U64.size,Std.U64.numBits]
  simp only [bald_arithmetic.align_up_pow2, core.num.U64.is_power_of_two, UScalar.is_power_of_two, ha,
    decide_true, massert, ite_true, bind_ok, lift, sub, wrap, WP.spec_ok, UScalar.val_and, invert, top, mv, Mir.roundUp,
    Mir.limit]

theorem saturated (f v : Std.U64) :
    (core.num.U64.saturating_sub f v).val = f.val - v.val := by
  change (BitVec.ofNat 64 (max 0 (f.val - v.val))).toNat = _
  have lim : f.val < 2^64 := f.bv.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.max_eq_right (by omega)]

def valid (s : OutputSection) := fits s ∧ (s.align.val = 0 ∨ s.align.val.isPowerOfTwo)

def summary (s : OutputSection) (ss : List OutputSection) :=
  ((s::ss).map view).foldl Mir.advance (Mir.initial (view s))

theorem bounds (s : OutputSection) (ss : List OutputSection)
    (safe : ∀ x ∈ s::ss, valid x) :
    (summary s ss).vaddr ≤ (summary s ss).memEnd ∧ (summary s ss).align.isPowerOfTwo := by
  have fold (a : Mir.Acc) (xs : List OutputSection)
      (mem : a.vaddr ≤ a.memEnd) (power : a.align.isPowerOfTwo)
      (h : ∀ x ∈ xs, valid x) :
      let z := (xs.map view).foldl Mir.advance a
      z.vaddr ≤ z.memEnd ∧ z.align.isPowerOfTwo := by
    induction xs generalizing a with
    | nil => exact ⟨mem,power⟩
    | cons x xs ih =>
      apply ih (Mir.advance a (view x)) _ _ (fun y hy => h y (by simp [hy]))
      · simp only [Mir.advance]; split <;> omega
      · simp only [Mir.advance, view]
        rcases le_total x.align.val a.align with le | le
        · rwa [Nat.max_eq_left le]
        · rw [Nat.max_eq_right le]
          exact (h x (by simp)).2.resolve_left (by have := Nat.pos_of_isPowerOfTwo power; omega)
  apply fold (Mir.advance (Mir.initial (view s)) (view s)) ss _ _ (fun y hy => safe y (by simp [hy]))
  · simp [Mir.advance, Mir.initial]
  · simp only [Mir.advance, Mir.initial, view]
    rcases (safe s (by simp)).2 with z | p
    · rw [z]; decide
    · rwa [Nat.max_eq_right (Nat.pos_of_isPowerOfTwo p)]

def project (r : Option bald_layout_types.TlsInfo × Std.U64) : Option Mir.Header × Nat :=
  (r.1.map (fun t => ⟨t.vaddr.val,t.paddr.val,t.offset.val,t.filesz.val,t.memsz.val,t.align.val⟩), r.2.val)

def outcome (h : Option Mir.Header) : Option Mir.Header × Nat :=
  (h, (h.map Mir.threadPointer).getD 0)

-- A build without overflow checks wraps instead.
set_option linter.unusedSimpArgs false in
theorem found (ss : Slice OutputSection) (lld : Bool) (members : Members) (page : Std.U64) (s : OutputSection)
    (xs : List OutputSection) (safe : ∀ x ∈ s::xs, valid x)
    {j} (first : selected.next ⟨⟨⟨ss,0⟩,0#usize⟩,(lld,members)⟩ = ok (some s,j)) (tail : Reads selected.next j xs) :
    tls_layout_in ss .X86_64 page (lld,members) ⦃ r =>
      project r = outcome (some (Mir.finish (summary s xs))) ⦄ := by
  have steps := IteratorStream.chain (IteratorOnce OutputSection) selected (once s) tail
  obtain ⟨⟨v,p,o,a,f,m⟩, exec, spec⟩ := walk steps
    (fun x h => (safe x h).1) (s.addr,s.lma,s.offset,1#u64,0#u64,0#u64)
  change acc (v,p,o,a,f,m) = summary s xs at spec
  have good := bounds s xs safe
  rw [← spec] at good
  have mem : v.val ≤ m.val := good.1
  have power : a.val.isPowerOfTwo := good.2
  have pos : 1 ≤ a.val := Nat.pos_of_isPowerOfTwo power
  obtain ⟨n,sub,sub',subVal⟩ := Straight.minus64 m v mem
  obtain ⟨_,subOne,subOne',_⟩ := Straight.minus64 a 1#u64 pos
  obtain ⟨e,add,add',endVal⟩ := Straight.plus64 v n (by scalar_tac)
  obtain ⟨tp,done,tpVal⟩ := result (align e a power)
  change core.iter.adapters.filter_map.FilterMap.next indexed chooseFn _ = _ at first
  simp only [run] at exec
  simp [tls_layout_in, core.slice.Slice.iter, Iterator.enumerate.trait_default,
    Iterator.enumerate.default, Iterator.filter_map.default, first,
    bald_address_domains.Lma.get, bald_address_domains.FileOffset.get, core.iter.sources.once.make,
    Iterator.chain.default,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, exec, sub, sub', lift, subOne, subOne', add, add', done]
  split <;> simp [project, outcome, Mir.finish, Mir.threadPointer, ← spec, acc,
    tpVal, endVal, subVal, saturated]

/-- All x86-64 sections selected by the scan have a representable
exclusive end and zero or power-of-two alignment. No assumption on
ordering, NOBITS placement, or the existence of a TLS section. -/
theorem segment (ss : Slice OutputSection) (lld : Bool) (members : Members) (page : Std.U64)
    (safe : ∀ x ∈ selectedSections lld members ss.val, valid x) :
    tls_layout_in ss .X86_64 page (lld,members) ⦃ r =>
      project r = outcome (Mir.layoutIn lld (indices members) (ss.val.map view)) ⦄ := by
  have read := readSections ss lld members 0#usize ss.val (by rfl)
  have same (ys : List OutputSection) (i : Nat) :
      Mir.selectedFrom id lld (indices members) i (ys.map view) =
      (Mir.selectedFrom view lld (indices members) i ys).map view := by
    induction ys generalizing i with
    | nil => rfl
    | cons s xs ih =>
      simp only [List.map_cons, Mir.selectedFrom, id, ih]
      split <;> rfl
  unfold Mir.layoutIn
  rw [same]
  change Reads selected.next ⟨⟨⟨ss,0⟩,0#usize⟩,(lld,members)⟩
    (selectedSections lld members ss.val) at read
  unfold selectedSections at *
  generalize Mir.selectedFrom view lld (indices members) 0 ss.val = xs at *
  cases xs with
  | nil =>
    cases read with
    | nil stop =>
      change core.iter.adapters.filter_map.FilterMap.next indexed chooseFn _ = _ at stop
      simp [tls_layout_in, core.slice.Slice.iter, Iterator.enumerate.trait_default,
        Iterator.enumerate.default, Iterator.filter_map.default, stop, project, outcome]
  | cons s xs =>
    cases read with
    | cons first tail => exact found ss lld members page s xs safe first tail

#print axioms segment
#print axioms reservation

end Relr.Dynamic.TlsLayout.Extracted
