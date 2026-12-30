import MachoUnwindEdgeCases
import PartialLoop
import Aeneas.Std.IteratorTrace

/-! What a function needs by its compact record: its exception table, and a personality function that other files cannot name (`edges_exact`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_graph
open PartialLoop (bound)
namespace MachoUnwindEdges
-- Only one of the two modes has an assertion.
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Object := bald_macho_input.MachoObject (σ := σ)
abbrev Info := bald_macho_types.RelocationInfo
abbrev Rows := Slice (alloc.vec.Vec bald_macho_ids.AtomId)

private theorem ok_injective {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

/-- The address that a relocation is about, as Bald compares it. -/
def addr (r : Info) : Nat := (IScalar.hcast .U64 r.r_address : Std.U64).val
def symbolic (r : Info) : Bool := r.r_info.val/2^27 % 2 == 1
def number (r : Info) : Nat := r.r_info.val % 2^24

theorem number_is {r : Info} {i} (h : bald_macho_types.RelocationInfo.symbolnum r = ok i) : i.val = number r := by
  cases ok_injective h
  show (r.r_info.bv &&& 16777215#32).toNat = r.r_info.bv.toNat % 2^24
  rw [BitVec.toNat_and, show (16777215#32).toNat = 2^24 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem symbolic_is {r : Info} {b} (h : bald_macho_types.RelocationInfo.is_extern r = ok b) : b = symbolic r := by
  have : bald_macho_types.RelocationInfo.is_extern r = ok ((r.r_info.bv >>> 27 &&& 1#32) != 0#32) := by
    straight [bald_macho_types.RelocationInfo.is_extern]
  cases ok_injective (h.symm.trans this)
  show _ = (r.r_info.bv.toNat/2^27 % 2 == 1)
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (1#32).toNat = 2^1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show (0#32).toNat = 0 from rfl]
  omega

def inside (y : bald_macho_types.Nlist64) : Bool := y.n_type.val &&& 0xe == 0xe
def external (y : bald_macho_types.Nlist64) : Bool := y.n_type.val &&& 1 != 0

theorem inside_is (y : bald_macho_types.Nlist64) : bald_macho_types.Nlist64.is_defined_sect y = ok (inside y) := by
  unfold bald_macho_types.Nlist64.is_defined_sect bald_macho_types.Nlist64.n_type_field inside
  simp only [bind_ok]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, UScalar.eq_equiv, UScalar.val_and]
  unfold bald_macho_types.N_SECT bald_macho_types.N_TYPE; rfl

theorem external_is {y : bald_macho_types.Nlist64} {b} (h : bald_macho_types.Nlist64.is_ext y = ok b) : b = external y := by
  unfold bald_macho_types.Nlist64.is_ext bald_macho_types.N_EXT at h
  simp only [lift, bind_ok, bind_tc_ok] at h
  rw [← ok_injective h, Bool.eq_iff_iff, bne_iff_ne]
  unfold external
  rw [bne_iff_ne, ne_eq, ne_eq, UScalar.eq_equiv, UScalar.val_and]
  rfl

/-- A relocation leads to atom `n`: that of its symbol, or the one that it names. -/
def Leads (x : Object (σ := σ)) (r : Info) (n : Nat) : Prop :=
  if symbolic r then ∃ y t, x.symbols.val[number r]? = some y ∧ inside y = true ∧ x.sym_sect.val[number r]? = some t ∧ UScalar.val t = n
  else number r = n+1

theorem get_ok {α : Type} {v : Slice α} {i : Std.Usize} {o} (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) v i = ok o) : o = v.val[i.val]? := by
  have h : ok (v[i]?) = ok o := h
  rw [← ok_injective h]
  exact Slice.getElem?_Usize_eq _ _

theorem ordinal {i : Std.U32} {o} (h : bald_macho_ids.InputSectionId.from_macho_ordinal i = ok o) :
    (i.val = 0 ∧ o = none) ∨ ∃ s, o = some s ∧ UScalar.val s+1 = i.val := by
  unfold bald_macho_ids.InputSectionId.from_macho_ordinal at h
  have sub := U32.checked_sub_bv_spec i 1#u32
  have one : (1#u32 : Std.U32).val = 1 := rfl
  cases e : U32.checked_sub i 1#u32 with
  | none =>
    simp only [lift, e, bind_ok] at h
    cases ok_injective h
    rw [e] at sub
    simp only at sub
    exact .inl ⟨by omega, rfl⟩
  | some v =>
    rw [e] at sub
    simp only [lift, e, bald_macho_ids.InputSectionId.from_u32, bind_ok] at h
    cases ok_injective h
    simp only at sub
    exact .inr ⟨v, rfl, by omega⟩

omit [Calls σ] in
theorem atom_exact {x : Object (σ := σ)} (wide : x.cputype.val ≠ 12) {scattered} {r : Info} {n o} (leads : Leads x r n) (run : atom x scattered r = ok o) :
    ∃ t, o = some t ∧ UScalar.val t = n := by
  have arm : ¬x.cputype = bald_macho_types.CPU_TYPE_ARM := fun h => wide (by rw [h]; unfold bald_macho_types.CPU_TYPE_ARM; rfl)
  unfold atom is_scattered at run
  simp only [arm, ite_false, bind_ok, Bool.false_eq_true] at run
  obtain ⟨b, hb, run⟩ := bound run
  have hb := symbolic_is hb
  unfold Leads at leads
  rw [← hb] at leads
  cases b with
  | true =>
    simp only [ite_true] at leads run
    obtain ⟨y, t, hy, ins, ht, is⟩ := leads
    obtain ⟨i, hi, run⟩ := bound run
    have hi := number_is hi
    simp only [bald_macho_ids.SymbolId.from_raw, bald_macho_ids.SymbolId.from_u32, bald_macho_ids.SymbolId.index, bind_ok] at run
    have same : (UScalar.cast .Usize i : Std.Usize).val = number r := by rw [← hi]; simp
    obtain ⟨o1, h1, run⟩ := bound run
    have h1 := get_ok h1
    rw [same, show (alloc.vec.Vec.deref x.symbols).val = x.symbols.val by simp [alloc.vec.Vec.deref], hy] at h1
    subst h1
    simp only [core.option.Try.branch, bind_ok, inside_is, ins, ite_true] at run
    obtain ⟨o2, h2, run⟩ := bound run
    have h2 := get_ok h2
    rw [same, show (alloc.vec.Vec.deref x.sym_sect).val = x.sym_sect.val by simp [alloc.vec.Vec.deref], ht] at h2
    subst h2
    exact ⟨t, (ok_injective (show ok (some t) = ok o from run)).symm, is⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at leads run
    obtain ⟨i, hi, run⟩ := bound run
    have hi := number_is hi
    rcases ordinal run with ⟨zero, _⟩ | ⟨s, rfl, h⟩
    · omega
    · exact ⟨s, rfl, by omega⟩

private theorem picked {α : Type} {w : Slice α} {i : Std.Usize} {v} (h : Slice.index_usize w i = ok v) : w.val[i.val]? = some v := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i e
    cases ok_injective h
    exact (Slice.getElem?_Usize_eq _ _).symm.trans e

/-- An edge between two atoms of an object. -/
def Edge (row : Rows) (o : bald_macho_ids.ObjectId) (n m : Nat) : Prop := ∃ v, row.val[n]? = some v ∧ ∃ a ∈ v.val, a.object = o ∧ UScalar.val a.section = m

/-- Edges stay. -/
def More (row row' : Rows) : Prop := ∀ (n : Nat) v, row.val[n]? = some v → ∃ v', row'.val[n]? = some v' ∧ ∀ a ∈ v.val, a ∈ v'.val

theorem More.refl {row : Rows} : More row row := fun _ v h => ⟨v, h, fun _ m => m⟩
theorem More.trans {a b c : Rows} (h : More a b) (g : More b c) : More a c := fun n v hv =>
  let ⟨_, h1, h2⟩ := h n v hv; let ⟨v2, g1, g2⟩ := g n _ h1; ⟨v2, g1, fun a m => g2 a (h2 a m)⟩
theorem Edge.more {row row' : Rows} {o n m} (h : Edge row o n m) (more : More row row') : Edge row' o n m :=
  let ⟨v, hv, a, ha, is⟩ := h; let ⟨v', hv', all⟩ := more n v hv; ⟨v', hv', a, all a ha, is⟩

theorem put_exact {row : Rows} {o : bald_macho_ids.ObjectId} {f t : bald_macho_ids.InputSectionId} {i v back a v1} (h0 : bald_macho_ids.InputSectionId.index f = ok i)
    (h : Slice.index_mut_usize row i = ok (v, back)) (h2 : bald_macho_ids.AtomId.new o t = ok a) (h1 : alloc.vec.Vec.push v a = ok v1) :
    More row (back v1) ∧ Edge (back v1) o (UScalar.val f) (UScalar.val t) := by
  cases ok_injective h0
  cases ok_injective h2
  unfold Slice.index_mut_usize at h
  obtain ⟨u, hu, h⟩ := bound h
  cases ok_injective h
  have hu := picked hu
  rw [show (UScalar.cast .Usize f : Std.Usize).val = UScalar.val f by simp] at hu
  have h1 := PartialLoop.pushed _ h1
  have lt := (List.getElem?_eq_some_iff.mp hu).1
  have set : (Slice.set row (UScalar.cast .Usize f) v1).val = row.val.set (UScalar.val f) v1 := by simp
  constructor
  · intro n w hw
    rw [set]
    by_cases same : UScalar.val f = n
    · subst same
      cases hu.symm.trans hw
      exact ⟨v1, List.getElem?_set_self lt, fun a m => by rw [h1]; exact List.mem_append_left _ m⟩
    · exact ⟨w, by rw [List.getElem?_set_ne same]; exact hw, fun _ m => m⟩
  · exact ⟨v1, by rw [set]; exact List.getElem?_set_self lt, _, by rw [h1]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, rfl⟩

theorem next_some {lo hi : Std.U64} (h : lo.val < hi.val) : ∃ j : Std.U64, j.val = lo.val+1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepU64 ⟨lo, hi⟩ = ok (some lo, ⟨j, hi⟩) := by
  obtain ⟨⟨a, b⟩, run, rfl, v, rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_U64_some_spec ⟨lo, hi⟩ h)
  exact ⟨_, v, run⟩

theorem next_none {lo hi : Std.U64} (h : ¬lo.val < hi.val) : ∃ j, core.iter.range.IteratorRange.next core.iter.range.StepU64 ⟨lo, hi⟩ = ok (none, j) := by
  obtain ⟨⟨a, b⟩, run, rfl, _⟩ := Straight.result (core.iter.range.IteratorRange.next_U64_none_spec ⟨lo, hi⟩ (Nat.le_of_not_lt h))
  exact ⟨_, run⟩

/-! ## The relocations of a record -/

/-- The first relocation at an address. -/
def at? (relocs : List Info) (a : Nat) : Option Info := relocs.find? fun r => addr r == a

private theorem take_calls (e : Std.U64) (r : Info) :
    take_before.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1RelocationInfoBool.call_mut e r = ok (decide (addr r < e.val), e) := by
  unfold take_before.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1RelocationInfoBool.call_mut
  simp only [lift, bind_ok, bind_tc_ok]
  congr 2

/-- What a record takes from the list. -/
theorem taken {rem own rest : Slice Info} {e : Std.U64} (run : take_before rem e = ok (own, rest)) :
    own.val = rem.val.takeWhile (fun r => decide (addr r < e.val)) ∧ rest.val = rem.val.dropWhile fun r => decide (addr r < e.val) := by
  unfold take_before at run
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.take_while.trait_default, core.iter.traits.iterator.Iterator.take_while.default, bind_ok, bind_tc_ok] at run
  have yields := (core.iter.traits.iterator.Iterator.Yields.ofSlice rem 0).takeWhile
    take_before.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1RelocationInfoBool e (fun r => decide (addr r < e.val)) fun r _ => take_calls e r
  rw [List.drop_zero] at yields
  unfold core.iter.traits.iterator.Iterator.count.default at run
  rw [yields.contents, List.reverse_nil, List.nil_append] at run
  simp only [bind_ok, bind_tc_ok] at run
  split at run
  · rename_i small
    simp only [bind_ok, bind_tc_ok] at run
    have le : (rem.val.takeWhile fun r => decide (addr r < e.val)).length ≤ rem.val.length := (List.takeWhile_prefix _).length_le
    obtain ⟨⟨a, b⟩, h, spec⟩ := Straight.result (core.slice.Slice.split_at.spec rem (Usize.ofNatCore _ small) (by simpa [UScalar.le_equiv] using le))
    rw [h] at run
    cases ok_injective run
    obtain ⟨_, _, h1, h2⟩ := spec
    have cut := List.takeWhile_append_dropWhile (p := fun r => decide (addr r < e.val)) (l := rem.val)
    constructor
    · rw [h1, Usize.ofNatCore_val_eq]
      exact (congrArg (List.take _) cut.symm).trans List.take_left
    · rw [h2, Usize.ofNatCore_val_eq]
      exact (congrArg (List.drop _) cut.symm).trans List.drop_left
  · simp at run

theorem found {relocs : Slice Info} {a : Std.U64} {o} (run : relocation_at relocs a = ok o) : o = at? relocs.val a.val := by
  unfold relocation_at core.slice.iter.IteratorSliceIter.find at run
  simp only [core.slice.Slice.iter, bind_ok, bind_tc_ok] at run
  obtain ⟨j, h, _⟩ := (core.iter.traits.iterator.Iterator.Yields.ofSlice relocs 0).find
    relocation_at.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1RelocationInfoBool a (fun r => addr r == a.val) fun r _ => by
      unfold relocation_at.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1RelocationInfoBool
        relocation_at.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1RelocationInfoBool.call_mut
      simp only [lift, bind_ok, bind_tc_ok]
      congr 2
      rw [Bool.eq_iff_iff]; simp [addr, UScalar.eq_equiv]
  rw [h] at run
  simp only [bind_ok, bind_tc_ok, uncurry, List.drop_zero] at run
  exact (ok_injective run).symm

/-! ## Sorted lists -/

abbrev Sorted (l : List Info) : Prop := l.Pairwise fun r s => addr r ≤ addr s

private theorem drop_twice {l : List Info} {p q : Info → Bool} (up : ∀ r, p r = true → q r = true) : (l.dropWhile p).dropWhile q = l.dropWhile q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : p x = true
    · rw [List.dropWhile_cons_of_pos h, ih, List.dropWhile_cons_of_pos (up x h)]
    · rw [List.dropWhile_cons_of_neg h]

/-- The first relocation at an address is among those between two others. -/
theorem window {l : List Info} (sorted : Sorted l) {lo hi a : Nat} (low : lo ≤ a) (high : a < hi) :
    at? ((l.dropWhile fun r => decide (addr r < lo)).takeWhile fun r => decide (addr r < hi)) a = at? l a := by
  have take : ∀ {m : List Info}, Sorted m → at? (m.takeWhile fun r => decide (addr r < hi)) a = at? m a := by
    intro m s
    induction m with
    | nil => rfl
    | cons x m ih =>
      obtain ⟨first, rest⟩ := List.pairwise_cons.mp s
      by_cases h : addr x < hi
      · rw [List.takeWhile_cons_of_pos (by simpa using h)]
        unfold at? at ih ⊢
        rw [List.find?_cons, List.find?_cons, ih rest]
      · rw [List.takeWhile_cons_of_neg (by simpa using h)]
        refine (List.find?_eq_none.mpr fun r mem => ?_).symm
        have : addr x ≤ addr r := by
          rcases List.mem_cons.mp mem with rfl | mem
          · exact Nat.le_refl _
          · exact first r mem
        simp; omega
  have drop : ∀ m : List Info, at? (m.dropWhile fun r => decide (addr r < lo)) a = at? m a := by
    intro m
    induction m with
    | nil => rfl
    | cons x m ih =>
      by_cases h : addr x < lo
      · rw [List.dropWhile_cons_of_pos (by simpa using h), ih]
        unfold at?
        rw [List.find?_cons_of_neg (by simp; omega)]
      · rw [List.dropWhile_cons_of_neg (by simpa using h)]
  rw [take (sorted.sublist (List.dropWhile_sublist _)), drop]

/-! ## One record -/

/-- Other files cannot name what the relocation is about. -/
def Own (x : Object (σ := σ)) (r : Info) : Prop := symbolic r = true → ∃ y, x.symbols.val[number r]? = some y ∧ external y = false

/-- **What the record at `a` keeps**, if `own` has its relocations: its function leads to the exception table, and to a personality function that other files
cannot name. -/
def Record (x : Object (σ := σ)) (o : bald_macho_ids.ObjectId) (own : List Info) (a : Nat) (row : Rows) : Prop :=
  ∀ f n, at? own a = some f → Leads x f n →
    (∀ r m, at? own (a+24) = some r → Leads x r m → Edge row o n m) ∧ ∀ r m, at? own (a+16) = some r → Own x r → Leads x r m → Edge row o n m

omit [Calls σ] in
/-- The atom behind a relocation that was looked up. All three closures do this. -/
theorem pointer_exact {F : Type} {inst : core.ops.function.FnOnce F Info (Option bald_macho_ids.InputSectionId)} {f : F} {x : Object (σ := σ)} {scattered}
    (calls : ∀ r, inst.call_once f r = atom x scattered r) (wide : x.cputype.val ≠ 12) {o v} (run : core.option.Option.and_then inst o f = ok v) {r : Info} (is : o = some r)
    {n} (leads : Leads x r n) : ∃ t, v = some t ∧ UScalar.val t = n := by
  subst is
  exact atom_exact wide leads ((calls r).symm.trans run)

/-- Such a relocation passes the test. -/
theorem own_exact {look : bald_macho_atom_lookup.AtomLookup (σ := σ)} {x : Object (σ := σ)}
    (at_ : bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look = ok x) {o v} (run : core.option.Option.filter
      add_compact_unwind_edges.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared6Shared3RelocationInfoBool o look = ok v) {r : Info} (is : o = some r) (own : Own x r) : v = some r := by
  subst is
  unfold core.option.Option.filter at run
  simp only at run
  obtain ⟨keep, hk, run⟩ := bound run
  suffices keep = true by rw [this] at run; exact (ok_injective run).symm
  unfold add_compact_unwind_edges.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared6Shared3RelocationInfoBool.call_once at hk
  obtain ⟨b, hb, hk⟩ := bound hk
  have hb := symbolic_is hb
  cases b with
  | false => exact (ok_injective (show ok true = ok keep from hk)).symm
  | true =>
    obtain ⟨y, hy, ext⟩ := own hb.symm
    simp only [ite_true, at_, bind_ok, bind_tc_ok] at hk
    obtain ⟨i, hi, hk⟩ := bound hk
    have hi := number_is hi
    simp only [lift, bind_ok, bind_tc_ok] at hk
    obtain ⟨o2, h2, hk⟩ := bound hk
    have h2 := get_ok h2
    rw [show (UScalar.cast .Usize i : Std.Usize).val = number r by rw [← hi]; simp,
      show (alloc.vec.Vec.deref x.symbols).val = x.symbols.val by simp [alloc.vec.Vec.deref], hy] at h2
    subst h2
    unfold core.option.Option.is_some_and at hk
    simp only [add_compact_unwind_edges.closure_4.closure.Insts.CoreOpsFunctionFnOnceTupleShared7Nlist64Bool.call_once] at hk
    obtain ⟨c, hc, hk⟩ := bound hk
    have hc := external_is hc
    rw [ext] at hc
    subst hc
    simpa using (ok_injective hk).symm

theorem calls_2 {look : bald_macho_atom_lookup.AtomLookup (σ := σ)} {x : Object (σ := σ)}
    (at_ : bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look = ok x) {scattered} (r : Info) :
    add_compact_unwind_edges.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared3RelocationInfoOptionInputSectionId.call_once (look, scattered) r = atom x scattered r := by
  unfold add_compact_unwind_edges.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared3RelocationInfoOptionInputSectionId.call_once
  show (do let mo ← bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look; atom mo scattered r) = _
  rw [at_]
  simp only [bind_ok, bind_tc_ok]

theorem calls_3 {look : bald_macho_atom_lookup.AtomLookup (σ := σ)} {x : Object (σ := σ)}
    (at_ : bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look = ok x) {scattered} (r : Info) :
    add_compact_unwind_edges.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared3RelocationInfoOptionInputSectionId.call_once (look, scattered) r = atom x scattered r := by
  unfold add_compact_unwind_edges.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared3RelocationInfoOptionInputSectionId.call_once
  show (do let mo ← bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look; atom mo scattered r) = _
  rw [at_]
  simp only [bind_ok, bind_tc_ok]

theorem calls_5 {look : bald_macho_atom_lookup.AtomLookup (σ := σ)} {x : Object (σ := σ)}
    (at_ : bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look = ok x) {scattered} (r : Info) :
    add_compact_unwind_edges.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared3RelocationInfoOptionInputSectionId.call_once (look, scattered) r = atom x scattered r := by
  unfold add_compact_unwind_edges.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared3RelocationInfoOptionInputSectionId.call_once
  show (do let mo ← bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look; atom mo scattered r) = _
  rw [at_]
  simp only [bind_ok, bind_tc_ok]

/-- What the record changes. -/
structure Turn (x : Object (σ := σ)) (o : bald_macho_ids.ObjectId) (lo hi : Std.U64) (row : Rows) (rem : Slice Info)
    (out : ControlFlow (core.ops.range.Range Std.U64 × Rows × Slice Info) Rows) : Prop where
  is : ∃ (j : Std.U64) (row' : Rows) (rem' : Slice Info), j.val = lo.val+1 ∧ out = .cont (⟨j, hi⟩, row', rem') ∧ rem'.val = rem.val.dropWhile (fun r => decide (addr r < j.val*32)) ∧
    More row row' ∧ Record x o (rem.val.takeWhile fun r => decide (addr r < j.val*32)) (lo.val*32) row'

/-- **One turn of the loop**, for records of 32 bytes. -/
theorem turn {look : bald_macho_atom_lookup.AtomLookup (σ := σ)} {x : Object (σ := σ)}
    (at_ : bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look = ok x) (wide : x.cputype.val ≠ 12) {o scattered} {lo hi : Std.U64} {row : Rows} {rem : Slice Info} {out}
    (h : lo.val < hi.val) (room : hi.val*32 < 2^64) (run : add_compact_unwind_edges_loop0_loop0.body look o 32#u64 16#u64 24#u64 scattered ⟨lo, hi⟩ row rem = ok out) :
    Turn x o lo hi row rem out := by
  unfold add_compact_unwind_edges_loop0_loop0.body at run
  obtain ⟨j, hj, e⟩ := next_some h
  rw [e] at run
  simp only [bind_ok, bind_tc_ok, uncurry] at run
  obtain ⟨z0, e1, e2, v0⟩ := Straight.times64 lo 32#u64 (by simp; scalar_tac)
  have v0 : z0.val = lo.val*32 := by simpa using v0
  obtain ⟨z1, e3, e4, v1⟩ := Straight.plus64 z0 32#u64 (by simp; scalar_tac)
  have v1 : z1.val = j.val*32 := by rw [hj]; simp at v1; omega
  obtain ⟨z2, e5, e6, v2⟩ := Straight.plus64 z0 24#u64 (by simp; scalar_tac)
  have v2 : z2.val = lo.val*32+24 := by simp at v2; omega
  obtain ⟨z3, e7, e8, v3⟩ := Straight.plus64 z0 16#u64 (by simp; scalar_tac)
  have v3 : z3.val = lo.val*32+16 := by simp at v3; omega
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, lift, bind_ok, bind_tc_ok] at run
  obtain ⟨⟨own, rest⟩, h1, run⟩ := bound run
  obtain ⟨own_, rest_⟩ := taken h1
  rw [v1] at own_ rest_
  obtain ⟨o1, h2, run⟩ := bound run
  have h2 := found h2
  obtain ⟨function, h3, run⟩ := bound run
  obtain ⟨o2, h4, run⟩ := bound run
  have h4 := found h4
  obtain ⟨lsda, h5, run⟩ := bound run
  obtain ⟨⟨row1, rem1, it1⟩, h6, run⟩ := bound run
  obtain ⟨o3, h7, run⟩ := bound run
  have h7 := found h7
  obtain ⟨o4, h8, run⟩ := bound run
  obtain ⟨personality, h9, run⟩ := bound run
  rw [v0, own_] at h2
  rw [v2, own_] at h4
  rw [v3, own_] at h7
  -- The exception table.
  obtain ⟨rfl, rfl, more1, edge1⟩ : rem1 = rest ∧ it1 = ⟨j, hi⟩ ∧ More row row1 ∧ ∀ t m, function = some t → lsda = some m → Edge row1 o (UScalar.val t) (UScalar.val m) := by
    cases function with
    | none => cases ok_injective h6; exact ⟨rfl, rfl, .refl, fun _ _ h => by cases h⟩
    | some t =>
      cases lsda with
      | none =>
        simp only [bind_ok, bind_tc_ok] at h6
        cases ok_injective h6; exact ⟨rfl, rfl, .refl, fun _ _ _ h => by cases h⟩
      | some m =>
        dsimp only at h6
        obtain ⟨row2, h, h6⟩ := bound h6
        obtain ⟨i3, a1, h⟩ := bound h
        obtain ⟨⟨v, back⟩, a2, h⟩ := bound h
        obtain ⟨ai, a3, h⟩ := bound h
        obtain ⟨w, a4, h⟩ := bound h
        cases ok_injective h
        cases ok_injective h6
        obtain ⟨more, edge⟩ := put_exact a1 a2 a3 a4
        exact ⟨rfl, rfl, more, fun _ _ h h' => by cases h; cases h'; exact edge⟩
  -- The personality function.
  obtain ⟨row2, rfl, more2, edge2⟩ : ∃ row2, out = .cont (⟨j, hi⟩, row2, rem1) ∧ More row1 row2 ∧
      ∀ t m, function = some t → personality = some m → Edge row2 o (UScalar.val t) (UScalar.val m) := by
    cases function with
    | none => cases ok_injective run; exact ⟨_, rfl, .refl, fun _ _ h => by cases h⟩
    | some t =>
      cases personality with
      | none => cases ok_injective run; exact ⟨_, rfl, .refl, fun _ _ _ h => by cases h⟩
      | some m =>
        dsimp only at run
        obtain ⟨i3, a1, run⟩ := bound run
        obtain ⟨⟨v, back⟩, a2, run⟩ := bound run
        obtain ⟨ai, a3, run⟩ := bound run
        obtain ⟨w, a4, run⟩ := bound run
        cases ok_injective run
        obtain ⟨more, edge⟩ := put_exact a1 a2 a3 a4
        exact ⟨_, rfl, more, fun _ _ h h' => by cases h; cases h'; exact edge⟩
  refine ⟨j, row2, rem1, hj, rfl, rest_, more1.trans more2, fun f n hf leads => ?_⟩
  obtain ⟨t, ht, is⟩ := pointer_exact (scattered := scattered) (calls_2 at_) wide h3 (h2.trans hf) leads
  rw [← is]
  constructor
  · intro r m hr leads'
    obtain ⟨u, hu, is'⟩ := pointer_exact (scattered := scattered) (calls_3 at_) wide h5 (h4.trans hr) leads'
    rw [← is']
    exact (edge1 t u ht hu).more more2
  · intro r m hr own' leads'
    obtain ⟨u, hu, is'⟩ := pointer_exact (scattered := scattered) (calls_5 at_) wide h9 (own_exact at_ h8 (h7.trans hr) own') leads'
    rw [← is']
    exact edge2 t u ht hu

/-! ## All records -/

omit [Calls σ] in
/-- Edges that a record has stay. -/
theorem Record.more {x : Object (σ := σ)} {o own a} {row row' : Rows} (h : Record x o own a row) (more : More row row') : Record x o own a row' :=
  fun f n hf leads => ⟨fun r m hr l => ((h f n hf leads).1 r m hr l).more more, fun r m hr own l => ((h f n hf leads).2 r m hr own l).more more⟩

omit [Calls σ] in
/-- What is found in a record is found in the whole list. -/
theorem Record.whole {x : Object (σ := σ)} {o a} {part all : List Info} {row : Rows} (h : Record x o part a row) (same : ∀ b, a ≤ b → b < a+32 → at? part b = at? all b) :
    Record x o all a row := by
  intro f n hf leads
  obtain ⟨h1, h2⟩ := h f n ((same a (Nat.le_refl _) (by omega)).trans hf) leads
  exact ⟨fun r m hr l => h1 r m ((same (a+24) (by omega) (by omega)).trans hr) l, fun r m hr l => h2 r m ((same (a+16) (by omega) (by omega)).trans hr) l⟩

abbrev LoopBody (σ : Type) [Foreign σ] := core.ops.range.Range Std.U64 → Rows → Slice Info →
  Result (ControlFlow (core.ops.range.Range Std.U64 × Rows × Slice Info) Rows)

/-- **The loop over the records of a section**, whose relocations are sorted. Aeneas writes the loop twice. -/
theorem records_exact {body : LoopBody σ} {look : bald_macho_atom_lookup.AtomLookup (σ := σ)} {x : Object (σ := σ)}
    (at_ : bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look = ok x) (wide : x.cputype.val ≠ 12) {o scattered} {count : Std.U64}
    (same : body = add_compact_unwind_edges_loop0_loop0.body look o 32#u64 16#u64 24#u64 scattered) {row row' : Rows} {all : Slice Info} (sorted : Sorted all.val)
    (room : count.val*32 < 2^64) (run : loop (fun (it, row, rem) => body it row rem) (⟨0#u64, count⟩, row, all) = ok row') :
    More row row' ∧ ∀ j < count.val, Record x o all.val (j*32) row' := by
  subst same
  refine PartialLoop.returns
    (inv := fun s : core.ops.range.Range Std.U64 × Rows × Slice Info => s.1.«end» = count ∧ s.2.2.val = all.val.dropWhile (fun r => decide (addr r < s.1.start.val*32)) ∧
      More row s.2.1 ∧ ∀ j < s.1.start.val, Record x o all.val (j*32) s.2.1)
    (post := fun row' => More row row' ∧ ∀ j < count.val, Record x o all.val (j*32) row') ?_ ?_ run
  · rintro ⟨⟨lo, hi⟩, row1, rem⟩ out ⟨rfl, rest, more, done_⟩ step
    dsimp only at rest more done_ step
    by_cases h : lo.val < hi.val
    · obtain ⟨j, row2, rem', hj, rfl, rest', more', rec_⟩ := (turn at_ wide h room step).is
      refine ⟨rfl, ?_, more.trans more', fun k lt => ?_⟩
      · dsimp only
        rw [rest', rest]
        exact drop_twice fun r => by simp only [decide_eq_true_eq]; intro h; rw [hj]; omega
      · dsimp only at lt ⊢
        rcases Nat.lt_or_ge k lo.val with old | new
        · exact (done_ k old).more more'
        · obtain rfl : k = lo.val := by omega
          rw [rest] at rec_
          exact rec_.whole fun b low high => window sorted low (by omega)
    · obtain ⟨it, e⟩ := next_none h
      unfold add_compact_unwind_edges_loop0_loop0.body at step
      rw [e] at step
      simp only [bind_ok, bind_tc_ok, uncurry] at step
      cases ok_injective step
      exact ⟨more, fun j lt => done_ j (by have lt : j < hi.val := lt; omega)⟩
  · refine ⟨rfl, ?_, .refl, fun j lt => absurd lt (by simp)⟩
    simp only [show (0#u64 : Std.U64).val = 0 from rfl, Nat.zero_mul, Nat.not_lt_zero, decide_false]
    cases all.val <;> simp

/-! ## All sections -/

/-- The records of a section with 32 bytes each. -/
def Kept (x : Object (σ := σ)) (o : bald_macho_ids.ObjectId) (s : bald_macho_input.MachoSection (σ := σ)) (row : Rows) : Prop :=
  ∀ j, (j+1)*32 ≤ s.size.val → Record x o s.relocs.val (j*32) row

/-- What sorting does: the relocations are in order, and those at one address are the same as before. -/
def Orders (σ : Type) [Foreign σ] [Calls σ] : Prop := ∀ (relocs : Slice Info) c r, ordered_relocations relocs = ok c →
  alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref (Slice.Insts.AllocBorrowToOwnedVec bald_macho_types.RelocationInfo.Insts.CoreCloneClone) c = ok r →
  Sorted r.val ∧ ∀ a, at? r.val a = at? relocs.val a

/-- The test for a list without personality functions and exception tables. -/
theorem test_calls (r : Info) : add_compact_unwind_edges.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3RelocationInfoBool.call_mut (16#u64, 24#u64, 32#u64) r =
    ok (addr r % 32 == 16 || addr r % 32 == 24, (16#u64, 24#u64, 32#u64)) := by
  obtain ⟨k, h, is⟩ := Straight.result (UScalar.rem_spec (IScalar.hcast .U64 r.r_address : Std.U64) (y := 32#u64) (by simp))
  have is : k.val = addr r % 32 := by simpa [addr] using is
  have both : core.slice.Slice.contains core.cmp.PartialEqU64 (Array.to_slice (Array.make 2#usize [16#u64, 24#u64])) k = ok (addr r % 32 == 16 || addr r % 32 == 24) := by
    unfold core.slice.Slice.contains
    rw [show (Array.to_slice (Array.make 2#usize [16#u64, 24#u64])).val = [16#u64, 24#u64] by simp [Array.to_slice, Array.make]]
    have one : ∀ y : Std.U64, core.cmp.impls.PartialEqU64.eq k y = (k.val == y.val) := by
      intro y
      rw [Bool.eq_iff_iff]
      simp [core.cmp.impls.PartialEqU64.eq, UScalar.eq_equiv]
    simp only [List.anyM, liftFun2, one, bind_ok, bind_tc_ok, is, show (16#u64 : Std.U64).val = 16 from rfl, show (24#u64 : Std.U64).val = 24 from rfl]
    cases addr r % 32 == 16 <;> cases addr r % 32 == 24 <;> rfl
  unfold add_compact_unwind_edges.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3RelocationInfoBool.call_mut
  simp only [lift, bind_ok, bind_tc_ok]
  show (do let i4 ← (IScalar.hcast .U64 r.r_address : Std.U64) % 32#u64
           let b ← core.slice.Slice.contains core.cmp.PartialEqU64 (Array.to_slice (Array.make 2#usize [16#u64, 24#u64])) i4
           ok (b, (16#u64, 24#u64, 32#u64))) = _
  rw [h]
  simp only [bind_ok, bind_tc_ok]
  rw [both]
  simp only [bind_ok, bind_tc_ok]

abbrev Sections := core.iter.adapters.filter.Filter (core.slice.iter.Iter (bald_macho_input.MachoSection (σ := σ))) add_compact_unwind_edges.closure
abbrev stepper := core.iter.traits.iterator.IteratorFilter (core.iter.traits.iterator.IteratorSliceIter (bald_macho_input.MachoSection (σ := σ)))
  add_compact_unwind_edges.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared3MachoSectionBool

/-- **One section.** -/
theorem section_exact {look : bald_macho_atom_lookup.AtomLookup (σ := σ)} {x : Object (σ := σ)}
    (at_ : bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look = ok x) (wide : x.cputype.val ≠ 12) (orders : Orders σ) {o}
    {it it' : Sections (σ := σ)} {s} (next : (stepper (σ := σ)).next it = ok (some s, it')) {row : Rows} {out} (run : add_compact_unwind_edges_loop0.body look o it row = ok out) :
    ∃ row', out = .cont (it', row') ∧ More row row' ∧ Kept x o s row' := by
  have arm : ¬x.cputype = bald_macho_types.CPU_TYPE_ARM := fun h => wide (by rw [h]; unfold bald_macho_types.CPU_TYPE_ARM; rfl)
  unfold add_compact_unwind_edges_loop0.body at run
  rw [show core.iter.adapters.filter.Filter.next _ _ it = _ from next] at run
  simp only [bind_ok, bind_tc_ok, uncurry, at_, arm, ite_false] at run
  obtain ⟨scattered, _, run⟩ := bound run
  obtain ⟨count, hc, run⟩ := bound run
  have hc : count.val = s.size.val/32 := by
    obtain ⟨z, h, v⟩ := UScalar.div_spec s.size (y := 32#u64) (by simp)
    cases ok_injective (h.symm.trans hc)
    simpa using v
  have small := s.size.hBounds
  have room : count.val*32 < 2^64 := by
    have := Nat.div_mul_le_self s.size.val 32
    rw [hc]; exact Nat.lt_of_le_of_lt this (by simpa using s.size.hBounds)
  have within : ∀ {j}, (j+1)*32 ≤ s.size.val → j < count.val := fun h => by
    rw [hc]; exact (Nat.le_div_iff_mul_le (by decide)).mpr h
  -- With the relocations sorted.
  have walked : ∀ {c rem row'} {body : LoopBody σ}, body = add_compact_unwind_edges_loop0_loop0.body look o 32#u64 16#u64 24#u64 scattered →
      ordered_relocations (alloc.vec.Vec.deref s.relocs) = ok c →
      alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref (Slice.Insts.AllocBorrowToOwnedVec bald_macho_types.RelocationInfo.Insts.CoreCloneClone) c = ok rem →
      loop (fun (it, row, rem) => body it row rem) (⟨0#u64, count⟩, row, rem) = ok row' → More row row' ∧ Kept x o s row' := by
    intro c rem row' body same h1 h2 h3
    obtain ⟨sorted, first⟩ := orders _ _ _ h1 h2
    obtain ⟨more, all⟩ := records_exact at_ wide same sorted room h3
    exact ⟨more, fun j h => (all j (within h)).whole fun b _ _ => (first b).trans (by simp [alloc.vec.Vec.deref])⟩
  split at run
  · obtain ⟨it1, h1, run⟩ := bound run
    cases ok_injective h1
    obtain ⟨⟨b, it2⟩, h2, run⟩ := bound run
    obtain ⟨j2, h3, _⟩ := (core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref s.relocs) 0).any
      add_compact_unwind_edges.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3RelocationInfoBool (16#u64, 24#u64, 32#u64) (fun r => addr r % 32 == 16 || addr r % 32 == 24)
      fun r _ => test_calls r
    have h2 := ok_injective (h3.symm.trans h2)
    cases b with
    | true =>
      simp only [uncurry, ite_true] at run
      obtain ⟨c, h4, run⟩ := bound run
      obtain ⟨rem, h5, run⟩ := bound run
      obtain ⟨row1, h6, run⟩ := bound run
      cases ok_injective run
      exact ⟨row1, rfl, walked rfl h4 h5 h6⟩
    | false =>
      simp only [uncurry, Bool.false_eq_true, ite_false] at run
      cases ok_injective run
      refine ⟨row, rfl, .refl, fun j h f n hf leads => ?_⟩
      -- Nothing is at such a place.
      have nothing : ∀ k, k = 16 ∨ k = 24 → at? s.relocs.val (j*32+k) = none := by
        intro k hk
        refine List.find?_eq_none.mpr fun r mem => ?_
        have no := List.any_eq_false.mp (congrArg Prod.fst h2) r (by simpa [alloc.vec.Vec.deref] using mem)
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at no
        simp only [beq_iff_eq]
        omega
      constructor
      · intro r m hr; rw [nothing 24 (.inr rfl)] at hr; cases hr
      · intro r m hr; rw [nothing 16 (.inl rfl)] at hr; cases hr
  · obtain ⟨c, h4, run⟩ := bound run
    obtain ⟨rem, h5, run⟩ := bound run
    obtain ⟨row1, h6, run⟩ := bound run
    cases ok_injective run
    exact ⟨row1, rfl, walked rfl h4 h5 h6⟩

/-- **Every function keeps what its compact record names**, apart from a personality function that has a name for other files. `compact` says which
sections have such records. -/
theorem edges_exact {look : bald_macho_atom_lookup.AtomLookup (σ := σ)} {x : Object (σ := σ)}
    (at_ : bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look = ok x) (wide : x.cputype.val ≠ 12) (orders : Orders σ)
    {compact : bald_macho_input.MachoSection (σ := σ) → Bool} (kinds : ∀ s ∈ x.sections.val, bald_macho_input.MachoSection.is_section s .CompactUnwind = ok (compact s))
    {o : bald_macho_ids.ObjectId} {row row' : Rows} (run : add_compact_unwind_edges look o row = ok row') :
    More row row' ∧ ∀ s ∈ x.sections.val, compact s = true → Kept x o s row' := by
  unfold add_compact_unwind_edges at run
  simp only [at_, bind_ok, bind_tc_ok, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.filter.default] at run
  have yields : (stepper (σ := σ)).Yields ⟨⟨alloc.vec.Vec.deref x.sections, 0⟩, ()⟩ (x.sections.val.filter compact) := by
    have := (core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref x.sections) 0).filter
      add_compact_unwind_edges.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared3MachoSectionBool () compact fun s mem => by
        unfold add_compact_unwind_edges.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared3MachoSectionBool
          add_compact_unwind_edges.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared3MachoSectionBool.call_mut
        show (do let b ← bald_macho_input.MachoSection.is_section s .CompactUnwind; ok (b, ())) = ok (compact s, ())
        rw [kinds s (by simpa [alloc.vec.Vec.deref] using mem)]
        simp only [bind_ok, bind_tc_ok]
    simpa [alloc.vec.Vec.deref] using this
  unfold add_compact_unwind_edges_loop0 at run
  have := PartialLoop.returns
    (inv := fun s : Sections (σ := σ) × Rows => More row s.2 ∧ ∃ rest, (stepper (σ := σ)).Yields s.1 rest ∧ ∀ t ∈ x.sections.val.filter compact, t ∈ rest ∨ Kept x o t s.2)
    (post := fun row' => More row row' ∧ ∀ t ∈ x.sections.val.filter compact, Kept x o t row') ?_ ⟨.refl, _, yields, fun _ mem => .inl mem⟩ run
  · exact ⟨this.1, fun s mem yes => this.2 s (List.mem_filter.mpr ⟨mem, yes⟩)⟩
  rintro ⟨it, row1⟩ out ⟨more, rest, left, all⟩ step
  dsimp only at more left all step
  cases left with
  | nil stop =>
    unfold add_compact_unwind_edges_loop0.body at step
    rw [show core.iter.adapters.filter.Filter.next _ _ it = _ from stop] at step
    simp only [bind_ok, bind_tc_ok, uncurry] at step
    cases ok_injective step
    exact ⟨more, fun t mem => (all t mem).resolve_left (by simp)⟩
  | @cons _ it' s rest next tail =>
    obtain ⟨row2, rfl, more', kept⟩ := section_exact at_ wide orders next step
    refine ⟨more.trans more', rest, tail, fun t mem => ?_⟩
    rcases all t mem with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr kept
      · exact .inl h
    · exact .inr fun j h' => (h j h').more more'

#print axioms edges_exact
end MachoUnwindEdges
