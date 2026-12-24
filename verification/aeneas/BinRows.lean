import StoreGnu
import OrphanNames
import LinkReferenceNamed

/-! The output sections of a GNU-mode link in the terms of the reference. `StoreGnu.gnu_laid` says that two
inputs share a section if they have one key. Here follows that this is so exactly when GNU ld puts them together
(`Named.together`), and what the type and the permissions of a section say about its inputs. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
open OutputLookup
open StoreInput StoreLink StoreGnu
open LinkObjects (Part)
open LinkReference
namespace BinRows

def bytes (n : Slice Std.U8) : List Nat := n.val.map (·.val)

/-- The binner stores this part, whose section is loaded. The output section comes from the name, and the rest from the header. -/
structure Means (x : Item) (p : Part) : Prop where
  called : OrphanNames.Titled x.called p.name
  look : x.look = x.flags
  flags : x.flags.val = p.flags
  /-- Allocated, and not for memory that the program binds itself. -/
  plain : p.flags &&& 2 = 2 ∧ p.flags &&& 0x1000000 = 0
  zero : x.kind.val = 8 ↔ p.zeroFill = true
  note : x.kind.val = 7 ↔ p.note = true
  align : x.align.val = max 1 p.alignment
  room : x.room.val = p.size

theorem Means.title {x : Item} {p : Part} (h : Means x p) : bytes x.called = Named.outputName p.name := h.called.exact

theorem bytes_inj {a b : Slice Std.U8} (h : bytes a = bytes b) : a = b := by
  have same : a.val = b.val := List.map_injective_iff.mpr (fun x y e => UScalar.eq_of_val_eq e) h
  exact (Slice.eq_iff a b).mpr same

theorem word_ascii : ∀ n ∈ Named.listed, (word n).map (·.val) = LinkReserved.ascii n := by decide +kernel

theorem listed_statements : statements = Named.listed.map word := by decide +kernel

/-- Bald and the reference agree on the sections that GNU ld's script writes. -/
theorem statement_mixed {x : Item} {p : Part} (h : Means x p) : statement x.called = Named.mixed p.name := by
  unfold statement Named.mixed
  rw [listed_statements,← h.title,Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,List.mem_map,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨n,mn,eq⟩
    exact ⟨n,mn,by rw [← word_ascii n mn,eq]; rfl⟩
  · rintro ⟨n,mn,eq⟩
    refine ⟨n,mn,?_⟩
    rw [← word_ascii n mn] at eq
    exact (List.map_injective_iff.mpr (fun x y e => UScalar.eq_of_val_eq e) eq).symm

/-- Outside of these sections, the lookup sees the type of the input. -/
theorem typed_plain {n : Slice Std.U8} {k : Std.U32} (h : statement n = false) : typed n k = k := by
  unfold statement at h
  have no (w : String) (mw : word w ∈ statements) : ¬n.val = word w := fun e => by
    rw [e] at h
    exact absurd mw (of_decide_eq_false h)
  unfold typed
  rw [ite_eq_right (no _ (by decide +kernel)),ite_eq_right (no _ (by decide +kernel)),ite_eq_right (no _ (by decide +kernel))]

theorem same_bits {x y : Item} {p q : Part} (hx : Means x p) (hy : Means y q) :
    x.look &&& OutputLookup.apart = y.look &&& OutputLookup.apart ↔ p.flags &&& 0x81000000 = q.flags &&& 0x81000000 := by
  rw [UScalar.eq_equiv,UScalar.val_and,UScalar.val_and,hx.look,hy.look,hx.flags,hy.flags]
  show p.flags &&& 2164260866 = q.flags &&& 2164260866 ↔ _
  constructor
  · intro h
    have := congrArg (· &&& 0x81000000) h
    simp only [Nat.and_assoc] at this
    exact this
  · intro h
    rw [show 2164260866 = 0x81000000 ||| 2 from rfl,Nat.and_or_distrib_left,Nat.and_or_distrib_left,h,hx.plain.1,hy.plain.1]

/-- **Two inputs have one key exactly if GNU ld puts them together.** -/
theorem key_together {x y : Item} {p q : Part} (hx : Means x p) (hy : Means y q) : gnu.key x = gnu.key y ↔ Named.together p q = true := by
  have spelt : x.called = y.called ↔ Named.outputName q.name = Named.outputName p.name := by
    rw [← hx.title,← hy.title]
    exact ⟨fun h => by rw [h],fun h => (bytes_inj h).symm⟩
  show OutputLookup.key true x.called _ = OutputLookup.key true y.called _ ↔ _
  unfold OutputLookup.key Named.together
  rw [Prod.mk.injEq,spelt,Bool.and_eq_true (Named.outputName q.name == Named.outputName p.name),beq_iff_eq]
  refine and_congr_right fun same => ?_
  have called := spelt.mpr same
  rw [← statement_mixed hx]
  have both : statement y.called = statement x.called := by rw [called]
  cases st : statement x.called with
  | true => simp [both,st]
  | false =>
    rw [st] at both
    simp only [both,Bool.and_false,Bool.false_eq_true,ite_false,Option.some.injEq,Bool.false_or,Bool.and_eq_true,beq_iff_eq]
    rw [typed_plain st,typed_plain both]
    unfold cls
    rw [Class.mk.injEq,same_bits hx hy,decide_eq_decide,decide_eq_decide,hx.zero,hy.zero,hx.note,hy.note]
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨⟨Bool.eq_iff_iff.mpr b.symm,Bool.eq_iff_iff.mpr c.symm⟩,a.symm⟩
    · rintro ⟨⟨b,c⟩,a⟩
      exact ⟨a.symm,Bool.eq_iff_iff.mp b.symm,Bool.eq_iff_iff.mp c.symm⟩

variable {last : OutSecs} {all : List Place} {meant : Place → Part}

/-- Inputs meet in an output section as in GNU ld. -/
theorem meets (laid : Laid gnu last all) {a b : Place} (ha : a ∈ all) (hb : b ∈ all) (ma : Means a.1 (meant a)) (mb : Means b.1 (meant b)) :
    a.2.1 = b.2.1 ↔ Named.together (meant a) (meant b) = true := by
  rw [← key_together ma mb]
  constructor
  · intro same
    have one := laid.homes a ha
    rw [same,laid.homes b hb] at one
    exact (Option.some.inj one).symm
  · exact laid_together laid ha hb

/-- The type of a section says whether the file stores it. -/
theorem zeros (laid : Laid gnu last all) {a : Place} (means : ∀ m ∈ all, m.2.1 = a.2.1 → Means m.1 (meant m)) (ha : a ∈ all) {s : OutputSection}
    (at_ : last.secs.val[a.2.1]? = some s) :
    (s.sh_type.val = 8 → (meant a).zeroFill = true) ∧ ((meant a).zeroFill = true → s.sh_type.val ≠ 8 → Named.mixed (meant a).name = true) := by
  have h := laid.holds _ _ at_
  have here : a ∈ all.filter (·.2.1 == a.2.1) := List.mem_filter.mpr ⟨ha,by simp⟩
  constructor
  · intro kind
    have := h.empty (UScalar.eq_of_val_eq kind) a here
    exact (means a ha rfl).zero.mp (by rw [this]; rfl)
  · intro zero kind
    apply Classical.byContradiction
    intro plain
    have st : statement a.1.called = false := by rw [statement_mixed (means a ha rfl)]; simpa using plain
    suffices all8 : ∀ m ∈ all.filter (·.2.1 == a.2.1), gnu.kind m.1 = 8#u32 from
      kind (by rw [h.stored (List.ne_nil_of_mem here) all8]; rfl)
    intro m mm
    obtain ⟨mm,same⟩ := List.mem_filter.mp mm
    have meet := (meets laid ha mm (means a ha rfl) (means m mm (beq_iff_eq.mp same))).mp (beq_iff_eq.mp same).symm
    unfold Named.together at meet
    simp only [Bool.and_eq_true,beq_iff_eq,show Named.mixed (meant a).name = false by simpa using plain,Bool.false_or] at meet
    have called : m.1.called = a.1.called := bytes_inj (by rw [(means m mm (beq_iff_eq.mp same)).title,(means a ha rfl).title,meet.1])
    show typed m.1.called m.1.kind = _
    rw [called,typed_plain st]
    exact UScalar.eq_of_val_eq ((means m mm (beq_iff_eq.mp same)).zero.mpr (meet.2.1.2.trans zero))

private theorem fold_bit (xs : List (BitVec 64)) (n : BitVec 64) (i : Nat) :
    (xs.foldl (· ||| ·) n).getLsbD i = (n.getLsbD i || xs.any (·.getLsbD i)) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,BitVec.getLsbD_or,List.any_cons,Bool.or_assoc]

/-- A section has one of these flags exactly if one of its inputs asks for it. -/
theorem asks (laid : Laid gnu last all) {k : Nat} (means : ∀ m ∈ all, m.2.1 = k → Means m.1 (meant m)) {s : OutputSection}
    (at_ : last.secs.val[k]? = some s) {i : Nat} (on : spread.bv.getLsbD i = true) :
    s.flags.val.testBit i = true ↔ ∃ m ∈ all, m.2.1 = k ∧ (meant m).flags.testBit i = true := by
  have h := congrArg (·.getLsbD i) (laid.holds _ _ at_).flags
  have masked (f : Std.U64) : (f.bv &&& spread.bv).getLsbD i = f.val.testBit i := by
    rw [BitVec.getLsbD_and,on,Bool.and_true]; rfl
  rw [fold_bit,masked,BitVec.getLsbD_zero,Bool.false_or] at h
  rw [h]
  simp only [List.any_map,List.any_eq_true,List.mem_filter,Function.comp_apply,masked,beq_iff_eq]
  constructor
  · rintro ⟨m,⟨mm,eq⟩,yes⟩
    exact ⟨m,mm,eq,by rw [← (means m mm eq).flags]; exact yes⟩
  · rintro ⟨m,mm,eq,yes⟩
    exact ⟨m,⟨mm,eq⟩,by rw [(means m mm eq).flags]; exact yes⟩

/-- A section can be written or executed exactly if one of its inputs asks for it. -/
theorem permits (laid : Laid gnu last all) {k : Nat} (means : ∀ m ∈ all, m.2.1 = k → Means m.1 (meant m)) {s : OutputSection}
    (at_ : last.secs.val[k]? = some s) {i : Nat} (low : i = 0 ∨ i = 2) :
    s.flags.val.testBit i = true ↔ ∃ m ∈ all, m.2.1 = k ∧ (meant m).flags.testBit i = true :=
  asks laid means at_ (by rcases low with rfl | rfl <;> decide)

#print axioms key_together
#print axioms meets
#print axioms zeros
#print axioms permits
end BinRows
