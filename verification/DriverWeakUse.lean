import LinkBinding
import LinkHistory

/-! The ordinary binder and the independent placement check for live
R_X86_64_64 uses. Absence alone never licenses a zero substitution. -/
namespace DriverWeakUse
open LinkResolve LinkPlan LinkLayout

def OptionalName (i : Input) (k : Nat) : Prop :=
  ∀ o ∈ LinkResolve.select i, ∀ r ∈ o.refs, r.key = k → r.weak = true

theorem optional_iff {i : Input} {k : Nat} :
    weakOnly i k = true ↔ OptionalName i k := by
  simp only [weakOnly, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, List.mem_flatMap]
  constructor
  · intro no o mem r use same
    cases r with
    | mk key weak =>
      change key = k at same
      subst key
      cases weak
      · exact False.elim (no ⟨o,mem,use⟩)
      · rfl
  · rintro all ⟨o,mem,use⟩
    exact Bool.false_ne_true (all o mem _ use rfl)

/-- No surviving definition of this key, with arbitrary unrelated definitions. -/
theorem unbound {i : Input} {k : Nat}
    (absent : ∀ d ∈ surviving i, d.key ≠ k) :
    oracle i k = none ∧ ∀ p, LinkBinding.winner p i k = none := by
  have empty : candidates i k = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d mem
    simpa using absent d mem
  have miss : lookup i k = none := by rw [lookup,empty]; rfl
  exact ⟨by rw [← lookup_oracle,miss],fun p => by rw [LinkBinding.winners,miss]⟩

/-- For a live section or group of sections containing only absolute
references to the absent key, characterize the entire coverage check.
A declaration outside these live sites can still prevent substitution. -/
theorem covered_iff {s : Source} {l : Layout} {k : Nat}
    (absent : ∀ d ∈ surviving s.input, d.key ≠ k)
    (live : sites s (oracle s.input) ≠ [])
    (uses : ∀ a ∈ sites s (oracle s.input), a.key = some k ∧ a.kind = .abs64) :
    covered s l = true ↔ (l.map Base.id).Nodup ∧ OptionalName s.input k ∧
      ∀ a ∈ sites s (oracle s.input), a.owner ∈ l.map Base.id ∧ a.weakUndef = true := by
  have miss := (unbound absent).1
  simp only [covered,covers,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem,← optional_iff]
  constructor
  · rintro ⟨ids,all⟩
    have each (a) (mem : a ∈ sites s (oracle s.input)) :
        a.owner ∈ l.map Base.id ∧ a.weakUndef = true ∧ weakOnly s.input k = true := by
      simpa [(uses a mem).1,(uses a mem).2,miss] using all a mem
    obtain ⟨a,mem⟩ := List.exists_mem_of_ne_nil _ live
    exact ⟨ids,(each a mem).2.2,fun b m => ⟨(each b m).1,(each b m).2.1⟩⟩
  · rintro ⟨ids,weak,all⟩
    refine ⟨ids,fun a mem => ?_⟩
    simp [(uses a mem).1,(uses a mem).2,miss,weak,(all a mem).1,(all a mem).2]

/-- Even in a mixed plan the live use occurs at its own file offset,
with S = 0 and the original signed A reduced to eight bytes. -/
theorem planned {s : Source} {k : Nat} {a : Site} (p : LinkBinding.Policy) (l : Layout)
    (absent : ∀ d ∈ surviving s.input, d.key ≠ k)
    (live : a ∈ sites s (oracle s.input)) (key : a.key = some k)
    (kind : a.kind = .abs64) (ok : covered s l = true) :
    a.weakUndef = true ∧ OptionalName s.input k ∧
    ∃ f ∈ plan s l (LinkBinding.winner p s.input), f.target = 0 ∧
      f.write = Relr.FileHistory.word 8 false ((atId l a.owner).file + a.offset)
        (a.addend % 2^64).toNat := by
  have miss := (unbound absent).1
  have check := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 a live)
  have pair : a.weakUndef = true ∧ weakOnly s.input k = true := by
    simpa [key,kind,miss] using (Bool.and_eq_true_iff.mp check).2
  rw [LinkBinding.winners,lookup_oracle]
  refine ⟨pair.1,optional_iff.mp pair.2,_,List.mem_map_of_mem live,?_,?_⟩
  · simp [place,key,miss]
  · simp [place,key,miss,kind,Field.write,Field.width,Field.expression,Field.base,
      Kind.form,Form.bits,Form.width]

end DriverWeakUse
