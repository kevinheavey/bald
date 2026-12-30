import MachoExportFind

/-! A small export trie with `a` at 1 and `ab` at 2, which is weak, for which the assumptions of `MachoExportFind.lookup_reads` hold. -/
open Aeneas Aeneas.Std Result LinkBytes MachoExportFind
open MachoLink.Tables.Trie (visit)
namespace TrieLookupExample

def trie : Slice Std.U8 := .from [0#u8,1#u8,97#u8,0#u8,5#u8,2#u8,0#u8,1#u8,1#u8,98#u8,0#u8,12#u8,2#u8,4#u8,2#u8,0#u8] (by scalar_tac)
def nodes : List (List UInt8 × Nat) := [([],0),([97],5),([97,98],12)]
def leafA : ByteArray := ⟨#[0,1]⟩
def leafAb : ByteArray := ⟨#[4,2]⟩

private theorem fine {α : Type} {x : CoreLink.Result α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | ok b => exact congrArg _ (Option.some.inj h)
  | error _ => cases h

theorem visits : visit (bytes trie.val) [] 0 = .ok (none,[([97],5)]) ∧ visit (bytes trie.val) [97] 5 = .ok (some ([97],leafA),[([97,98],12)]) ∧
    visit (bytes trie.val) [97,98] 12 = .ok (some ([97,98],leafAb),[]) := by
  refine ⟨fine (by decide +kernel),fine (by decide +kernel),fine (by decide +kernel)⟩

theorem reached {n m : List UInt8 × Nat} (h : Reach (bytes trie.val) n m) : n ∈ nodes → m ∈ nodes := by
  induction h with
  | refl => exact id
  | step v i _ ih =>
    intro there
    apply ih
    simp only [nodes,List.mem_cons,List.not_mem_nil,or_false] at there
    rcases there with rfl | rfl | rfl
    · cases visits.1.symm.trans v; simp_all [nodes]
    · cases visits.2.1.symm.trans v; simp_all [nodes]
    · cases visits.2.2.symm.trans v; simp_all [nodes]

theorem clear : Clear (bytes trie.val) ([],0) := by
  intro n here kids via v
  have there := reached via (by simp [nodes])
  simp only [nodes,List.mem_cons,List.not_mem_nil,or_false] at there
  rcases there with rfl | rfl | rfl
  · cases visits.1.symm.trans v; simp
  · cases visits.2.1.symm.trans v; simp
  · cases visits.2.2.symm.trans v; simp

theorem read : MachoLink.Tables.Trie.read (bytes trie.val) = .ok [([97],leafA),([97,98],leafAb)] :=
  fine (by decide +kernel)

/-- **`ab` is found and `b` is not**, on a machine with 64 bits. -/
theorem looked (wide : System.Platform.numBits = 64) :
    (∃ t, bald_macho_incr_exports.lookup trie (.from [97#u8,98#u8] (by scalar_tac)) = ok (some (some t)) ∧ t.addr.val = 2 ∧ t.weak = true) ∧
    bald_macho_incr_exports.lookup trie (.from [98#u8] (by scalar_tac)) = ok (some none) := by
  have plain : ∀ x ∈ [([97],leafA),([97,98],leafAb)], leafOf x.1 x.2 ≠ none := by
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · exact Option.isSome_iff_ne_none.mp (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp h
      exact Option.isSome_iff_ne_none.mp (by decide +kernel)
  constructor
  · obtain ⟨o,run,yes,_⟩ := lookup_reads wide trie (.from [97#u8,98#u8] (by scalar_tac)) (List.cons_ne_nil _ _) read clear plain
    have is := yes leafAb (by exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have value : (leafOf [97,98] leafAb).map (fun e => (e.target,e.weak)) = some (.regular 2,true) := by decide +kernel
    have is : o.map (exported _) = leafOf [97,98] leafAb := is
    rw [← is] at value
    cases o with
    | none => cases value
    | some t =>
      have value := Option.some.inj value
      obtain ⟨goes,weak⟩ := Prod.mk.inj value
      refine ⟨t,run,?_,weak⟩
      change MachoExportFind.target t = _ at goes
      unfold MachoExportFind.target at goes
      split at goes
      · exact MachoLink.ExportTarget.regular.inj goes
      · cases goes
      · cases goes
  · obtain ⟨o,run,_,no⟩ := lookup_reads wide trie (.from [98#u8] (by scalar_tac)) (List.cons_ne_nil _ _) read clear plain
    rw [no (by
      intro leaf h
      change ([98],leaf) ∈ _ at h
      simp at h)] at run
    exact run

#print axioms looked
end TrieLookupExample
