import LinkReferenceNames
import LinkReferenceUpgrade
import LinkReferenceWinners

/-! Each load request in a selected object comes from an ELF
reference, an external tentative definition or a command root. -/
open LinkResolve LinkObjects Relr.Elf Relr.Elf.Objects
namespace LinkReference.Archive
set_option maxHeartbeats 1600000

def Named (mode : ArchiveMode) (os : List Object) :=
  ∀ d ∈ LinkResolve.demands mode os, external d.ref.key

theorem Named.subset {mode : ArchiveMode} {xs ys : List Object}
    (h : Named mode ys) (sub : xs ⊆ ys) : Named mode xs := by
  intro d mem
  obtain ⟨owner,why⟩ := demand_iff.mp mem
  exact h _ (demand_iff.mpr ⟨sub owner,why⟩)

private theorem external_row {b f file o} (raw : Tables b f) (rows : Declarations file b f o)
    {i : Nat} {sym : Objects.Symbol} (pos : f.symbols[i]? = some sym) (global : sym.binding ≠ 0) :
    external (LinkObjects.key sym.name) := by
  obtain ⟨_,_,_,_,_,_,_,_,small⟩ := raw.symbol pos
  exact external_key small ((rows.bounds i sym pos).1.resolve_left global).1.2

theorem named {r : Request} {j : Job} (ready : prepare r = .ok j) :
    Named j.source.input.mode (select j.source.input) := by
  obtain ⟨_,_,sources⟩ := input_declarations ready
  intro d request
  obtain ⟨owner,why⟩ := demand_iff.mp request
  rcases sources.member ((select_exact _ _).mp rfl) owner with cmd | ⟨idx,b,f,_,_,raw,rows⟩
  · simp only [LinkOptions.extra,List.mem_singleton] at cmd
    rw [cmd] at why
    simp only [Object.refs,LinkOptions.command,List.append_nil] at why
    rcases why with ⟨_,ref⟩ | ⟨_,_,_,x,h,_,common⟩
    · obtain ⟨n,_,eq⟩ := List.mem_map.mp ref
      rw [← eq]
      exact external_key n.small n.named
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact False.elim (common rfl)
  rcases why with ⟨_,ref⟩ | ⟨_,_,_,x,h,key,common⟩
  · obtain ⟨_,sym,pos,demand,eq⟩ := (rows.reference _).mp ref
    have gl : sym.binding ≠ 0 := by simpa [LinkObjects.demands] using (Bool.and_eq_true_iff.mp demand).2
    rw [← eq]
    exact external_row raw rows pos gl
  · obtain ⟨i,sym,pos,yes,rfl⟩ := (rows.definition _).mp h
    have tag : isCommon sym.sect := by
      apply Classical.byContradiction
      intro no
      exact common (by simp [fromSymbol,no])
    have gl : sym.binding ≠ 0 := by
      rcases ((rows.bounds i sym pos).2 yes).2.2 with abs | ⟨sec,hit,_⟩ | ⟨_,binding,_⟩
      · rw [abs] at tag
        exact False.elim ((by decide : ¬isCommon inputAbs) tag)
      · exact False.elim (LinkIndex.physical (Nat.lt_trans
          (Array.getElem?_eq_some_iff.mp hit).choose raw.2.1) tag)
      · omega
    rw [← key]
    simpa [fromSymbol,gl] using external_row raw rows pos gl

end LinkReference.Archive
