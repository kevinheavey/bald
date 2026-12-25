import BinDelivers

/-! **The names that the binners give.** A section of an ordinary GNU link has the name that `LinkReference.Named.outputName` makes of one of its inputs. So no section has the name of
one of Bald's own tables, unless an input has it. -/
open Aeneas Aeneas.Std Result
namespace RoomNames
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection)
open OutputLookup StoreInput StoreLink StoreGnu BinRows BinDelivers

private theorem distinct {α : Type} [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,distinct _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- Each section of the binners has an input. -/
theorem filled {last : OutSecs} {all : List Place} (L : Laid gnu last all) {k : Nat} {s : OutputSection} (at_ : last.secs.val[k]? = some s) : ∃ m ∈ all, m.2.1 = k := by
  have low := (List.getElem?_eq_some_iff.mp at_).1
  have low' : k < (gnu.keys last).length := by simpa [Lookup.keys] using low
  have from_ : ∀ x ∈ gnu.keys last, x ∈ all.map (gnu.key ·.1) := by
    rw [L.keys]; exact fun x h => List.mem_eraseDups.mp h
  have mem := from_ _ (List.getElem_mem low')
  obtain ⟨m,mm,e⟩ := List.mem_map.mp mem
  refine ⟨m,mm,?_⟩
  have h := L.homes m mm
  obtain ⟨low2,h⟩ := List.getElem?_eq_some_iff.mp h
  have nodup : (gnu.keys last).Nodup := by rw [L.keys]; exact distinct _
  exact (List.Nodup.getElem_inj_iff nodup).mp (h.trans e)

/-- The section has the name of its first input. -/
theorem called {last : OutSecs} {all : List Place} (L : Laid gnu last all) {k : Nat} {s : OutputSection} (at_ : last.secs.val[k]? = some s) :
    ∃ m ∈ all, m.2.1 = k ∧ s.name = m.1.called := by
  obtain ⟨m,mm,e⟩ := filled L at_
  have h := L.homes m mm
  rw [e,Lookup.keys,List.getElem?_map,at_] at h
  exact ⟨m,mm,e,congrArg Prod.fst (Option.some.inj h)⟩

/-- The sections that Bald makes itself, and those of its tables. -/
def own : List String :=
  [".got",".got.plt",".plt",".plt.sec",".rela.plt",".iplt",".igot",".rela.iplt",".dynsym",".dynstr",".hash",".gnu.hash",".gnu.version",".gnu.version_r",".gnu.version_d",
    ".rela.dyn",".relr.dyn",".interp",".dynamic",".note.gnu.property",".note.gnu.build-id",".eh_frame",".eh_frame_hdr"]

/-- Only an input with the same name goes to such a section. -/
theorem owned : ∀ t ∈ own, ∀ n, LinkReference.Named.outputName n = LinkReserved.ascii t → n = LinkReserved.ascii t := by
  have other : ∀ t ∈ own, ∀ r ∈ LinkReference.Named.collected, LinkReserved.ascii r.name ≠ LinkReserved.ascii t := by decide +kernel
  intro t mt n h
  unfold LinkReference.Named.outputName at h
  cases c : LinkReference.Named.collector n with
  | none => rw [c] at h; exact h
  | some r => rw [c] at h; exact absurd h (other t mt r (List.mem_of_find?_eq_some c))

/-- **No section has the name of one of Bald's own tables**, if no input that the binners place has it. `meant` says which part a loaded input is. -/
theorem unclaimed {last : OutSecs} {all : List Place} (L : Laid gnu last all) {meant : Place → Part} (means : ∀ m ∈ all, Loaded m → Means m.1 (meant m)) {t : String}
    (mt : t ∈ own) (none_ : ∀ m ∈ all, Loaded m → (meant m).name ≠ LinkReserved.ascii t) (other : ∀ m ∈ all, ¬Loaded m → bytes m.1.called ≠ LinkReserved.ascii t)
    {k : Nat} {s : OutputSection} (at_ : last.secs.val[k]? = some s) : bytes s.name ≠ LinkReserved.ascii t := by
  intro h
  obtain ⟨m,mm,-,e⟩ := called L at_
  rw [e] at h
  by_cases on : Loaded m
  · exact none_ m mm on (owned t mt _ (Eq.trans (Means.title (means m mm on)).symm h))
  · exact other m mm on h

#print axioms called
#print axioms unclaimed
end RoomNames
