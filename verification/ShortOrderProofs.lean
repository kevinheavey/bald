import ShortFillProofs
import ShortHashProofs
import SystemLinkMeaning

/-! The detailed description of a file with a dynamic section implies what the short one asks of its entries and tables: `Orders`. -/
namespace Short
open SystemLink (View)
open SystemLink.Meaning
open Relr

/-- A file with a dynamic section, as both descriptions read it. -/
structure Loaded (c : Case) (moves : Bool) : Prop where
  read : View.read c.bytes .x86 none = .ok c.view
  mappable : Mappable moves c.bytes

namespace Loaded
variable {c : Case} {moves : Bool}

theorem allows_access (h : Loaded c moves) {flags a n : Nat} (ok : c.view.allows flags a n = true) {i : Nat} (lt : i < n) :
    access c.bytes (a+i) &&& flags = flags := by
  obtain ⟨g,mem,has,low,high⟩ := allows_header (linked_reads h.read) ok
  unfold access
  rw [covers_only h.mappable mem (covers_inside (by omega) (by omega))]
  exact has

/-- Copies name rows of the file, since the names of each copy are compared with those in the library. -/
theorem rowed (h : Loaded c moves) (ok : c.aliases = true) : Rowed c.bytes c.view := by
  intro e mem code
  have := List.all_eq_true.mp ok e mem
  have copy : c.view.machine.request e.code = some .copy := by rw [(linked_reads h.read).machine,code]; rfl
  simp only [copy,bne_self_eq_false,Bool.false_or] at this
  cases at_ : c.view.symbol c.bytes e.row with
  | none => rw [at_] at this; cases this
  | some s => rfl

theorem apart (h : Loaded c moves) (ok : c.aliases = true) : (entries c.bytes).Pairwise fun e f => e.site+e.width c.bytes ≤ f.site ∨ f.site+f.width c.bytes ≤ e.site :=
  linked_apart h.mappable h.read (h.rowed ok)

/-- DT_TEXTREL is a tag that the short description doesn't know, and DF_TEXTREL is the same as a flag. -/
theorem writable (h : Loaded c moves) (names : c.aliases = true) (ok : c.fillable = true) (none_ : tag c.bytes 22 = none) (flag : (tag c.bytes 30).getD 0 &&& 4 = 0) :
    ∀ e ∈ entries c.bytes, ∀ i < e.width c.bytes, access c.bytes (e.site+i) &&& 2 = 2 := by
  intro f mem i lt
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ((linked_entries h.mappable h.read).mem_iff.mpr mem)
  rw [← linked_width h.mappable h.read (h.rowed names) he] at lt
  unfold Case.fillable at ok
  simp only [linked_tag h.read,none_,flag,Option.isSome_none,bne_self_eq_false,Bool.false_or] at ok
  exact h.allows_access (List.all_eq_true.mp ok e he) lt

/-- glibc wants DT_PLTREL to be DT_RELA even if DT_JMPREL is empty. -/
theorem sizes (h : Loaded c moves) (ok : c.hashed = true) (named : c.places.count ≠ 0) (kind : tag c.bytes 2 = some 0 → ∀ n ∈ tag c.bytes 20, n = 7) :
    (∀ t ∈ [(9,24),(11,24),(20,7),(37,8)], ∀ v ∈ tag c.bytes t.1, v = t.2) ∧ ((tag c.bytes 23).isSome = true → (tag c.bytes 20).isSome = true) := by
  obtain ⟨units,jumps,seven,_⟩ := linked_tables h.read
  refine ⟨?_,jumps⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at units ⊢
  refine ⟨units.1,?_,fun n mem => (seven n mem).elim id fun zero => kind zero n mem,units.2⟩
  unfold Case.hashed at ok
  simp only [linked_tag h.read,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,named,or_false] at ok
  rcases ok with none_ | ⟨ok,_⟩
  · intro v mem
    rw [← linked_tag h.read,show c.view.tags = [] from List.isEmpty_iff.mp none_] at mem
    simp at mem
  · intro v mem
    rw [ok] at mem
    exact (Option.some.inj mem).symm

/-- The tables of entries and names are in memory. -/
theorem inside (h : Loaded c moves) (ok : c.spelled = true) : ∀ t ∈ [(7,8),(23,2),(36,35),(5,10)], ∀ a ∈ tag c.bytes t.1, ∃ n ∈ tag c.bytes t.2, Present c.bytes a n := by
  have rest := (linked_tables h.read).2.2.2
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at rest ⊢
  refine ⟨rest.1,rest.2.1,rest.2.2,fun a mem => ?_⟩
  unfold Case.spelled at ok
  simp only [linked_tag h.read] at ok
  rcases Bool.or_eq_true_iff.mp ok with none_ | ok
  · rw [← linked_tag h.read,show c.view.tags = [] from List.isEmpty_iff.mp none_] at mem
    simp at mem
  · rw [show tag c.bytes 5 = some a from mem] at ok
    cases size : tag c.bytes 10 with
    | none => rw [size] at ok; cases ok
    | some n =>
      rw [size] at ok
      simp only [Bool.and_eq_true] at ok
      cases near : c.near a n with
      | none => rw [near] at ok; simp at ok
      | some p =>
        have := range_present (linked_reads h.read) (show Mapping.mapRange c.view.segments c.bytes.size a n = some p from near) (start := 0) (size := n) (by omega)
        exact ⟨n,rfl,this⟩

private theorem dups_nodup {l : List Nat} (same : l.eraseDups.length = l.length) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons] at same
    have le : ∀ l : List Nat, l.eraseDups.length ≤ l.length := by
      intro l
      induction h : l.length using Nat.strongRecOn generalizing l with
      | ind n ih =>
        cases l with
        | nil => simp
        | cons b l =>
          rw [List.eraseDups_cons,List.length_cons]
          have f := List.length_filter_le (fun x => !x == b) l
          rw [List.length_cons] at h
          have := ih _ (by omega) (l.filter fun x => !x == b) rfl
          omega
    have f := List.length_filter_le (fun x => !x == a) l
    have e := le (l.filter fun x => !x == a)
    have all : (l.filter fun x => !x == a) = l := List.filter_sublist.eq_of_length (by omega)
    rw [all] at same
    refine List.nodup_cons.mpr ⟨fun mem => ?_,ih (by omega)⟩
    rw [← all] at mem
    simpa using (List.mem_filter.mp mem).2

/-- Only DT_NEEDED repeats, if the file has no DT_AUXILIARY. -/
theorem directory (h : Loaded c moves) (understood : ∀ t ∈ tags c.bytes, t.1 ∈ knownTags) : (((tags c.bytes).map (·.1)).filter (· != 1)).Nodup := by
  have one := dups_nodup (linked_single h.read)
  rw [List.filter_map]
  rwa [show (tags c.bytes).filter ((· != 1) ∘ (·.1)) = (tags c.bytes).filter (fun t => t.1 != 1 && t.1 != 0x7ffffffd) from List.filter_congr fun t mem => by
    have : t.1 ≠ 0x7ffffffd := fun same => by have := understood t mem; rw [same] at this; exact absurd this (by decide)
    simp [this]]

end Loaded
end Short
