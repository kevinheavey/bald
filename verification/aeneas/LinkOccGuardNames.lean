import BaldStage
import LinkOccCheck
import LinkOccGuardOperands

/-! Project the validation operands from the same parsed object used for
collection. The two extractions of GsymMeta have distinct Lean types.
The guard scans all rows only on the large-table arm. -/
open Aeneas Aeneas.Std Result Aeneas.Control Control_bald_resolve_shards
namespace LinkReference.Occurrence.Guard
set_option maxHeartbeats 2500000

abbrev Meta := bald_output_apply_types.bald_input_facts.member.GsymMeta

def checkRow (m : Meta) : OccData.bald_input_facts.member.GsymMeta :=
  ⟨m.len,m.flags,m.h,m.c⟩

def project {α β : Type} (f : α → β) (xs : Slice α) : Slice β :=
  .from (xs.val.map f) (by rw [List.length_map]; exact xs.property)

/-- One file reaches the occurrence-counter update. The length test
uses the translated predicate's returned bit, including on a fast accept. -/
def advanced (count first : Nat) (table : Slice Std.U8) (ms : Slice Meta) : Prop :=
  ∃ bit, OccData.original_lengths_fit table.len (project checkRow ms) = ok bit ∧
    ∃ word, Returns fn_phase (iteration (decide (count < 2^32))
      (decide (ms.val.length ≠ count - min first count)) bit) word ∧ 238 ∈ word

theorem validated {count first : Nat} {t : Slice Std.U8} {ms : Slice Meta}
    (passed : advanced count first t ms) :
    count < 2^32 ∧ ms.val.length = count - min first count ∧
      OccData.original_lengths_fit t.len (project checkRow ms) = ok true := by
  obtain ⟨bit,call,run⟩ := passed
  obtain ⟨fits,agree,rfl⟩ := (back_edge ..).mp run
  exact ⟨of_decide_eq_true fits,by simpa using agree,call⟩

/-- Only the small branch needs provenance. The large branch tests
metadata itself, even for a malformed object. -/
theorem below {count first : Nat} {t : Slice Std.U8} {ms : Slice Meta}
    (passed : advanced count first t ms)
    (small : t.val.length ≤ 2^31-1 → ∀ m ∈ ms.val, m.len.val < t.val.length) :
    ∀ m ∈ ms.val, m.len.val < 2^31-1 := by
  have guard := (validated passed).2.2
  by_cases h : t.val.length ≤ 2^31-1
  · have term : ∀ x ∈ (project checkRow ms).val, x.len.val < t.len.val := by
      simp only [project,Slice.from_val,List.forall_mem_map,Slice.len_val,Slice.length]
      exact small h
    have all := (accepted term).mp guard
    simpa only [project,Slice.from_val,List.forall_mem_map,checkRow] using all
  · rw [checked,ite_eq_right (by simpa only [Slice.len_val,Slice.length] using h)] at guard
    intro m mem
    have all := List.all_eq_true.mp (Result.ok_injective guard)
    exact of_decide_eq_true (all (checkRow m) (by simp only [project,Slice.from_val]; exact List.mem_map_of_mem mem))

private theorem noZero (xs : List Nat) : 0 ∉ xs.takeWhile (· != 0) := by
  induction xs with
  | nil => simp
  | cons a xs ih => by_cases h : a = 0 <;> simp [h,ih]

/-- Even a nonzero offset with no terminator in its suffix loses at least
one byte to the offset. At zero we need an actual NUL. This is a strict
length result only, not a parser validity criterion. -/
theorem text_short {t : Slice Std.U8} (nul : 0#u8 ∈ t.val) (i : Nat) :
    (BaldStage.text t i).length < t.val.length := by
  let xs := (t.val.drop i).map (·.val)
  have pre := List.takeWhile_prefix (l := xs) (· != 0)
  have len : xs.length = t.val.length - i := by simp [xs]
  have pos := List.length_pos_of_mem nul
  change (xs.takeWhile (· != 0)).length < _
  by_contra bad
  have eq := pre.eq_of_length (by have := pre.length_le; omega)
  have zero : i = 0 := by have := pre.length_le; omega
  apply noZero xs
  rw [eq]
  exact List.mem_map.mpr ⟨0#u8,by simpa [zero] using nul,rfl⟩

variable {σ : Type} [bald_output_apply_types.Foreign σ]
  {u : BaldStage.Parsed σ} {b : ByteArray} {f : Relr.Elf.Objects.FileInfo}
  {look : BaldStage.Lookup}

/-- Resolve the same ordinal in the metadata suffix, the reference
symbol array, and the implementation symbol slice. -/
theorem aligned (read : BaldStage.ReadsTables u b f) (indexed : BaldStage.Indexed look u b f)
    {i : Nat} {m : Meta} (atRow : u.file.gsym_meta.val[i]? = some m) :
    let j := u.file.first_global.val + i
    ∃ x s, u.file.symbols.val[j]? = some x ∧ f.symbols[j]? = some s ∧
      BaldStage.text u.file.strtab x.st_name.val = s.name ∧
      m.len.val = s.name.length ∧ m.c.val = look.hash s.name ∧ m.h.val % 16 = look.route s.name := by
  obtain ⟨size,each⟩ := List.forall₂_iff_get.mp indexed.metas
  obtain ⟨left,rfl⟩ := List.getElem?_eq_some_iff.mp atRow
  have right := left.trans_eq size
  have pair := each i left right
  simp only [List.get_eq_getElem,List.getElem_drop,Array.getElem_toList] at pair
  simp only [List.length_drop,Array.length_toList] at right
  have inside : u.file.first_global.val + i < f.symbols.size := by omega
  have here : u.file.first_global.val + i < u.file.symbols.val.length := by
    rw [read.symbols.1]; exact inside
  have x := List.getElem?_eq_getElem here
  have s := Array.getElem?_eq_getElem inside
  exact ⟨_,_,x,s,(read.symbols.2 _ _ _ x s).spelling,pair⟩

def Passed (u : BaldStage.Parsed σ) :=
  advanced u.file.symbols.val.length u.file.first_global.val u.file.strtab u.file.gsym_meta

theorem lengths (read : BaldStage.ReadsTables u b f) (indexed : BaldStage.Indexed look u b f)
    (nul : u.file.strtab.val.length ≤ 2^31-1 → u.file.gsym_meta.val ≠ [] → 0#u8 ∈ u.file.strtab.val)
    (passed : Passed u) : ∀ m ∈ u.file.gsym_meta.val, m.len.val < 2^31-1 := by
  apply below passed
  intro small m mem
  obtain ⟨i,row⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨x,_,_,_,same,len,_⟩ := aligned read indexed row
  rw [len,← same]
  exact text_short (nul small (List.ne_nil_of_mem mem)) x.st_name.val

#print axioms validated
#print axioms below
#print axioms aligned
#print axioms lengths
end LinkReference.Occurrence.Guard
