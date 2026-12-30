import SpelledOrder
import PeLinkMeaning
import PartialLoop
import PeSectionGc

/-! What GNU ld keeps under `--gc-sections` though nothing refers to it, Bald keeps under that name too: the names of the claim
(`PeLink.Meaning.scriptKeeps`) are among those of `keep::section`. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc bald_pe_gnu_reach
open PartialLoop (bound)
open PeParts (spelled)
namespace PeKeepNames

/-- The names that count as a whole, with their bytes. -/
private def wholes : List (String × List Std.U8) :=
  [(".init", [46#u8, 105#u8, 110#u8, 105#u8, 116#u8]), (".fini", [46#u8, 102#u8, 105#u8, 110#u8, 105#u8]),
    (".ctors", [46#u8, 99#u8, 116#u8, 111#u8, 114#u8, 115#u8]), (".ctor", [46#u8, 99#u8, 116#u8, 111#u8, 114#u8]),
    (".dtors", [46#u8, 100#u8, 116#u8, 111#u8, 114#u8, 115#u8]), (".dtor", [46#u8, 100#u8, 116#u8, 111#u8, 114#u8]),
    (".gcc_except_table", [46#u8, 103#u8, 99#u8, 99#u8, 95#u8, 101#u8, 120#u8, 99#u8, 101#u8, 112#u8, 116#u8, 95#u8, 116#u8, 97#u8, 98#u8, 108#u8, 101#u8]),
    (".jcr", [46#u8, 106#u8, 99#u8, 114#u8]),
    (".rdata_runtime_pseudo_reloc", [46#u8, 114#u8, 100#u8, 97#u8, 116#u8, 97#u8, 95#u8, 114#u8, 117#u8, 110#u8, 116#u8, 105#u8, 109#u8, 101#u8, 95#u8, 112#u8, 115#u8, 101#u8, 117#u8, 100#u8, 111#u8, 95#u8, 114#u8, 101#u8, 108#u8, 111#u8, 99#u8]),
    (".tls", [46#u8, 116#u8, 108#u8, 115#u8]), (".rsrc", [46#u8, 114#u8, 115#u8, 114#u8, 99#u8]),
    (".idata$2", [46#u8, 105#u8, 100#u8, 97#u8, 116#u8, 97#u8, 36#u8, 50#u8]),
    (".idata$3", [46#u8, 105#u8, 100#u8, 97#u8, 116#u8, 97#u8, 36#u8, 51#u8]),
    (".idata$4", [46#u8, 105#u8, 100#u8, 97#u8, 116#u8, 97#u8, 36#u8, 52#u8]),
    (".idata$5", [46#u8, 105#u8, 100#u8, 97#u8, 116#u8, 97#u8, 36#u8, 53#u8]),
    (".idata$6", [46#u8, 105#u8, 100#u8, 97#u8, 116#u8, 97#u8, 36#u8, 54#u8]),
    (".idata$7", [46#u8, 105#u8, 100#u8, 97#u8, 116#u8, 97#u8, 36#u8, 55#u8])]

/-- The names that count by how they begin. -/
private def parts : List (String × List Std.U8) :=
  [(".ctors.", [46#u8, 99#u8, 116#u8, 111#u8, 114#u8, 115#u8, 46#u8]),
    (".dtors.", [46#u8, 100#u8, 116#u8, 111#u8, 114#u8, 115#u8, 46#u8]),
    (".eh_frame", [46#u8, 101#u8, 104#u8, 95#u8, 102#u8, 114#u8, 97#u8, 109#u8, 101#u8]),
    (".pdata", [46#u8, 112#u8, 100#u8, 97#u8, 116#u8, 97#u8]), (".xdata", [46#u8, 120#u8, 100#u8, 97#u8, 116#u8, 97#u8]),
    (".CRT$XC", [46#u8, 67#u8, 82#u8, 84#u8, 36#u8, 88#u8, 67#u8]), (".CRT$XI", [46#u8, 67#u8, 82#u8, 84#u8, 36#u8, 88#u8, 73#u8]),
    (".CRT$XL", [46#u8, 67#u8, 82#u8, 84#u8, 36#u8, 88#u8, 76#u8]), (".CRT$XP", [46#u8, 67#u8, 82#u8, 84#u8, 36#u8, 88#u8, 80#u8]),
    (".CRT$XT", [46#u8, 67#u8, 82#u8, 84#u8, 36#u8, 88#u8, 84#u8]), (".tls$", [46#u8, 116#u8, 108#u8, 115#u8, 36#u8]),
    (".rsrc$", [46#u8, 114#u8, 115#u8, 114#u8, 99#u8, 36#u8])]

private theorem spells : ∀ p ∈ wholes ++ parts, p.1 = spelled p.2 := by decide

/-- Bytes that a name with these letters begins with. -/
private theorem begins {l p : List Std.U8} (h : (spelled l).startsWith (spelled p) = true) : p <+: l := by
  rw [String.startsWith_string_iff] at h
  simp only [spelled, String.toList_ofList] at h
  obtain ⟨t, h⟩ := h
  obtain ⟨a, r, e, one, _⟩ := List.map_eq_append_iff.mp h.symm
  exact ⟨r, by rw [e, List.map_injective_iff.mpr (fun _ _ => SpelledOrder.byte_same) one]⟩

private theorem len_is {n : Slice Std.U8} {k : Std.Usize} : Slice.len n = k ↔ n.val.length = k.val := by
  constructor
  · rintro rfl; simp
  · intro h; apply UScalar.eq_of_val_eq; simpa using h

private theorem whole {n : Slice Std.U8} {p : String × List Std.U8} (mem : p ∈ wholes) (is : n.val = p.2) : keep.section n false = ok true := by
  simp only [wholes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [keep.section, core.slice.Slice.starts_with_u8, core.intrinsics.slice_prefix_mismatch, is, lift, len_is] <;>
    (change (Bind.bind (ok true) _ : Result Bool) = _; simp)

private theorem part {n : Slice Std.U8} {b : Bool} {p : String × List Std.U8} {r : List Std.U8} (mem : p ∈ parts) (is : n.val = p.2 ++ r)
    (run : keep.section n false = ok b) : b = true := by
  unfold keep.section at run
  simp only [Bool.false_eq_true, ite_false, lift, bind_ok, core.slice.Slice.starts_with_u8, is] at run
  generalize (if Slice.len n = 5#usize then _ else _ : Result Bool) = m at run
  simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at run <;> try exact run
  all_goals
    obtain ⟨c, _, run⟩ := bound run
    cases c <;> simp at run <;> exact run

/-- **Bald keeps the names that GNU ld's scripts keep.** -/
theorem keeps {n : Slice Std.U8} {b : Bool} (run : keep.section n false = ok b) (kept : PeLink.Meaning.scriptKeeps (spelled n.val) = true) :
    b = true := by
  simp only [PeLink.Meaning.scriptKeeps, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at kept
  rcases kept with h | ⟨s, h, start⟩
  · obtain ⟨p, mem, e⟩ := List.mem_map.mp (show spelled n.val ∈ wholes.map (·.1) from h)
    have is := SpelledOrder.spelled_inj (e.symm.trans (spells p (List.mem_append_left _ mem)))
    exact ok_injective (run.symm.trans (whole mem is))
  · obtain ⟨p, mem, rfl⟩ := List.mem_map.mp (show s ∈ parts.map (·.1) from h)
    rw [spells p (List.mem_append_right _ mem)] at start
    obtain ⟨r, e⟩ := begins start
    exact part mem e.symm run

#print axioms keeps
end PeKeepNames
