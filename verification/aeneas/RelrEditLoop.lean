import RelrEditRoute
import RelrEditFinish
import RelrWords

/-! Specify errors by the original queue, independently of the checkpoint
and the partially accumulated writes in the extracted code. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.Edit
open decode alloc.vec

abbrev Outcome := core.result.Result (List Rela × Area) String × Queue

def observe (out : core.result.Result (Vec Rela × Area) String × Writes) : Outcome :=
  (match out.1 with
   | .Ok (rs, area) => .Ok (rs.val, area)
   | .Err msg => .Err msg, queue out.2)

def missing := "a packed relocation is outside the file"

def predict (t : Tags) (a : Area) (locate : Locate) (k : Std.U32) (prior : Queue) :
    List Rela → List Std.U64 → List Rela → Queue → Outcome
  | [], sites, other, staged =>
    let bs := data sites
    if bs.length ≤ a.capacity.val then
      let area := resized a bs.length
      (.Ok (other, area), staged ++ publication t area bs)
    else (.Err full, prior)
  | r :: rs, sites, other, staged =>
    if packs k r then
      match locate r.offset with
      | none => (.Err missing, prior)
      | some dest => predict t a locate k prior rs (sites ++ [r.offset]) other
          (staged ++ [(dest.val, octets 8 r.addend.bv.toNat)])
    else predict t a locate k prior rs sites (other ++ [r]) staged

set_option maxRecDepth 4096 in
private theorem message :
    Aeneas.Std.alloc.string.String.Insts.CoreConvertFromShared0Str.from
      (toStr missing) = ok missing := by
  unfold Aeneas.Std.alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some missing := by rw [← he]; decide +kernel
  rw [h]

private theorem restore (w : Writes) (cp : Std.Usize) :
    ∃ v, w.bytes.truncate cp = ok v ∧ queue ⟨v⟩ = (queue w).take cp.val := by
  obtain ⟨v, run, eq⟩ := returned (Vec.truncate_spec w.bytes cp)
  exact ⟨v, run, by simp [queue, eq]⟩

theorem runLoop {F : Type} (fn : MapFn F) (f : F) (locate : Locate)
    (mapEq : ∀ x, fn.call f x = ok (locate x)) (k : Std.U32) (a : Area)
    (s : Slice Rela) (cp : Std.Usize) (i : Nat) (rs : List Rela) (tail : s.val.drop i = rs)
    (p : EditPlan) (w : Writes) (tags : TagsFit p.tags)
    (even : ∀ x ∈ p.places.val, x.val % 2 = 0)
    (room : 8 * (p.places.val.length + rs.length) ≤ Std.Usize.max)
    (small : 8 * (p.places.val.length + rs.length) < 2^64)
    (other : p.other.val.length + rs.length ≤ Std.Usize.max)
    (space : w.bytes.val.length + rs.length + 3 ≤ Std.Usize.max)
    (before : cp.val ≤ w.bytes.val.length) :
    Table.rewrite_loop fn ⟨s, i⟩ a f k w p cp ⦃ out => observe out =
      predict p.tags a locate k ((queue w).take cp.val) rs p.places.val p.other.val (queue w) ⦄ := by
  induction rs generalizing i p w with
  | nil =>
    have stop : core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (none, ⟨s, i⟩) := by
      have h := List.drop_eq_nil_iff.mp tail
      simp [core.slice.iter.IteratorSliceIter.next, Nat.not_lt.mpr h]
    obtain ⟨r, run, h⟩ := returned (finish p a even room small)
    unfold Table.rewrite_loop
    rw [loop.eq_1]
    cases r with
    | Err msg =>
      obtain ⟨v, cut, eq⟩ := restore w cp
      obtain ⟨rfl, large⟩ := h
      simp [Table.rewrite_loop.body, stop, run, cut, observe, predict, Nat.not_le.mpr large, eq]
    | Ok ready =>
      obtain ⟨fits, area, t, o, dataEq⟩ := h
      obtain ⟨⟨pair, out⟩, pub, pairEq, q⟩ := returned (publish ready w (t.symm ▸ tags) space)
      simp [Table.rewrite_loop.body, stop, run, pub, observe, predict, fits, pairEq, q, area, t, o, dataEq]
  | cons r rs ih =>
    have next := Reader.nextItem s i r rs tail
    have rest : s.val.drop (i+1) = rs := by rw [← List.drop_drop, tail]; rfl
    have routeEq := routed fn f locate mapEq k r
    simp only [List.length_cons] at room small other space
    unfold Table.rewrite_loop
    rw [loop.eq_1]
    by_cases eligible : packs k r
    · rw [ite_eq_left eligible] at routeEq
      cases loc : locate r.offset with
      | none =>
        obtain ⟨v, cut, eq⟩ := restore w cp
        have msg := message
        unfold missing at msg
        simp [Table.rewrite_loop.body, next, routeEq, loc, cut, msg, observe, predict, eligible, missing, eq]
      | some dest =>
        obtain ⟨⟨q, v⟩, push, t, places, o, queued⟩ :=
          returned (packed p w r dest (by omega) (by omega))
        have len := congrArg List.length queued
        simp at len
        have same : (queue v).take cp.val = (queue w).take cp.val := by
          rw [queued, List.take_append_of_le_length (by simpa)]
        have valid : ∀ x ∈ q.places.val, x.val % 2 = 0 := by
          rw [places]
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact even x h
          · rw [List.mem_singleton.mp h]; exact eligible.2.2
        have recRun := ih _ rest q v (t.symm ▸ tags) valid
          (by rw [places]; simp; omega) (by rw [places]; simp; omega)
          (by rw [o]; omega) (by omega) (by omega)
        simpa [Table.rewrite_loop, Table.rewrite_loop.body, next, routeEq, loc, push, predict,
          eligible, t, places, o, same, queued, List.take_append_of_le_length (show cp.val ≤ (queue w).length by simpa)]
          using recRun
    · obtain ⟨⟨q, v⟩, push, t, places, o, rfl⟩ := returned (unpacked p w r (by omega))
      have recRun := ih _ rest q _ (t.symm ▸ tags) (places.symm ▸ even)
        (by rw [places]; omega) (by rw [places]; omega)
        (by rw [o]; simp; omega) (by omega) before
      simpa [Table.rewrite_loop, Table.rewrite_loop.body, next, routeEq, push, predict, eligible, t, places, o]
        using recRun

end Relr.Extracted.Edit
