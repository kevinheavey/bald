import LinkPatchCutRange
import LinkPatchRelaxed

/-! Relate the two-level cursor algorithm to filtering the whole
input. The exact list of writes is the same, including the final gap
emitted by the empty window at the end of the section. -/
namespace LinkPatch.Relax.Cursor
open Relr Relr.Elf Relr.Store

variable {xs : List Nat} {ds spent rest ws : Cuts} {pos : Nat}

private theorem lower (sorted : valid xs.length pos ws) (fits : Inside ws rest) :
    ∀ d ∈ rest, pos ≤ d.start := by
  intro d m
  obtain ⟨_,w,mem,lo,_⟩ := fits d m
  exact Nat.le_trans (after sorted w mem).1 lo

theorem steps (base : Nat) (sorted : valid xs.length 0 ds)
    (split : ds = spent ++ rest) (prev : ∀ d ∈ spent, d.stop ≤ pos)
    (cuts : valid xs.length pos rest) (windows : valid xs.length pos ws)
    (fits : Inside ws rest) :
    ∃ spans, scan xs.length pos (total spent) rest (ws ++ [⟨xs.length,xs.length⟩]) = some spans ∧
      spans.map (Span.write base xs) =
        copies base (thin ds xs) (rank ds pos) (ws.map (shift ds)) := by
  induction ws generalizing pos spent rest with
  | nil =>
    have none : rest = [] := by
      cases rest with
      | nil => rfl
      | cons d ds => exact False.elim (by simpa using (fits d List.mem_cons_self).2)
    subst rest
    have bound : pos ≤ xs.length := of_decide_eq_true windows
    obtain ⟨count,eq⟩ := projected base sorted split prev (by simp) bound (Nat.le_refl _)
    refine ⟨emit pos xs.length (total spent),?_,by simpa [copies,length] using eq⟩
    simp [scan,drain,Nat.not_lt.mpr bound,Nat.not_lt.mpr count]
  | cons w ws ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at windows
    obtain ⟨⟨lo,order,hi⟩,next⟩ := windows
    have later : ∀ d ∈ rest, w.start ≤ d.start :=
      lower (ws := w::ws) (by
        simp only [valid,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨⟨Nat.le_refl _,order,hi⟩,next⟩) fits
    obtain ⟨count,head⟩ := projected base sorted split prev later lo (Nat.le_trans order hi)
    have start : valid xs.length w.start rest := by
      cases rest with
      | nil => exact decide_eq_true (Nat.le_trans order hi)
      | cons d ds =>
        simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at cuts ⊢
        exact ⟨⟨later d List.mem_cons_self,cuts.1.2⟩,cuts.2⟩
    obtain ⟨piece,tail,separate,visit,ends,right,inside⟩ :=
      consumed hi next start fits (total spent)
    have cat : ds = (spent ++ piece) ++ tail := by rw [split,separate,List.append_assoc]
    have boundary : ∀ d ∈ spent ++ piece, d.stop ≤ w.stop := by
      intro d m
      rcases List.mem_append.mp m with before | here
      · have := prev d before
        omega
      exact ends d here
    obtain ⟨spans,passed,exact⟩ := ih cat boundary right next inside
    have add : total (spent ++ piece) = total spent + total piece := by
      simp [total]
    rw [add] at passed
    refine ⟨emit pos w.start (total spent) ++ spans,?_,?_⟩
    · simp [scan,Nat.not_lt.mpr lo,Nat.not_lt.mpr order,Nat.not_lt.mpr hi,
        Nat.not_lt.mpr count,visit,passed]
    · simp only [List.map_append,head,exact,List.map_cons,copies,shift]

theorem exact {c : Copy} (ok : admits c ds) :
    ∃ spans, run c.input.length c.windows ds = some spans ∧
      spans.map (Span.write c.base c.input) = (reduce c ds).writes := by
  simp only [admits,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq] at ok
  exact steps c.base ok.1.2 (spent := []) (rest := ds) rfl (by simp) ok.1.2 ok.1.1 ok.2

/-- In Rust a relaxed comparison either skips or emits every gap.
In the second case the complete validated operation list has the
input slices and destination positions selected by the cursors. -/
theorem observed {old data file : ByteArray} {b : Body} (made : Verified old data b file) :
    ∃ spans, run b.src.input.length b.src.windows b.cuts = some spans ∧
      let ws := spans.map (Span.write b.src.base b.src.input)
      (b.tag = 0 ↔ ∀ w ∈ ws, read (bytes old) w.offset w.bytes.length = w.bytes) ∧
      program data old.size = .ok (if b.tag = 0 then [] else ws) ∧
      ByteStore.batch old (if b.tag = 0 then [] else ws) = some file := by
  obtain ⟨spans,ran,proj⟩ := exact made.sorted
  refine ⟨spans,ran,?_⟩
  dsimp only
  rw [proj]
  change (b.tag = 0 ↔ ∀ w ∈ b.source.copy.writes, _) ∧ _
  rw [← Decision.unchanged_iff]
  have choice := made.tag
  have selection : b.writes old = if b.tag = 0 then [] else (reduce b.src b.cuts).writes := by
    simp only [Body.writes,Decision.select,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      choice,Decision.decideFor,Body.source]
    split <;> rename_i h <;> simp [h,Decision.Choice.writes,Decision.Choice.tag]
  exact ⟨by rw [choice]; cases Decision.decideFor (bytes old) b.source <;> simp [Decision.Choice.tag],
    by rw [← selection]; exact made.stores,by rw [← selection]; exact made.wrote⟩

end LinkPatch.Relax.Cursor
