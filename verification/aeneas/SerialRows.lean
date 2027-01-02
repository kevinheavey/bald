import StoreLink
import TableRows

/-! The serial binner stores an input and writes its place into the table of its file. At the end, each input that it stored has
the row with its output section and its offset. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSectionId)
open bald_layout_placement (Placement)
open StoreInput StoreLink
namespace SerialRows

/-- The row has this output section and this offset. -/
def Says (p : Placement) (i : OutputSectionId) (o : Std.U64) : Prop := p.out_sec.val + i.val = 2^32 - 1 ∧ p.offset = o

/-- A write is one change of the table, and it needs the row to be there. -/
private theorem write_shape (rows : Slice Placement) (n : Std.Usize) (i : OutputSectionId) (o : Std.U64) :
    write_row rows n i o = Slice.update rows n ⟨~~~i,o⟩ := by
  unfold write_row
  simp only [bind_ok,lift,core.convert.IntoFrom.into,bald_layout_merge_types.OutputSectionId.get,
    bald_layout_placement.PlacementTarget.Insts.CoreConvertFromOutputSectionId.from,bald_layout_placement.Placements.set]

theorem write_exact (rows : Slice Placement) (n : Std.Usize) (i : OutputSectionId) (o : Std.U64) (low : n.val < rows.val.length) :
    ∃ new p, write_row rows n i o = ok new ∧ new.val = rows.val.set n.val p ∧ Says p i o := by
  refine ⟨rows.set n ⟨~~~i,o⟩,⟨~~~i,o⟩,?_,by simp,?_,rfl⟩
  · rw [write_shape]
    have at_ : rows.val[n.val]? = some rows.val[n.val] := List.getElem?_eq_getElem low
    simp only [Slice.update,at_]
    rfl
  · show (~~~i.bv).toNat + i.val = _
    rw [BitVec.toNat_not]
    have := i.hBounds
    show 2^32 - 1 - i.val + i.val = _
    scalar_tac

/-- The number of a section in its file. If the binner stores the section, also the input, its output section and its offset. -/
abbrev Step := Std.Usize × Option (Item × OutputSectionId × Std.U64)

/-- The binner goes through a file. A section that it doesn't store, such as a merged one, may change its own row. -/
inductive Filed (r : Lookup) : OutSecs → Slice Placement → List Step → OutSecs → Slice Placement → Prop
  | nil (out rows) : Filed r out rows [] out rows
  | other {out last rows rows' final n es} : (∀ k, k ≠ n.val → rows'.val[k]? = rows.val[k]?) →
      Filed r out rows' es last final → Filed r out rows ((n,none) :: es) last final
  | place {out mid last rows rows' final n x i j o s s' es} : r.get out x = ok (i,mid) → OutputSectionId.index i = ok j →
      mid.secs.val[j.val]? = some s → Serial r.lld s x o s' → write_row rows n i o = ok rows' →
      Filed r {mid with secs := mid.secs.set j s'} rows' es last final → Filed r out rows ((n,some (x,i,o)) :: es) last final

/-- A write succeeds only inside the table. -/
theorem write_low {rows new : Slice Placement} {n : Std.Usize} {i : OutputSectionId} {o : Std.U64} (run : write_row rows n i o = ok new) :
    n.val < rows.val.length := by
  by_contra high
  have gone : rows.val[n.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt high)
  rw [write_shape] at run
  simp [Slice.update,gone] at run

variable {r : Lookup}

/-- **Each stored section has its row.** The rows of sections that the binner never came to are as before. -/
theorem filed_rows {out last : OutSecs} {rows final : Slice Placement} {es : List Step} (f : Filed r out rows es last final)
    (once : (es.map Prod.fst).Nodup) : (∀ n x i o, (n,some (x,i,o)) ∈ es → ∃ p, final.val[n.val]? = some p ∧ Says p i o) ∧
      ∀ k, (∀ e ∈ es, e.1.val ≠ k) → final.val[k]? = rows.val[k]? := by
  induction f with
  | nil => exact ⟨fun _ _ _ _ h => by simp at h,fun _ _ => rfl⟩
  | other same _ ih =>
    simp only [List.map_cons,List.nodup_cons] at once
    obtain ⟨has,keeps⟩ := ih once.2
    refine ⟨fun n x i o h => has n x i o (by simpa using h),fun k no => ?_⟩
    rw [keeps k fun e m => no e (by simp [m])]
    exact same k fun e => no _ (List.mem_cons_self ..) e.symm
  | @place out mid last rows rows' final n x i j o s s' es _ _ _ _ wrote _ ih =>
    simp only [List.map_cons,List.nodup_cons] at once
    obtain ⟨has,keeps⟩ := ih once.2
    have low := write_low wrote
    obtain ⟨_,p,run,new,told⟩ := write_exact rows n i o low
    rw [wrote] at run
    cases (by simpa using run : rows' = _)
    refine ⟨fun n' x' i' o' h => ?_,fun k no => ?_⟩
    · rcases List.mem_cons.mp h with h | h
      · cases h
        refine ⟨p,?_,told⟩
        rw [keeps n.val fun e m eq => once.1 (List.mem_map.mpr ⟨e,m,UScalar.eq_of_val_eq eq⟩),new,List.getElem?_set_self low]
      · exact has n' x' i' o' h
    · rw [keeps k fun e m => no e (by simp [m]),new,List.getElem?_set_ne (no _ (List.mem_cons_self ..))]

/-- The inputs that a file brings, with their places. -/
def stored (es : List Step) : List (Item × OutputSectionId × Std.U64) := es.filterMap Prod.snd

theorem filled_append {put} {a b c : OutSecs} {xs ys ps qs} (f : Filled r put a xs ps b) (g : Filled r put b ys qs c) :
    Filled r put a (xs ++ ys) (ps ++ qs) c := by
  induction f with
  | nil => exact g
  | cons run isJ at_ p _ ih => exact .cons run isJ at_ p (ih g)

theorem filed_filled {out last : OutSecs} {rows final : Slice Placement} {es : List Step} (f : Filed r out rows es last final) :
    Filled r (Serial r.lld) out ((stored es).map Prod.fst) ((stored es).map Prod.snd) last := by
  induction f with
  | nil => exact .nil _
  | other _ _ ih => simpa [stored] using ih
  | place run isJ at_ put _ _ ih => exact .cons run isJ at_ put ih

/-- One file after the other. Each has a table of its own. -/
inductive Files (r : Lookup) : OutSecs → List (List Step) → OutSecs → List (Slice Placement) → Prop
  | nil (out) : Files r out [] out []
  | cons {out mid last start rows es fs tables} : Filed r out start es mid rows → Files r mid fs last tables →
      Files r out (es :: fs) last (rows :: tables)

theorem files_filled {out last : OutSecs} {fs : List (List Step)} {tables : List (Slice Placement)} (f : Files r out fs last tables) :
    Filled r (Serial r.lld) out ((fs.flatMap stored).map Prod.fst) ((fs.flatMap stored).map Prod.snd) last := by
  induction f with
  | nil => exact .nil _
  | cons one _ ih => simpa using filled_append (filed_filled one) ih

theorem files_rows {out last : OutSecs} {fs : List (List Step)} {tables : List (Slice Placement)} (f : Files r out fs last tables)
    (once : ∀ es ∈ fs, (es.map Prod.fst).Nodup) : ∀ (file : Nat) es, fs[file]? = some es → ∀ n x i o, (n,some (x,i,o)) ∈ es →
      ∃ rows p, tables[file]? = some rows ∧ rows.val[n.val]? = some p ∧ Says p i o := by
  induction f with
  | nil => intro _ _ h; simp at h
  | cons one _ ih =>
    intro file es at_ n x i o me
    cases file with
    | zero =>
      cases (by simpa using at_ : _ = es)
      obtain ⟨p,here,told⟩ := (filed_rows one (once _ (by simp))).1 n x i o me
      exact ⟨_,p,rfl,here,told⟩
    | succ file => exact ih (fun es m => once es (by simp [m])) file es (by simpa using at_) n x i o me

/-- **The serial binner.** Each output section holds its inputs in order and without overlap, and the tables have the place of each. -/
theorem serial_exact (rule : Rule r) {out last : OutSecs} {fs : List (List Step)} {tables : List (Slice Placement)}
    (f : Files r out fs last tables) (start : Start out) (once : ∀ es ∈ fs, (es.map Prod.fst).Nodup)
    (room : (fs.flatMap stored).length < 2^32) (fit : ∀ e ∈ fs.flatMap stored, r.Fit e.1) :
    Laid r last ((fs.flatMap stored).map fun e => (e.1,e.2.1.val,e.2.2.val)) ∧
      ∀ (file : Nat) es, fs[file]? = some es → ∀ n x i o, (n,some (x,i,o)) ∈ es →
        ∃ rows p, tables[file]? = some rows ∧ rows.val[n.val]? = some p ∧ Says p i o := by
  refine ⟨?_,files_rows f once⟩
  have laid := filled_laid rule (files_filled f) start (by simpa using room)
    (fun x m => by obtain ⟨e,me,rfl⟩ := List.mem_map.mp m; exact fit e me) fun _ _ _ _ _ => serial_puts _ _ _ _
  have same : places ((fs.flatMap stored).map Prod.fst) ((fs.flatMap stored).map Prod.snd) =
      (fs.flatMap stored).map fun e => (e.1,e.2.1.val,e.2.2.val) := by
    unfold places
    rw [List.zip_map',List.map_map]; rfl
  rwa [same] at laid

/-- If later steps keep such a row, it is the one that `ArrangeClaims.Ran` asks for. -/
theorem row_kept {s : BaldStage.Sections} {m : BaldStage.Match} {q : BinDelivers.Part} {file sec : Nat} {p : Placement}
    {i : OutputSectionId} {o : Std.U64} (told : Says p i o) (lt : file < m.slots.length) (id : q.block.id = m.section file sec)
    {row} (here : s.placements file sec = some row) (target : row.out_sec.val = p.out_sec.val) (offset : row.offset.val = p.offset.val) :
    TableRows.Row s m q i.val o.val :=
  ⟨file,sec,row,lt,id,here,by rw [target]; exact told.1,by rw [offset,told.2]⟩

#print axioms write_exact
#print axioms filed_rows
#print axioms serial_exact
#print axioms row_kept
end SerialRows
