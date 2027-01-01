import PartialLoop
import ScanFrames

/-! What GC's scan of a section leaves alone: a property of the sink that the calls of one part keep still holds after it. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_section_scan
open PartialLoop
namespace QuietScan
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] {S R : Type}

/-- This call of a sink keeps `P`. -/
def Keep {A : Type} (call : S → A → Result S) (P : S → Prop) : Prop := ∀ s a s', call s a = ok s' → P s → P s'

private theorem both {α β : Type} {m : Result α} {f : α → Result β} {p : α → Prop} {q : β → Prop} (first : Gives m p)
    (rest : ∀ x, p x → Gives (f x) q) : Gives (m >>= f) q := Gives.step fun x ran => rest x (first x ran)

variable {sink : Sink S} {P : S → Prop}

/-- Noting a symbol of the file, if it is global. -/
private theorem maybe {c : Prop} [Decidable c] {m : Result S} {s : S} (h : Gives m P) (now : P s) : Gives (if c then m else ok s) P := by
  split
  · exact h
  · exact .ret now

/-- Noting the edge of a symbol keeps `P`, with the note before it that the file refers to a global. -/
def Edges (sink : Sink S) (obj : bald_input_types.ObjectFile) (P : S → Prop) : Prop :=
  ∀ (k : Std.U32) (e : bald_gc_edges.GcEdge) (s s1 s2 : S), symbol_edge obj k = ok (some e) →
    (if (UScalar.cast .Usize k : Std.Usize) ≥ obj.first_global then sink.referenced s (UScalar.cast .Usize k) else ok s) = ok s1 →
    sink.edge s1 e = ok s2 → P s → P s2

theorem Edges.of (seen : Keep sink.referenced P) (edge : Keep sink.edge P) (obj) : Edges sink obj P := by
  intro k e s s1 s2 _ ref put now
  refine edge _ _ _ put ?_
  split at ref
  · exact seen _ _ _ ref now
  · exact ok_injective ref ▸ now

theorem row_still {obj} (edges : Edges sink obj P) (r f) {s : S} (now : P s) :
    Gives (scan_row sink obj r f s) (fun x => P x.2) := by
  unfold scan_row
  refine .step fun k _ => .step fun o leads => ?_
  cases o with
  | none => exact .ret now
  | some e =>
    refine .step fun x _ => ?_
    obtain ⟨b,f'⟩ := x
    cases b with
    | true => exact .step fun _ i => .step fun s1 ref => .step fun s2 put => .ret (edges k e s s1 s2 leads (by obtain rfl := ok_injective i; simpa only [lift,bind_ok] using ref) put now)
    | false => exact .ret now

theorem rows_still (row : Row R) {obj} (edges : Edges sink obj P) (rows : Slice R) {s : S} (now : P s) :
    Gives (scan_rows row sink obj rows s) (fun x => P x.2) := by
  unfold scan_rows scan_rows_loop
  refine .step fun _ _ => .step fun _ _ => .loops (fun x => P x.2.1) (fun x here => ?_) now
  unfold scan_rows_loop.body
  refine .step fun o _ => ?_
  obtain ⟨o,it⟩ := o
  cases o with
  | none => exact .ret here
  | some x => exact .step fun _ _ => both (row_still edges _ _ here) fun _ next => .step fun _ _ => .ret next

theorem fde_still (row : Row R) (seen : Keep sink.referenced P) (fde : Keep sink.fde P) (fdes : Keep sink.fdes P) (obj) (rows : Slice R)
    (from_ to_ p) {s : S} (now : P s) : Gives (scan_fde row sink obj rows from_ to_ p s) P := by
  unfold scan_fde
  refine .step fun _ _ => .step fun _ _ => .step fun _ _ =>
    .step fun _ _ => .step fun _ _ => .step fun _ _ => .step fun _ _ => ?_
  split
  · exact .ret now
  refine both (p := P) (fun _ ran => fde _ _ _ ran now) fun s1 now1 =>
    .step fun _ _ => both (p := P) (fun _ ran => fde _ _ _ ran now1) fun s2 now2 =>
    .step fun _ _ => both (p := P) ?_ fun s3 now3 => both (p := P) (fun _ ran => fdes _ _ _ ran now3) fun s4 now4 => ?_
  · unfold scan_fde_loop0
    refine .loops (fun x => P x.1) (fun x here => ?_) now2
    unfold scan_fde_loop0.body
    dsimp only
    split
    · exact .step fun _ _ => .step fun _ _ => .step fun _ _ => both (p := P) (fun _ ran => fde _ _ _ ran here) fun _ next =>
        .step fun _ _ => .ret next
    · exact .ret here
  · unfold scan_fde_loop1
    refine .loops (fun x => P x.1) (fun x here => ?_) now4
    unfold scan_fde_loop1.body
    dsimp only
    split
    · exact .step fun _ _ => .step fun _ _ => .step fun _ _ => .step fun _ _ =>
        both (p := P) (maybe (maybe (fun _ ran => seen _ _ _ ran here) here) here) fun _ next => .step fun _ _ => .ret next
    · exact .ret here

theorem cie_still (row : Row R) (seen : Keep sink.referenced P) (personality : Keep sink.personality P) (obj) (rows : Slice R)
    (from_ to_ offset c) {s : S} (now : P s) : Gives (scan_cie row sink obj rows from_ to_ offset c s) (fun x => P x.2) := by
  unfold scan_cie scan_cie_loop
  refine .loops (fun x => P x.2.1) (fun x here => ?_) now
  unfold scan_cie_loop.body
  dsimp only
  split
  · refine .step fun _ _ => .step fun _ _ => .step fun _ _ => .step fun _ _ => both (p := fun x => P x.2) ?_ fun _ next =>
      .step fun _ _ => .ret next
    split
    · exact .step fun _ _ => both (p := P) (maybe (.step fun _ _ => fun _ ran => seen _ _ _ ran here) here) fun _ next =>
        .step fun _ _ => both (p := P) (fun _ ran => personality _ _ _ ran next) fun _ last => .ret last
    · exact .ret here
  · exact .ret here

theorem record_still (row : Row R) (seen : Keep sink.referenced P) (personality : Keep sink.personality P) (fde : Keep sink.fde P)
    (fdes : Keep sink.fdes P) (obj record) (rows : Slice R) (cursor c) {s : S} (now : P s) :
    Gives (scan_record row sink obj record rows cursor c s) (fun x => P x.2.2) := by
  unfold scan_record
  refine .step fun _ _ => .step fun _ _ => .step fun _ _ => .step fun _ _ => .step fun _ _ => .step fun b _ => ?_
  split
  · exact .step fun _ _ => both (cie_still row seen personality _ _ _ _ _ _ now) fun _ next => .ret next
  · split
    · exact .step fun _ _ => .step fun _ _ => both (fde_still row seen fde fdes _ _ _ _ _ now) fun _ next => .ret next
    · exact .ret now

theorem terminator_still (row : Row R) {obj} (edges : Edges sink obj P) (pin : Keep sink.pin P) (si offset) (rows : Slice R) (from_)
    {s : S} (now : P s) : Gives (terminator_edges row sink obj si offset rows from_ s) P := by
  unfold terminator_edges terminator_edges_loop
  refine .loops (fun x => P x.1) (fun x here => ?_) now
  obtain ⟨s,done_,index⟩ := x
  unfold terminator_edges_loop.body
  dsimp only
  split
  · refine .step fun _ _ => .step fun _ _ => .step fun _ _ => .step fun _ _ => ?_
    split
    · refine .step fun _ _ => .step fun _ _ => .step fun _ _ => ?_
      split
      · refine .step fun k _ => .step fun o leads => ?_
        cases o with
        | none => exact .ret here
        | some e =>
          refine .step fun _ i => .step fun s1 ref => .step fun s2 put => ?_
          have next : P s2 := edges k e s s1 s2 leads (by obtain rfl := ok_injective i; simpa only [lift,bind_ok] using ref) put here
          split
          · exact .ret next
          · exact .step fun _ _ => both (p := P) (fun _ ran => pin _ _ _ ran next) fun _ last => .ret last
      · exact .ret here
    · exact .ret here
  · exact .ret here

variable [Calls σ]

theorem start_still (pin : Keep sink.pin P) (free : Keep sink.collectable P) (obj si) {s : S} (now : P s) :
    Gives (start_section sink obj si s) (fun x => P x.2) := by
  have rest (c : bald_section_class.SectionClass) (a : Bool × Bool × Bool) : Gives (do
      let (pinned_name,is_eh_frame,is_sframe) := a
      let sink1 ← if pinned_name = true then do
            let i ← lift (UScalar.cast .U32 si)
            sink.pin s i
        else do
          let b1 ← bald_section_class.features.NameFlags.binary_root obj.name_flags
          if b1 = true then do
            let b2 ← bald_section_class.SectionClass.alloc c
            if b2 = true then do
              let i ← lift (UScalar.cast .U32 si)
              sink.pin s i
            else ok s
          else ok s
      if is_sframe = true then ok (Walk.Nothing,sink1)
      else if is_eh_frame = true then ok (Walk.Frames,sink1)
      else do
        let b1 ← bald_section_class.SectionClass.alloc c
        if b1 = true then do
          let sink2 ← sink.collectable sink1 si
          ok (Walk.Rows,sink2)
        else ok (Walk.Rows,sink1)) (fun x => P x.2) := by
    obtain ⟨a,b,c⟩ := a
    refine both (p := P) ?_ fun s1 now1 => ?_
    · have pins : Gives (do let i ← lift (UScalar.cast .U32 si); sink.pin s i) P := .step fun _ _ => fun _ ran => pin _ _ _ ran now
      split
      · exact pins
      · exact .step fun _ _ => maybe (.step fun _ _ => maybe pins now) now
    · split
      · exact .ret now1
      · split
        · exact .ret now1
        · refine .step fun _ _ => ?_
          split
          · exact both (p := P) (fun _ ran => free _ _ _ ran now1) fun _ last => .ret last
          · exact .ret now1
  unfold start_section
  refine .step fun c _ => .step fun _ _ => ?_
  split
  · exact .step fun a _ => rest c a
  · split
    · refine .step fun _ _ => .step fun _ _ => .step fun _ _ => ?_
      split
      · exact .step fun a _ => rest c a
      · exact .ret now
    · exact .ret now

omit [Calls σ] in
theorem scan_records_still (row : Row R) {obj} (edges : Edges sink obj P) (seen : Keep sink.referenced P) (pin : Keep sink.pin P)
    (personality : Keep sink.personality P) (fde : Keep sink.fde P) (fdes : Keep sink.fdes P) (si records) (rows : Slice R) {s : S}
    (now : P s) : Gives (scan_records row sink obj si records rows s) P := by
  unfold scan_records scan_records_loop
  refine .step fun _ _ => .loops (fun x => P x.2.1) (fun x here => ?_) now
  unfold scan_records_loop.body
  refine .step fun o _ => ?_
  obtain ⟨o,it⟩ := o
  cases o with
  | none => exact .ret here
  | some r =>
    cases r with
    | Err e => exact .ret here
    | Ok entry =>
      cases entry with
      | Record r => exact both (record_still row seen personality fde fdes _ _ _ _ _ here) fun _ next => .ret next
      | Terminator o => exact both (p := P) (terminator_still row edges pin _ _ _ _ here) fun _ next => .ret next

/-- Steps over everything that has no sink in it. -/
local macro "quiet" now:ident : tactic => `(tactic| repeat first
  | exact .ret $now
  | (split)
  | (refine .step fun _ _ => ?_)
  | dsimp only)

/-- What every call of a sink keeps, the scan of a section keeps, also if it fails. -/
theorem section_still {obj} (edges : Edges sink obj P) (seen : Keep sink.referenced P) (pin : Keep sink.pin P)
    (free : Keep sink.collectable P) (personality : Keep sink.personality P) (fde : Keep sink.fde P) (fdes : Keep sink.fdes P)
    (si) {s : S} (now : P s) : Gives (scan_section sink obj si s) (fun x => P x.2) := by
  have frames (table) {s : S} (now : P s) : Gives (scan_frames sink obj si table s) (fun x => P x.2) := by
    unfold scan_frames
    refine .step fun _ _ => .step fun cf _ => ?_
    cases cf with
    | Break _ => exact .step fun _ _ => .ret now
    | Continue data =>
      refine .step fun cached _ => ?_
      cases cached with
      | some _ => exact .ret now
      | none =>
        refine .step fun _ _ => .step fun _ _ => .step fun early _ => ?_
        cases early with
        | some _ => exact .ret now
        | none =>
          refine .step fun _ _ => .step fun t _ => .step fun _ _ => ?_
          obtain ⟨t,_⟩ := t
          cases t <;> exact both (p := P) (scan_records_still _ edges seen pin personality fde fdes _ _ _ now) fun _ next => .ret next
  have walk : Gives (scan_section_walk sink obj si s) (fun x => P x.2) := by
    unfold scan_section_walk
    refine both (start_still pin free obj si now) fun x now => ?_
    obtain ⟨walk,s⟩ := x
    dsimp only at now
    cases walk with
    | Nothing => exact .ret now
    | Frames =>
      refine .step fun _ _ => .step fun cf _ => ?_
      cases cf with
      | Break _ => exact .step fun _ _ => .ret now
      | Continue table =>
        refine both (frames table now) fun x now => .step fun cf _ => ?_
        cases cf with
        | Break _ => exact .step fun _ _ => .ret now
        | Continue _ => exact .step fun _ _ => .ret now
    | Rows =>
      refine .step fun _ _ => .step fun cf _ => ?_
      cases cf with
      | Break _ => exact .step fun _ _ => .ret now
      | Continue table =>
        cases table with
        | Full rows =>
          dsimp only
          split
          · exact .ret now
          · exact both (rows_still _ edges rows now) fun _ next => .step fun _ _ => .ret next
        | Compact rows =>
          dsimp only
          split
          · exact .ret now
          · exact both (rows_still _ edges rows now) fun _ next => .step fun _ _ => .ret next
  unfold scan_section
  refine both walk fun x now => ?_
  obtain ⟨r,s⟩ := x
  dsimp only at now ⊢
  quiet now

#print axioms rows_still
#print axioms record_still
#print axioms terminator_still
#print axioms start_still
#print axioms section_still
end QuietScan
