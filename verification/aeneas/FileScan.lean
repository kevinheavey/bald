import ScanSection

/-! What GC's scan of a file adds: the edges of each section in a row of its own, and everything else in tables of the file. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_section_scan
open PartialLoop ScanRows ScanSection QuietScan
namespace FileScan
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] {S : Type}

/-- A sink that starts a new row of edges for each section. `rows` has the rows before the current one. The first of them holds
what was there before the first section. -/
structure Files (sink : Sink S) (look : S → Findings) (rows : S → List (Set Nat)) : Prop extends Records sink look where
  begin_ : ∀ s s', sink.begin s = ok s' → rows s' = rows s ++ [(look s).edges] ∧ look s' = {look s with edges := ∅}
  edge_ : ∀ r, Keep sink.edge fun s => rows s = r
  referenced_ : ∀ r, Keep sink.referenced fun s => rows s = r
  pin_ : ∀ r, Keep sink.pin fun s => rows s = r
  collectable_ : ∀ r, Keep sink.collectable fun s => rows s = r
  personality_ : ∀ r, Keep sink.personality fun s => rows s = r
  fde_ : ∀ r, Keep sink.fde fun s => rows s = r
  fdes_ : ∀ r, Keep sink.fdes fun s => rows s = r

/-- What the sections from the first number up to the second add, one after the other. -/
inductive Scanned [Calls σ] (obj : bald_input_types.ObjectFile) (stop : Nat) : Nat → List (Set Nat) × Findings → List (Set Nat) × Findings → Prop
  | done {at_ f} : stop ≤ at_ → Scanned obj stop at_ f f
  | step {si : Std.Usize} {r f g fin} : si.val < stop → Section obj si {f with edges := ∅} g →
      Scanned obj stop (si.val+1) (r ++ [f.edges],g) fin → Scanned obj stop si.val (r,f) fin

/-- Each global that an edge of any row names is noted as one that the file refers to. -/
def AllCovered (obj : bald_input_types.ObjectFile) (rows : List (Set Nat)) (f : Findings) : Prop :=
  ∀ E ∈ rows ++ [f.edges], Covered obj {f with edges := E}

private theorem next_none (lo hi : Std.Usize) (h : ¬lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem next_some (lo hi : Std.Usize) (h : lo.val < hi.val) : ∃ j : Std.Usize, j.val = lo.val + 1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  obtain ⟨⟨a,b⟩,run,rfl,v,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo,hi⟩ h)
  exact ⟨b.start,v,run⟩

variable [Calls σ] {sink : Sink S} {look : S → Findings} {rows : S → List (Set Nat)}

/-- One section: its edges get their own row, and the rows before stay covered. -/
private theorem one (files : Files sink look rows) {obj : bald_input_types.ObjectFile} (sound : Sound obj) (si : Std.Usize)
    (small : si.val < 2^32) (under : Under (σ := σ) obj si) {s s1 s' : S} (start : sink.begin s = ok s1)
    (run : scan_section sink obj si s1 = ok (.Ok (),s')) :
    rows s' = rows s ++ [(look s).edges] ∧ Section obj si {look s with edges := ∅} (look s') ∧
      (AllCovered obj (rows s) (look s) → AllCovered obj (rows s') (look s')) := by
  obtain ⟨r1,l1⟩ := files.begin_ _ _ start
  obtain ⟨adds,covers⟩ := section_exact files.toRecords sound si small under run
  have same : rows s' = rows s1 := section_still (P := fun x => rows x = rows s1) (.of (files.referenced_ _) (files.edge_ _) obj)
    (files.referenced_ _) (files.pin_ _) (files.collectable_ _) (files.personality_ _) (files.fde_ _) (files.fdes_ _) si rfl _ run
  have more (n : Nat) (mem : n ∈ (look s1).seen) : n ∈ (look s').seen := by
    have records := files.toRecords
    have ref : Keep sink.referenced fun x => n ∈ (look x).seen := by
      intro a m b ran now; rw [records.referenced _ _ _ ran]; exact .inr now
    have edge : Keep sink.edge fun x => n ∈ (look x).seen := by intro a m b ran now; rw [records.edge _ _ _ ran]; exact now
    refine section_still (P := fun x => n ∈ (look x).seen) (.of ref edge obj) ref ?_ ?_ ?_ ?_ ?_ si mem _ run
    · intro a m b ran now; rw [records.pin _ _ _ ran]; exact now
    · intro a m b ran now; rw [records.collectable _ _ _ ran]; exact now
    · intro a m b ran now; rw [records.personality _ _ _ ran]; exact now
    · intro a m b ran now; rw [records.fde _ _ _ ran]; exact now
    · intro a m b ran now; rw [records.fdes _ _ _ ran]; exact now
  refine ⟨same.trans r1,l1 ▸ adds,fun now E mem => ?_⟩
  rw [same,r1] at mem
  rcases List.mem_append.mp mem with old | last
  · intro k n global is there
    have := now E old k n global is there
    exact more k (by rw [l1]; exact this)
  · cases List.mem_singleton.mp last
    exact covers (by rw [l1]; exact fun _ _ _ _ no => absurd no (Set.notMem_empty _))

/-- The scan of a range of sections. -/
theorem sections_exact (files : Files sink look rows) {obj : bald_input_types.ObjectFile} (sound : Sound obj) (stop : Std.Usize)
    (small : stop.val ≤ 2^32) (under : ∀ si : Std.Usize, si.val < stop.val → Under (σ := σ) obj si) :
    ∀ (n : Nat) (start : Std.Usize) {s s' : S}, stop.val - start.val = n → scan_sections sink obj ⟨start,stop⟩ s = ok (.Ok (),s') →
      Scanned obj stop.val start.val (rows s,look s) (rows s',look s') ∧
        (AllCovered obj (rows s) (look s) → AllCovered obj (rows s') (look s')) := by
  intro n
  induction n with
  | zero =>
    intro start s s' left run
    have past : ¬start.val < stop.val := by omega
    unfold scan_sections scan_sections_loop at run
    rcases ScanFrames.round run with ⟨x,body,_⟩ | body
    all_goals simp only [scan_sections_loop.body,next_none _ _ past,bind_ok,uncurry] at body
    · cases ok_injective body
    · obtain rfl := (Prod.mk.inj (ControlFlow.done.inj (ok_injective body))).2
      exact ⟨.done (by omega),id⟩
  | succ n ih =>
    intro start s s' left run
    have more : start.val < stop.val := by omega
    obtain ⟨up,up_,next⟩ := next_some _ _ more
    unfold scan_sections scan_sections_loop at run
    rcases ScanFrames.round run with ⟨x,body,rest⟩ | body
    all_goals
      simp only [scan_sections_loop.body,next,bind_ok,uncurry] at body
      obtain ⟨s1,start_,body⟩ := ScanFrames.split body
      obtain ⟨⟨r,s2⟩,scan,body⟩ := ScanFrames.split body
      cases r
    · rename_i u
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at body
      obtain rfl := ControlFlow.cont.inj (ok_injective body)
      obtain ⟨r_,adds,covers⟩ := one files sound start (by omega) (under _ more) start_ scan
      obtain ⟨tail,covers'⟩ := ih up (by omega) rest
      rw [up_,r_] at tail
      exact ⟨.step more adds tail,fun now => covers' (covers now)⟩
    · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at body
      obtain ⟨_,_,body⟩ := ScanFrames.split body
      cases ok_injective body
    · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at body
      cases ok_injective body
    · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame,core.convert.FromSame.from] at body

/-- A sink that is its own tables. It shows that `Files` can hold. -/
def tables : Sink (List (Set Nat) × Findings) where
  begin := fun (r,f) => ok (r ++ [f.edges],{f with edges := ∅})
  edge := fun (r,f) e => ok (r,{f with edges := insert (GcEdgeWord.Edge.raw e) f.edges})
  referenced := fun (r,f) n => ok (r,{f with seen := insert n.val f.seen})
  collectable := fun (r,f) n => ok (r,{f with free := insert n.val f.free})
  pin := fun (r,f) n => ok (r,{f with pins := insert n.val f.pins})
  fde := fun (r,f) w => ok (r,{f with words := f.words ++ [w.val]})
  fdes := fun (r,f) ws => ok (r,{f with words := f.words ++ ws.val.map (·.val)})
  personality := fun x _ => ok x

omit [Calls σ] in
theorem tables_hold : Files tables Prod.snd Prod.fst := by
  constructor
  · constructor <;> (intro s n s' run; cases ok_injective run; rfl)
  · intro s s' run; cases ok_injective run; exact ⟨rfl,rfl⟩
  all_goals (intro r s n s' run now; cases ok_injective run; exact now)

#print axioms tables_hold
#print axioms sections_exact
end FileScan
