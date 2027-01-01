import QuietScan

/-! Two sinks that stay related under every call stay related under the scan of a file's sections. A theorem about one of them then
holds for the other. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_section_scan
namespace SinkSimulation
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] {S T R : Type}

/-- If the first computation returns, the second one does, and `q` holds between the results. -/
def Sim {A B : Type} (m : Result A) (m' : Result B) (q : A → B → Prop) : Prop := ∀ x, m = ok x → ∃ y, m' = ok y ∧ q x y

theorem Sim.ret {A B : Type} {x : A} {y : B} {q : A → B → Prop} (h : q x y) : Sim (ok x) (ok y) q := by
  intro z ran
  exact ⟨y,rfl,ok_injective ran ▸ h⟩

theorem Sim.bind {A B C D : Type} {m : Result A} {m' : Result B} {f : A → Result C} {g : B → Result D} {p : A → B → Prop} {q : C → D → Prop}
    (first : Sim m m' p) (rest : ∀ x y, p x y → Sim (f x) (g y) q) : Sim (m >>= f) (m' >>= g) q := by
  intro z ran
  obtain ⟨x,one,two⟩ := PartialLoop.bound ran
  obtain ⟨y,one',rel⟩ := first x one
  obtain ⟨w,two',last⟩ := rest x y rel z two
  exact ⟨w,by rw [one']; simpa using two',last⟩

/-- A step that both share. -/
theorem Sim.same {A C D : Type} {m : Result A} {f : A → Result C} {g : A → Result D} {q : C → D → Prop}
    (rest : ∀ x, m = ok x → Sim (f x) (g x) q) : Sim (m >>= f) (m >>= g) q := by
  intro z ran
  obtain ⟨x,one,two⟩ := PartialLoop.bound ran
  obtain ⟨w,two',last⟩ := rest x one z two
  exact ⟨w,by rw [one]; simpa using two',last⟩

/-- The rounds of two loops side by side. -/
inductive Round {A B C D : Type} (inv : A → B → Prop) (post : C → D → Prop) : ControlFlow A C → ControlFlow B D → Prop
  | more {x y} : inv x y → Round inv post (.cont x) (.cont y)
  | last {x y} : post x y → Round inv post (.done x) (.done y)

theorem Sim.loops {A B C D : Type} {body : A → Result (ControlFlow A C)} {body' : B → Result (ControlFlow B D)} (inv : A → B → Prop)
    {post : C → D → Prop} (step : ∀ x y, inv x y → Sim (body x) (body' y) (Round inv post)) {x : A} {y : B} (start : inv x y) :
    Sim (loop body x) (loop body' y) post := by
  intro z ran
  refine PartialLoop.returns (fun a => ∃ b, inv a b ∧ loop body' y = loop body' b) (fun c => ∃ d, loop body' y = ok d ∧ post c d)
    (fun a r here run => ?_) ⟨y,start,rfl⟩ ran
  obtain ⟨b,now,same⟩ := here
  obtain ⟨r',run',rel⟩ := step a b now r run
  cases rel with
  | more next => exact ⟨_,next,by rw [same,LoopRounds.more run']⟩
  | last done_ => exact ⟨_,by rw [same,LoopRounds.last run'],done_⟩

/-- Every call keeps the relation. The numbers of symbols and sections fit in 32 bits. -/
structure Sinks (a : Sink S) (b : Sink T) (rel : S → T → Prop) : Prop where
  begin_ : ∀ s t, rel s t → Sim (a.begin s) (b.begin t) rel
  edge : ∀ s t e, rel s t → Sim (a.edge s e) (b.edge t e) rel
  referenced : ∀ s t n, n.val < 2^32 → rel s t → Sim (a.referenced s n) (b.referenced t n) rel
  collectable : ∀ s t n, n.val < 2^32 → rel s t → Sim (a.collectable s n) (b.collectable t n) rel
  pin : ∀ s t n, rel s t → Sim (a.pin s n) (b.pin t n) rel
  fde : ∀ s t w, rel s t → Sim (a.fde s w) (b.fde t w) rel
  fdes : ∀ s t ws, rel s t → Sim (a.fdes s ws) (b.fdes t ws) rel
  personality : ∀ s t n, rel s t → Sim (a.personality s n) (b.personality t n) rel

variable {a : Sink S} {b : Sink T} {rel : S → T → Prop}

private theorem small (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val < 2^32 := by
  have : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp
  rw [this]; exact n.hBounds

private theorem maybe {c : Prop} [Decidable c] {m : Result S} {m' : Result T} {s : S} {t : T} (h : Sim m m' rel) (now : rel s t) :
    Sim (if c then m else ok s) (if c then m' else ok t) rel := by
  split
  · exact h
  · exact .ret now

/-- Equal parts next to related sinks. -/
def With {A : Type} (rel : S → T → Prop) (x : A × S) (y : A × T) : Prop := x.1 = y.1 ∧ rel x.2 y.2

variable (sinks : Sinks a b rel)
include sinks

/-- Noting that the file refers to a global. -/
private theorem global (k : Std.U32) {c : Prop} [Decidable c] {s : S} {t : T} (now : rel s t) :
    Sim (if c then do let i ← lift (UScalar.cast .Usize k); a.referenced s i else ok s)
      (if c then do let i ← lift (UScalar.cast .Usize k); b.referenced t i else ok t) rel :=
  maybe (.same fun _ i => by obtain rfl := ok_injective i; exact sinks.referenced _ _ _ (small k) now) now

private theorem row_sim (obj r f) {s : S} {t : T} (now : rel s t) : Sim (scan_row a obj r f s) (scan_row b obj r f t) (With rel) := by
  unfold scan_row
  refine .same fun k _ => .same fun o _ => ?_
  cases o with
  | none => exact .ret ⟨rfl,now⟩
  | some e =>
    refine .same fun x _ => ?_
    obtain ⟨new,f'⟩ := x
    cases new with
    | true =>
      exact .same fun _ i => .bind (p := rel) (by obtain rfl := ok_injective i; exact global sinks k now) fun _ _ now1 =>
        .bind (sinks.edge _ _ e now1) fun _ _ now2 => .ret ⟨rfl,now2⟩
    | false => exact .ret ⟨rfl,now⟩

private theorem rows_sim (row : Row R) (obj) (rows : Slice R) {s : S} {t : T} (now : rel s t) :
    Sim (scan_rows row a obj rows s) (scan_rows row b obj rows t) (With rel) := by
  unfold scan_rows scan_rows_loop
  refine .same fun f _ => .same fun it _ => .loops (fun x y => x.1 = y.1 ∧ rel x.2.1 y.2.1 ∧ x.2.2 = y.2.2) (fun x y here => ?_) ⟨rfl,now,rfl⟩
  obtain ⟨it,s,f,m⟩ := x
  obtain ⟨it',t,f',m'⟩ := y
  obtain ⟨rfl,here,h⟩ := here
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  unfold scan_rows_loop.body
  refine .same fun o _ => ?_
  obtain ⟨o,it⟩ := o
  cases o with
  | none => exact .ret (.last ⟨rfl,here⟩)
  | some x =>
    refine .same fun r _ => .bind (row_sim sinks _ _ _ here) fun x y next => ?_
    obtain ⟨f1,s1⟩ := x
    obtain ⟨f2,t1⟩ := y
    obtain ⟨rfl,next⟩ := next
    exact .same fun _ _ => .ret (.more ⟨rfl,next,rfl⟩)

private theorem fde_sim (row : Row R) (obj) (rows : Slice R) (from_ to_ p) {s : S} {t : T} (now : rel s t) :
    Sim (scan_fde row a obj rows from_ to_ p s) (scan_fde row b obj rows from_ to_ p t) rel := by
  unfold scan_fde
  refine .same fun _ _ => .same fun _ _ => .same fun _ _ =>
    .same fun _ _ => .same fun _ _ => .same fun _ _ => .same fun _ _ => ?_
  split
  · exact .ret now
  refine .bind (sinks.fde _ _ _ now) fun s1 t1 now1 =>
    .same fun _ _ => .bind (sinks.fde _ _ _ now1) fun s2 t2 now2 =>
    .same fun _ _ => .bind (p := rel) ?_ fun s3 t3 now3 => .bind (sinks.fdes _ _ _ now3) fun s4 t4 now4 => ?_
  · unfold scan_fde_loop0
    refine .loops (fun x y => rel x.1 y.1 ∧ x.2 = y.2) (fun x y here => ?_) ⟨now2,rfl⟩
    obtain ⟨s,i⟩ := x
    obtain ⟨t,i'⟩ := y
    obtain ⟨here,rfl⟩ := here
    unfold scan_fde_loop0.body
    dsimp only
    split
    · exact .same fun _ _ => .same fun _ _ => .same fun _ _ => .bind (sinks.fde _ _ _ here) fun _ _ next =>
        .same fun _ _ => .ret (.more ⟨next,rfl⟩)
    · exact .ret (.last here)
  · unfold scan_fde_loop1
    refine .loops (fun x y => rel x.1 y.1 ∧ x.2 = y.2) (fun x y here => ?_) ⟨now4,rfl⟩
    obtain ⟨s,i⟩ := x
    obtain ⟨t,i'⟩ := y
    obtain ⟨here,rfl⟩ := here
    unfold scan_fde_loop1.body
    dsimp only
    split
    · exact .same fun _ _ => .same fun _ _ => .same fun k _ => .same fun _ i => .bind (p := rel)
        (maybe (maybe (by obtain rfl := ok_injective i; exact sinks.referenced _ _ _ (small k) here) here) here) fun _ _ next =>
        .same fun _ _ => .ret (.more ⟨next,rfl⟩)
    · exact .ret (.last here)

private theorem cie_sim (row : Row R) (obj) (rows : Slice R) (from_ to_ offset c) {s : S} {t : T} (now : rel s t) :
    Sim (scan_cie row a obj rows from_ to_ offset c s) (scan_cie row b obj rows from_ to_ offset c t) (With rel) := by
  unfold scan_cie scan_cie_loop
  refine .loops (fun x y => x.1 = y.1 ∧ rel x.2.1 y.2.1 ∧ x.2.2 = y.2.2) (fun x y here => ?_) ⟨rfl,now,rfl⟩
  obtain ⟨c,s,i⟩ := x
  obtain ⟨c',t,i'⟩ := y
  obtain ⟨rfl,here,h⟩ := here
  dsimp only at h here
  subst h
  unfold scan_cie_loop.body
  dsimp only
  split
  · refine .same fun _ _ => .same fun _ _ => .same fun k _ => .same fun _ _ => .bind (p := With rel) ?_ fun x y next => ?_
    · split
      · exact .same fun _ _ => .bind (global sinks k here) fun _ _ next => .same fun _ _ =>
          .bind (sinks.personality _ _ _ next) fun _ _ last => .ret ⟨rfl,last⟩
      · exact .ret ⟨rfl,here⟩
    · obtain ⟨c1,s1⟩ := x
      obtain ⟨c2,t1⟩ := y
      obtain ⟨rfl,next⟩ := next
      exact .same fun _ _ => .ret (.more ⟨rfl,next,rfl⟩)
  · exact .ret (.last ⟨rfl,here⟩)

private theorem record_sim (row : Row R) (obj record) (rows : Slice R) (cursor c) {s : S} {t : T} (now : rel s t) :
    Sim (scan_record row a obj record rows cursor c s) (scan_record row b obj record rows cursor c t)
      fun x y => x.1 = y.1 ∧ With rel x.2 y.2 := by
  unfold scan_record
  refine .same fun _ _ => .same fun _ _ => .same fun _ _ => .same fun _ _ => .same fun _ _ => .same fun _ _ => ?_
  split
  · refine .same fun _ _ => .bind (cie_sim sinks row obj rows _ _ _ _ now) fun x y next => ?_
    obtain ⟨c1,s1⟩ := x
    obtain ⟨c2,t1⟩ := y
    exact .ret ⟨rfl,next⟩
  · split
    · exact .same fun _ _ => .same fun _ _ => .bind (fde_sim sinks row obj rows _ _ _ now) fun _ _ next => .ret ⟨rfl,rfl,next⟩
    · exact .ret ⟨rfl,rfl,now⟩

private theorem terminator_sim (row : Row R) (obj si offset) (rows : Slice R) (from_) {s : S} {t : T} (now : rel s t) :
    Sim (terminator_edges row a obj si offset rows from_ s) (terminator_edges row b obj si offset rows from_ t) rel := by
  unfold terminator_edges terminator_edges_loop
  refine .loops (fun x y => rel x.1 y.1 ∧ x.2 = y.2) (fun x y here => ?_) ⟨now,rfl⟩
  obtain ⟨s,p⟩ := x
  obtain ⟨t,p'⟩ := y
  obtain ⟨here,rfl⟩ := here
  obtain ⟨done_,index⟩ := p
  unfold terminator_edges_loop.body
  dsimp only
  split
  · refine .same fun _ _ => .same fun _ _ => .same fun _ _ => .same fun _ _ => ?_
    split
    · refine .same fun _ _ => .same fun _ _ => .same fun _ _ => ?_
      split
      · refine .same fun k _ => .same fun o _ => ?_
        cases o with
        | none => exact .ret (.more ⟨here,rfl⟩)
        | some e =>
          refine .same fun _ i => .bind (p := rel) (by obtain rfl := ok_injective i; exact global sinks k here) fun _ _ now1 =>
            .bind (sinks.edge _ _ e now1) fun _ _ now2 => ?_
          split
          · exact .ret (.more ⟨now2,rfl⟩)
          · exact .same fun _ _ => .bind (sinks.pin _ _ _ now2) fun _ _ last => .ret (.more ⟨last,rfl⟩)
      · exact .ret (.more ⟨here,rfl⟩)
    · exact .ret (.last here)
  · exact .ret (.last here)

private theorem records_sim (row : Row R) (obj si records) (rows : Slice R) {s : S} {t : T} (now : rel s t) :
    Sim (scan_records row a obj si records rows s) (scan_records row b obj si records rows t) rel := by
  unfold scan_records scan_records_loop
  refine .same fun _ _ => .loops (fun x y => x.1 = y.1 ∧ rel x.2.1 y.2.1 ∧ x.2.2 = y.2.2) (fun x y here => ?_) ⟨rfl,now,rfl⟩
  obtain ⟨it,s,p⟩ := x
  obtain ⟨it',t,p'⟩ := y
  obtain ⟨rfl,here,h⟩ := here
  dsimp only at h here
  subst h
  obtain ⟨cursor,c⟩ := p
  unfold scan_records_loop.body
  refine .same fun o _ => ?_
  obtain ⟨o,it⟩ := o
  cases o with
  | none => exact .ret (.last here)
  | some r =>
    cases r with
    | Err e => exact .ret (.last here)
    | Ok entry =>
      cases entry with
      | Record r =>
        refine .bind (record_sim sinks row _ _ _ _ _ here) fun x y next => ?_
        obtain ⟨i,c1,s1⟩ := x
        obtain ⟨i',c2,t1⟩ := y
        obtain ⟨rfl,rfl,next⟩ := next
        exact .ret (.more ⟨rfl,next,rfl⟩)
      | Terminator o => exact .bind (terminator_sim sinks row _ _ _ _ _ here) fun _ _ next => .ret (.last next)

private theorem start_sim [Calls σ] (obj) (si : Std.Usize) (few : si.val < 2^32) {s : S} {t : T} (now : rel s t) :
    Sim (start_section a obj si s) (start_section b obj si t) (With rel) := by
  have pins (c : bald_section_class.SectionClass) (pinned : Bool) : Sim (if pinned = true then do
        let i ← lift (UScalar.cast .U32 si)
        a.pin s i
      else do
        let b1 ← bald_section_class.features.NameFlags.binary_root obj.name_flags
        if b1 = true then do
          let b2 ← bald_section_class.SectionClass.alloc c
          if b2 = true then do
            let i ← lift (UScalar.cast .U32 si)
            a.pin s i
          else ok s
        else ok s) (if pinned = true then do
        let i ← lift (UScalar.cast .U32 si)
        b.pin t i
      else do
        let b1 ← bald_section_class.features.NameFlags.binary_root obj.name_flags
        if b1 = true then do
          let b2 ← bald_section_class.SectionClass.alloc c
          if b2 = true then do
            let i ← lift (UScalar.cast .U32 si)
            b.pin t i
          else ok t
        else ok t) rel := by
    have pin : Sim (do let i ← lift (UScalar.cast .U32 si); a.pin s i) (do let i ← lift (UScalar.cast .U32 si); b.pin t i) rel :=
      .same fun _ _ => sinks.pin _ _ _ now
    split
    · exact pin
    · exact .same fun _ _ => maybe (.same fun _ _ => maybe pin now) now
  have tail (c : bald_section_class.SectionClass) (eh sframe : Bool) {s : S} {t : T} (now : rel s t) :
      Sim (if sframe = true then ok (Walk.Nothing,s) else if eh = true then ok (Walk.Frames,s) else do
          let b1 ← bald_section_class.SectionClass.alloc c
          if b1 = true then do
            let s2 ← a.collectable s si
            ok (Walk.Rows,s2)
          else ok (Walk.Rows,s))
        (if sframe = true then ok (Walk.Nothing,t) else if eh = true then ok (Walk.Frames,t) else do
          let b1 ← bald_section_class.SectionClass.alloc c
          if b1 = true then do
            let s2 ← b.collectable t si
            ok (Walk.Rows,s2)
          else ok (Walk.Rows,t)) (With rel) := by
    split
    · exact .ret ⟨rfl,now⟩
    · split
      · exact .ret ⟨rfl,now⟩
      · refine .same fun _ _ => ?_
        split
        · exact .bind (sinks.collectable _ _ _ few now) fun _ _ last => .ret ⟨rfl,last⟩
        · exact .ret ⟨rfl,now⟩
  unfold start_section
  refine .same fun c _ => .same fun _ _ => ?_
  split
  · refine .same fun x _ => ?_
    obtain ⟨p,eh,sf⟩ := x
    exact .bind (pins c p) fun _ _ next => tail c eh sf next
  · split
    · refine .same fun _ _ => .same fun _ _ => .same fun _ _ => ?_
      split
      · refine .same fun x _ => ?_
        obtain ⟨p,eh,sf⟩ := x
        exact .bind (pins c p) fun _ _ next => tail c eh sf next
      · exact .ret ⟨rfl,now⟩
    · exact .ret ⟨rfl,now⟩

private theorem frames_sim [Calls σ] (obj si table) {s : S} {t : T} (now : rel s t) :
    Sim (scan_frames a obj si table s) (scan_frames b obj si table t) (With rel) := by
  unfold scan_frames
  refine .same fun _ _ => .same fun cf _ => ?_
  cases cf with
  | Break _ => exact .same fun _ _ => .ret ⟨rfl,now⟩
  | Continue data =>
    refine .same fun cached _ => ?_
    cases cached with
    | some _ => exact .ret ⟨rfl,now⟩
    | none =>
      refine .same fun _ _ => .same fun _ _ => .same fun early _ => ?_
      cases early with
      | some _ => exact .ret ⟨rfl,now⟩
      | none =>
        refine .same fun _ _ => .same fun x _ => .same fun _ _ => ?_
        obtain ⟨x,_⟩ := x
        cases x <;> exact .bind (records_sim sinks _ _ _ _ _ now) fun _ _ next => .ret ⟨rfl,next⟩

private theorem walk_sim [Calls σ] (obj) (si : Std.Usize) (few : si.val < 2^32) {s : S} {t : T} (now : rel s t) :
    Sim (scan_section_walk a obj si s) (scan_section_walk b obj si t) (With rel) := by
  unfold scan_section_walk
  refine .bind (start_sim sinks obj si few now) fun x y next => ?_
  obtain ⟨w,s⟩ := x
  obtain ⟨w',t⟩ := y
  obtain ⟨h,now⟩ := next
  dsimp only at h now
  subst h
  cases w with
  | Nothing => exact .ret ⟨rfl,now⟩
  | Frames =>
    refine .same fun _ _ => .same fun cf _ => ?_
    cases cf with
    | Break _ => exact .same fun _ _ => .ret ⟨rfl,now⟩
    | Continue table =>
      refine .bind (frames_sim sinks obj si table now) fun x y next => ?_
      obtain ⟨r,s⟩ := x
      obtain ⟨r',t⟩ := y
      obtain ⟨h,now⟩ := next
      dsimp only at h now
      subst h
      refine .same fun cf _ => ?_
      cases cf <;> exact .same fun _ _ => .ret ⟨rfl,now⟩
  | Rows =>
    refine .same fun _ _ => .same fun cf _ => ?_
    have scanned {R : Type} (row : Row R) (rows : Slice R) (table : bald_reloc_records.Relocations) :
        Sim (do
            let (maxima,sink2) ← scan_rows row a obj rows s
            let w ← bald_reloc_records.bounds.Walked.scanned table maxima
            ok (core.result.Result.Ok (E := anyhow.Error) (some w),sink2))
          (do
            let (maxima,sink2) ← scan_rows row b obj rows t
            let w ← bald_reloc_records.bounds.Walked.scanned table maxima
            ok (core.result.Result.Ok (E := anyhow.Error) (some w),sink2)) (With rel) := by
      refine .bind (rows_sim sinks row obj rows now) fun x y next => ?_
      obtain ⟨m,s⟩ := x
      obtain ⟨m',t⟩ := y
      obtain ⟨h,now⟩ := next
      dsimp only at h now
      subst h
      exact .same fun _ _ => .ret ⟨rfl,now⟩
    cases cf with
    | Break _ => exact .same fun _ _ => .ret ⟨rfl,now⟩
    | Continue table =>
      cases table with
      | Full rows =>
        dsimp only
        split
        · exact .ret ⟨rfl,now⟩
        · exact scanned _ rows _
      | Compact rows =>
        dsimp only
        split
        · exact .ret ⟨rfl,now⟩
        · exact scanned _ rows _

private theorem section_sim [Calls σ] (obj) (si : Std.Usize) (few : si.val < 2^32) {s : S} {t : T} (now : rel s t) :
    Sim (scan_section a obj si s) (scan_section b obj si t) (With rel) := by
  unfold scan_section
  refine .bind (walk_sim sinks obj si few now) fun x y next => ?_
  obtain ⟨r,s⟩ := x
  obtain ⟨r',t⟩ := y
  obtain ⟨h,now⟩ := next
  dsimp only at h now
  subst h
  dsimp only
  repeat first
    | exact .ret ⟨rfl,now⟩
    | (refine .same fun _ _ => ?_)
    | split

/-- The scan of a range of sections with related sinks: the same answer, and related sinks. -/
theorem sections_sim [Calls σ] (obj) (sections : core.ops.range.Range Std.Usize) (few : sections.end.val ≤ 2^32) {s : S} {t : T} (now : rel s t) :
    Sim (scan_sections a obj sections s) (scan_sections b obj sections t) (With rel) := by
  unfold scan_sections scan_sections_loop
  refine .loops (fun x y => x.1 = y.1 ∧ x.1.end = sections.end ∧ rel x.2 y.2) (fun x y here => ?_) ⟨rfl,rfl,now⟩
  obtain ⟨it,s⟩ := x
  obtain ⟨it',t⟩ := y
  obtain ⟨h,stop,now⟩ := here
  dsimp only at h stop now
  subst h
  unfold scan_sections_loop.body
  refine .same fun r next => ?_
  obtain ⟨o,it1⟩ := r
  have low : ∀ i, o = some i → i.val < sections.end.val ∧ it1.end = sections.end := by
    intro i is
    subst is
    by_cases more : it.start.val < it.end.val
    · obtain ⟨⟨o,b⟩,run,rfl,-,e⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec it more)
      rw [next] at run
      obtain ⟨h,rfl⟩ := Prod.mk.inj (ok_injective run)
      obtain rfl := Option.some.inj h
      exact ⟨stop ▸ more,e.trans stop⟩
    · simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,more] at next
  cases o with
  | none => exact .ret (.last ⟨rfl,now⟩)
  | some i =>
    obtain ⟨low,keeps⟩ := low i rfl
    refine .bind (sinks.begin_ _ _ now) fun s1 t1 now => .bind (section_sim sinks _ i (by omega) now) fun x y next => ?_
    obtain ⟨r,s⟩ := x
    obtain ⟨r',t⟩ := y
    obtain ⟨h,now⟩ := next
    dsimp only at h now
    subst h
    refine .same fun cf _ => ?_
    cases cf with
    | Continue _ => exact .ret (.more ⟨rfl,keeps,now⟩)
    | Break _ => exact .same fun _ _ => .ret (.last ⟨rfl,now⟩)

#print axioms sections_sim
end SinkSimulation
