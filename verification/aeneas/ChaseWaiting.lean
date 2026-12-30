import UnwindPass
import MarkerRefs
import PartialLoop

/-! The end of the conditional edges: a few passes, then a chase that looks up the edges of each section as it comes alive. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_unwind bald_gc_unwind.chase
open ScanFrames
namespace ChaseWaiting
set_option linter.unusedSimpArgs false

abbrev Id := bald_input_types.InputSectionId

section Settle
variable {R : Type} {rounds : Rounds R} {held : R → Set Id} {Fine Owed : R → Prop} {keeps follows : Id → Id → Prop}

/-- What a step may add: sections that the marked ones reach. -/
def Added (E : Id → Id → Prop) (s t : Set Id) : Prop := s ⊆ t ∧ ∀ n ∈ t, ∃ a ∈ s, Relation.ReflTransGen E a n

theorem Added.refl (E : Id → Id → Prop) (s : Set Id) : Added E s s := ⟨fun _ h => h,fun n h => ⟨n,h,.refl⟩⟩

theorem Added.trans {E : Id → Id → Prop} {s t u : Set Id} (x : Added E s t) (y : Added E t u) : Added E s u :=
  ⟨x.1.trans y.1,fun n hn => by
    obtain ⟨a,ha,path⟩ := y.2 n hn
    obtain ⟨b,hb,first⟩ := x.2 a ha
    exact ⟨b,hb,first.trans path⟩⟩

/-- Nothing is left to mark along these edges. -/
def Closed (E : Id → Id → Prop) (s : Set Id) : Prop := ∀ a b, E a b → a ∈ s → b ∈ s

/-- A set that is closed and was only added to is the closure of the first one. -/
theorem Added.closure {E : Id → Id → Prop} {s t : Set Id} (added : Added E s t) (closed : Closed E t) :
    t = {n | ∃ a ∈ s, Relation.ReflTransGen E a n} := by
  ext n
  refine ⟨added.2 n,?_⟩
  rintro ⟨a,ha,path⟩
  induction path with
  | refl => exact added.1 ha
  | tail _ edge ih => exact closed _ _ edge ih

/-- What the steps of the fixpoint do. `Fine` is what they need of their tables and keep. `Owed` says that the worklist has every section whose ordinary edges are still to
follow. -/
structure Steps (rounds : Rounds R) (held : R → Set Id) (Fine Owed : R → Prop) (keeps follows : Id → Id → Prop) : Prop where
  pass : ∀ r b r', rounds.pass r = ok (b,r') → Fine r → Closed follows (held r) → Fine r' ∧
    Added (fun a b => keeps a b ∨ follows a b) (held r) (held r') ∧ Owed r' ∧ (b = false → held r' = held r ∧ Closed keeps (held r))
  drain : ∀ r r', rounds.drain r = ok r' → Fine r → Owed r → Fine r' ∧
    Added (fun a b => keeps a b ∨ follows a b) (held r) (held r') ∧ Closed follows (held r')
  finish : ∀ r r', rounds.finish r = ok r' → Fine r → Closed follows (held r) →
    Added (fun a b => keeps a b ∨ follows a b) (held r) (held r') ∧ Closed (fun a b => keeps a b ∨ follows a b) (held r')

/-- From a drained worklist, the fixpoint marks exactly what the marked sections reach along both kinds of edges. -/
theorem settle_exact (steps : Steps rounds held Fine Owed keeps follows) {r r' : R} (fine : Fine r) (drained : Closed follows (held r))
    (run : settle rounds r = ok r') :
    held r' = {n | ∃ a ∈ held r, Relation.ReflTransGen (fun a b => keeps a b ∨ follows a b) a n} := by
  suffices ∀ (n : Nat) (scans : Std.Usize) (r : R), 8 - scans.val = n → Fine r → Closed follows (held r) →
      loop (fun (x : R × Std.Usize) => settle_loop.body rounds x.1 x.2) (r,scans) = ok r' →
      Added (fun a b => keeps a b ∨ follows a b) (held r) (held r') ∧ Closed (fun a b => keeps a b ∨ follows a b) (held r') by
    obtain ⟨added,closed⟩ := this _ 0#usize r rfl fine drained run
    exact added.closure closed
  intro n
  induction n with
  | zero =>
    intro scans r left fine drained run
    have over : ¬scans.val < 8 := by omega
    rcases round run with ⟨x,body,rest⟩ | body
    all_goals simp only [settle_loop.body,SCANS,UScalar.lt_equiv] at body
    · rw [ite_eq_right (by simpa using over)] at body
      obtain ⟨_,_,body⟩ := split body
      cases ok_injective body
    · rw [ite_eq_right (by simpa using over)] at body
      obtain ⟨r1,last,body⟩ := split body
      obtain rfl := ControlFlow.done.inj (ok_injective body)
      exact steps.finish _ _ last fine drained
  | succ n ih =>
    intro scans r left fine drained run
    have more : scans.val < 8 := by omega
    obtain ⟨up,plus,wrap,up_⟩ := next_ scans (by scalar_tac)
    rcases round run with ⟨x,body,rest⟩ | body
    all_goals
      simp only [settle_loop.body,SCANS,UScalar.lt_equiv] at body
      rw [ite_eq_left (by simpa using more)] at body
      obtain ⟨⟨b,r1⟩,pass,body⟩ := split body
      obtain ⟨fine1,added,owed,quiet⟩ := steps.pass _ _ _ pass fine drained
    · cases b with
      | false => cases ok_injective body
      | true =>
        simp only [uncurry,ite_true] at body
        obtain ⟨r2,drain,body⟩ := split body
        simp only [plus,wrap,lift,bind_ok] at body
        obtain rfl := ControlFlow.cont.inj (ok_injective body)
        obtain ⟨fine2,added2,drained2⟩ := steps.drain _ _ drain fine1 owed
        obtain ⟨added3,closed⟩ := ih up r2 (by omega) fine2 drained2 rest
        exact ⟨(added.trans added2).trans added3,closed⟩
    · cases b with
      | true =>
        simp only [uncurry,ite_true] at body
        obtain ⟨r2,drain,body⟩ := split body
        simp only [plus,wrap,lift,bind_ok] at body
        cases ok_injective body
      | false =>
        simp only [uncurry,Bool.false_eq_true,ite_false] at body
        obtain rfl := ControlFlow.done.inj (ok_injective body)
        obtain ⟨same,closed⟩ := quiet rfl
        refine ⟨added,?_⟩
        rw [same]
        rintro a b (h | h) ha
        · exact closed a b h ha
        · exact drained a b h ha
end Settle

section Chase
variable {M : Type} {marks : Marks M} {held : M → Set Id} {follows : Id → Id → Prop}

/-- What marking along the edges `E a` does to the marks and the worklist: each newly marked section is on the list. -/
structure Grew (held : M → Set Id) (E : Id → Prop) (m m' : M) (w w' : List Id) : Prop where
  keeps : held m ⊆ held m'
  old : ∀ n ∈ w, n ∈ w'
  new : ∀ n ∈ w', n ∈ w ∨ n ∈ held m' ∧ n ∉ held m
  owed : ∀ n ∈ held m', n ∈ held m ∨ E n ∧ n ∈ w'

theorem Grew.refl (E : Id → Prop) (m : M) (w : List Id) : Grew held E m m w w :=
  ⟨fun _ h => h,fun _ h => h,fun _ h => .inl h,fun _ h => .inl h⟩

theorem Grew.trans {E : Id → Prop} {a b c : M} {u v w : List Id} (x : Grew held E a b u v) (y : Grew held E b c v w) : Grew held E a c u w :=
  ⟨x.keeps.trans y.keeps,fun n h => y.old n (x.old n h),fun n h => by
    rcases y.new n h with h | ⟨h,no⟩
    · rcases x.new n h with h | ⟨h,no⟩
      · exact .inl h
      · exact .inr ⟨y.keeps h,no⟩
    · exact .inr ⟨h,fun yes => no (x.keeps yes)⟩,fun n h => by
    rcases y.owed n h with h | h
    · rcases x.owed n h with h | ⟨e,h⟩
      · exact .inl h
      · exact .inr ⟨e,y.old n h⟩
    · exact .inr h⟩

theorem Grew.widen {E F : Id → Prop} {a b : M} {u v : List Id} (x : Grew held E a b u v) (sub : ∀ n, E n → F n) : Grew held F a b u v :=
  ⟨x.keeps,x.old,x.new,fun n h => (x.owed n h).imp_right fun h => ⟨sub n h.1,h.2⟩⟩

/-- What the caller does to the marks. `expand` marks what a section refers to, and lists what it newly marks. -/
structure Marking (marks : Marks M) (held : M → Set Id) (follows : Id → Id → Prop) : Prop where
  mark : ∀ m a b new m', marks.mark m a b = ok (new,m') → (new = true ↔ b ∉ held m) ∧ held m' = insert b (held m)
  expand : ∀ m a w m' w', marks.expand m a w = ok (m',w') → Grew held (follows a) m m' w.val w'.val ∧ ∀ n, follows a n → n ∈ held m'

private theorem pushed (w : alloc.vec.Vec Id) (t : Id) {w' : alloc.vec.Vec Id} (run : alloc.vec.Vec.push w t = ok w') : w'.val = w.val ++ [t] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · rw [← ok_injective run]; simp
  · simp at run

theorem mark_all_exact (c : Marking marks held follows) (a : Id) (ts : Slice Id) (E : Id → Prop) (all : ∀ t ∈ ts.val, E t)
    {w w' : alloc.vec.Vec Id} {m m' : M} (run : mark_all marks a ts w m = ok (w',m')) :
    Grew held E m m' w.val w'.val ∧ ∀ t ∈ ts.val, t ∈ held m' := by
  simp only [mark_all,bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,mark_all_loop] at run
  suffices ∀ (rest : List Id) (i : Nat) (w : alloc.vec.Vec Id) (m : M), ts.val.drop i = rest → (∀ t ∈ rest, E t) →
      loop (fun (x : core.slice.iter.Iter Id × alloc.vec.Vec Id × M) => mark_all_loop.body marks a x.1 x.2.1 x.2.2) (⟨ts,i⟩,w,m) = ok (w',m') →
      Grew held E m m' w.val w'.val ∧ ∀ t ∈ rest, t ∈ held m' from this ts.val 0 w m rfl all run
  intro rest
  induction rest with
  | nil =>
    intro i w m at_ _ run
    rw [LoopRounds.last (by simp only [mark_all_loop.body,LoopRounds.noItem ts i at_,bind_ok,uncurry]; rfl)] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
    exact ⟨.refl E m w.val,by simp⟩
  | cons t rest ih =>
    intro i w m at_ all run
    obtain ⟨next,at_,-⟩ := LoopRounds.item ts i _ _ at_
    rcases round run with ⟨x,body,go⟩ | body
    all_goals
      simp only [mark_all_loop.body,next,bind_ok,uncurry] at body
      obtain ⟨⟨new,m1⟩,mark,body⟩ := split body
      obtain ⟨fresh,set_⟩ := c.mark _ _ _ _ _ mark
    · cases new with
      | true =>
        simp only [uncurry,ite_true] at body
        obtain ⟨w1,push,body⟩ := split body
        obtain rfl := ControlFlow.cont.inj (ok_injective body)
        have step : Grew held E m m1 w.val w1.val := by
          rw [pushed w t push]
          refine ⟨by rw [set_]; exact Set.subset_insert _ _,by simp +contextual,?_,?_⟩
          · intro n h
            rcases List.mem_append.mp h with h | h
            · exact .inl h
            · obtain rfl := List.mem_singleton.mp h
              exact .inr ⟨by rw [set_]; exact .inl rfl,fresh.mp rfl⟩
          · rw [set_]
            rintro n (rfl | h)
            · exact .inr ⟨all _ List.mem_cons_self,by simp⟩
            · exact .inl h
        obtain ⟨rest_,marked⟩ := ih (i+1) w1 m1 at_ (fun t h => all t (List.mem_cons_of_mem _ h)) go
        refine ⟨step.trans rest_,fun u h => ?_⟩
        rcases List.mem_cons.mp h with rfl | h
        · exact rest_.keeps (by rw [set_]; exact .inl rfl)
        · exact marked u h
      | false =>
        simp only [uncurry,Bool.false_eq_true,ite_false] at body
        obtain rfl := ControlFlow.cont.inj (ok_injective body)
        have there : t ∈ held m := by by_contra no; simpa using fresh.mpr no
        have same : held m1 = held m := by rw [set_]; exact Set.insert_eq_of_mem there
        have step : Grew held E m m1 w.val w.val := ⟨same.symm.subset,fun _ h => h,fun _ h => .inl h,fun _ h => .inl (same ▸ h)⟩
        obtain ⟨rest_,marked⟩ := ih (i+1) w m1 at_ (fun t h => all t (List.mem_cons_of_mem _ h)) go
        refine ⟨step.trans rest_,fun u h => ?_⟩
        rcases List.mem_cons.mp h with rfl | h
        · exact rest_.keeps (by rw [same]; exact there)
        · exact marked u h
    · cases new with
      | true =>
        simp only [uncurry,ite_true] at body
        obtain ⟨w1,push,body⟩ := split body
        cases ok_injective body
      | false =>
        simp only [uncurry,Bool.false_eq_true,ite_false] at body
        cases ok_injective body

/-- Records that share the start of a range have the same range. -/
def Shared (groups : List ArmedFdeGroup) (shared : Nat) : Prop :=
  ∀ g G g' G' f f', shared ≤ g → shared ≤ g' → groups[g]? = some G → groups[g']? = some G' → f ∈ G.fdes.val → f' ∈ G'.fdes.val →
    f.lsda_start.val = f'.lsda_start.val → f.lsda_len.val ≠ 0 → ∀ t ∈ UnwindPass.of G' f', t ∈ UnwindPass.of G f

/-- The claimed ranges are marked. -/
def Claimed (groups : List ArmedFdeGroup) (shared : Nat) (done_ : List Bool) (s : Set Id) : Prop :=
  ∀ g G f, shared ≤ g → groups[g]? = some G → f ∈ G.fdes.val → done_[f.lsda_start.val]? = some true → ∀ t ∈ UnwindPass.of G f, t ∈ s

theorem follow_exact (c : Marking marks held follows) (groups : List ArmedFdeGroup) (shared : Nat) (same : Shared groups shared)
    (g : Nat) (G : ArmedFdeGroup) (here : groups[g]? = some G) (fits : UnwindPass.Fits G) (index : Std.Usize) (f : Fde)
    (at_ : G.fdes.val[index.val]? = some f) (b : Bool) (is : b = true ↔ shared ≤ g) (a : Id) {d d' : Slice Bool} {w w' : alloc.vec.Vec Id}
    {m m' : M} (claims : Claimed groups shared d.val (held m)) (run : follow marks G index b a d w m = ok (d',w',m')) :
    Grew held (· ∈ UnwindPass.of G f) m m' w.val w'.val ∧ (∀ t ∈ UnwindPass.of G f, t ∈ held m') ∧ Claimed groups shared d'.val (held m') := by
  have mem : f ∈ G.fdes.val := List.mem_of_getElem? at_
  have record : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Fde) G.fdes index = ok f := by
    simp only [alloc.vec.Vec.index,core.slice.index.Usize.index]
    unfold Slice.index_usize
    simp [show G.fdes.slice.val = G.fdes.val from rfl,at_]
  obtain ⟨ts,list,are⟩ := UnwindPass.dependents_exact G f (fits f mem)
  unfold follow at run
  simp only [record,bind_ok,list] at run
  have marked {d1 : Slice Bool} (run : (do
        let (w1,m1) ← mark_all marks a ts w m
        ok (d1,w1,m1)) = ok (d',w',m')) :
      d1 = d' ∧ Grew held (· ∈ UnwindPass.of G f) m m' w.val w'.val ∧ ∀ t ∈ UnwindPass.of G f, t ∈ held m' := by
    obtain ⟨⟨w1,m1⟩,go,run⟩ := split run
    simp only [uncurry,ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    obtain ⟨grew,all⟩ := mark_all_exact c a ts (· ∈ UnwindPass.of G f) (fun t h => are ▸ h) go
    exact ⟨rfl,grew,fun t h => all t (are ▸ h)⟩
  cases b with
  | false =>
    simp only [uncurry,Bool.false_eq_true,ite_false] at run
    obtain ⟨rfl,grew,all⟩ := marked run
    exact ⟨grew,all,fun g G f h1 h2 h3 h4 t h5 => grew.keeps (claims g G f h1 h2 h3 h4 t h5)⟩
  | true =>
    have late := is.mp rfl
    simp only [uncurry,ite_true] at run
    obtain ⟨⟨known,d1⟩,claim,run⟩ := split run
    simp only [uncurry] at run
    unfold claimed at claim
    by_cases none_ : f.lsda_len = 0#u32
    · simp only [none_,ite_true,ok.injEq,Prod.mk.injEq] at claim
      obtain ⟨rfl,rfl⟩ := claim
      simp only [uncurry,ite_true,ok.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      exact ⟨.refl _ _ _,by simp [UnwindPass.of,none_],claims⟩
    · have some_ : f.lsda_len.val ≠ 0 := fun h => none_ (UScalar.eq_of_val_eq (by simpa using h))
      simp only [none_,ite_false,lift,bind_ok] at claim
      obtain ⟨before,read_,claim⟩ := split claim
      obtain ⟨d2,write_,claim⟩ := split claim
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective claim)
      have wide : (UScalar.cast .Usize f.lsda_start : Std.Usize).val = f.lsda_start.val := by simp
      have was := indexed read_
      rw [wide] at was
      have now : d2.val = d.val.set f.lsda_start.val true := by
        unfold Slice.update at write_
        split at write_
        · simp at write_
        · rw [← ok_injective write_]; simp
      cases before with
      | true =>
        simp only [uncurry,ite_true,ok.injEq,Prod.mk.injEq] at run
        obtain ⟨rfl,rfl,rfl⟩ := run
        have still : d2.val = d.val := by
          rw [now]
          exact List.ext_getElem? fun j => by
            by_cases e : f.lsda_start.val = j
            · subst e
              obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp was
              rw [List.getElem?_set_self lt,was]
            · rw [List.getElem?_set_ne e]
        exact ⟨.refl _ _ _,claims g G f late here mem was,by rw [still]; exact claims⟩
      | false =>
        simp only [uncurry,Bool.false_eq_true,ite_false] at run
        obtain ⟨rfl,grew,all⟩ := marked run
        refine ⟨grew,all,fun g' G' f' h1 h2 h3 h4 t h5 => ?_⟩
        by_cases e : f.lsda_start.val = f'.lsda_start.val
        · exact all t (same g G g' G' f f' late h1 here h2 mem h3 e some_ t h5)
        · rw [now,List.getElem?_set_ne e] at h4
          exact grew.keeps (claims g' G' f' h1 h2 h3 h4 t h5)
/-- The place of a section in the order of files and sections. -/
def key (s : Id) : Nat := UScalar.val (ty := .U32) s.file * 2^32 + UScalar.val (ty := .U32) s.section

theorem key_inj {a b : Id} (h : key a = key b) : a = b := by
  obtain ⟨f,s⟩ := a
  obtain ⟨g,t⟩ := b
  change Std.U32 at f s g t
  have := s.hBounds; have := t.hBounds
  simp only [key,UScalarTy.numBits] at *
  have : f.val = g.val ∧ s.val = t.val := by omega
  rw [UScalar.eq_of_val_eq this.1,UScalar.eq_of_val_eq this.2]

private theorem less_exact (a b : Id) : core.cmp.PartialOrd.lt.trait_default
    bald_input_types.InputSectionId.Insts.CoreCmpPartialOrdInputSectionId a b = ok (decide (key a < key b)) := by
  have cmp_ : bald_input_types.InputSectionId.Insts.CoreCmpOrd.cmp a b = ok (compare (key a) (key b)) := by
    obtain ⟨f,s⟩ := a
    obtain ⟨g,t⟩ := b
    change Std.U32 at f s g t
    have := s.hBounds; have := t.hBounds
    simp only [UScalarTy.numBits] at *
    have order (x y : Std.U32) : core.cmp.impls.OrdU32.cmp x y = compare x.val y.val := rfl
    unfold key
    simp only [bald_input_types.InputSectionId.Insts.CoreCmpOrd.cmp,bald_input_types.FileId.Insts.CoreCmpOrd.cmp,
      bald_input_types.SectionId.Insts.CoreCmpOrd.cmp,order,bind_ok]
    rcases Nat.lt_trichotomy f.val g.val with h | h | h
    · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (show f.val * 2^32 + s.val < g.val * 2^32 + t.val by omega)]
    · rw [Nat.compare_eq_eq.mpr h,h]
      rcases Nat.lt_trichotomy s.val t.val with h' | h' | h'
      · rw [Nat.compare_eq_lt.mpr h',Nat.compare_eq_lt.mpr (by omega)]
      · rw [Nat.compare_eq_eq.mpr h',Nat.compare_eq_eq.mpr (by omega)]
      · rw [Nat.compare_eq_gt.mpr h',Nat.compare_eq_gt.mpr (by omega)]
    · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (show g.val * 2^32 + t.val < f.val * 2^32 + s.val by omega)]
  have partial_ : bald_input_types.InputSectionId.Insts.CoreCmpPartialOrdInputSectionId.partial_cmp a b = ok (some (compare (key a) (key b))) := by
    rw [bald_input_types.InputSectionId.Insts.CoreCmpPartialOrdInputSectionId.partial_cmp,cmp_]; simp
  rw [core.cmp.PartialOrd.lt.trait_default,core.cmp.PartialOrd.lt.default,core.cmp.PartialOrd.lt_body]
  refine (Straight.pass partial_ _).trans ?_
  rcases Nat.lt_trichotomy (key a) (key b) with h | h | h
  · simp [Nat.compare_eq_lt.mpr h,h]
  · simp [Nat.compare_eq_eq.mpr h,h]
  · simp [Nat.compare_eq_gt.mpr h,Nat.not_lt_of_gt h]

/-- A row of `waiting` by its numbers. -/
abbrev Row := Id × Std.U32 × Std.U32

private theorem search_exact (rank : Id → Nat) (less : ∀ a b, core.cmp.PartialOrd.lt.trait_default
    bald_input_types.InputSectionId.Insts.CoreCmpPartialOrdInputSectionId a b = ok (decide (rank a < rank b))) (waiting : Slice Row) (sorted : (waiting.val.map (rank ·.1)).Pairwise (· ≤ ·)) (a : Id) {i : Std.Usize}
    (run : first_waiting waiting a = ok i) :
    (∀ j r, waiting.val[j]? = some r → j < i.val → rank r.1 < rank a) ∧ ∀ j r, waiting.val[j]? = some r → i.val ≤ j → rank a ≤ rank r.1 := by
  have length : (waiting.val.map (rank ·.1)).length = waiting.val.length := List.length_map _
  have size : (Slice.len waiting).val = waiting.val.length := by simp
  have at_ (j : Nat) (r : Row) (h : waiting.val[j]? = some r) : ∃ lt : j < (waiting.val.map (rank ·.1)).length, (waiting.val.map (rank ·.1))[j] = rank r.1 := by
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨by omega,by simp [is]⟩
  unfold first_waiting first_waiting_loop at run
  obtain ⟨-,low,high⟩ := MarkerRefs.bisect (waiting.val.map (rank ·.1)) sorted (rank a) (by rw [length]; exact waiting.property) _ (by
      intro low high no
      simp only [first_waiting_loop.body,UScalar.lt_equiv,no,ite_false]) (by
      intro low high mid up inside more mv uv
      have inside' : mid.val < waiting.val.length := by omega
      obtain ⟨d,minus,wrapm,dv⟩ := Straight.minusSize high low (by omega)
      obtain ⟨e,halved,ev⟩ := MarkerRefs.half d
      obtain ⟨mid',plus,wrapp,mv'⟩ := Straight.plusSize low e (by have := high.hBounds; scalar_tac)
      obtain rfl : mid' = mid := UScalar.eq_of_val_eq (by omega)
      obtain ⟨up',plus1,wrap1,uv'⟩ := next_ mid' (by have := waiting.property; omega)
      obtain rfl : up' = up := UScalar.eq_of_val_eq (by omega)
      have row : Slice.index_usize waiting mid' = ok waiting.val[mid'.val] := SymbolEdge.read _ _ inside'
      have there : (waiting.val.map (rank ·.1))[mid'.val] = rank waiting.val[mid'.val].1 := List.getElem_map _
      rw [there]
      generalize waiting.val[mid'.val] = r at row ⊢
      simp only [first_waiting_loop.body,UScalar.lt_equiv,more,ite_true,minus,wrapm,halved,plus,wrapp,row,plus1,wrap1,lift,bind_ok,
        uncurry,less,decide_eq_true_eq]
      split <;> rfl) _ 0#usize (Slice.len waiting) i rfl (by simp) (by omega) (by simp) (by omega) run
  refine ⟨fun j r h lt => ?_,fun j r h le => ?_⟩
  · obtain ⟨inside,is⟩ := at_ j r h
    exact is ▸ low j inside lt
  · obtain ⟨inside,is⟩ := at_ j r h
    exact is ▸ high j inside le

theorem first_waiting_exact (waiting : Slice Row) (sorted : (waiting.val.map (key ·.1)).Pairwise (· ≤ ·)) (a : Id) {i : Std.Usize}
    (run : first_waiting waiting a = ok i) :
    (∀ j r, waiting.val[j]? = some r → j < i.val → key r.1 < key a) ∧ ∀ j r, waiting.val[j]? = some r → i.val ≤ j → key a ≤ key r.1 :=
  search_exact key less_exact waiting sorted a run

/-- The record that a row of `waiting` stands for. -/
def Record (groups : List ArmedFdeGroup) (r : Row) (G : ArmedFdeGroup) (f : Fde) : Prop :=
  groups[r.2.1.val]? = some G ∧ G.fdes.val[r.2.2.val]? = some f ∧ f.func = r.1

/-- What the tables of the chase hold. -/
structure Table (groups : List ArmedFdeGroup) (shared : Nat) (waiting : List Row) : Prop where
  fits : ∀ G ∈ groups, UnwindPass.Fits G
  same : Shared groups shared
  sorted : (waiting.map (key ·.1)).Pairwise (· ≤ ·)
  rows : ∀ r ∈ waiting, ∃ G f, Record groups r G f

/-- `a` keeps `b` alive, by a record of one of the groups. -/
def Kept (groups : List ArmedFdeGroup) (a b : Id) : Prop := ∃ G ∈ groups, UnwindPass.Keeps G a b

/-- The rows of one section, from the first on. -/
private theorem rows_exact (c : Marking marks held follows) (groups : Slice ArmedFdeGroup) (shared : Std.Usize) (waiting : Slice Row)
    (table : Table groups.val shared.val waiting.val) (a : Id) : ∀ (n : Nat) (at_ : Std.Usize) (d d' : Slice Bool) (w w' : alloc.vec.Vec Id) (m m' : M),
      waiting.val.length - at_.val = n → (∀ j r, waiting.val[j]? = some r → at_.val ≤ j → key a ≤ key r.1) →
      Claimed groups.val shared.val d.val (held m) →
      chase_waiting_loop0_loop0 marks groups shared waiting d w m a at_ = ok (d',w',m') →
      Grew held (Kept groups.val a) m m' w.val w'.val ∧ Claimed groups.val shared.val d'.val (held m') ∧
        ∀ j r G f, at_.val ≤ j → waiting.val[j]? = some r → r.1 = a → Record groups.val r G f → ∀ t ∈ UnwindPass.of G f, t ∈ held m' := by
  have size : (Slice.len waiting).val = waiting.val.length := by simp
  have limit := waiting.property
  intro n
  induction n with
  | zero =>
    intro at_ d d' w w' m m' left _ claims run
    have past : ¬at_.val < waiting.val.length := by omega
    unfold chase_waiting_loop0_loop0 at run
    rcases round run with ⟨x,body,rest⟩ | body
    · simp [chase_waiting_loop0_loop0.body,UScalar.lt_equiv,size,past] at body
    · simp only [chase_waiting_loop0_loop0.body,UScalar.lt_equiv,size,past,ite_false] at body
      have body := ControlFlow.done.inj (ok_injective body)
      simp only [Prod.mk.injEq] at body
      obtain ⟨rfl,rfl,rfl⟩ := body
      refine ⟨.refl _ _ _,claims,fun j r G f le h => ?_⟩
      rw [List.getElem?_eq_none (by omega)] at h
      cases h
  | succ n ih =>
    intro at_ d d' w w' m m' left above claims run
    have more : at_.val < waiting.val.length := by omega
    have there := List.getElem?_eq_getElem more
    have row : Slice.index_usize waiting at_ = ok waiting.val[at_.val] := SymbolEdge.read _ _ more
    generalize waiting.val[at_.val] = r at there row
    obtain ⟨f_,g_,i_⟩ := r
    obtain ⟨up,plus,wrap,up_⟩ := next_ at_ (by omega)
    have equal (b : Bool) (h : bald_input_types.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq f_ a = ok b) : b = true ↔ f_ = a := by
      obtain ⟨x,y⟩ := f_
      obtain ⟨z,u⟩ := a
      simp only [bald_input_types.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq,bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,
        bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId.eq,bind_ok] at h
      split at h <;> (have h := ok_injective h; simp_all [eq_comm])
    unfold chase_waiting_loop0_loop0 at run
    -- The last row is the first of another section.
    have stop (no : f_ ≠ a) : ∀ j r, at_.val ≤ j → waiting.val[j]? = some r → r.1 ≠ a := by
      intro j r le h is
      have low := above at_.val _ there (le_refl _)
      have order : key f_ ≤ key r.1 := by
        obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp h
        obtain ⟨lt',eq'⟩ := List.getElem?_eq_some_iff.mp there
        rcases Nat.lt_or_eq_of_le le with less | rfl
        · have := List.pairwise_iff_getElem.mp table.sorted at_.val j (by simpa using lt') (by simpa using lt) less
          simpa [eq,eq'] using this
        · rw [eq'] at eq; rw [← eq]
      exact no (key_inj (by rw [is] at order; exact Nat.le_antisymm order low))
    rcases round run with ⟨x,body,rest⟩ | body
    all_goals
      simp only [chase_waiting_loop0_loop0.body,UScalar.lt_equiv,size,more,ite_true,row,bind_ok,uncurry] at body
      obtain ⟨b,eq,body⟩ := split body
      have is := equal b eq
    · cases b with
      | false => simp only [Bool.false_eq_true,ite_false] at body; cases ok_injective body
      | true =>
        obtain rfl := is.mp rfl
        simp only [ite_true,lift,bind_ok] at body
        obtain ⟨G,group,body⟩ := split body
        obtain ⟨⟨d1,w1,m1⟩,step,body⟩ := split body
        simp only [uncurry,plus,wrap,bind_ok] at body
        obtain rfl := ControlFlow.cont.inj (ok_injective body)
        have wide (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp
        have group := indexed group
        rw [wide] at group
        obtain ⟨G',f,rec1,rec2,rec3⟩ := table.rows _ (List.mem_of_getElem? there)
        obtain rfl : G' = G := Option.some.inj (rec1.symm.trans group)
        obtain ⟨grew,all,claims1⟩ := follow_exact c groups.val shared.val table.same g_.val G' group (table.fits _ (List.mem_of_getElem? group))
          _ f (by rw [wide]; exact rec2) _ (by simp [UScalar.le_equiv]) f_ claims step
        have first : Grew held (Kept groups.val f_) m m1 w.val w1.val :=
          grew.widen fun n h => ⟨G',List.mem_of_getElem? group,f,List.mem_of_getElem? rec2,rec3,h⟩
        obtain ⟨grew2,claims2,done2⟩ := ih up d1 d' w1 w' m1 m' (by omega) (fun j r h le => above j r h (by omega)) claims1 rest
        refine ⟨first.trans grew2,claims2,fun j r H h le at' own record t mem => ?_⟩
        rcases Nat.lt_or_eq_of_le le with less | rfl
        · exact done2 j r H h (by omega) at' own record t mem
        · rw [there] at at'
          obtain rfl := Option.some.inj at'
          obtain rfl : G' = H := Option.some.inj (rec1.symm.trans record.1)
          obtain rfl : f = h := Option.some.inj (rec2.symm.trans record.2.1)
          exact grew2.keeps (all t mem)
    · cases b with
      | true =>
        simp only [ite_true,lift,bind_ok] at body
        obtain ⟨G,group,body⟩ := split body
        obtain ⟨⟨d1,w1,m1⟩,step,body⟩ := split body
        simp only [uncurry,plus,wrap,bind_ok] at body
        cases ok_injective body
      | false =>
        simp only [Bool.false_eq_true,ite_false] at body
        have body := ControlFlow.done.inj (ok_injective body)
        simp only [Prod.mk.injEq] at body
        obtain ⟨rfl,rfl,rfl⟩ := body
        exact ⟨.refl _ _ _,claims,fun j r G f le h own => absurd own (stop (fun e => by simpa using is.mpr e) j r le h)⟩

private theorem popped (w : alloc.vec.Vec Id) {o : Option Id} {w' : alloc.vec.Vec Id} (run : alloc.vec.Vec.pop w = ok (o,w')) :
    (o = none ∧ w.val = []) ∨ ∃ a, o = some a ∧ w.val = w'.val ++ [a] := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
  rcases List.eq_nil_or_concat w.val with h | ⟨init,a,h⟩
  · exact .inl ⟨by simp [h],h⟩
  · rw [List.concat_eq_append] at h
    exact .inr ⟨a,by simp [h],by simp [h]⟩

/-- Where the chase stands: the listed sections are marked, and each marked one is on the list or has no edge left to
follow. The table has every record of a section that is on the list or not marked yet. -/
structure Stand (held : M → Set Id) (follows : Id → Id → Prop) (groups : List ArmedFdeGroup) (shared : Nat) (waiting : List Row)
    (w : List Id) (d : List Bool) (m : M) : Prop where
  listed : ∀ a ∈ w, a ∈ held m
  followed : ∀ a ∈ held m, a ∈ w ∨ ∀ n, Kept groups a n ∨ follows a n → n ∈ held m
  waits : ∀ G ∈ groups, ∀ f ∈ G.fdes.val, f.func ∈ w ∨ f.func ∉ held m → ∃ r ∈ waiting, Record groups r G f
  claims : Claimed groups shared d (held m)

/-- The chase marks exactly what the marked sections reach along both kinds of edges. -/
theorem chase_exact (c : Marking marks held follows) (groups : Slice ArmedFdeGroup) (shared : Std.Usize) (waiting : Slice Row)
    (table : Table groups.val shared.val waiting.val) {d d' : Slice Bool} {w w' : alloc.vec.Vec Id} {m m' : M}
    (stand : Stand held follows groups.val shared.val waiting.val w.val d.val m)
    (run : chase_waiting marks groups shared waiting d w m = ok (d',w',m')) :
    held m' = {n | ∃ a ∈ held m, Relation.ReflTransGen (fun a b => Kept groups.val a b ∨ follows a b) a n} := by
  unfold chase_waiting chase_waiting_loop0 at run
  have last := PartialLoop.returns
    (inv := fun x : alloc.vec.Vec Id × Slice Bool × M => Stand held follows groups.val shared.val waiting.val x.1.val x.2.1.val x.2.2 ∧
      Added (fun a b => Kept groups.val a b ∨ follows a b) (held m) (held x.2.2))
    (post := fun y : Slice Bool × alloc.vec.Vec Id × M => Added (fun a b => Kept groups.val a b ∨ follows a b) (held m) (held y.2.2) ∧
      Closed (fun a b => Kept groups.val a b ∨ follows a b) (held y.2.2)) ?_ ⟨stand,.refl _ _⟩ run
  · exact last.1.closure last.2
  clear run stand
  rintro ⟨w,d,m1⟩ r ⟨stand,added⟩ first_
  simp only [chase_waiting_loop0.body] at first_
  obtain ⟨⟨o,w1⟩,pop,body⟩ := split first_
  clear first_
  simp only [uncurry] at body
  rcases popped w pop with ⟨rfl,empty⟩ | ⟨a,rfl,cut⟩
  · obtain rfl := ok_injective body
    refine ⟨added,fun a b edge ha => ?_⟩
    rcases stand.followed a ha with h | h
    · simp only [empty,List.not_mem_nil] at h
    · exact h b edge
  · simp only at body
    obtain ⟨⟨m2,w2⟩,expand,body⟩ := split body
    simp only [uncurry] at body
    obtain ⟨i,first,body⟩ := split body
    obtain ⟨⟨d3,w3,m3⟩,rows,body⟩ := split body
    simp only [uncurry] at body
    obtain rfl := ok_injective body
    dsimp only
    obtain ⟨grew,direct⟩ := c.expand _ _ _ _ _ expand
    obtain ⟨before,after⟩ := first_waiting_exact waiting table.sorted a first
    obtain ⟨grew2,claims,done_⟩ := rows_exact c groups shared waiting table a _ i _ _ _ _ _ _ rfl after
      (fun g G f h1 h2 h3 h4 t h5 => grew.keeps (stand.claims g G f h1 h2 h3 h4 t h5)) rows
    have alive : a ∈ held m1 := stand.listed a (by simp [cut])
    have whole : Grew held (fun n => Kept groups.val a n ∨ follows a n) m1 m3 w1.val w3.val :=
      (grew.widen fun _ h => .inr h).trans (grew2.widen fun _ h => .inl h)
    -- Every record of `a` is in its rows.
    have own : ∀ n, Kept groups.val a n → n ∈ held m3 := by
      rintro n ⟨G,mem,f,mem',func,target⟩
      obtain ⟨r,row,record⟩ := stand.waits G mem f mem' (.inl (by rw [func,cut]; simp))
      obtain ⟨j,at_⟩ := List.getElem?_of_mem row
      have same : r.1 = a := record.2.2.symm.trans func
      refine done_ j r G f ?_ at_ same record n target
      by_contra low
      have := before j r at_ (by omega)
      rw [same] at this
      exact Nat.lt_irrefl _ this
    refine ⟨⟨fun b hb => ?_,fun b hb => ?_,fun G hG f hf h => stand.waits G hG f hf ?_,claims⟩,?_⟩
    · rcases whole.new b hb with h | h
      · exact whole.keeps (stand.listed b (by rw [cut]; exact List.mem_append_left _ h))
      · exact h.1
    · by_cases is : b = a
      · subst is
        exact .inr fun n h => h.elim (own n) fun h => grew2.keeps (direct n h)
      · rcases whole.owed b hb with h | h
        · rcases stand.followed b h with h | h
          · rw [cut] at h
            rcases List.mem_append.mp h with h | h
            · exact .inl (whole.old b h)
            · exact absurd (List.mem_singleton.mp h) is
          · exact .inr fun n e => whole.keeps (h n e)
        · exact .inl h.2
    · rcases h with h | h
      · rcases whole.new _ h with h | h
        · exact .inl (by rw [cut]; exact List.mem_append_left _ h)
        · exact .inr h.2
      · exact .inr fun yes => h (whole.keeps yes)
    · refine added.trans ⟨whole.keeps,fun n hn => ?_⟩
      rcases whole.owed n hn with h | h
      · exact ⟨n,h,.refl⟩
      · exact ⟨a,alive,.single h.1⟩
end Chase

#print axioms settle_exact
#print axioms mark_all_exact
#print axioms follow_exact
#print axioms first_waiting_exact
#print axioms chase_exact
end ChaseWaiting
