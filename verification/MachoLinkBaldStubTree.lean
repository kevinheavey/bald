import MachoLinkBaldStub

/-! The tree that the Lean linker makes of the lines that Bald's reader of text stubs goes through. -/
namespace MachoLink.Bald.Stub
open CoreLink Read Yaml

/-- A tree while its lines come in. Everything is backwards. -/
structure Tree where
  done : List (String × Node) := []
  /-- The last key if it has a list of entries: the finished ones, and the one that is being read. -/
  last : Option (String × List Node × Option (List (String × Node))) := none

def Tree.rows (t : Tree) : List (String × Node) :=
  match t.last with
  | none => t.done
  | some (k,_,none) => (k,.text "")::t.done
  | some (k,items,some e) => (k,.list (Node.table e.reverse::items).reverse)::t.done

def Tree.grow (t : Tree) : Event → Tree
  | .row k v => ⟨(k,v)::t.rows,none⟩
  | .start k => ⟨t.rows,some (k,[],none)⟩
  | .item _ _ k v => match t.last with
    | some (k0,_,none) => ⟨t.done,some (k0,[],some [(k,v)])⟩
    | some (k0,items,some e) => ⟨t.done,some (k0,.table e.reverse::items,some [(k,v)])⟩
    | none => t
  | .field _ k v => match t.last with
    | some (k0,items,some e) => ⟨t.done,some (k0,items,some ((k,v)::e))⟩
    | _ => t

/-- How the state of the reader fits the tree. -/
def Fits (s : State) (t : Tree) : Prop :=
  match t.last with
  | none => s.section_ = none ∧ s.opened = false
  | some (k,_,none) => s.section_ = some k ∧ s.opened = false
  | some (k,_,some e) => s.section_ = some k ∧ s.opened = true ∧ s.dash < s.column ∧ e ≠ []

/-- No key comes twice. -/
def Distinct (rows : List (String × Node)) : Prop := (rows.map (·.1)).Nodup

/-- Nor in any entry of a row, unless the row is ignored. -/
def Neat (r : String × Node) : Prop := r.1 ∈ ignored ∨ ∀ items, r.2 = .list items → ∀ e, .table e ∈ items → Distinct e

def Tree.Distinct (t : Tree) : Prop :=
  (Stub.Distinct t.done ∧ ∀ r ∈ t.done, Neat r) ∧ match t.last with
    | none => True
    | some (k,items,e) => (∀ x ∈ items, ∃ r, x = .table r ∧ Stub.Distinct r) ∧ ∀ e' ∈ e, Stub.Distinct e' ∧ k ∉ t.done.map (·.1)

theorem distinct_reverse {rows : List (String × Node)} (h : Stub.Distinct rows) : Stub.Distinct rows.reverse := by
  unfold Stub.Distinct at h ⊢
  rw [List.map_reverse]
  exact (List.reverse_perm _).nodup_iff.mpr h

theorem Tree.Distinct.neat {t : Tree} (d : t.Distinct) : ∀ r ∈ t.rows, Neat r := by
  obtain ⟨done,last⟩ := t
  cases last with
  | none => exact d.1.2
  | some x =>
    obtain ⟨k,items,e⟩ := x
    cases e with
    | none =>
      intro r m
      rcases List.mem_cons.mp m with rfl | m
      · exact .inr fun items h => by cases h
      · exact d.1.2 r m
    | some e =>
      intro r m
      rcases List.mem_cons.mp m with rfl | m
      · refine .inr fun items' h e' m => ?_
        cases h
        rcases List.mem_cons.mp (List.mem_reverse.mp m) with h | m
        · cases h; exact distinct_reverse (d.2.2 e rfl).1
        · obtain ⟨r,h,x⟩ := d.2.1 _ m; cases h; exact x
      · exact d.1.2 r m

theorem texts_neat {k : String} {v : Node} {ws} (h : texts v = some ws) : Neat (k,v) := by
  refine .inr fun items e e' m => ?_
  simp only at e
  subst e
  unfold texts at h
  exact absurd h (by
    clear h
    induction items generalizing ws with
    | nil => cases m
    | cons x xs ih =>
      simp only [List.mapM_cons]
      intro h
      obtain ⟨w,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ws',h2,h⟩ := Option.bind_eq_some_iff.mp h
      rcases List.mem_cons.mp m with rfl | m
      · cases h1
      · exact ih m h2)

theorem row_neat {s s' : State} {k : String} {v : Node} (h : s.row k v = some s') : Neat (k,v) := by
  unfold State.row at h
  simp only at h
  split at h
  · split at h
    · cases h
    · obtain ⟨ws,e,_⟩ := Option.map_eq_some_iff.mp h; exact texts_neat e
  split at h
  · rename_i m; exact .inl m
  split at h
  · exact .inr fun _ e => by cases e
  · cases h

/-- What the Lean linker does with the lines that are left. -/
def resume (f1 f2 f3 : Nat) (s : State) (t : Tree) (ls : List Line) : Result (Node × List Line) :=
  match t.last with
  | none => readTable f1 0 t.done ls
  | some (k,_,none) => readTable f1 0 t.done (.row 0 k none::ls)
  | some (k,items,some e) => do
    let (item,ls) ← readTable f3 s.column e ls
    let (v,ls) ← readList f2 s.dash (item::items) ls
    readTable f1 0 ((k,v)::t.done) ls

theorem ok_bind {α β : Type} (x : α) (f : α → Result β) : ((Except.ok x : Result α) >>= f) = f x := rfl

theorem table_other {n c : Nat} {rows : List (String × Node)} {l : Line} {ls : List Line} (h : ∀ k v, l ≠ .row c k v) : readTable (n+1) c rows (l::ls) = .ok (.table rows.reverse,l::ls) := by
  cases l with
  | row m k v =>
    have : m ≠ c := by rintro rfl; exact h k v rfl
    simp [readTable,this]
  | dash m => rw [readTable]; (· intro h; omega); intros; rename_i h; cases h
  | item m v => rw [readTable]; (· intro h; omega); intros; rename_i h; cases h

theorem table_end {n c : Nat} {rows : List (String × Node)} : readTable (n+1) c rows [] = .ok (.table rows.reverse,[]) := by
  rw [readTable]; (· intro h; omega); intros; rename_i h; cases h

theorem list_other {n d : Nat} {items : List Node} {m : Nat} {k : String} {v : Option Node} {ls : List Line} : readList (n+1) d items (.row m k v::ls) = .ok (.list items.reverse,.row m k v::ls) := by
  rw [readList]; (· intro h; omega); intros; rename_i h; cases h

theorem list_end {n d : Nat} {items : List Node} : readList (n+1) d items [] = .ok (.list items.reverse,[]) := by
  rw [readList]; (· intro h; omega); intros; rename_i h; cases h

theorem table_row {n c : Nat} {rows : List (String × Node)} {k : String} {v : Node} {ls : List Line} {r} (h : readTable (n+1) c rows (.row c k (some v)::ls) = .ok r) :
    k ∉ rows.map (·.1) ∧ readTable n c ((k,v)::rows) ls = .ok r := by
  rw [readTable] at h
  simp only [bne_self_eq_false,Bool.false_eq_true,ite_false] at h
  split at h
  · cases h
  · rename_i no
    refine ⟨fun m => no ?_,h⟩
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    exact List.any_eq_true.mpr ⟨x,mx,by simp⟩


theorem list_dash {n d : Nat} {items : List Node} {l : Line} {ls : List Line} (h : l.indent > d) :
    readList (n+1) d items (.dash d::l::ls) = (do let (item,ls) ← readBlock n (l::ls); readList n d (item::items) ls) := by
  simp [readList,h]

/-- A key whose value is on the lines below. -/
theorem table_nested {n : Nat} {rows : List (String × Node)} {k : String} {l : Line} {ls : List Line} (nested : l.indent > 0 ∨ l = .dash 0) {r}
    (h : readTable (n+1) 0 rows (.row 0 k none::l::ls) = .ok r) :
    k ∉ rows.map (·.1) ∧ (do let (value,ls) ← readBlock n (l::ls); readTable n 0 ((k,value)::rows) ls) = .ok r := by
  have deep : ((l::ls).head?.any fun l => decide (l.indent > 0) || l.isDash && l.indent == 0) = true := by
    rcases nested with h | rfl
    · show (decide (l.indent > 0) || l.isDash && l.indent == 0) = true
      rw [decide_eq_true h]; rfl
    · rfl
  simp only [readTable,bne_self_eq_false,Bool.false_eq_true,ite_false] at h
  split at h
  · cases h
  · rename_i no
    refine ⟨fun m => no ?_,?_⟩
    · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      exact List.any_eq_true.mpr ⟨x,mx,by simp⟩
    · exact h

theorem table_empty {n : Nat} {rows : List (String × Node)} {k : String} {ls : List Line} (nested : ∀ l ∈ ls.head?, ∃ k v, l = .row 0 k v) {r}
    (h : readTable (n+1) 0 rows (.row 0 k none::ls) = .ok r) : k ∉ rows.map (·.1) ∧ readTable n 0 ((k,.text "")::rows) ls = .ok r := by
  have flat : (ls.head?.any fun l => decide (l.indent > 0) || l.isDash && l.indent == 0) = false := by
    cases ls with
    | nil => rfl
    | cons l ls => obtain ⟨k,v,rfl⟩ := nested l (by simp); rfl
  simp only [readTable,bne_self_eq_false,Bool.false_eq_true,ite_false] at h
  split at h
  · cases h
  · rename_i no
    refine ⟨fun m => no ?_,?_⟩
    · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      exact List.any_eq_true.mpr ⟨x,mx,by simp⟩
    · split at h
      · rename_i k; rw [flat] at k; cases k
      · exact h

theorem ok_split {α β : Type} {x : Result α} {f : α → Result β} {r : β} (h : (x >>= f) = .ok r) : ∃ y, x = .ok y ∧ f y = .ok r := by
  cases x with
  | error e => cases h
  | ok y => exact ⟨y,rfl,h⟩

/-- An open entry is finished by what isn't one of its keys. -/
theorem resume_close {f1 f2 f3 : Nat} {s : State} {t : Tree} {ls : List Line} (fit : Fits s t) (h2 : f2 > 0) (h3 : f3 > 0) (next : ∀ l ∈ ls.head?, ∃ k v, l = .row 0 k v) {r}
    (h : resume (f1+1) f2 f3 s t ls = .ok r) (d : t.Distinct) : (∃ f ≥ f1, readTable f 0 t.rows ls = .ok r) ∧ Distinct t.rows := by
  obtain ⟨done,last⟩ := t
  cases last with
  | none => exact ⟨⟨_,Nat.le_succ _,h⟩,d.1.1⟩
  | some x =>
  obtain ⟨k,items,e⟩ := x
  cases e with
  | none =>
    obtain ⟨no,h⟩ := table_empty next h
    exact ⟨⟨f1,Nat.le_refl _,h⟩,List.nodup_cons.mpr ⟨no,d.1.1⟩⟩
  | some e =>
    obtain ⟨_,_,deep,_⟩ := fit
    obtain ⟨f2,rfl⟩ : ∃ k, f2 = k+1 := ⟨f2-1,by omega⟩
    obtain ⟨f3,rfl⟩ : ∃ k, f3 = k+1 := ⟨f3-1,by omega⟩
    have c0 : s.column ≠ 0 := by omega
    have e1 : readTable (f3+1) s.column e ls = .ok (.table e.reverse,ls) := by
      cases ls with
      | nil => exact table_end
      | cons l ls =>
        obtain ⟨k,v,rfl⟩ := next l (by simp)
        exact table_other fun k' v' h => by injection h with h; omega
    have e2 : readList (f2+1) s.dash (.table e.reverse::items) ls = .ok (.list (.table e.reverse::items).reverse,ls) := by
      cases ls with
      | nil => exact list_end
      | cons l ls =>
        obtain ⟨k,v,rfl⟩ := next l (by simp)
        exact list_other
    simp only [resume,e1,e2,ok_bind] at h
    exact ⟨⟨_,Nat.le_succ _,h⟩,List.nodup_cons.mpr ⟨(d.2.2 e rfl).2,d.1.1⟩⟩

theorem row_keeps {s s' : State} {k : String} {v : Node} (h : s.row k v = some s') : s'.section_ = none ∧ s'.opened = false := by
  unfold State.row at h
  simp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨rfl,rfl⟩)
    | (cases h; unfold State.cover; split <;> exact ⟨rfl,rfl⟩)
    | (obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨rfl,rfl⟩)
    | skip

/-- What a key of an entry leaves alone. -/
theorem field_keeps {a : Aim} {s s' : State} {sec k : String} {v : Node} (h : s.field a sec k v = some s') :
    s'.section_ = s.section_ ∧ s'.opened = s.opened ∧ s'.dash = s.dash ∧ s'.column = s.column := by
  unfold State.field at h
  simp only at h
  have same_ : ∀ x : State, some x = some s' → x.section_ = s.section_ ∧ x.opened = s.opened ∧ x.dash = s.dash ∧ x.column = s.column →
      s'.section_ = s.section_ ∧ s'.opened = s.opened ∧ s'.dash = s.dash ∧ s'.column = s.column := by rintro x h; cases h; exact id
  split at h
  · exact same_ _ h ⟨rfl,rfl,rfl,rfl⟩
  split at h
  · split at h
    · cases h
    obtain ⟨ws,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    all_goals
      obtain ⟨live,_,h⟩ := Option.bind_eq_some_iff.mp h
      exact same_ _ h ⟨rfl,rfl,rfl,rfl⟩
  split at h
  · split at h
    · split at h <;> exact same_ _ h ⟨rfl,rfl,rfl,rfl⟩
    · cases h
  obtain ⟨ws,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · split at h <;> exact same_ _ h ⟨rfl,rfl,rfl,rfl⟩
  split at h
  · exact same_ _ h ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨kind,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> exact same_ _ h ⟨rfl,rfl,rfl,rfl⟩

/-- An entry from its dash on. -/
theorem entry_starts {f d c : Nat} {items : List Node} {k : String} {v : Node} {ls : List Line} (h : d < c) {r} (run : readList (f+4) d items (.dash d::.row c k (some v)::ls) = .ok r) :
    (do let (item,ls) ← readTable (f+1) c [(k,v)] ls; readList (f+3) d (item::items) ls) = .ok r := by
  rw [list_dash (l := .row c k (some v)) h] at run
  obtain ⟨⟨item,ls'⟩,e1,run⟩ := ok_split run
  rw [readBlock] at e1
  obtain ⟨_,e1⟩ := table_row e1
  rw [e1]
  exact run

theorem grow_ok {a : Aim} : ∀ (es : List Event) (s s' : State) (t : Tree) (f1 f2 f3 : Nat) {n : Node}, s.run a es = some s' → Fits s t → t.Distinct → (∀ e ∈ es, e.fine) →
    f1 ≥ 6*es.length+6 → f2 ≥ 6*es.length+6 → f3 ≥ 6*es.length+6 → resume f1 f2 f3 s t (es.flatMap Event.lines) = .ok (n,[]) →
    n = .table (es.foldl Tree.grow t).rows.reverse ∧ (es.foldl Tree.grow t).Distinct ∧ Distinct (es.foldl Tree.grow t).rows ∧ Fits s' (es.foldl Tree.grow t) := by
  intro es
  induction es with
  | nil =>
    intro s s' t f1 f2 f3 n run fit d _ b1 b2 b3 h
    cases run
    simp only [List.length_nil] at b1 b2 b3
    obtain ⟨f1,rfl⟩ : ∃ k, f1 = k+1 := ⟨f1-1,by omega⟩
    obtain ⟨⟨f,big,h⟩,d'⟩ := resume_close fit (by omega) (by omega) (by simp) h d
    obtain ⟨f,rfl⟩ : ∃ k, f = k+1 := ⟨f-1,by omega⟩
    simp only [List.flatMap_nil,table_end] at h
    cases h
    exact ⟨rfl,d,d',fit⟩
  | cons e es ih =>
    intro s s' t f1 f2 f3 n run fit d fine b1 b2 b3 h
    obtain ⟨s1,step,run⟩ := Option.bind_eq_some_iff.mp run
    simp only [List.length_cons] at b1 b2 b3
    have go (f1' f2' f3' : Nat) (c1 : f1' ≥ 6*es.length+6) (c2 : f2' ≥ 6*es.length+6) (c3 : f3' ≥ 6*es.length+6) (fit' : Fits s1 (t.grow e)) (d' : (t.grow e).Distinct)
        (h' : resume f1' f2' f3' s1 (t.grow e) (es.flatMap Event.lines) = .ok (n,[])) := ih s1 s' (t.grow e) f1' f2' f3' run fit' d' (fun x m => fine x (List.mem_cons_of_mem _ m)) c1 c2 c3 h'
    rw [List.foldl_cons]
    rw [List.flatMap_cons] at h
    -- A key without spaces before it finishes what is open.
    have top {k : String} {v : Option Node} {rest : List Line} (h : resume f1 f2 f3 s t (.row 0 k v::rest) = .ok (n,[])) :
        (∃ f ≥ 6*es.length+11, readTable f 0 t.rows (.row 0 k v::rest) = .ok (n,[])) ∧ Distinct t.rows := by
      obtain ⟨f1,rfl⟩ : ∃ k, f1 = k+1 := ⟨f1-1,by omega⟩
      obtain ⟨⟨f,big,h⟩,d'⟩ := resume_close fit (by omega) (by omega) (by simp) h d
      exact ⟨⟨f,by omega,h⟩,d'⟩
    cases e with
    | row k v =>
      obtain ⟨⟨f,big,h⟩,d'⟩ := top h
      obtain ⟨f,rfl⟩ : ∃ k, f = k+1 := ⟨f-1,by omega⟩
      obtain ⟨no,h⟩ := table_row h
      exact go f (6*es.length+6) (6*es.length+6) (by omega) (by omega) (by omega) (row_keeps step) ⟨⟨List.nodup_cons.mpr ⟨no,d'⟩,fun r m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact row_neat step
        · exact d.neat r m⟩,trivial⟩ h
    | start k =>
      obtain ⟨⟨f,big,h⟩,d'⟩ := top h
      unfold State.step at step
      dsimp only at step
      by_cases known : k ∈ sections
      · rw [ite_eq_left known] at step
        cases step
        exact go f (6*es.length+6) (6*es.length+6) (by omega) (by omega) (by omega) ⟨rfl,rfl⟩ (And.intro ⟨d',d.neat⟩ (And.intro (fun x m => by cases m) (fun e m => by cases m))) h
      · rw [ite_eq_right known] at step
        cases step
    | item dash column k v =>
      have less_ : dash < column := fine _ List.mem_cons_self
      obtain ⟨sec,e1,step⟩ := Option.bind_eq_some_iff.mp step
      split at step
      · cases step
      rename_i same_
      obtain ⟨here,_,step⟩ := Option.bind_eq_some_iff.mp step
      obtain ⟨g1,g2,g3,g4⟩ := field_keeps step
      simp only at g1 g2 g3 g4
      obtain ⟨done,last⟩ := t
      cases last with
      | none => rw [fit.1] at e1; cases e1
      | some x =>
      obtain ⟨k0,items,e⟩ := x
      cases e with
      | none =>
        obtain ⟨f,rfl⟩ : ∃ k, f1 = k+6 := ⟨f1-6,by omega⟩
        obtain ⟨no,h⟩ := table_nested (by by_cases z : dash = 0; exact .inr (by rw [z]); exact .inl (by show dash > 0; omega)) h
        obtain ⟨⟨value,ls⟩,e2,h⟩ := ok_split h
        rw [readBlock] at e2
        have e2 := entry_starts less_ e2
        refine go (f+5) (f+3) (f+1) (by omega) (by omega) (by omega) ⟨by rw [g1]; exact fit.1,g2,by rw [g3,g4]; exact less_,by simp⟩
          (And.intro d.1 (And.intro (fun x m => by cases m) (fun e m => by cases m; exact ⟨by simp [Distinct],no⟩))) ?_
        show (do let (item,ls) ← readTable (f+1) s1.column [(k,v)] _; let (v,ls) ← readList (f+3) s1.dash (item::[]) ls; readTable (f+5) 0 ((k0,v)::done) ls) = _
        rw [g3,g4]
        obtain ⟨⟨item,ls'⟩,e3,e4⟩ := ok_split e2
        rw [show readTable (f+1) column [(k,v)] (es.flatMap Event.lines) = _ from e3]
        simp only [ok_bind]
        simp only at e4
        rw [e4]
        exact h
      | some e =>
        obtain ⟨f2',e2'⟩ : ∃ k, f2 = k+4 := ⟨f2-4,by omega⟩
        obtain ⟨f3',e3'⟩ : ∃ k, f3 = k+1 := ⟨f3-1,by omega⟩
        subst e2' e3'
        obtain ⟨_,op,_,_⟩ := fit
        have dd : dash = s.dash := by rw [op] at same_; simpa using same_
        obtain ⟨⟨x,ls⟩,e2,h⟩ := ok_split h
        have e2 : readTable (f3'+1) s.column e (.dash dash::.row column k (some v)::es.flatMap Event.lines) = .ok (x,ls) := e2
        rw [table_other (fun k v h => by cases h)] at e2
        cases e2
        obtain ⟨⟨value,ls⟩,e2,h⟩ := ok_split h
        rw [← dd] at e2
        have e2 := entry_starts less_ e2
        have dis := d.2
        refine go f1 (f2'+3) (f2'+1) (by omega) (by omega) (by omega) ⟨by rw [g1]; assumption,g2,by rw [g3,g4]; exact less_,by simp⟩
          (And.intro d.1 (And.intro (fun x m => ?_) (fun e' m => by cases m; exact ⟨by simp [Distinct],(d.2.2 e rfl).2⟩))) ?_
        · rcases List.mem_cons.mp m with rfl | m
          · exact ⟨_,rfl,distinct_reverse (d.2.2 e rfl).1⟩
          · exact d.2.1 x m
        show (do let (item,ls) ← readTable (f2'+1) s1.column [(k,v)] _; let (v,ls) ← readList (f2'+3) s1.dash (item::.table e.reverse::items) ls; readTable f1 0 ((k0,v)::done) ls) = _
        rw [g3,g4]
        obtain ⟨⟨item,ls'⟩,e3,e4⟩ := ok_split e2
        rw [show readTable (f2'+1) column [(k,v)] (es.flatMap Event.lines) = _ from e3]
        simp only [ok_bind]
        simp only at e4
        rw [e4]
        exact h
    | field column k v =>
      obtain ⟨sec,e1,step⟩ := Option.bind_eq_some_iff.mp step
      split at step
      · cases step
      rename_i same_
      obtain ⟨g1,g2,g3,g4⟩ := field_keeps step
      obtain ⟨done,last⟩ := t
      have op : s.opened = true ∧ column = s.column := by simpa using same_
      cases last with
      | none => rw [fit.1] at e1; cases e1
      | some x =>
      obtain ⟨k0,items,e⟩ := x
      cases e with
      | none => rw [fit.2] at op; exact absurd op.1 (by decide)
      | some e =>
        obtain ⟨f3',e3'⟩ : ∃ k, f3 = k+1 := ⟨f3-1,by omega⟩
        subst e3'
        obtain ⟨a1,a2,a3,a4⟩ := fit
        obtain ⟨⟨x,ls⟩,e2,h⟩ := ok_split h
        rw [← op.2] at e2
        obtain ⟨no,e2⟩ := table_row e2
        refine go f1 f2 f3' (by omega) (by omega) (by omega) ⟨by rw [g1]; exact a1,by rw [g2]; exact a2,by rw [g3,g4]; exact a3,by simp⟩
          (And.intro d.1 (And.intro d.2.1 (fun e' m => by cases m; exact ⟨List.nodup_cons.mpr ⟨no,(d.2.2 e rfl).1⟩,(d.2.2 e rfl).2⟩))) ?_
        show (do let (item,ls) ← readTable f3' s1.column ((k,v)::e) _; let (v,ls) ← readList f2 s1.dash (item::items) ls; readTable f1 0 ((k0,v)::done) ls) = _
        rw [g3,g4,← op.2,show readTable f3' column ((k,v)::e) (es.flatMap Event.lines) = _ from e2]
        exact h
end MachoLink.Bald.Stub
