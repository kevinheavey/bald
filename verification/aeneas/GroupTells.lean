import GroupFiles
import GroupLoads

/-! **`GroupPasses` notes what `group_loads` asks of it.** `Tracks` holds for Bald's own `allows` and `extracted`, if the symbols of the
named files are in its list in the order of the command, and the rows of a member spell its names. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_input_facts.member (LazySym)
open bald_resolve_extract_pipeline.bald_resolve_group_passes (GroupPasses)
open LinkResolve (Object Demand Offers Provides Shelf Place Lazy Due)
namespace GroupTells
open GroupTrack (Notes)
open GroupScan (Notes_ reads Gone Sure served offers early_sure)
open GroupCalm (Tracks Seen later firstVisit Passes)
open GroupNotes (Eager Kind Rec Runs Replays Leads Tells noted time one seen last cutAt)
open DrainRun (Archives hard wide At)
open ScanVisits (ScanOrder Visit Placed To rankOf startOf due)
open SeedNeeds (Table)
open ServeStep (Member)
variable {σ : Type} [Foreign σ] [Calls σ]
abbrev Act := GroupTrack.Event

/-! ### Two ways to count visits
Bald notes a pass for the rank of a group, the proof of the scan for the unit of the command. -/
/-- The same notes, by ranks and by units. -/
structure Match (a : Archives) (place : Object → Place) (U s : Notes) : Prop where
  flag : ∀ k, U.flag k = s.flag k
  grew : ∀ i o, a.file i = some o → ∀ n, U.grew (rankOf a.base.order i) n ↔ s.grew (place o).unit n

/-- A visit and a time in the scan are about the same pass of the same group. -/
structure Meets (a : Archives) (place : Object → Place) (size : Nat → Nat) (v : Visit) (t : Due) : Prop where
  rank : ∀ i o, a.file i = some o → (rankOf a.base.order i = v.rank.val ↔ (place o).unit = t.unit)
  pass : GroupTrack.pass size t = v.pass.val

theorem Match.event {a : Archives} {place : Object → Place} {size : Nat → Nat} {v : Visit} {t : Due} (m : Meets a place size v t) {U s : Notes} (h : Match a place U s) (x : Nat × Act) :
    Match a place (U.event one (time v) x) (s.event size t x) := by
  obtain ⟨k, x⟩ := x
  have p1 : GroupTrack.pass one (time v) = v.pass.val := by simp [GroupTrack.pass, one, time]
  cases x with
  | ask => exact ⟨fun n => by simp only [Notes.event, Notes.set, h.flag], h.grew⟩
  | define => exact ⟨fun n => by simp only [Notes.event, Notes.set, h.flag], h.grew⟩
  | strong =>
    refine ⟨fun n => by simp only [Notes.event, Notes.strong, Notes.set, h.flag], fun i o hi n => ?_⟩
    show (U.grew _ n ∨ ((U.flag k).strong.2 = true ∧ rankOf a.base.order i = v.rank.val ∧ n = GroupTrack.pass one (time v))) ↔ (s.grew _ n ∨ ((s.flag k).strong.2 = true ∧ (place o).unit = t.unit ∧ n = GroupTrack.pass size t))
    rw [h.grew i o hi, h.flag, m.rank i o hi, p1, m.pass]

theorem Match.events {a : Archives} {place : Object → Place} {size : Nat → Nat} {v : Visit} {t : Due} (m : Meets a place size v t) (es : List (Nat × Act)) : ∀ {U s : Notes}, Match a place U s →
    Match a place (noted U v es) (es.foldl (Notes.event size t) s) := by
  induction es with
  | nil => exact id
  | cons x es ih => exact fun h => ih (h.event m x)

theorem meets {a : Archives} {place : Object → Place} {pl : Nat → Place} {size : Nat → Nat} (placed : Placed a.base.order size pl) (file : ∀ i o, a.file i = some o → pl i = place o)
    (within : ∀ i o, a.file i = some o → i < a.base.order.rank.val.length) {v : Visit} {i : Nat} {o : Object} (hi : a.file i = some o) (to_ : To a.base.order v i) :
    Meets a place size v (due size v.pass.val 0 (place o)) := by
  refine ⟨fun j q hj => ?_, ?_⟩
  · have u1 := placed.unit i j (within _ _ hi) (within _ _ hj)
    have u2 := placed.unit j i (within _ _ hj) (within _ _ hi)
    rw [file _ _ hi, file _ _ hj] at u1 u2
    rw [to_.1]
    show _ ↔ (place q).unit = (place o).unit
    omega
  · have small := placed.small i (within _ _ hi)
    rw [file _ _ hi] at small
    show (v.pass.val * size (place o).unit + (place o).shelf) / size (place o).unit = _
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt small, Nat.zero_add]

/-! ### What the files say -/
/-- The symbols of a named file, as `eager::collect` lists them. -/
structure Tale (num : List Std.U8 → Nat) (p : Object) (es : List (bald_resolve_group_growing.EagerName × Kind)) : Prop where
  asks : ∀ d ∈ hard p, ∃ e ∈ es, num e.1.bytes.val = d.ref.key ∧ e.2 = .StrongReference
  strong : ∀ e ∈ es, e.2 = .StrongReference → ∃ d ∈ hard p, d.ref.key = num e.1.bytes.val
  gives : ∀ e ∈ es, e.2 = .Common ∨ e.2 = .StrongDefinition ∨ e.2 = .WeakDefinition → Provides (num e.1.bytes.val) p

/-- The list has the symbols of the named files in the order of the command. -/
structure Listed (num : List Std.U8 → Nat) (a : Archives) (start reg : List Object) (place : Object → Place) (E : alloc.vec.Vec Eager) (files : List (Nat × Object)) (visit : Nat → Visit)
    (tale : Object → List (bald_resolve_group_growing.EagerName × Kind)) : Prop where
  whole : E.val = files.flatMap fun f => (tale f.2).map fun e => (visit f.1, e)
  each : ∀ f ∈ files, a.file f.1 = some f.2 ∧ f.2 ∈ reg ∧ f.2 ∉ start
  all : ∀ p ∈ reg, p ∉ start → ∃ i, (i, p) ∈ files
  order : files.Pairwise fun f g => f.2 ≠ g.2 ∧ ¬(place g.2).time.Lt (place f.2).time
  first : ∀ f ∈ files, To a.base.order (visit f.1) f.1 ∧ (visit f.1).pass.val = 0
  tale : ∀ f ∈ files, Tale num f.2 (tale f.2)

/-- The rows of a member spell its names: a strong reference for each demand, and a name that it has for each definition. -/
structure Spelled {R : Type} (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))) (rename : R) (num : List Std.U8 → Nat) (a : Archives) (row : Member) (o : Object) : Prop where
  asks : ∀ d ∈ hard o, ∃ n, (LazySym.StrongUndef n, a.entry d.ref.key) ∈ row.1.val.zip row.2.2.val ∧ ∀ m, GroupNotes.Named names rename n m → num m.val = d.ref.key
  strong : ∀ n, LazySym.StrongUndef n ∈ row.1.val → ∀ m, GroupNotes.Named names rename n m → ∃ d ∈ hard o, d.ref.key = num m.val
  gives : ∀ n, LazySym.Common n ∈ row.1.val ∨ LazySym.StrongDef n ∈ row.1.val ∨ LazySym.Def n ∈ row.1.val → Provides (num n.val) o

/-! ### The named files -/
theorem code_place (v : Visit) : ScanQueue.code v 0 = GroupNotes.place v * 2^32 := by
  unfold ScanQueue.code GroupNotes.place; omega

theorem first_place {o : ScanOrder} {v : Visit} {i : Nat} (to_ : To o v i) (first : v.pass.val = 0) : firstVisit o i = GroupNotes.place v * 2^32 := by
  unfold firstVisit GroupNotes.place
  rw [first, ← to_.1, ← to_.2]; omega

theorem later_last (u : Option Visit) (v : Visit) : some (later u v) = last u v := by
  cases u with
  | none => rfl
  | some w =>
    have e : (ScanQueue.code w 0 < ScanQueue.code v 0) = (GroupNotes.place w < GroupNotes.place v) := by rw [code_place, code_place, propext_iff]; omega
    show some (if ScanQueue.code w 0 < ScanQueue.code v 0 then v else w) = some (if GroupNotes.place w < GroupNotes.place v then v else w)
    simp only [e]

variable {num : List Std.U8 → Nat} {a : Archives} {us : List (List Shelf)} {place : Object → Place} {pl : Nat → Place} {start reg : List Object}
  {E : alloc.vec.Vec Eager} {files : List (Nat × Object)} {visit : Nat → Visit} {tale : Object → List (bald_resolve_group_growing.EagerName × Kind)}

omit [Calls σ] in
/-- Bald has read a named file once the scan is at a visit that isn't before the first one to the file. -/
theorem seen_file (l : Listed num a start reg place E files visit tale) (one_file : ∀ i j o, a.file i = some o → a.file j = some o → i = j) {f : Nat × Object} (mf : f ∈ files) (u : Option Visit) :
    seen u (visit f.1) = true ↔ Seen a start u f.2 := by
  obtain ⟨hf, _, out⟩ := l.each f mf
  obtain ⟨to_, first⟩ := l.first f mf
  have e := first_place to_ first
  constructor
  · intro h
    cases u with
    | none => cases h
    | some w =>
      refine .inr ⟨w, f.1, rfl, hf, ?_⟩
      have h : GroupNotes.place (visit f.1) ≤ GroupNotes.place w := of_decide_eq_true h
      rw [e, code_place]; omega
  · rintro (h | ⟨w, i, rfl, hi, h⟩)
    · exact absurd h out
    · cases one_file _ _ _ hi hf
      rw [e, code_place] at h
      exact decide_eq_true (by omega)

/-- What is left of the symbols of one file: the notes that they lead to. -/
theorem file_notes (l : Tale num p es) {v : Visit} {U U' : Notes} (runs : Runs num ((es.map fun e => (v, e)).map Eager.rec) U U') {t : LinkResolve.Table} {now : Due} {live : List Object} :
    ∃ acts, U' = noted U v acts ∧ Notes_ t now live p acts := by
  obtain ⟨acts, rfl, from_, into⟩ := GroupNotes.runs_one (v := v) (fun r hr => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx; rfl) runs
  have source {x : Nat × Act} (hx : x ∈ acts) : ∃ e ∈ es, ∃ es', Leads e.2 (num e.1.bytes.val) es' ∧ x ∈ es' := by
    obtain ⟨r, hr, es', lead, mx⟩ := from_ x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact ⟨e, he, es', lead, mx⟩
  refine ⟨acts, rfl, fun k hk => ?_, fun d hd _ => ?_, fun k hk => ?_⟩
  · obtain ⟨⟨n, e⟩, he, es', lead, mx⟩ := source hk
    cases e with
    | StrongReference => cases lead; simp at mx
    | WeakReference => cases lead; simp at mx
    | Common => rcases lead with rfl | rfl <;> simp at mx
    | StrongDefinition => rcases lead with rfl | rfl <;> simp at mx; exact mx ▸ l.gives _ he (.inr (.inl rfl))
    | WeakDefinition => rcases lead with rfl | rfl <;> simp at mx; exact mx ▸ l.gives _ he (.inr (.inr rfl))
  · obtain ⟨⟨n, e⟩, he, key, kind⟩ := l.asks d hd
    subst kind
    obtain ⟨es', lead, sub_⟩ := into _ (List.mem_map_of_mem (List.mem_map_of_mem he))
    exact .inl (sub_ _ (by rw [show es' = _ from lead, ← key]; exact List.mem_cons_self))
  · obtain ⟨⟨n, e⟩, he, es', lead, mx⟩ := source hk
    cases e with
    | StrongReference =>
      cases lead
      obtain ⟨d, hd, key⟩ := l.strong _ he rfl
      exact .inl ⟨d, hd, by simp at mx; rw [mx]; exact key⟩
    | WeakReference => cases lead; simp at mx
    | Common => rcases lead with rfl | rfl <;> simp at mx; exact .inr (mx ▸ l.gives _ he (.inl rfl))
    | StrongDefinition => rcases lead with rfl | rfl <;> simp at mx
    | WeakDefinition => rcases lead with rfl | rfl <;> simp at mx

/-- The notes of several files, one after the other. -/
theorem files_notes {size : Nat → Nat} {t : LinkResolve.Table} (ts : t.size = size) (tp : t.place = place) (fs : List (Nat × Object)) (tales : ∀ f ∈ fs, Tale num f.2 (tale f.2)) (at_ : ∀ f ∈ fs, Meets a place size (visit f.1) (place f.2).time) :
    ∀ {U U' s : Notes}, Match a place U s → Runs num ((fs.flatMap fun f => (tale f.2).map fun e => (visit f.1, e)).map Eager.rec) U U' →
      ∃ ps : List (Object × List (Nat × Act)), ps.map Prod.fst = fs.map Prod.snd ∧ Match a place U' (reads t s ps) ∧ ∀ p ∈ ps, Notes_ t (place p.1).time reg p.1 p.2 := by
  subst ts tp
  induction fs with
  | nil => intro U U' s h runs; cases runs; exact ⟨[], rfl, h, by simp⟩
  | cons f fs ih =>
    intro U U' s h runs
    rw [List.flatMap_cons, List.map_append] at runs
    obtain ⟨U1, r1, r2⟩ := GroupNotes.runs_split runs
    obtain ⟨acts, rfl, n⟩ := file_notes (tales f (by simp)) r1 (t := t) (now := (t.place f.2).time) (live := reg)
    obtain ⟨ps, e, m, ns⟩ := ih (fun x hx => tales x (List.mem_cons_of_mem _ hx)) (fun x hx => at_ x (List.mem_cons_of_mem _ hx)) (h.events (at_ f (by simp)) acts) r2
    exact ⟨(f.2, acts) :: ps, by simp [e], m, by simpa using ⟨n, fun a b => ns (a, b)⟩⟩
#print axioms files_notes

/-! ### Loaded members -/
theorem each_mem {T : Type} {P : T → List Rec → Prop} {xs : List T} {rs : List Rec} (h : GroupNotes.Each P xs rs) :
    (∀ r ∈ rs, ∃ x ∈ xs, ∃ rs', P x rs' ∧ r ∈ rs') ∧ ∀ x ∈ xs, ∃ rs', P x rs' ∧ ∀ r ∈ rs', r ∈ rs := by
  induction h with
  | nil => simp
  | @cons x xs a b p _ ih =>
    refine ⟨fun r hr => ?_, fun y hy => ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact ⟨x, by simp, a, p, hr⟩
      · obtain ⟨y, my, rest⟩ := ih.1 r hr; exact ⟨y, List.mem_cons_of_mem _ my, rest⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨a, p, fun r hr => List.mem_append_left _ hr⟩
      · obtain ⟨rs', q, sub_⟩ := ih.2 y hy; exact ⟨rs', q, fun r hr => List.mem_append_right _ (sub_ r hr)⟩

omit [Foreign σ] [Calls σ] in
/-- A name with a definition in the table is one that a loaded file has. -/
theorem known_gone {t : Table} {live : List Object} {flags : Slice Bool} (at_ : At a t live flags) {k : Nat} (h : GroupNotes.Known t (a.entry k)) : Gone live k := by
  obtain ⟨x, d, e, state, is⟩ := h
  have rec_ := at_.bytes k ⟨x, none, ⟨⟨1#u32, by decide⟩⟩, false, false, false, false, false, false, false, false⟩ e
  have two := (SeedNeeds.state_exact rec_).2
  cases ParseRun.same (two.symm.trans state)
  have pos : 1 ≤ SeedNeeds.strongest live k := by
    rcases Nat.eq_zero_or_pos (SeedNeeds.strongest live k) with z | z
    · rw [z] at is
      have : bald_resolve_lazy_table.Definition.is_defined .None = ok false := by simp [bald_resolve_lazy_table.Definition.is_defined, SeedNeeds.differs]
      rw [show SeedNeeds.state 0 = .None from rfl, this] at is
      cases ParseRun.same is
    · exact z
  cases live with
  | nil => cases pos
  | cons y live =>
    obtain ⟨o, mo, d, md, key, _⟩ := (SeedNeeds.served_iff (y :: live) ⟨y, ⟨k, false⟩, false⟩).mpr pos
    exact ⟨o, mo, d, md, key⟩

section
variable {R : Type} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))} {rename : R}

/-- The notes of a loaded member. -/
theorem member_notes {o : Object} {t : Table} {live tabled : List Object} {flags : Slice Bool} (at_ : At a t tabled flags) {tb : LinkResolve.Table} (sure : ∀ now, ∀ d ∈ hard o, Gone tabled d.ref.key → Sure tb now live d.ref.key) {row : Member} (sp : Spelled names rename num a row o) {v : Visit} {ra rb rc : List Rec}
    (ha : GroupNotes.Each (GroupNotes.Asks names rename v) row.1.val ra) (hb : GroupNotes.Each (GroupNotes.Uses names rename t v) (row.1.val.zip row.2.2.val) rb) (hc : GroupNotes.Each (GroupNotes.Gives v) row.1.val rc)
    {U U' : Notes} (runs : Runs num (ra ++ rb ++ rc) U U') : ∃ acts, U' = noted U v acts ∧ ∀ now, Notes_ tb now live o acts := by
  have one {n : Slice Std.U8} {k} {r : Rec} (h : r ∈ [((v, n, k) : Rec)]) : r.1 = v := congrArg Prod.fst (List.mem_singleton.mp h)
  have same : ∀ r ∈ ra ++ rb ++ rc, r.1 = v := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨x, _, rs', p, mr⟩ := (each_mem ha).1 r hr
        cases x with
        | WeakUndef n => obtain ⟨m, _, rfl⟩ := p; exact one mr
        | _ => cases p; cases mr
      · obtain ⟨⟨x, e⟩, _, rs', p, mr⟩ := (each_mem hb).1 r hr
        cases x with
        | StrongUndef n => obtain ⟨m, _, rfl | ⟨_, rfl⟩⟩ := p <;> exact one mr
        | Common n => cases p; exact one mr
        | _ => cases p; cases mr
    · obtain ⟨x, _, rs', p, mr⟩ := (each_mem hc).1 r hr
      cases x with
      | Def n => cases p; exact one mr
      | StrongDef n => cases p; exact one mr
      | _ => cases p; cases mr
  obtain ⟨acts, rfl, from_, into⟩ := GroupNotes.runs_one same runs
  -- Where a note comes from.
  have source {x : Nat × Act} (hx : x ∈ acts) : (∃ (n m : Slice Std.U8), LazySym.WeakUndef n ∈ row.1.val ∧ x = (num m.val, .ask)) ∨
      (∃ (n m : Slice Std.U8), LazySym.StrongUndef n ∈ row.1.val ∧ GroupNotes.Named names rename n m ∧ x = (num m.val, .strong)) ∨ (∃ n, LazySym.Common n ∈ row.1.val ∧ x = (num n.val, .strong)) ∨
      ∃ n, (LazySym.StrongDef n ∈ row.1.val ∨ LazySym.Def n ∈ row.1.val) ∧ x = (num n.val, .define) := by
    obtain ⟨r, hr, es', lead, mx⟩ := from_ x hx
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨y, my, rs', p, mr⟩ := (each_mem ha).1 r hr
        cases y with
        | WeakUndef n =>
          obtain ⟨m, _, rfl⟩ := p
          cases List.mem_singleton.mp mr
          cases lead
          exact .inl ⟨n, m, my, List.mem_singleton.mp mx⟩
        | _ => cases p; cases mr
      · obtain ⟨⟨y, e⟩, my, rs', p, mr⟩ := (each_mem hb).1 r hr
        have my := (List.of_mem_zip my).1
        cases y with
        | StrongUndef n =>
          obtain ⟨m, named, rfl | ⟨_, rfl⟩⟩ := p
          · cases List.mem_singleton.mp mr
            cases lead
            exact .inr (.inl ⟨n, m, my, named, List.mem_singleton.mp mx⟩)
          · cases List.mem_singleton.mp mr
            rcases lead with rfl | rfl
            · exact .inr (.inl ⟨n, m, my, named, List.mem_singleton.mp mx⟩)
            · cases mx
        | Common n =>
          cases p
          cases List.mem_singleton.mp mr
          rcases lead with rfl | rfl
          · exact .inr (.inr (.inl ⟨n, my, List.mem_singleton.mp mx⟩))
          · cases mx
        | _ => cases p; cases mr
    · obtain ⟨y, my, rs', p, mr⟩ := (each_mem hc).1 r hr
      cases y with
      | Def n =>
        cases p
        cases List.mem_singleton.mp mr
        rcases lead with rfl | rfl
        · exact .inr (.inr (.inr ⟨n, .inr my, List.mem_singleton.mp mx⟩))
        · cases mx
      | StrongDef n =>
        cases p
        cases List.mem_singleton.mp mr
        rcases lead with rfl | rfl
        · exact .inr (.inr (.inr ⟨n, .inl my, List.mem_singleton.mp mx⟩))
        · cases mx
      | _ => cases p; cases mr
  refine ⟨acts, rfl, fun now => ⟨fun k hk => ?_, fun d hd _ => ?_, fun k hk => ?_⟩⟩
  · rcases source hk with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨n, mn, h⟩
    · cases h
    · cases h
    · cases h
    · cases h; exact sp.gives n (.inr mn)
  · obtain ⟨n, mn, key⟩ := sp.asks d hd
    obtain ⟨rs', p, sub_⟩ := (each_mem hb).2 _ mn
    obtain ⟨m, named, rfl | ⟨know, rfl⟩⟩ := p
    · obtain ⟨es', lead, inside⟩ := into _ (List.mem_append_left _ (List.mem_append_right _ (sub_ _ List.mem_cons_self)))
      exact .inl (inside _ (by rw [show es' = _ from lead, ← key m named]; exact List.mem_cons_self))
    · exact .inr (.inl (sure now d hd (known_gone at_ know)))
  · rcases source hk with ⟨_, _, _, h⟩ | ⟨n, m, mn, named, h⟩ | ⟨n, mn, h⟩ | ⟨_, _, h⟩
    · cases h
    · cases h; exact .inl (sp.strong n mn m named)
    · cases h; exact .inr (sp.gives n (.inl mn))
    · cases h
#print axioms member_notes
end

/-! ### The tracker -/
/-- Bald's tracker holds these notes. -/
def Keeps (num : List Std.U8 → Nat) (a : Archives) (place : Object → Place) (E : alloc.vec.Vec Eager) (g : Passes (σ := σ)) (s : Notes) (u : Option Visit) : Prop :=
  ∃ (base : GroupPasses) (U : Notes), g = .All base ∧ Tells (σ := σ) num E base U (cutAt E u) ∧ Match a place U s

/-- The first visits to two named files are in the order of the files. -/
theorem first_order (placed : Placed a.base.order size pl) (file : ∀ i o, a.file i = some o → pl i = place o) (within : ∀ i o, a.file i = some o → i < a.base.order.rank.val.length) {i j : Nat} {p q : Object}
    (hi : a.file i = some p) (hj : a.file j = some q) {v w : Visit} (tv : To a.base.order v i ∧ v.pass.val = 0) (tw : To a.base.order w j ∧ w.pass.val = 0) (h : ¬(place q).time.Lt (place p).time) : GroupNotes.place v ≤ GroupNotes.place w := by
  by_contra lt
  apply h
  have u := placed.unit j i (within _ _ hj) (within _ _ hi)
  have s := placed.shelf j i (within _ _ hj) (within _ _ hi)
  have u' := placed.unit i j (within _ _ hi) (within _ _ hj)
  rw [file _ _ hi, file _ _ hj] at u s u'
  rw [← tv.1.1, ← tw.1.1] at u s u'
  rw [← tv.1.2, ← tw.1.2] at s
  unfold GroupNotes.place at lt
  rw [tv.2, tw.2] at lt
  have h1 : v.archive.val < 2^32 := by scalar_tac
  have h2 : w.archive.val < 2^32 := by scalar_tac
  simp only [Due.Lt, LinkResolve.Place.time]
  by_cases c : w.rank.val < v.rank.val
  · exact .inl (u.mp c)
  · have e : w.rank.val = v.rank.val := by omega
    have := (s e).mp (by omega)
    exact .inr ⟨by omega, .inl this⟩

theorem listed_ordered (l : Listed num a start reg place E files visit tale) (placed : Placed a.base.order size pl) (file : ∀ i o, a.file i = some o → pl i = place o)
    (within : ∀ i o, a.file i = some o → i < a.base.order.rank.val.length) : GroupNotes.Ordered E := by
  unfold GroupNotes.Ordered
  rw [l.whole, List.pairwise_flatMap]
  refine ⟨fun f _ => ?_, ?_⟩
  · rw [List.pairwise_map]; exact List.pairwise_of_forall fun _ _ => Nat.le_refl _
  · refine l.order.imp_of_mem fun {f g} mf mg h x hx y hy => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact first_order placed file within (l.each f mf).1 (l.each g mg).1 (l.first f mf) (l.first g mg) h.2

/-- A name that the table has a definition for is defined whenever the scan looks at a member with it. -/
theorem tabled_sure {told live : List Object} (laid : GroupCalm.Laid a us place pl start reg) (named : ScanAsks.Named a start reg us place told) {o : Object} (lazy_ : Lazy us o) (now : Due) {d : Demand} (hd : d ∈ hard o)
    (h : Gone (ScanAsks.tab told reg live) d.ref.key) : Sure (wide a start reg us place) now live d.ref.key := by
  have flat := laid.whole.plain o (.inr lazy_) d hd
  rcases ScanAsks.tab_served.mp ((served flat).mpr h) with old | ⟨y, my, out, x, mx, a_⟩
  · by_cases some_ : ∃ y, Lazy us y ∧ Offers .gnu d y
    · exact early_sure laid.whole flat (named.sound d flat some_ old)
    · exact .inr fun y ly py => (some_ ⟨y, ly, (offers flat).mpr py⟩).elim
  · exact .inl ⟨y, my, out, x, mx, a_.1⟩

/-- **`Tracks` holds for Bald's `GroupPasses`.** -/
theorem tracks {M R : Type} {members : core.ops.function.Fn M Std.Usize (Option Member)} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))} {m : M} {rename : R}
    (inj : ∀ a b, num a = num b → a = b) (laid : GroupCalm.Laid a us place pl start reg) {told : List Object} (named : ScanAsks.Named a start reg us place told) (one_file : ∀ i j o, a.file i = some o → a.file j = some o → i = j) (l : Listed num a start reg place E files visit tale)
    (spelled : ∀ (i : Std.Usize) o row, a.member i.val = some o → members.call m i = ok (some row) → Spelled names rename num a row o) :
    Tracks (σ := σ) members names m rename a us place start reg told (Keeps num a place E) := by
  have ordered := listed_ordered l laid.placed laid.file laid.within
  constructor
  · rintro g s u v b g' ⟨base, U, rfl, tells, same⟩ run
    obtain ⟨⟨b0, base'⟩, ran, run⟩ := ParseRun.bind_ok.mp run
    cases ParseRun.same run
    obtain ⟨U', runs, tells', answer⟩ := GroupNotes.allows_exact (σ := σ) inj ordered tells ran
    rw [GroupNotes.cut_last] at runs tells'
    have pick (f) (mf : f ∈ files) (e) (he : e ∈ (tale f.2).map fun e => (visit f.1, e)) : (!seen u e.1 && seen (last u v) e.1) = (!seen u (visit f.1) && seen (last u v) (visit f.1)) := by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; rfl
    have parts := GroupNotes.filter_files (fun f : Nat × Object => (tale f.2).map fun e => ((visit f.1, e) : Eager)) (fun e => !seen u e.1 && seen (last u v) e.1)
      (fun f => !seen u (visit f.1) && seen (last u v) (visit f.1)) files pick
    rw [GroupNotes.part_files ordered, l.whole, parts] at runs
    have sub_ {f} (mf : f ∈ files.filter fun f => !seen u (visit f.1) && seen (last u v) (visit f.1)) := List.mem_of_mem_filter mf
    have meet (f) (mf : f ∈ files) : Meets a place (wide a start reg us place).size (visit f.1) (place f.2).time := by
      have h := meets laid.placed laid.file laid.within (l.each f mf).1 (l.first f mf).1
      rw [show due (wide a start reg us place).size (visit f.1).pass.val 0 (place f.2) = (place f.2).time by rw [(l.first f mf).2]; simp [due, LinkResolve.Place.time]] at h
      exact h
    obtain ⟨ps, firsts, same', notes⟩ := files_notes (size := (wide a start reg us place).size) (t := wide a start reg us place) rfl rfl _ (fun f mf => l.tale f (sub_ mf)) (fun f mf => meet f (sub_ mf)) same runs
    refine ⟨ps, ⟨base', U', rfl, by rw [later_last]; exact tells', same'⟩, notes, fun o => ?_, ?_, fun i o hi to_ => ?_⟩
    · have : (∃ p ∈ ps, p.1 = o) ↔ o ∈ (files.filter fun f => !seen u (visit f.1) && seen (last u v) (visit f.1)).map Prod.snd := by rw [← firsts]; simp
      rw [this]
      constructor
      · intro h
        obtain ⟨f, mf, rfl⟩ := List.mem_map.mp h
        obtain ⟨mf, c⟩ := List.mem_filter.mp mf
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
        exact ⟨(l.each f mf).2.1, later_last u v ▸ (seen_file l one_file mf _).mp c.2, fun h => by rw [(seen_file l one_file mf _).mpr h] at c; cases c.1⟩
      · rintro ⟨mo, now_, no⟩
        have out : o ∉ start := fun h => no (.inl h)
        obtain ⟨i, mf⟩ := l.all o mo out
        refine List.mem_map.mpr ⟨(i, o), List.mem_filter.mpr ⟨mf, ?_⟩, rfl⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨by
          cases h : seen u (visit i) with
          | false => rfl
          | true => exact (no ((seen_file l one_file mf u).mp h)).elim, (seen_file l one_file mf _).mpr (later_last u v ▸ now_)⟩
    · have h := (l.order.sublist (List.filter_sublist (p := fun f => !seen u (visit f.1) && seen (last u v) (visit f.1))))
      have h : ((files.filter fun f => !seen u (visit f.1) && seen (last u v) (visit f.1)).map Prod.snd).Pairwise fun p q => p ≠ q ∧ ¬(place q).time.Lt (place p).time := List.pairwise_map.mpr h
      rw [← firsts, List.pairwise_map] at h
      exact h
    · rw [answer]
      have mt := meets laid.placed laid.file laid.within hi to_
      show _ ↔ (GroupTrack.pass _ _ = 0 ∨ _)
      rw [mt.pass, to_.1, same'.grew i o hi]; rfl
  · rintro g s v t row g' live flags i o ⟨base, U, rfl, tells, same⟩ ho call at_ mo to_ run
    obtain ⟨base', ran, run⟩ := ParseRun.bind_ok.mp run
    cases ParseRun.same run
    obtain ⟨ra, rb, rc, U', ha, hb, hc, runs, tells'⟩ := GroupNotes.extracted_exact (σ := σ) inj tells ran
    obtain ⟨acts, rfl, notes⟩ := member_notes at_ (tb := wide a start reg us place) (fun now d hd h => tabled_sure laid named ((laid.member o).mpr ⟨_, ho⟩) now hd h) (spelled i o row ho call) ha hb hc runs
    have m := meets laid.placed laid.file laid.within (laid.sub _ _ ho) to_
    refine ⟨acts, fun sweep => notes _, ?_⟩
    apply Exists.intro base'
    apply Exists.intro (noted U v acts)
    exact ⟨rfl, tells', same.events m acts⟩
#print axioms tracks

/-- Before the scan, the tracker has read nothing. It has only the names of the command line. -/
theorem begins {base : GroupPasses} (eager : base.eager = E) (read : base.read.val = 0) (d : base.deferred = some ⟨0#usize, alloc.vec.Vec.new _⟩) (changed : base.changed.keys = [])
    (inj : ∀ a b, num a = num b → a = b) (flags : ∀ e ∈ base.flags.entries, e.2 = bald_resolve_group_growing.SEEN) :
    Keeps (σ := σ) num a place E (.All base) (GroupCalm.rooted (base.flags.entries.map fun e => num (GroupNotes.text e.1))) none := by
  have zero : cutAt E none = 0 := by
    show (E.val.takeWhile fun _ => false).length = 0
    cases E.val <;> rfl
  refine ⟨base, GroupCalm.rooted _, rfl, ?_, ⟨fun _ => rfl, fun _ _ _ _ => Iff.rfl⟩⟩
  rw [zero]
  refine ⟨eager, Nat.zero_le _, ?_⟩
  rw [d]
  refine ⟨rfl, by rw [read]; exact Nat.le_refl _, base, ?_, fun n => ?_, fun r p => ?_⟩
  · rw [read]
    show GroupNotes.replays (GroupNotes.part E 0 0) base = _
    rw [GroupNotes.part_none E (Nat.le_refl _)]; rfl
  · show GroupNotes.Fits (GroupNotes.look _ n) (if num n ∈ _ then _ else _) = true
    have found := List.find?_isSome (p := fun e : GroupNotes.Key × Std.U8 => decide (n = GroupNotes.text e.1)) (xs := base.flags.entries)
    unfold GroupNotes.look
    cases h : base.flags.entries.find? fun e => decide (n = GroupNotes.text e.1) with
    | none =>
      rw [ite_eq_right fun m => ?_]
      · exact GroupNotes.fits_none
      · obtain ⟨e, he, k⟩ := List.mem_map.mp m
        have := found.mpr ⟨e, he, by simpa using (inj _ _ k).symm⟩
        rw [h] at this; cases this
    | some e =>
      have own : n = GroupNotes.text e.1 := by simpa using List.find?_some h
      rw [ite_eq_left (List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some h, by rw [← own]⟩)]
      show GroupNotes.Fits e.2 _ = true
      rw [flags e (List.mem_of_find?_eq_some h)]
      exact GroupNotes.fits_seen
  · rw [changed]; simp [GroupCalm.rooted]

end GroupTells
