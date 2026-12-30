import ClaimStages

/-! What the stage for stack traces owes to the claim about whole links: the condition `stack traces` of `Case.conditions`, which says that the table
`.sframe` tells for each function what the inputs say about it. Stream 129 proves it. -/
namespace SystemLink.Meaning.Case
open Std
open LinkReference.Equivalence (Stage Delivers)

/-- The stage has only one condition. -/
theorem delivers_traces {c : Case} (right : c.traceable = true) : Delivers Stage.traces c := by
  intro x mem own
  simp only [conditions,List.mem_cons,List.not_mem_nil,or_false] at mem
  repeat' rcases mem with rfl | mem
  all_goals first
    | exact right
    | (exfalso; dsimp only at own; revert own; decide)
    | (subst mem; exfalso; dsimp only at own; revert own; decide)

/-- No object has a table that takes part. -/
def Untraced (c : Case) : Prop := ∀ s ∈ Live.places c.link.source,
  Traces.named c.link.source.files[s.1]!.sections[s.2]! = true → c.link.source.dropped[s.1]!.contains s.2 = true

/-- A loop that passes over each element changes nothing. -/
private theorem passed {σ : Type} (f : α → σ → Option (ForInStep σ)) (init : σ) : ∀ (l : List α), (∀ a ∈ l, f a init = some (.yield init)) →
    forIn l init f = some init
  | [], _ => rfl
  | a::l, all => by
    rw [List.forIn_cons,all a (by simp)]
    exact passed f init l fun b mem => all b (by simp [mem])

theorem traced_of_untraced {c : Case} (none_ : c.Untraced) : c.traced = some ([],[]) := by
  unfold traced
  dsimp only
  rw [passed _ _ _ fun s mem => ?_]
  · rfl
  · dsimp only
    rw [ite_eq_left]
    · rfl
    · cases named : Traces.named c.link.source.files[s.1]!.sections[s.2]!
      · rfl
      · simpa using none_ s mem named

/-- A link without such tables owes nothing, if the file has no header for one. -/
theorem traceable_of_untraced {c : Case} (none_ : c.Untraced) (bare : c.traces = none) : c.traceable = true := by
  unfold traceable
  rw [traced_of_untraced none_]
  simp [bare]

/-- The first row reaches into the second one in the same section, and the second one behind the end of it. The third one is fine, and stays so
if a function of another section starts in it. -/
example :
    let told : List Told := [((100,9,[],0,[]),(0,1),108),((104,8,[],0,[]),(0,1),108),((200,8,[],0,[]),(0,2),208),((204,8,[],0,[]),(0,3),216)]
    told.map (fun x => astray told x.1) = [true,true,false,false] := by decide +kernel

/-- What the rows of the joined table say. -/
def said (c : Case) (at_ p : Nat) (t : Traces.Table) : List Trace := t.rows.map fun (r : Traces.Row) =>
  let from_ := if t.fields then at_+(r.site-p) else at_
  trace c.bytes ((from_ : Int)+r.start).toNat r

/-- What Bald has to show: the joined table fits its inputs and is sorted, no row reaches into the next one unless its object contradicts it, each row
that an input wants is there, and the others are about code that no input has. -/
theorem traceable_of {c : Case} {at_ p : Nat} {t : Traces.Table} {tables : List Traces.Table} {told : List Told}
    (asked : c.traced = some (tables,told)) (found : c.traces = some (at_,p,t)) (sorted : t.sorted = true)
    (agree : ∀ s ∈ tables, s.version = t.version ∧ s.abi = t.abi ∧ (s.pointers = true ∨ t.pointers = false))
    (apart : ∀ x ∈ (c.said at_ p t).zip ((c.said at_ p t).drop 1), x.1.1 ≤ x.2.1 ∧ (x.1.1+x.1.2.1 ≤ x.2.1 ∨ x.1 = x.2 ∨ astray told x.1 = true))
    (there : ∀ w ∈ told.map (·.1), w ∈ c.said at_ p t)
    (clear : ∀ r ∈ c.said at_ p t, r ∉ told.map (·.1) → ∀ x ∈ c.present, (c.data x.1).code = true → (c.data x.1).size ≠ 0 →
      r.1+r.2.1 ≤ x.2 ∨ x.2+(c.data x.1).size ≤ r.1) : c.traceable = true := by
  unfold traceable
  rw [asked]
  simp only [Option.bind_eq_bind,Option.bind_some,found]
  have g1 : (t.sorted && tables.all fun s => s.version == t.version && s.abi == t.abi && (s.pointers || !t.pointers)) = true := by
    simp only [sorted,Bool.true_and,List.all_eq_true]
    intro s mem
    obtain ⟨a,b,e⟩ := agree s mem
    rcases e with e | e <;> simp [a,b,e]
  have g2 : (((c.said at_ p t).zip ((c.said at_ p t).drop 1)).all fun (x : Trace × Trace) => x.1.1 ≤ x.2.1 && (x.1.1+x.1.2.1 ≤ x.2.1 || x.1 == x.2 || astray told x.1)) = true := by
    rw [List.all_eq_true]; intro x mem
    obtain ⟨o,h | h | h⟩ := apart x mem <;> simp [o,h]
  have g3 : ((told.map (·.1)).all (HashSet.ofList (c.said at_ p t)).contains) = true := by
    rw [List.all_eq_true]; intro w mem
    rw [HashSet.contains_ofList]; exact List.contains_iff_mem.mpr (there w mem)
  unfold said at g2 g3 clear
  simp only [g1,g2,g3,guard,ite_true,Option.bind_some,Option.pure_def,Option.getD_some]
  rw [List.all_eq_true]; intro r mem
  by_cases known : r ∈ told.map (·.1)
  · rw [Bool.or_eq_true]; left
    rw [HashSet.contains_ofList]; exact List.contains_iff_mem.mpr known
  · rw [Bool.or_eq_true]; right
    rw [List.all_eq_true]; intro x own
    have h := List.mem_filter.mp own
    simp only [Bool.and_eq_true,bne_iff_ne] at h
    simpa using clear r mem known x h.1 h.2.1 h.2.2

/-- A loop that adds to its state what each element says. -/
private theorem gathers {σ : Type} (f : α → σ → Option (ForInStep σ)) (P : List α → σ → Prop) : ∀ (l done_ : List α) (init : σ), P done_ init →
    (∀ (done_ : List α) a s, a ∈ l → P done_ s → ∃ s', f a s = some (.yield s') ∧ P (done_++[a]) s') → ∃ s, forIn l init f = some s ∧ P (done_++l) s
  | [], done_, init, start, _ => ⟨init,rfl,by simpa using start⟩
  | a::l, done_, init, start, each => by
    obtain ⟨s,one,next⟩ := each done_ a init (by simp) start
    obtain ⟨t,rest,last⟩ := gathers f P l (done_++[a]) s next fun d b s mem => each d b s (by simp [mem])
    refine ⟨t,?_,by simpa using last⟩
    rw [List.forIn_cons,one]; exact rest

/-- The function that a kept row is about, and what the row says of it. -/
def tells (c : Case) (k : Traces.Kept) : Trace :=
  let file := c.link.source.files[k.file]!
  let s := file.symbols[k.symbol]!
  let base := match s.location with
    | .inside m => (c.home (k.file,m) s.value).getD 0
    | _ => 0
  trace file.sections[k.section_]!.data ((base : Int)+k.addend).toNat k.row

/-- The section of that function, and where it ends. -/
def lies (c : Case) (k : Traces.Kept) : Section × Nat :=
  let file := c.link.source.files[k.file]!
  match file.symbols[k.symbol]!.location with
  | .inside m => ((k.file,m),(c.home (k.file,m) file.sections[m]!.size).getD 0)
  | _ => ((k.file,0),0)

/-- A kept row with its section. -/
def told (c : Case) (k : Traces.Kept) : Told := (c.tells k,c.lies k)

/-- The file has this section. -/
def kept (c : Case) (f n : Nat) : Bool := (c.places.base[((f,n) : Section)]?).isSome

theorem home_some {c : Case} {f n v : Nat} (h : c.kept f n = true) : ∃ a, c.home (f,n) v = some a := by
  unfold kept at h
  obtain ⟨b,is⟩ := Option.isSome_iff_exists.mp h
  exact ⟨b+v,by unfold home; rw [is]; rfl⟩

theorem home_none {c : Case} {f n v : Nat} (h : c.kept f n = false) : c.home (f,n) v = none := by
  unfold kept at h
  have none_ : c.places.base[((f,n) : Section)]? = none := by
    cases g : c.places.base[((f,n) : Section)]? with
    | none => rfl
    | some b => rw [g] at h; cases h
  unfold home; rw [none_]; rfl

/-- A loop that adds to its state, and what follows it. -/
private theorem then_ {σ ζ : Type} {f : α → σ → Option (ForInStep σ)} {l : List α} {init : σ} {k : σ → Option ζ} {R : ζ → Prop} (P : List α → σ → Prop) (start : P [] init)
    (each : ∀ (done_ : List α) a s, a ∈ l → P done_ s → ∃ s', f a s = some (.yield s') ∧ P (done_++[a]) s')
    (last : ∀ s, P l s → ∃ z, k s = some z ∧ R z) : ∃ z, (forIn l init f >>= k) = some z ∧ R z := by
  obtain ⟨s,run,holds⟩ := gathers f P l [] init start each
  obtain ⟨z,is,r⟩ := last s (by simpa using holds)
  exact ⟨z,by rw [run]; exact is,r⟩

/-- The tables of a section, and the rows that a linker keeps of them. -/
structure Sorted (c : Case) (s : Nat × Nat) (ts : List Traces.Table) (kss : List (List Traces.Kept)) : Prop where
  tables : Traces.tables .x86 c.link.source.files[s.1]!.sections[s.2]!.data = .ok ts
  rows : ts.mapM (Traces.keep .x86 s.1 s.2 c.link.source.files[s.1]! (c.kept s.1)) = .ok kss

/-- A section whose tables count. -/
def takesPart (c : Case) (s : Nat × Nat) : Bool := Traces.named c.link.source.files[s.1]!.sections[s.2]! && !c.link.source.dropped[s.1]!.contains s.2

/-- What `traced` does with a row. -/
def takes (c : Case) (s : Nat × Nat) (t : Traces.Table) (row : Traces.Row) (out : List Told) : Option (ForInStep (List Told)) := do
  let q ← c.link.source.files[s.1]!.sections[s.2]!.relocs.find? (·.offset == row.site)
  if q.code == 0 then return .yield out
  guard (Traces.code .x86 t.version == some q.code)
  match c.link.source.files[s.1]!.symbols[q.symbol]!.location with
  | .inside m => match c.home (s.1,m) c.link.source.files[s.1]!.symbols[q.symbol]!.value with
    | some base => return .yield ((trace c.link.source.files[s.1]!.sections[s.2]!.data ((base : Int)+q.addend).toNat row,(s.1,m),(c.home (s.1,m) c.link.source.files[s.1]!.sections[m]!.size).getD 0)::out)
    | _ => return .yield out
  | _ => return .yield out

theorem rows_ok {c : Case} {s : Nat × Nat} {t : Traces.Table} : ∀ (rows : List Traces.Row) (ks : List (Option Traces.Kept)) (out : List Told),
    rows.mapM (fun (r : Traces.Row) => (do
      let some q := c.link.source.files[s.1]!.sections[s.2]!.relocs.find? (·.offset == r.site) | throw s!"{c.link.source.files[s.1]!.path}: a row for stack traces has no function"
      if q.code == 0 then return none
      CoreLink.require (some q.code == Traces.code .x86 t.version && q.less.isNone) s!"{c.link.source.files[s.1]!.path}: unsupported relocation in .sframe"
      let stays := match c.link.source.files[s.1]!.symbols[q.symbol]!.location with
        | .inside n => c.kept s.1 n
        | _ => false
      return if stays then some ⟨s.1,s.2,r,q.symbol,q.addend⟩ else none : CoreLink.Result (Option Traces.Kept))) = .ok ks →
    forIn rows out (c.takes s t) = some (((ks.filterMap id).map c.told).reverse++out) := by
  intro rows
  induction rows with
  | nil => intro ks out h; cases h; rfl
  | cons r rows ih =>
    intro ks out h
    rw [List.mapM_cons] at h
    obtain ⟨k,one,h⟩ := CoreLink.bind_ok.mp h
    obtain ⟨rest,more,h⟩ := CoreLink.bind_ok.mp h
    cases h
    have step : c.takes s t r out = some (.yield ((k.toList.map c.told)++out)) := by
      cases found : c.link.source.files[s.1]!.sections[s.2]!.relocs.find? (·.offset == r.site) with
      | none => rw [found] at one; cases one
      | some q =>
        rw [found] at one
        dsimp only at one
        unfold takes
        rw [found]
        simp only [Option.bind_eq_bind,Option.bind_some]
        by_cases zero : (q.code == 0) = true
        · rw [ite_eq_left zero] at one ⊢
          cases one; rfl
        · rw [ite_eq_right zero] at one ⊢
          obtain ⟨_,fits,one⟩ := CoreLink.bind_ok.mp one
          have fits : (some q.code == Traces.code .x86 t.version && q.less.isNone) = true := by
            unfold CoreLink.require at fits
            split at fits
            · assumption
            · cases fits
          have code_ : (Traces.code .x86 t.version == some q.code) = true := by
            rw [Bool.and_eq_true] at fits
            rw [beq_iff_eq] at fits ⊢; exact fits.1.symm
          simp only [code_,guard,ite_true,Option.bind_some,Option.pure_def]
          cases place : c.link.source.files[s.1]!.symbols[q.symbol]!.location with
          | inside m =>
            rw [place] at one
            dsimp only at one ⊢
            cases lives : c.kept s.1 m with
            | true =>
              simp only [lives,ite_true] at one
              cases one
              obtain ⟨base,isBase⟩ := home_some (v := c.link.source.files[s.1]!.symbols[q.symbol]!.value) lives
              rw [isBase]
              simp [told,tells,lies,place,isBase]
            | false =>
              simp only [lives,Bool.false_eq_true,ite_false] at one
              cases one
              rw [home_none lives]; rfl
          | _ => rw [place] at one; cases one; rfl
    rw [List.forIn_cons,step]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [ih rest _ more]
    cases k <;> simp

theorem keep_rows {c : Case} {s : Nat × Nat} {t : Traces.Table} {ks : List Traces.Kept} {out : List Told}
    (kept_ : Traces.keep .x86 s.1 s.2 c.link.source.files[s.1]! (c.kept s.1) t = .ok ks) : forIn t.rows out (c.takes s t) = some ((ks.map c.told).reverse++out) := by
  unfold Traces.keep at kept_
  obtain ⟨rows,each,is⟩ := CoreLink.bind_ok.mp kept_
  cases is
  exact rows_ok t.rows rows out each

theorem tables_ok {c : Case} {s : Nat × Nat} : ∀ (ts : List Traces.Table) (kss : List (List Traces.Kept)) (st : List Traces.Table × List Told),
    ts.mapM (Traces.keep .x86 s.1 s.2 c.link.source.files[s.1]! (c.kept s.1)) = .ok kss →
    forIn ts st (fun (t : Traces.Table) (st : List Traces.Table × List Told) => do
      let out ← forIn t.rows st.2 (c.takes s t)
      pure (ForInStep.yield (t::st.1,out))) = some (ts.reverse++st.1,((kss.flatten).map c.told).reverse++st.2) := by
  intro ts
  induction ts with
  | nil => intro kss st h; cases h; rfl
  | cons t ts ih =>
    intro kss st h
    rw [List.mapM_cons] at h
    obtain ⟨ks,one,h⟩ := CoreLink.bind_ok.mp h
    obtain ⟨rest,more,h⟩ := CoreLink.bind_ok.mp h
    cases h
    rw [List.forIn_cons,keep_rows one]
    simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    have := ih rest (t::st.1,(ks.map c.told).reverse++st.2) more
    simp only [Option.bind_eq_bind,Option.pure_def] at this
    rw [this]
    simp

theorem traced_ok {c : Case} {ts : Nat × Nat → List Traces.Table} {kss : Nat × Nat → List (List Traces.Kept)}
    (all_ : ∀ s ∈ Live.places c.link.source, c.takesPart s = true → c.Sorted s (ts s) (kss s)) :
    ∃ z, c.traced = some z ∧ (∀ t, t ∈ z.1 ↔ ∃ s ∈ Live.places c.link.source, c.takesPart s = true ∧ t ∈ ts s) ∧
      ∀ w, w ∈ z.2 ↔ ∃ s ∈ Live.places c.link.source, c.takesPart s = true ∧ ∃ k ∈ (kss s).flatten, w = c.told k := by
  unfold traced
  dsimp only
  refine then_ (fun done_ (st : List Traces.Table × List Told) => (∀ t, t ∈ st.1 ↔ ∃ s ∈ done_, c.takesPart s = true ∧ t ∈ ts s) ∧
    ∀ w, w ∈ st.2 ↔ ∃ s ∈ done_, c.takesPart s = true ∧ ∃ k ∈ (kss s).flatten, w = c.told k) (by simp) ?_ ?_
  · intro done_ s st mem holds
    by_cases part : c.takesPart s = true
    · have sorted := all_ s mem part
      have go : (!Traces.named c.link.source.files[s.1]!.sections[s.2]! || c.link.source.dropped[s.1]!.contains s.2) = false := by
        unfold takesPart at part
        cases a : Traces.named c.link.source.files[s.1]!.sections[s.2]! <;> cases b : c.link.source.dropped[s.1]!.contains s.2 <;> simp [a,b] at part ⊢
      rw [go]
      refine ⟨((ts s).reverse++st.1,(((kss s).flatten).map c.told).reverse++st.2),?_,?_⟩
      · have run := tables_ok (ts s) (kss s) st sorted.rows
        rw [ite_eq_right (by decide),sorted.tables]
        exact (congrArg (fun o => o >>= fun (r : List Traces.Table × List Told) => (pure (ForInStep.yield (r.1,r.2)) : Option _)) run)
      · refine ⟨fun t => ?_,fun w => ?_⟩
        · rw [List.mem_append,List.mem_reverse,holds.1 t]
          constructor
          · rintro (h | ⟨x,h1,h2⟩)
            · exact ⟨s,by simp,part,h⟩
            · exact ⟨x,by simp [h1],h2⟩
          · rintro ⟨x,h1,h2,h3⟩
            rcases List.mem_append.mp h1 with h | h
            · exact .inr ⟨x,h,h2,h3⟩
            · rw [List.mem_singleton.mp h] at h3; exact .inl h3
        · rw [List.mem_append,List.mem_reverse,holds.2 w]
          constructor
          · rintro (h | ⟨x,h1,h2⟩)
            · obtain ⟨k,h1,h2⟩ := List.mem_map.mp h
              exact ⟨s,by simp,part,k,h1,h2.symm⟩
            · exact ⟨x,by simp [h1],h2⟩
          · rintro ⟨x,h1,h2,k,h3,h4⟩
            rcases List.mem_append.mp h1 with h | h
            · exact .inr ⟨x,h,h2,k,h3,h4⟩
            · rw [List.mem_singleton.mp h] at h3; exact .inl (List.mem_map.mpr ⟨k,h3,h4.symm⟩)
    · have skip : (!Traces.named c.link.source.files[s.1]!.sections[s.2]! || c.link.source.dropped[s.1]!.contains s.2) = true := by
        unfold takesPart at part
        cases a : Traces.named c.link.source.files[s.1]!.sections[s.2]! <;> cases b : c.link.source.dropped[s.1]!.contains s.2 <;> simp [a,b] at part ⊢
      rw [skip]
      refine ⟨st,rfl,?_,?_⟩
      · intro t; rw [holds.1 t]
        constructor
        · rintro ⟨x,h1,h2⟩; exact ⟨x,by simp [h1],h2⟩
        · rintro ⟨x,h1,h2⟩
          rcases List.mem_append.mp h1 with h | h
          · exact ⟨x,h,h2⟩
          · rw [List.mem_singleton.mp h] at h2; exact absurd h2.1 part
      · intro w; rw [holds.2 w]
        constructor
        · rintro ⟨x,h1,h2⟩; exact ⟨x,by simp [h1],h2⟩
        · rintro ⟨x,h1,h2⟩
          rcases List.mem_append.mp h1 with h | h
          · exact ⟨x,h,h2⟩
          · rw [List.mem_singleton.mp h] at h2; exact absurd h2.1 part
  · intro st holds
    exact ⟨st,rfl,holds⟩

end SystemLink.Meaning.Case
