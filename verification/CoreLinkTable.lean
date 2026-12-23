import CoreLink

/-! The global names of a link: who needs each one and which definition was
chosen. Files enter one at a time, as summaries, and the format's `Join`
settles two definitions of a name. -/
namespace CoreLink
open Std

/-- A definition: a row in the symbol table of a file. Files are numbered in
the order in which they entered the table. -/
structure Choice (δ : Type) where
  file : Nat
  symbol : Nat
  claim : δ
  deriving Repr, Inhabited

structure Global (δ : Type) where
  name : String
  chosen : Option (Choice δ) := none
  /-- Some file wants an archive member loaded for this name. -/
  pulls : Bool := false
  /-- Some file cannot be linked without it. -/
  strict : Bool := false
  deriving Repr, Inhabited

structure Table (δ : Type) where
  /-- The path of each file, for messages. -/
  files : Array String := #[]
  globals : Array (Global δ) := #[]
  index : HashMap String Nat := {}
  deriving Inhabited

namespace Table
variable {δ : Type}

def find? (t : Table δ) (name : String) : Option (Global δ) :=
  t.index[name]?.bind (t.globals[·]?)

/-- Change what is known of a name, which may be new. -/
def put (t : Table δ) (name : String) (f : Global δ → Result (Global δ)) : Result (Table δ) :=
  match t.index[name]? with
  | some i =>
    match t.globals[i]? with
    | some g => do return {t with globals := t.globals.setIfInBounds i (← f g)}
    | none => .error s!"name {name} has no entry"
  | none => do
    -- Number it first: an array still in use would be copied by the push.
    let i := t.globals.size
    return {t with index := t.index.insert name i, globals := t.globals.push (← f {name})}

/-- Take a definition into account. -/
def define (join : Join δ) (files : Array String) (file : Nat) (o : Offer δ) (g : Global δ) : Result (Global δ) :=
  match g.chosen with
  | none => .ok {g with chosen := some ⟨file,o.symbol,o.claim⟩}
  | some c =>
    match join g.name c.claim o.claim with
    | .error e => .error s!"{files.getD file ""}: {e}, first defined in {files.getD c.file ""}"
    | .ok (replace,claim) =>
      .ok {g with chosen := some (if replace then ⟨file,o.symbol,claim⟩ else {c with claim})}

def demand (d : Demand) (g : Global δ) : Result (Global δ) :=
  .ok {g with pulls := g.pulls || d.pulls, strict := g.strict || d.strict}

/-- Note names that something other than a file needs, such as `-u`. -/
def need (t : Table δ) (ds : List Demand) : Result (Table δ) :=
  ds.foldlM (fun t d => t.put d.name (demand d)) t

/-- Let a file into the link. -/
def add (join : Join δ) (t : Table δ) (s : Summary δ) : Result (Table δ) := do
  let file := t.files.size
  let t := {t with files := t.files.push s.path}
  let files := t.files
  (← s.offers.toList.foldlM (fun t o => t.put o.name (define join files file o)) t).need s.demands.toList

/-- A name that an archive member should supply. -/
def _root_.CoreLink.Global.missing (g : Global δ) : Bool := g.chosen.isNone && g.pulls

/-- Whether an archive member with this summary supplies a missing name. -/
def wants (t : Table δ) (s : Summary δ) : Bool :=
  s.offers.any fun o => (t.find? o.name).any Global.missing

/-- Names that the link cannot do without. -/
def undefined (t : Table δ) : List String :=
  (t.globals.toList.filter fun g => g.chosen.isNone && g.strict).map (·.name)

/-- The index finds exactly the entry with the name. -/
def Exact (t : Table δ) : Prop :=
  ∀ (name : String) (i : Nat), t.index[name]? = some i ↔ ∃ g, t.globals[i]? = some g ∧ g.name = name

theorem find_name {t : Table δ} (exact : t.Exact) {name : String} {g : Global δ} (h : t.find? name = some g) :
    g.name = name := by
  obtain ⟨i,hi,hg⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g',hg',eq⟩ := (exact name i).mp hi
  rw [hg] at hg'
  cases hg'
  exact eq

theorem put_exact {t u : Table δ} {name : String} {f : Global δ → Result (Global δ)} (exact : t.Exact)
    (keeps : ∀ g g', f g = .ok g' → g'.name = g.name) (ok : t.put name f = .ok u) :
    u.Exact ∧ u.files = t.files ∧ ∃ g', f ((t.find? name).getD {name}) = .ok g' ∧
      ∀ n, u.find? n = if n = name then some g' else t.find? n := by
  unfold put at ok
  cases hi : t.index[name]? with
  | some i =>
    obtain ⟨g,hg,eq⟩ := (exact name i).mp hi
    simp only [hi,hg,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
    obtain ⟨g',hf,rfl⟩ := ok
    have lt : i < t.globals.size := (Array.getElem?_eq_some_iff.mp hg).1
    have here : (t.globals.setIfInBounds i g')[i]? = some g' := by simp [lt]
    have there : ∀ j, j ≠ i → (t.globals.setIfInBounds i g')[j]? = t.globals[j]? :=
      fun j ne => Array.getElem?_setIfInBounds_ne (Ne.symm ne)
    refine ⟨fun n j => ?_,rfl,g',by simpa [find?,hi,hg] using hf,fun n => ?_⟩
    · rw [exact n j]
      by_cases e : j = i
      · subst e
        simp only [hg,here,Option.some.injEq,exists_eq_left',keeps _ _ hf]
      · simp only [there j e]
    · by_cases e : n = name
      · subst e; simp [find?,hi,lt]
      · rw [ite_eq_right e]
        unfold find?
        simp only
        cases hj : t.index[n]? with
        | none => rfl
        | some j =>
          obtain ⟨h,hh,hn⟩ := (exact n j).mp hj
          have : j ≠ i := by rintro rfl; rw [hg] at hh; cases hh; exact e (hn.symm.trans eq)
          exact there j this
  | none =>
    simp only [hi,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
    obtain ⟨g',hf,rfl⟩ := ok
    have named : g'.name = name := keeps _ _ hf
    have old : ∀ n i, t.index[n]? = some i → i < t.globals.size := fun n i h => by
      obtain ⟨g,hg,_⟩ := (exact n i).mp h
      exact (Array.getElem?_eq_some_iff.mp hg).1
    refine ⟨fun n j => ?_,rfl,g',by simpa [find?,hi] using hf,fun n => ?_⟩
    · simp only [HashMap.getElem?_insert,beq_iff_eq,Array.getElem?_push]
      by_cases e : name = n
      · subst e
        simp only [ite_true,Option.some.injEq]
        constructor
        · rintro rfl; simp [named]
        · rintro ⟨g,hg,eq⟩
          split at hg
          · rename_i h; exact h.symm
          · have := (exact _ _).mpr ⟨g,hg,eq⟩
            rw [hi] at this
            cases this
      · rw [ite_eq_right e,exact n j]
        by_cases s : j = t.globals.size
        · subst s
          simp only [ite_true,Option.some.injEq,exists_eq_left',named,e,iff_false]
          rintro ⟨g,hg,_⟩
          simp at hg
        · simp only [s,ite_false]
    · unfold find?
      simp only [HashMap.getElem?_insert,beq_iff_eq]
      by_cases e : n = name
      · subst e; simp
      · rw [ite_eq_right (Ne.symm e),ite_eq_right e]
        cases hj : t.index[n]? with
        | none => rfl
        | some j =>
          have := old n j hj
          simp only [Option.bind_some,Array.getElem?_push]
          rw [ite_eq_right (by omega)]

/-- What an entry says about the summaries `ss` that entered so far. -/
def Backed (ss : List (Summary δ)) (g : Global δ) : Prop :=
  ∀ c, g.chosen = some c → ∃ s, ss[c.file]? = some s ∧ ∃ o ∈ s.offers, o.name = g.name ∧ o.symbol = c.symbol

/-- `h` knows all that `g` does. -/
def Extends (g h : Global δ) : Prop :=
  (g.chosen.isSome → h.chosen.isSome) ∧ (g.pulls → h.pulls) ∧ (g.strict → h.strict)

private def Grows (t u : Table δ) : Prop :=
  ∀ n g, t.find? n = some g → ∃ h, u.find? n = some h ∧ Extends g h

private theorem Grows.refl (t : Table δ) : Grows t t := fun _ g h => ⟨g,h,id,id,id⟩

private theorem Grows.trans {t u v : Table δ} (a : Grows t u) (b : Grows u v) : Grows t v := fun n g h => by
  obtain ⟨g',h',x,y,z⟩ := a n g h
  obtain ⟨g'',h'',x',y',z'⟩ := b n g' h'
  exact ⟨g'',h'',x' ∘ x,y' ∘ y,z' ∘ z⟩

/-- A run of changes that keep names and `P` only adds to each entry, and
leaves `Q` true of the entry that each one changed. -/
private theorem fold {α : Type} {name : α → String} {f : α → Global δ → Result (Global δ)}
    {P : Global δ → Prop} {Q : α → Global δ → Prop}
    (keeps : ∀ a g g', f a g = .ok g' → g'.name = g.name ∧ Extends g g' ∧ Q a g')
    (up : ∀ a g h, Q a g → Extends g h → Q a h) (new : ∀ n, P {name := n}) {xs : List α} {t u : Table δ}
    (step : ∀ a ∈ xs, ∀ g g', g.name = name a → P g → f a g = .ok g' → P g')
    (exact : t.Exact) (all : ∀ n g, t.find? n = some g → P g)
    (ok : xs.foldlM (fun t a => t.put (name a) (f a)) t = .ok u) :
    u.Exact ∧ u.files = t.files ∧ Grows t u ∧ (∀ n g, u.find? n = some g → P g) ∧
      ∀ a ∈ xs, ∃ g, u.find? (name a) = some g ∧ Q a g := by
  induction xs generalizing t with
  | nil => cases ok; exact ⟨exact,rfl,.refl _,all,by simp⟩
  | cons a xs ih =>
    obtain ⟨v,one,ok⟩ := bind_ok.mp (by simpa only [List.foldlM_cons] using ok)
    obtain ⟨ev,fv,g',hf,look⟩ := put_exact exact (fun g g' h => (keeps a g g' h).1) one
    obtain ⟨_,ext,q⟩ := keeps a _ _ hf
    have grows : Grows t v := fun n g h => by
      rw [look n]
      split
      · rename_i e
        subst e
        rw [h] at ext
        exact ⟨g',rfl,ext⟩
      · exact ⟨g,h,id,id,id⟩
    have held : ∀ n g, v.find? n = some g → P g := fun n g h => by
      rw [look n] at h
      split at h
      · cases h
        refine step a List.mem_cons_self _ _ ?_ ?_ hf
        · cases e : t.find? (name a) with
          | none => rfl
          | some g => exact find_name exact e
        · cases e : t.find? (name a) with
          | none => exact new _
          | some g => exact all _ _ e
      · exact all n g h
    obtain ⟨eu,fu,gu,pu,qu⟩ := ih (fun b hb => step b (List.mem_cons_of_mem _ hb)) ev held ok
    refine ⟨eu,fu.trans fv,grows.trans gu,pu,fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨h,found,e⟩ := gu (name b) g' (by simp [look])
      exact ⟨h,found,up _ _ _ q e⟩
    · exact qu b hb

private theorem define_ok {join : Join δ} {files : Array String} {file : Nat} {o : Offer δ} {g g' : Global δ}
    (ok : define join files file o g = .ok g') :
    g'.name = g.name ∧ Extends g g' ∧ g'.chosen.isSome ∧
      ∀ c, g'.chosen = some c → (c.file = file ∧ c.symbol = o.symbol) ∨
        ∃ d, g.chosen = some d ∧ c.file = d.file ∧ c.symbol = d.symbol := by
  unfold define at ok
  split at ok
  · cases ok
    exact ⟨rfl,⟨fun _ => rfl,id,id⟩,rfl,fun c h => by cases h; exact .inl ⟨rfl,rfl⟩⟩
  · rename_i d hd
    split at ok
    · cases ok
    · cases ok
      refine ⟨rfl,⟨fun _ => rfl,id,id⟩,rfl,fun c h => ?_⟩
      simp only [Option.some.injEq] at h
      subst h
      split
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨d,hd,rfl,rfl⟩

private theorem demand_ok {d : Demand} {g g' : Global δ} (ok : demand d g = .ok g') :
    g'.name = g.name ∧ g'.chosen = g.chosen ∧ Extends g g' ∧ (d.pulls → g'.pulls) ∧ (d.strict → g'.strict) := by
  cases ok
  refine ⟨rfl,rfl,⟨id,?_,?_⟩,?_,?_⟩ <;> simp +contextual

/-- The table tells the truth about the summaries that entered it. -/
structure Sound (t : Table δ) (ss : List (Summary δ)) : Prop where
  exact : t.Exact
  files : t.files.size = ss.length
  /-- A choice is a definition of that name in one of the files. -/
  real : ∀ n g, t.find? n = some g → Backed ss g
  /-- A name that some file defines has a choice. -/
  offered : ∀ s ∈ ss, ∀ o ∈ s.offers, ∃ g, t.find? o.name = some g ∧ g.chosen.isSome
  demanded : ∀ s ∈ ss, ∀ d ∈ s.demands, ∃ g, t.find? d.name = some g ∧ (d.pulls → g.pulls) ∧ (d.strict → g.strict)

theorem empty_sound : Sound ({} : Table δ) [] :=
  ⟨fun n i => by simp,rfl,fun n g h => by simp [find?] at h,by simp,by simp⟩

private theorem need_ok {t u : Table δ} {ds : List Demand} {ss : List (Summary δ)} (exact : t.Exact)
    (real : ∀ n g, t.find? n = some g → Backed ss g) (ok : t.need ds = .ok u) :
    u.Exact ∧ u.files = t.files ∧ Grows t u ∧ (∀ n g, u.find? n = some g → Backed ss g) ∧
      ∀ d ∈ ds, ∃ g, u.find? d.name = some g ∧ (d.pulls → g.pulls) ∧ (d.strict → g.strict) :=
  fold (name := Demand.name) (f := demand) (P := Backed ss) (Q := fun d g => (d.pulls → g.pulls) ∧ (d.strict → g.strict))
    (fun _ _ _ h => ⟨(demand_ok h).1,(demand_ok h).2.2⟩)
    (fun _ _ _ q e => ⟨e.2.1 ∘ q.1,e.2.2 ∘ q.2⟩) (fun _ _ h => by cases h)
    (fun _ _ g g' _ p h c hc => by
      obtain ⟨name,same,_⟩ := demand_ok h
      rw [name]
      exact p c (same ▸ hc)) exact real ok

theorem need_sound {t u : Table δ} {ds : List Demand} {ss : List (Summary δ)} (h : t.Sound ss)
    (ok : t.need ds = .ok u) : u.Sound ss := by
  obtain ⟨exact,files,grows,real,_⟩ := need_ok h.exact h.real ok
  refine ⟨exact,by rw [files]; exact h.files,real,fun s hs o ho => ?_,fun s hs d hd => ?_⟩
  · obtain ⟨g,hg,some_⟩ := h.offered s hs o ho
    obtain ⟨g',hg',e⟩ := grows _ _ hg
    exact ⟨g',hg',e.1 some_⟩
  · obtain ⟨g,hg,a,b⟩ := h.demanded s hs d hd
    obtain ⟨g',hg',e⟩ := grows _ _ hg
    exact ⟨g',hg',e.2.1 ∘ a,e.2.2 ∘ b⟩

theorem add_sound {join : Join δ} {t u : Table δ} {s : Summary δ} {ss : List (Summary δ)} (h : t.Sound ss)
    (ok : t.add join s = .ok u) : u.Sound (ss++[s]) := by
  obtain ⟨v,offers,needs⟩ := bind_ok.mp ok
  have wide : ∀ n g, t.find? n = some g → Backed (ss++[s]) g := fun n g hg c hc => by
    obtain ⟨r,hr,x⟩ := h.real n g hg c hc
    exact ⟨r,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1]; exact hr,x⟩
  obtain ⟨ev,fv,gv,rv,qv⟩ := fold (t := {t with files := t.files.push s.path}) (name := Offer.name)
    (P := Backed (ss++[s])) (Q := fun _ g => g.chosen.isSome)
    (fun _ _ _ h => ⟨(define_ok h).1,(define_ok h).2.1,(define_ok h).2.2.1⟩)
    (fun _ _ _ q e => e.1 q) (fun _ _ h => by cases h)
    (fun o ho g g' named p hf c hc => by
      obtain ⟨name,_,_,from_⟩ := define_ok hf
      rw [name]
      rcases from_ c hc with ⟨file,row⟩ | ⟨d,hd,file,row⟩
      · exact ⟨s,by rw [file,h.files]; simp,o,Array.mem_toList_iff.mp ho,named.symm,row.symm⟩
      · rw [file,row]; exact p d hd) h.exact wide offers
  obtain ⟨eu,fu,gu,ru,du⟩ := need_ok ev rv needs
  have grows := gv.trans gu
  refine ⟨eu,by rw [fu,fv]; simp [h.files],ru,fun r hr o ho => ?_,fun r hr d hd => ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨g,hg,some_⟩ := h.offered r hr o ho
      obtain ⟨g',hg',e⟩ := grows _ _ hg
      exact ⟨g',hg',e.1 some_⟩
    · cases List.mem_singleton.mp hr
      obtain ⟨g,hg,some_⟩ := qv o (Array.mem_toList_iff.mpr ho)
      obtain ⟨g',hg',e⟩ := gu _ _ hg
      exact ⟨g',hg',e.1 some_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨g,hg,a,b⟩ := h.demanded r hr d hd
      obtain ⟨g',hg',e⟩ := grows _ _ hg
      exact ⟨g',hg',e.2.1 ∘ a,e.2.2 ∘ b⟩
    · cases List.mem_singleton.mp hr
      exact du d (Array.mem_toList_iff.mpr hd)

/-- Each name that a file cannot do without has a definition with that name in
one of the files, unless it is listed as undefined. -/
theorem defined {t : Table δ} {ss : List (Summary δ)} (h : t.Sound ss)
    {s : Summary δ} (hs : s ∈ ss) {d : Demand} (hd : d ∈ s.demands) (strict : d.strict) (there : d.name ∉ t.undefined) :
    ∃ g c r, t.find? d.name = some g ∧ g.chosen = some c ∧ ss[c.file]? = some r ∧
      ∃ o ∈ r.offers, o.name = d.name ∧ o.symbol = c.symbol := by
  obtain ⟨g,hg,_,b⟩ := h.demanded s hs d hd
  have named := find_name h.exact hg
  cases hc : g.chosen with
  | none =>
    exfalso
    obtain ⟨i,_,mem⟩ := Option.bind_eq_some_iff.mp hg
    have : g.name ∈ t.undefined := List.mem_map_of_mem
      (List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr (Array.mem_of_getElem? mem),by simp [hc,b strict]⟩)
    exact there (named ▸ this)
  | some c =>
    obtain ⟨r,hr,o,ho,name,row⟩ := h.real _ _ hg c hc
    exact ⟨g,c,r,hg,hc,hr,o,ho,name.trans named,row⟩

theorem resolved {t : Table δ} {ss : List (Summary δ)} (h : t.Sound ss) (none : t.undefined = [])
    {s : Summary δ} (hs : s ∈ ss) {d : Demand} (hd : d ∈ s.demands) (strict : d.strict) :
    ∃ g c r, t.find? d.name = some g ∧ g.chosen = some c ∧ ss[c.file]? = some r ∧
      ∃ o ∈ r.offers, o.name = d.name ∧ o.symbol = c.symbol :=
  defined h hs hd strict (by simp [none])

end Table
end CoreLink
