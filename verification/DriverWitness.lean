import JoinWitness

/-! The assumptions of `driver_system` can hold together. `calls` are functions as the driver calls them, but they only pass on what a run of the Lean linker
gives: `openInputs` has all of it, `contents` writes the file, and `identify` returns the finished one. With them, `Correct`, `Faithful`, `Threads` and
`Drives` hold for every link that is `Slotted`, and the linker that they describe is the Lean linker (`together`). This says nothing about
Bald's own functions. -/
namespace LinkReference.Equivalence.DriverWitness
open CoreLink (Files)
open LinkRoutes LinkSchedule JoinWitness SystemLink.Meaning SystemLink.Stages

/-! ## A run through the tables -/

/-- What the driver does if every function takes this path, and the first of two parallel ones runs first. -/
def follow (t : Fn → List Path) (pick : Fn → Path) : Nat → Fn → Option (List (Atom Call))
  | 0,_ => none
  | n+1,f => if pick f ∈ t f ∧ (pick f).ok = true then steps (follow t pick n) (pick f).events else none
where
  steps (next : Fn → Option (List (Atom Call))) : List Step → Option (List (Atom Call))
  | [] => some []
  | .call c seen :: es => if seen = some false then none else return .call c true :: (← steps next es)
  | .enter f seen :: es => if seen = some false then none else return (← next f) ++ (← steps next es)
  | .fork f a g b :: es => if a = some false ∨ b = some false then none else return ((← next f) ++ (← next g)) ++ (← steps next es)
  | .loop _ seen :: es => if seen = some false then none else steps next es
  | .foreign :: _ => none

theorem fits_true {seen : Option Bool} (h : ¬seen = some false) : Fits seen true := by
  intro r eq; subst eq; cases r <;> simp_all

theorem follow_within {t : Fn → List Path} {pick : Fn → Path} : ∀ {n f as}, follow t pick n f = some as → Within t n f true as
  | 0,_,_,h => by cases h
  | n+1,f,as,h => by
    unfold follow at h
    split at h
    · rename_i here
      refine ⟨pick f,here.1,here.2,?_⟩
      have go : ∀ (es : List Step) as, follow.steps (follow t pick n) es = some as → Runs (Within t n) es as := by
        intro es
        induction es with
        | nil => intro as h; cases h; exact .nil
        | cons e es ih =>
          intro as h
          cases e <;> simp only [follow.steps] at h
          case call c seen =>
            split at h
            · cases h
            · rename_i ok
              simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
              obtain ⟨bs,two,rfl⟩ := h
              exact .call (fits_true ok) (ih _ two)
          case enter g seen =>
            split at h
            · cases h
            · rename_i ok
              simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
              obtain ⟨xs,one,bs,two,rfl⟩ := h
              exact .enter (fits_true ok) (follow_within one) (ih _ two)
          case fork f a g b =>
            split at h
            · cases h
            · rename_i ok
              simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
              obtain ⟨xs,one,ys,two,bs,three,rfl⟩ := h
              exact .fork (fits_true fun e => ok (.inl e)) (fits_true fun e => ok (.inr e)) (follow_within one) (follow_within two) (interleaved xs ys) (ih _ three)
          case loop g seen =>
            split at h
            · cases h
            · rename_i ok; exact .loop (bs := []) (fits_true ok) .done (ih _ h)
          case foreign => cases h
      exact go _ _ h
    · cases h

/-- The first path on which a function succeeds. -/
def pick (f : Fn) : Path := ((table f).find? (·.ok)).getD ⟨[],true⟩
def passes : List (Atom Call) := (follow table pick 40 .link).getD []
theorem passes_is : follow table pick 40 .link = some passes := by decide +kernel
theorem returns : Returns table .link true passes := ⟨40,follow_within passes_is⟩
/-- The driver can't open the files. -/
theorem fails : Returns table .link false [Atom.call Call.openInputs false] := by
  have fit : Fits (some false) false := by intro r h; cases h; rfl
  refine ⟨5,⟨[.enter .linkInner (some false)],false⟩,by decide,rfl,?_⟩
  refine .enter (bs := [Atom.call Call.openInputs false]) (as := []) fit ?_ .nil
  refine ⟨⟨[.enter .runFull (some false)],false⟩,by decide,rfl,?_⟩
  refine .enter (bs := [Atom.call Call.openInputs false]) (as := []) fit ?_ .nil
  refine ⟨⟨[.enter .full (some false)],false⟩,by decide,rfl,?_⟩
  refine .enter (bs := [Atom.call Call.openInputs false]) (as := []) fit ?_ .nil
  exact ⟨⟨[.call .openInputs (some false)],false⟩,by decide,rfl,.call fit .nil⟩

/-! ## The functions -/

def between : Between := ⟨Run,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Run,Unit,Unit,Unit,Unit,Unit⟩

/-- Every byte of a file, with its place. -/
def every (b : ByteArray) : Stores := (List.range b.size).map fun i => (i,b.data[i]!)

theorem write_every (b : ByteArray) : write (zeros b.size) (every b) = b := by
  have go : ∀ n ≤ b.size, (write (zeros b.size) ((List.range n).map fun i => (i,b.data[i]!))).data.size = b.size ∧
      ∀ i, (write (zeros b.size) ((List.range n).map fun i => (i,b.data[i]!))).data[i]? = if i < n then b.data[i]? else (zeros b.size).data[i]? := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by simp [write,zeros],fun i => by simp [write]⟩
    | succ n ih =>
      intro le
      obtain ⟨size,same⟩ := ih (by omega)
      rw [List.range_succ,List.map_append,write_append]
      simp only [List.map_cons,List.map_nil,write,List.foldl_cons,List.foldl_nil,store] at size same ⊢
      refine ⟨by simp [size],fun i => ?_⟩
      rw [Array.getElem?_setIfInBounds]
      have here : n < b.data.size := by have : b.data.size = b.size := rfl; omega
      by_cases e : n = i
      · subst e; simp [size,show n < b.size from by omega]
      · rw [ite_eq_right e,same]
        by_cases l : i < n
        · rw [ite_eq_left l,ite_eq_left (by omega)]
        · rw [ite_eq_right l,ite_eq_right (by omega)]
  obtain ⟨size,same⟩ := go b.size (Nat.le_refl _)
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  change (write (zeros b.size) ((List.range b.size).map fun i => (i,b.data[i]!))).data[i]? = _
  rw [same i]
  split
  · rfl
  · rename_i h
    have a : b.data.size ≤ i := Nat.not_lt.mp h
    rw [Array.getElem?_eq_none a,Array.getElem?_eq_none (by simp [zeros]; exact a)]

open Classical in
noncomputable def calls : Calls between.types where
  openInputs files args := if h : ∃ r, Good files args r then some (h.choose,()) else none
  select _ _ _ := some []
  parse _ := some ()
  comdat _ _ := some ()
  globals _ _ := some ()
  edges _ _ := some ()
  winners _ _ _ _ := ()
  bind _ _ _ _ := some ()
  overlaps _ _ _ := false
  markEarly _ _ _ _ _ := ()
  drain _ _ := ()
  finishMarks _ _ _ _ _ := some fun _ _ => true
  collect _ _ _ _ _ := some fun _ _ => true
  collects _ := false
  kept _ _ _ := true
  classify _ _ _ := some ()
  undefined _ _ _ _ := some ()
  bin _ _ _ _ := some ()
  references _ _ _ _ := some ()
  scan x _ _ _ _ _ := some x
  place _ _ _ _ _ := some ()
  shape _ _ _ _ _ _ := some ()
  frames _ _ _ _ _ := some ()
  assign _ _ _ _ _ := some ()
  first := ()
  next _ _ _ _ _ := none
  count _ := 0
  sizes _ := []
  sections _ := ()
  extent x _ _ _ _ := some x.own.size
  contents x _ _ _ _ := some ⟨every x.own,[]⟩
  dynamic _ _ _ _ _ := some []
  unwind _ _ _ _ _ := some []
  tables _ _ _ _ _ := some []
  headers _ _ _ _ _ := some []
  identify x b := if b = x.own then some x.out else none

/-- What the values of these functions mean: as in [JoinWitness](JoinWitness.lean). -/
def meanings : Meanings (LinkRoutes.Program between.types) between.Slots (between.Sections × between.Addresses) where
  on := Slotted
  knows x p kept := (∃ files args, Good files args x.settings) ∧ p = Selection.grown (Run.p x.settings) (Run.extra x.settings) ∧ kept = fun _ => true
  slots := Run.slots
  changes x := Run.changes x.settings
  places t _ := Run.places t

def programOf (r : Run) : LinkRoutes.Program between.types := ⟨r,[],(),fun _ _ => true⟩

theorem select_some {files args x} (h : (driven calls).select files args = some x) : ∃ r, Good files args r ∧ x = programOf r := by
  change Stage.inputs calls files args = some x at h
  by_cases ex : ∃ r, Good files args r
  · refine ⟨ex.choose,ex.choose_spec,?_⟩
    have : Stage.inputs calls files args = some (programOf ex.choose) := by
      simp [Stage.inputs,Stage.bind,Stage.live,calls,programOf,dite_eq_left ex]; rfl
    exact Option.some.inj (h.symm.trans this)
  · simp [Stage.inputs,calls,dite_eq_right ex] at h

theorem select_good {files args r} (h : Good files args r) : ((driven calls).select files args).isSome := by
  change (Stage.inputs calls files args).isSome
  simp [Stage.inputs,Stage.bind,Stage.live,calls,dite_eq_left (⟨r,h⟩ : ∃ r, Good files args r)]; rfl

theorem scans (p : LinkRoutes.Program between.types) : (driven calls).scan p = some p.settings := rfl
theorem writes (p : LinkRoutes.Program between.types) (t l) : (driven calls).write p t l = some (Run.own p.settings) := by
  have e : LinkRoutes.Stage.extent calls p l.1 l.2 = some (Run.own p.settings).size := rfl
  have a (old : ByteArray) : LinkRoutes.Stage.apply calls p l.1 l.2 old = some (write old (every (Run.own p.settings))) := rfl
  have r (old : ByteArray) : LinkRoutes.Stage.rewrite calls p l.1 l.2 old = some old := rfl
  have h (old : ByteArray) : LinkRoutes.Stage.headers calls p l.1 l.2 old = some old := rfl
  change (do let image ← LinkRoutes.Stage.apply calls p l.1 l.2 (zeros (← LinkRoutes.Stage.extent calls p l.1 l.2)); LinkRoutes.Stage.headers calls p l.1 l.2 (← LinkRoutes.Stage.rewrite calls p l.1 l.2 image)) = _
  simp only [e,a,r,h,Option.bind_eq_bind,Option.bind_some,write_every]

theorem finishes (p : LinkRoutes.Program between.types) (l) : (driven calls).finish p l (Run.own p.settings) = some (Run.out p.settings) := by
  change (if Run.own p.settings = Run.own p.settings then some (Run.out p.settings) else none) = _
  exact ite_eq_left rfl

theorem correct : Correct (driven calls) meanings where
  select := {
    sound := fun files args p x linked chosen => by
      obtain ⟨r,good,rfl⟩ := select_some chosen
      cases asks_one linked.2.1 good.asks
      exact ⟨r.extra,fun _ => true,linked,good.allowed,⟨files,args,good⟩,rfl,rfl⟩
    complete := fun files args p linked => .inl (by obtain ⟨r,good⟩ := selects linked; exact select_good good) }
  scan := {
    sound := fun files args p extra kept x t chose scanned => by
      cases (scans x).symm.trans scanned
      obtain ⟨⟨_,_,good⟩,same,rfl⟩ := chose.knows
      rw [same]; exact good.enough
    complete := fun _ _ _ _ _ _ _ => .inl rfl }
  refuses files args on clash := by
    unfold Pipeline.link
    cases h : (driven calls).select files args with
    | none => rfl
    | some x =>
      obtain ⟨r,good,_⟩ := select_some h
      have := good.out
      rw [reference_clashes clash] at this; cases this
  owes stage files args p extra kept x t l b f ready written bytes opened := by
    cases (scans x).symm.trans ready.scanned
    cases (writes x _ l).symm.trans written
    obtain ⟨⟨_,_,good⟩,same,_⟩ := ready.chose.knows
    cases good.opened.symm.trans opened
    intro c mem _
    rw [same] at mem
    exact good.right c mem
  limits files args p extra kept x t l b f ready written bytes opened := by
    cases (scans x).symm.trans ready.scanned
    cases (writes x _ l).symm.trans written
    obtain ⟨⟨_,_,good⟩,same,_⟩ := ready.chose.knows
    cases good.opened.symm.trans opened
    rw [same]
    exact good.bounded
  completes := {
    place := fun _ _ _ _ _ _ _ _ _ => .inl rfl
    write := fun _ _ _ _ _ x t l _ => .inl (by rw [writes]; rfl)
    opens := fun files args p extra kept x t l b ready written => by
      cases (scans x).symm.trans ready.scanned
      cases (writes x _ l).symm.trans written
      obtain ⟨⟨_,_,good⟩,_,_⟩ := ready.chose.knows
      exact ⟨_,good.opened⟩
    finish := fun files args p extra kept x t l b ready written => by
      cases (writes x _ l).symm.trans written
      obtain ⟨⟨_,_,good⟩,_,_⟩ := ready.chose.knows
      exact ⟨_,finishes x l,good.behind⟩ }

/-! ## The driver -/

theorem faithful (files : Files) (args : List String) : Faithful calls files args where
  overlap := by intro x xs raw us d s e b _ _ _ _ _ _ h; cases h
  apart := by
    intro p o a one two three four five _ _ _ h1 h2 h3 h4 h5
    cases h1; cases h2; cases h3; cases h4; cases h5
    simp [LinkRoutes.Apart]

/-- Writers that run one after the other. -/
def mix (n : Nat) (ws : List Stores) : ByteArray := write (zeros n) ws.flatten

/-- The state after calls that all succeed. -/
noncomputable def after (files : Files) (args : List String) : List (Atom Call) → State between.types → Option (State between.types)
  | [],s => some s
  | .call c true :: as,s => (act calls mix files args s c).bind fun t => t.bind (after files args as)
  | _ :: _,_ => none

theorem does_after {files args} : ∀ {as s t}, after files args as s = some t → Does calls mix files args s as t
  | [],_,_,h => by cases h; exact .nil
  | .call c true :: as,s,t,h => by
    unfold after at h
    obtain ⟨u,one,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,rfl,h⟩ := Option.bind_eq_some_iff.mp h
    exact .returned one (does_after h)
  | .call c false :: as,_,_,h => by cases h
  | .foreign :: as,_,_,h => by cases h

theorem does_pass {files args} {x : Run} (h : calls.openInputs files args = some (x,())) :
    ∃ s, Does calls mix files args (start calls) passes s ∧ s.out = some x.out := by
  have all : passes = Atom.call Call.openInputs true :: (passes.drop 1).dropLast ++ [Atom.call Call.identify true] := by decide +kernel
  have step : act calls mix files args (start calls) .openInputs = some (some {start calls with command := some (x,())}) := by
    simp only [act,h]; rfl
  have made : ∃ s, after files args ((passes.drop 1).dropLast) {start calls with command := some (x,())} = some s ∧ s.command = some (x,()) ∧ s.size = some x.own.size ∧
      s.contents = some ⟨every x.own,[]⟩ ∧ s.dynamic = some [] ∧ s.unwind = some [] ∧ s.tables = some [] ∧ s.headers = some [] := ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨s,ran,command,size,contents,dynamic,unwind,tables,headers⟩ := made
  have whole : mix x.own.size [every x.own ++ [],[],[],[],[]] = x.own := by
    change write (zeros x.own.size) ([every x.own ++ [],[],[],[],[]] : List Stores).flatten = x.own
    simp only [List.append_nil,List.flatten_cons,List.flatten_nil]
    exact write_every x.own
  have last : act calls mix files args s .identify = some (some {s with out := some x.out}) := by
    have i : calls.identify x (mix x.own.size [every x.own ++ [],[],[],[],[]]) = some x.out := by rw [whole]; exact ite_eq_left rfl
    simp only [act,command,size,contents,dynamic,unwind,tables,headers,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    change some ((calls.identify x _).bind _) = _
    rw [i]; rfl
  have append : ∀ (as bs : List (Atom Call)) (s : State between.types), after files args (as ++ bs) s = (after files args as s).bind (after files args bs) := by
    intro as bs
    induction as with
    | nil => intro s; rfl
    | cons a as ih =>
      intro s
      match a with
      | .call c true =>
        simp only [List.cons_append,after]
        cases act calls mix files args s c with
        | none => rfl
        | some t => cases t with
          | none => rfl
          | some t => exact ih t
      | .call c false | .foreign => rfl
  refine ⟨{s with out := some x.out},does_after ?_,rfl⟩
  rw [all,List.cons_append]
  change ((act calls mix files args (start calls) .openInputs).bind fun t => t.bind (after files args _)) = _
  rw [step,Option.bind_some,Option.bind_some,append,ran,Option.bind_some]
  change ((act calls mix files args s .identify).bind fun t => t.bind (after files args [])) = _
  rw [last]; rfl

/-- The driver with these functions is the Lean linker, for each link that is `Slotted`. -/
theorem drives : Drives calls mix Slotted reference := by
  intro files args on meant
  by_cases ex : ∃ r, Good files args r
  · have opened : calls.openInputs files args = some (ex.choose,()) := dite_eq_left ex
    obtain ⟨s,does,out⟩ := does_pass opened
    exact ⟨true,passes,s,returns,does,fun _ => by decide +kernel,ex.choose_spec.out.trans out.symm⟩
  · have closed : calls.openInputs files args = none := dite_eq_right ex
    refine ⟨false,[Atom.call Call.openInputs false],start calls,fails,.failed ?_ .nil,fun _ => by simp,?_⟩
    · simp only [act,closed]; rfl
    · cases made : reference files args with
      | none => rfl
      | some b =>
        rcases meant with ⟨p,asks⟩ | clash
        · exact absurd (selects (p := p) ⟨on,asks,by change (reference files args).isSome = true; rw [made]; rfl⟩) ex
        · rw [reference_clashes clash] at made; cases made

/-- All assumptions of `driver_system` hold together: with these functions, for the Lean linker and every link that is `Slotted`. -/
theorem together : Correct (driven calls) meanings ∧ (∀ files args, meanings.on files args → Meant files args → Faithful calls files args) ∧
    LinkRoutes.Threads mix ∧ Drives calls mix meanings.on reference := ⟨correct,fun files args _ _ => faithful files args,in_order,drives⟩

#print axioms together
end LinkReference.Equivalence.DriverWitness
