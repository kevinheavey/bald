import MachoLinkWalked

/-! What a walk starts with, from the roots that Bald finds in each object to those of the claim (`Walked.Starts`). -/
namespace MachoLink
open CoreLink

namespace Read
/-- N_PEXT. -/
def Row.hidden (y : Row) : Bool := y.type &&& 0x10 != 0
/-- `.no_dead_strip` or REFERENCED_DYNAMICALLY. -/
def Row.pinned (y : Row) : Bool := y.desc &&& 0x30 != 0
/-- A weak definition that a linker may hide. -/
def Row.automatic (y : Row) : Bool := y.weak && y.desc &&& 0x40 != 0
end Read

namespace Bald
open Read Meaning

/-- Row `r` of object `o` is a definition in atom `n`. -/
def Walked.Home (w : Walked) (o r n : Nat) (y : Row) : Prop :=
  ∃ q, w.parts o = some q ∧ q.held.rows[r]? = some y ∧ y.stab = false ∧ y.kind = 0xe ∧ q.home[r]? = some n ∧ n < q.held.sections.length

/-- What `collect` knows of the command. -/
structure Wishes where
  /-- Other images may find the name. -/
  shows : String → Bool
  /-- And the command says so by naming what to export. -/
  auto : Bool
  /-- By object and row: a label. It stands for no data of its own. -/
  label : Nat → Nat → Bool

def Wishes.finds (a : Wishes) (y : Row) : Bool := y.external && !y.hidden && (a.auto || !y.automatic) && a.shows y.name

variable (w : Walked) (a : Wishes)

/-- Another file's definition replaces this weak one. -/
def Walked.Loses (o r n : Nat) (y : Row) : Prop := w.Home o r n y ∧ y.external = true ∧ y.weak = true ∧ w.leads y.name ≠ some (o,n)

/-- Only definitions that lose name the atom. -/
def Walked.Only (o n : Nat) : Prop :=
  (∃ r y, w.Loses o r n y) ∧ ∀ r y, w.Home o r n y → (y.external = true ∨ a.label o r = false) → w.Loses o r n y

/-- Even if an object doesn't promise that its sections may be cut, Bald drops unused parts of these. -/
def splitNames (segment name : String) : Bool :=
  segment == "__TEXT" && name == "__eh_frame" || segment == "__DATA" && name == "__cfstring" || segment == "__DATA" &&
    ["__objc_classrefs","__objc_catlist","__objc_nlcatlist","__objc_classlist","__objc_nlclslist"].any (name.startsWith ·)

/-- And of literals and pointers that dyld binds. -/
def splitTypes : List Nat := [2,3,4,6,14]

/-- **What an object starts the walk with**, as `roots_exact` proves of the Rust. -/
structure Walked.Rooted : Prop where
  own : ∀ o r n y, w.Home o r n y → (y.external && y.weak) = false → (y.pinned || a.finds y) = true → w.live o n
  /-- Of a weak definition that others may find, the one that the link chose. -/
  chosen : ∀ o r n y, w.Home o r n y → y.external = true → y.weak = true → a.finds y = true → ∀ z, w.leads y.name = some z → w.live z.1 z.2
  pinned : ∀ o r n y, w.Home o r n y → y.external = true → y.weak = true → y.pinned = true → w.leads y.name = some (o,n) → w.live o n
  lost : ∀ o r n y, w.Loses o r n y → ¬w.Only a o n → (y.pinned || a.shows y.name) = true → w.live o n
  typed : ∀ o n q s, w.parts o = some q → q.held.sections[n]? = some s → [9,10].contains (s.flags%256) = true ∨ s.flags &&& 0x10000000 ≠ 0 →
    ¬w.Only a o n → w.live o n
  whole : ∀ o n q s, w.parts o = some q → q.held.sections[n]? = some s → q.held.atoms = false → splitTypes.contains (s.flags%256) = false →
    s.flags &&& 0x2000000 = 0 → splitNames s.segment s.name = false → ¬w.Only a o n → w.live o n

/-- Some object has a definition of the name that others may find. If it is strong, it counts. -/
def Walked.Open (name : String) : Prop :=
  ∃ o r n y, w.Home o r n y ∧ y.name = name ∧ y.external = true ∧ y.hidden = false ∧ y.automatic = false ∧ (y.weak = false → w.leads name = some (o,n))

variable {w a} {l : Link} {x : Selected}

/-- So the definition that counts is a root. -/
theorem Walked.Rooted.found (rooted : w.Rooted a) {name : String} (open_ : w.Open name) (shown : a.shows name = true) {z} (leads : w.leads name = some z) : w.live z.1 z.2 := by
  obtain ⟨o,r,n,y,home,rfl,ext,plain,auto_,strong⟩ := open_
  have finds : a.finds y = true := by simp [Wishes.finds,ext,plain,auto_,shown]
  cases h : y.weak with
  | true => exact rooted.chosen o r n y home ext h finds _ leads
  | false =>
    have := strong h
    rw [leads] at this
    cases this
    exact rooted.own o r n y home (by simp [h]) (by simp [finds])

/-- The symbol, as the row that Bald has of it. -/
structure RowOf (y : Row) (s : Symbol) : Prop where
  name : y.name = s.name
  external : y.external = s.external
  hidden : y.hidden = s.hidden
  desc : y.desc = s.desc

/-- Another definition of the name counts. -/
def _root_.MachoLink.Job.replaced (j : Job) (name : String) (f k : Nat) : Bool := (j.resolved.chosen name).any fun c => c.file != f || c.symbol != k

/-- **What Bald's roots need to include those of the claim**, for a piece `p` of object `o` in atom `n`. -/
structure Fits (w : Walked) (a : Wishes) (l : Link) (x : Selected) (p : MachoLink.Piece) (f o n : Nat) : Prop where
  section_ : ∀ q s, w.parts o = some q → q.held.sections[n]? = some s → s.flags = p.flags ∧ s.segment = p.segment ∧ s.name = p.name ∧
    q.held.atoms = l.job.resolved.files[f]!.atoms
  /-- The Lean linker adds symbols for references in `__eh_frame`. They are local, and nothing pins them. -/
  symbols : ∀ k ∈ p.symbols, ∀ s, l.job.resolved.files[f]!.symbols[k]? = some s → (s.external || Job.pinned s) = true →
    (∃ r y, w.Home o r n y ∧ RowOf y s) ∧ (s.external = true → s.claim.isSome = true)
  /-- The names lead to the definitions that the link chooses, and only weak ones lose. -/
  leads : ∀ k ∈ p.symbols, ∀ s, l.job.resolved.files[f]!.symbols[k]? = some s → s.claim.isSome = true →
    if l.job.replaced s.name f k then s.weak = true ∧ w.leads s.name ≠ some (o,n) else w.leads s.name = some (o,n)
  /-- If all names of the atom lose, then so do those of the piece. -/
  whole : (∀ k ∈ p.symbols, ∀ s, l.job.resolved.files[f]!.symbols[k]? = some s → s.claim.isSome = false) → ¬w.Only a o n
  /-- If others can find the chosen definition, some object has it in the open. -/
  visible : ∀ k ∈ p.symbols, ∀ s c, l.job.resolved.files[f]!.symbols[k]? = some s → s.external = true → l.job.resolved.chosen s.name = some c → c.claim.hidden = false →
    w.Open s.name

private theorem any_some {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ x, o = some x ∧ p x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨x,rfl,h⟩

theorem RowOf.weak {y : Row} {s : Symbol} (same : RowOf y s) (kind : y.kind = 0xe) : y.weak = s.weak := by
  unfold Row.weak Symbol.weak
  rw [kind,same.desc]; rfl

/-- A piece that isn't lost has a name that counts, or none. -/
theorem Fits.not_only {p : MachoLink.Piece} {f o n : Nat} (fits : Fits w a l x p f o n) (own : p.file = some f) (kept : l.job.lost p = false) : ¬w.Only a o n := by
  by_cases none_ : ∀ k ∈ p.symbols, ∀ s, l.job.resolved.files[f]!.symbols[k]? = some s → s.claim.isSome = false
  · exact fits.whole none_
  · -- One of the names counts.
    have : ∃ k ∈ p.symbols, ∃ s, l.job.resolved.files[f]!.symbols[k]? = some s ∧ s.claim.isSome = true ∧ l.job.replaced s.name f k = false := by
      unfold Job.lost at kept
      rw [own] at kept
      dsimp only at kept
      refine Classical.byContradiction fun no => ?_
      refine absurd kept ?_
      rw [Bool.not_eq_false,Bool.and_eq_true]
      constructor
      · rw [Bool.not_eq_true',List.isEmpty_eq_false_iff]
        intro empty
        refine none_ fun k mem s hs => ?_
        cases h : s.claim.isSome with
        | false => rfl
        | true =>
          have : (k,s) ∈ (p.symbols.toList.filterMap fun i => (l.job.resolved.files[f]!.symbols[i]?).filter (·.claim.isSome) |>.map (i,·)) :=
            List.mem_filterMap.mpr ⟨k,Array.mem_toList_iff.mpr mem,by simp [hs,h]⟩
          rw [empty] at this; cases this
      · rw [List.all_eq_true]
        rintro ⟨k,s⟩ mem
        obtain ⟨k',mem',h⟩ := List.mem_filterMap.mp mem
        obtain ⟨s',hs,e⟩ := Option.map_eq_some_iff.mp h
        cases e
        obtain ⟨hs,claim⟩ := Option.filter_eq_some_iff.mp hs
        cases h : l.job.replaced s.name f k with
        | true => exact h
        | false => exact absurd ⟨k,Array.mem_toList_iff.mp mem',s,hs,claim,h⟩ no
    obtain ⟨k,mem,s,hs,claim,here⟩ := this
    have ext : s.external = true := by
      cases h : s.external with
      | true => rfl
      | false => simp [Symbol.claim,h] at claim
    obtain ⟨⟨r,y,home,same⟩,_⟩ := fits.symbols k mem s hs (by rw [ext]; rfl)
    have to_ := fits.leads k mem s hs claim
    rw [here] at to_
    intro only_
    exact (only_.2 r y home (.inl (same.external.trans ext))).2.2.2 (by rw [same.name]; exact to_)

/-- **All roots of the claim are among Bald's.** -/
theorem Walked.Rooted.roots (rooted : w.Rooted a) (lists : Pieces.Lists l.job.resolved l.job.resolved.files.size l.pieces) (reads : w.Reads l x)
    (collect : l.job.options.collect = true) (shows_ : ∀ name, l.job.keeps = true → l.job.shows name = true → a.shows name = true)
    -- Tentative storage is no root. The Lean linker's own files have `__objc_imageinfo`, which refers to nothing.
    (made : ∀ (i : Nat) p, l.pieces.all[i]? = some p → l.root p = true → ∃ f, p.file = some f ∧ (x.object f = none → p.fixups = #[]))
    (fits : ∀ (i : Nat) p f o n, l.pieces.all[i]? = some p → l.root p = true → p.file = some f → x.object f = some o → w.Has x p o n → Fits w a l x p f o n) :
    ∀ i < l.pieces.all.size, l.root l.pieces.all[i]! = true → ∀ j, Through l x i j → w.Keeps l x j := by
  intro i lt root
  have at_ : l.pieces.all[i]? = some l.pieces.all[i]! := by rw [Array.getElem?_eq_getElem lt,getElem!_pos l.pieces.all _ lt]
  generalize same_ : l.pieces.all[i]! = p at at_ root
  obtain ⟨f,own,alone⟩ := made i p at_ root
  cases object : x.object f with
  | none =>
    intro j through
    cases through with
    | here => unfold Walked.Keeps; rw [same_,own]; dsimp only; rw [object]; trivial
    | made _ _ mem => rw [same_,alone object] at mem; simp at mem
  | some o =>
  obtain ⟨n,has⟩ := has_some lists reads at_ own object
  have fits := fits i p f o n at_ root own object has
  refine kept_here at_ has ?_
  obtain ⟨q,parts,known,debug⟩ : ∃ q, w.parts o = some q ∧ n < q.held.sections.length ∧ p.flags &&& 0x2000000 = 0 := by
    obtain ⟨f',q,ps,u,v,own',object',parts,hps,mem,_⟩ := has
    cases own.symm.trans own'
    obtain ⟨k,m0,j0,g,s,atoms,b,inside,file,hs,_,hf,_,_,rfl⟩ := lists.only i p f at_ own
    obtain ⟨q',parts',read⟩ := reads.files f o g object file
    cases parts.symm.trans parts'
    refine ⟨q,parts,read.known _ ps hps _ mem,?_⟩
    have := (lists.loaded f k m0 g s file hs hf).1
    unfold Section.dropped at this
    simpa [MachoLink.Piece.ofAtom] using (Bool.or_eq_false_iff.mp this).1
  unfold Link.root Job.root at root
  simp only [collect,Bool.not_true,Bool.false_eq_true,ite_false,Bool.and_eq_true] at root
  obtain ⟨⟨⟨root,varied⟩,_⟩,_⟩ := root
  split at root
  · cases root
  rename_i kept
  have frame : p.isFrame = false := by
    cases h : p.isFrame with
    | false => rfl
    | true => simp [h] at kept
  have kept : l.job.lost p = false := by
    cases h : l.job.lost p with
    | false => rfl
    | true => simp [h] at kept
  have some_ := fits.not_only own kept
  rw [Bool.or_eq_true,Bool.or_eq_true] at root
  rcases root with typed | root
  · obtain ⟨s,hs⟩ : ∃ s, q.held.sections[n]? = some s := ⟨_,List.getElem?_eq_getElem known⟩
    refine rooted.typed o n q s parts hs ?_ some_
    rw [(fits.section_ q s parts hs).1]
    exact typed.imp id (by simp)
  rw [own] at root
  dsimp only at root
  rcases Bool.or_eq_true _ _ |>.mp root with uncut | root
  · obtain ⟨s,hs⟩ : ∃ s, q.held.sections[n]? = some s := ⟨_,List.getElem?_eq_getElem known⟩
    obtain ⟨e1,e2,e3,e4⟩ := fits.section_ q s parts hs
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at uncut
    obtain ⟨uncut,parted⟩ := uncut
    unfold Job.parted at parted
    simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne] at parted
    unfold constant at varied
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne] at varied
    refine rooted.whole o n q s parts hs (e4.trans uncut) ?_ (by rw [e1]; exact debug) ?_ some_
    · rw [e1]
      have := varied.1
      have := parted.1
      simp_all [splitTypes]
    · rw [e2,e3]
      unfold splitNames
      unfold MachoLink.Piece.isFrame at frame
      rw [frame,parted.2,show (p.name == "__cfstring") = false from beq_eq_false_iff_ne.mpr varied.2]
      simp
  obtain ⟨k,mem,h⟩ := Array.any_eq_true'.mp root
  obtain ⟨s,hs,why⟩ := any_some h
  obtain ⟨⟨r,y,home,same⟩,claim⟩ := fits.symbols k mem s hs (by
    rcases Bool.or_eq_true _ _ |>.mp why with h | h
    · rw [h,Bool.or_true]
    · simp only [Bool.and_eq_true] at h; rw [h.1.2]; rfl)
  have to_ := fits.leads k mem s hs
  have kind := home.choose_spec.2.2.2.1
  have weak := same.weak kind
  have lose : s.external = true → l.job.replaced s.name f k = true → w.Loses o r n y := fun ext h => by
    have := to_ (claim ext)
    rw [h] at this
    exact ⟨home,same.external.trans ext,weak.trans this.1,by rw [same.name]; exact this.2⟩
  rcases Bool.or_eq_true _ _ |>.mp why with why | why
  · -- The symbol is pinned.
    have pin : y.pinned = true := by
      unfold Job.pinned Symbol.kept at why
      unfold Row.pinned
      rw [same.desc,show 0x30 = 0x20 ||| 0x10 from rfl,Nat.and_or_distrib_left]
      rw [bne_iff_ne]
      intro zero
      obtain ⟨h1,h2⟩ := Nat.or_eq_zero_iff.mp zero
      simp [h1,h2] at why
    by_cases both : y.external = true ∧ y.weak = true
    · have ext := same.external.symm.trans both.1
      cases h : l.job.replaced s.name f k with
      | true => exact rooted.lost o r n y (lose ext h) some_ (by simp [pin])
      | false =>
        have := to_ (claim ext)
        rw [h] at this
        exact rooted.pinned o r n y home both.1 both.2 pin (by rw [same.name]; exact this)
    · exact rooted.own o r n y home (by cases h1 : y.external <;> cases h2 : y.weak <;> simp_all) (by simp [pin])
  · -- Other images can find it.
    simp only [Bool.and_eq_true] at why
    obtain ⟨⟨keeps,ext⟩,open_⟩ := why
    obtain ⟨c,hc,open_⟩ := any_some open_
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at open_
    have shown := shows_ _ keeps open_.2
    cases h : l.job.replaced s.name f k with
    | true => exact rooted.lost o r n y (lose ext h) some_ (by rw [same.name,shown,Bool.or_true])
    | false =>
      have here := to_ (claim ext)
      rw [h] at here
      have here : w.leads s.name = some (o,n) := here
      exact rooted.found (fits.visible k mem s c hs ext hc open_.1) shown here

/-- The names that the command asks for, and aliases that other images can find. -/
def _root_.MachoLink.Job.wishes (j : Job) : List String :=
  (if j.options.kind == .program then j.options.entry :: j.options.wanted else j.options.wanted) ++
    (Job.exports j.options).filter (fun name => !(j.resolved.chosen (j.resolved.follow name)).any (·.claim.hidden)) ++
    if !j.keeps then [] else (j.resolved.table.globals.toList.map (·.name)).filter fun name => (j.resolved.aliased name).isSome && j.visible name

/-- **Bald keeps what the command asks for.** It marks those names. If an export list has the name of a definition, that is a root instead. -/
theorem Walked.Closed.asked (closed : w.Closed) (rooted : w.Rooted a) (agrees : w.Agrees l x) (reads : w.Reads l x)
    (lists : Pieces.Lists l.job.resolved l.job.resolved.files.size l.pieces)
    (uses : ∀ name ∈ l.job.wishes, (l.pieces.of l.job.resolved (l.job.resolved.home (l.job.resolved.named name))).isSome = true → w.uses name ∨
      a.shows (l.job.resolved.follow name) = true ∧ w.Open (l.job.resolved.follow name) ∧ ∃ f k v o m, l.job.resolved.home (l.job.resolved.named name) = .inside f k v ∧ x.object f = some o ∧
        w.leads (l.job.resolved.follow name) = some (o,m) ∧ ∀ g q s ps, l.job.resolved.files[f]? = some g → w.parts o = some q → g.sections[k]? = some s → q.pieces[k]? = some ps →
          Holds ps (v-s.address) m) :
    ∀ i ∈ l.job.asked l.pieces, ∀ j, Through l x i j → w.Keeps l x j := by
  intro i asked
  obtain ⟨name,mem,to_⟩ := List.mem_filterMap.mp asked
  obtain ⟨⟨t,off⟩,found,e⟩ := Option.map_eq_some_iff.mp to_
  cases e
  rcases uses name mem (by rw [found]; rfl) with uses | ⟨shown,open_,f,k,v,o,m,home,object,leads,around⟩
  · exact closed.name agrees reads lists uses to_
  · rw [home] at found
    obtain ⟨p,at_,has⟩ := located_has lists reads found object around
    exact kept_here at_ has (rooted.found open_ shown leads)

#print axioms Fits.not_only
#print axioms Walked.Rooted.roots
#print axioms Walked.Closed.asked
end Bald
end MachoLink
