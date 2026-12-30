import PeLinkKept

/-! From the sections that Bald's garbage collector walks to the marks that the stage `Keeps` asks for. See clanker-docs/pe-link-claim.md.

`Walked` has the graph of the walk in plain types: the sections that it starts from, what goes with what, and what its own table of names says.
`Walked.Closed` is what the walk makes true of the sections that it reached. The collector looks names up before the link gives them their
meaning, so `Walked.Agrees` says that both find the same section. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link

/-- The garbage collector's view of the objects. Sections go by object and number. -/
structure Walked where
  /-- COMDAT selection kept it, and the program may need it. Not so for debug information. -/
  chosen : Nat → Nat → Bool
  /-- The walk reached it. -/
  reached : Nat → Nat → Bool
  /-- It stays without a reference. -/
  root : Nat → Nat → Bool
  /-- The section that it stays with. -/
  parent : Nat → Nat → Option Nat
  /-- A pointer to data of a DLL that Bald leaves out, because the import slot does as well (`Assigned.part`). -/
  spared : Nat → Nat → Bool
  /-- The section that a name leads to. -/
  name : String → Option (Nat × Nat)
  /-- Names whose sections stay without a reference. -/
  asked : List String

/-- **What the walk makes true.** -/
structure Walked.Closed (w : Walked) (x : Selected) : Prop where
  roots : ∀ o n, w.chosen o n = true → w.root o n = true → w.reached o n = true
  names : ∀ name ∈ w.asked, ∀ r, w.name name = some r → w.reached r.1 r.2 = true
  children : ∀ o n p, w.chosen o n = true → w.parent o n = some p → w.reached o p = true → w.reached o n = true
  /-- A relocation for a symbol that others can see leads where the name does. -/
  shared : ∀ (o : Nat) (b : ObjectFile) (n : Nat) (s : Section) (y : Symbol), x.file o = some b → b.sections[n]? = some s → w.reached o n = true →
    ∀ q ∈ s.fixups.toList, b.symbols[q.target]? = some y → y.isGlobal = true → ∀ r, w.name y.name = some r → w.reached r.1 r.2 = true
  /-- One for a symbol of the object itself leads to its section. -/
  local_ : ∀ (o : Nat) (b : ObjectFile) (n : Nat) (s : Section) (y : Symbol) (t : Nat), x.file o = some b → b.sections[n]? = some s → w.reached o n = true →
    ∀ q ∈ s.fixups.toList, b.symbols[q.target]? = some y → y.isGlobal = false → y.location = .inside t → w.chosen o t = true → w.reached o t = true

/-! ### The least that can stay

Bald also keeps sections that nothing needs: call frame records, debug information, or all of them without `/opt:ref`. Some name functions that are
gone. So `kept` has only what the roots lead to, and Bald's marks have to include that. -/

/-- What the walk reaches from the roots that `counts` allows. -/
inductive Walked.Needs (w : Walked) (x : Selected) (counts : Nat → Nat → Bool) : Nat → Nat → Prop
  | root {o n} (chosen : w.chosen o n = true) (root : w.root o n = true) (yes : counts o n = true) : w.Needs x counts o n
  | asked {name r} (mem : name ∈ w.asked) (to : w.name name = some r) : w.Needs x counts r.1 r.2
  | child {o n p} (chosen : w.chosen o n = true) (parent : w.parent o n = some p) (stays : w.Needs x counts o p) : w.Needs x counts o n
  | shared {o : Nat} {b : ObjectFile} {n : Nat} {s : Section} {q : Fixup} {y : Symbol} {r : Nat × Nat} (file : x.file o = some b) (section_ : b.sections[n]? = some s)
      (stays : w.Needs x counts o n) (mem : q ∈ s.fixups.toList) (symbol : b.symbols[q.target]? = some y) (others : y.isGlobal = true)
      (to : w.name y.name = some r) : w.Needs x counts r.1 r.2
  | local_ {o : Nat} {b : ObjectFile} {n : Nat} {s : Section} {q : Fixup} {y : Symbol} {t : Nat} (file : x.file o = some b) (section_ : b.sections[n]? = some s)
      (stays : w.Needs x counts o n) (mem : q ∈ s.fixups.toList) (symbol : b.symbols[q.target]? = some y) (own : y.isGlobal = false)
      (inside : y.location = .inside t) (chosen : w.chosen o t = true) : w.Needs x counts o t

open Classical in
/-- The same walk, but only what its roots need counts as reached. -/
noncomputable def Walked.least (w : Walked) (x : Selected) (counts : Nat → Nat → Bool) : Walked :=
  { w with root := fun o n => w.root o n && counts o n, reached := fun o n => decide (w.Needs x counts o n) }

theorem Walked.least_reached {w : Walked} {x : Selected} {counts : Nat → Nat → Bool} {o n : Nat} :
    (w.least x counts).reached o n = true ↔ w.Needs x counts o n := by simp [least]

theorem Walked.least_closed (w : Walked) (x : Selected) (counts : Nat → Nat → Bool) : (w.least x counts).Closed x where
  roots o n chosen root := by
    have root : w.root o n = true ∧ counts o n = true := by simpa [least] using root
    exact least_reached.mpr (.root chosen root.1 root.2)
  names name mem r to := least_reached.mpr (.asked mem to)
  children o n p chosen parent stays := least_reached.mpr (.child chosen parent (least_reached.mp stays))
  shared o b n s y hb hs stays q mem hy others r to := least_reached.mpr (.shared hb hs (least_reached.mp stays) mem hy others to)
  local_ o b n s y t hb hs stays q mem hy own inside chosen :=
    least_reached.mpr (.local_ hb hs (least_reached.mp stays) mem hy own inside chosen)

/-- **Bald's marks have all of that** if its walk is closed. -/
theorem Walked.Closed.least {w : Walked} {x : Selected} (h : w.Closed x) (counts : Nat → Nat → Bool) {o n : Nat}
    (stays : (w.least x counts).reached o n = true) : w.reached o n = true := by
  have needs : w.Needs x counts o n := least_reached.mp stays
  clear stays
  induction needs with
  | root chosen root _ => exact h.roots _ _ chosen root
  | asked mem to => exact h.names _ mem _ to
  | child chosen parent _ ih => exact h.children _ _ _ chosen parent ih
  | shared file section_ _ mem symbol others to ih => exact h.shared _ _ _ _ _ file section_ ih _ mem symbol others _ to
  | local_ file section_ _ mem symbol own inside chosen ih => exact h.local_ _ _ _ _ _ _ file section_ ih _ mem symbol own inside chosen

/-- The section that something lies in. -/
def Selected.within (x : Selected) : Sense → Option (Nat × Nat)
  | .symbol o k => match (x.file o).bind (·.symbols[k]?) with
    | some y => match y.location with
      | .inside n => some (o,n)
      | _ => none
    | none => none
  | .data h => x.within h
  | _ => none

/-- Something that stays refers to the name, or the command asks for it. -/
inductive Walked.Uses (w : Walked) (x : Selected) : String → Prop
  | asked {name} (mem : name ∈ w.asked) : w.Uses x name
  | field {o : Nat} {b : ObjectFile} {n : Nat} {s : Section} {q : Fixup} {y : Symbol} (file : x.file o = some b) (section_ : b.sections[n]? = some s)
      (stays : w.reached o n = true) (mem : q ∈ s.fixups.toList) (symbol : b.symbols[q.target]? = some y) (shared : y.isGlobal = true) : w.Uses x y.name
  /-- `__imp_NAME`, which the linker makes a pointer to `NAME` for. -/
  | cell {name} (uses : w.Uses x ("__imp_" ++ name)) (is : x.names ("__imp_" ++ name) = some (.cell name)) : w.Uses x name

/-- **The names of the walk are those of the link**, as far as they are used. Missing may be a section that stays anyway, or a pointer that Bald
leaves out. -/
structure Walked.Agrees (w : Walked) (x : Selected) : Prop where
  names : ∀ name h r, w.Uses x name → x.names name = some h → x.within h = some r →
    w.name name = some r ∨ w.chosen r.1 r.2 = true ∧ w.root r.1 r.2 = true ∨ w.spared r.1 r.2 = true
  cells : ∀ name, w.Uses x ("__imp_" ++ name) → x.names ("__imp_" ++ name) = some (.cell name) → w.name ("__imp_" ++ name) = w.name name

/-- What the linker gives a place for the names in use, apart from sections: tentative storage, slots, jumps and pointers. -/
structure Marked.Planned (m : Marked) (x : Selected) (w : Walked) (machine : Machine) : Prop where
  part : ∀ o n, m.part o n = (w.reached o n || w.spared o n)
  /-- The import slot takes the place of such a pointer, and the pointer refers to nothing else. -/
  spared : ∀ (o : Nat) (b : ObjectFile) (n : Nat) (s : Section), x.file o = some b → b.sections[n]? = some s → w.reached o n = false →
    w.spared o n = true → ∀ q ∈ s.fixups.toList, ∀ h, x.to o q.target = some h → m.Has x h
  names : ∀ name h, w.Uses x name → x.names name = some h → x.within h = none → h.filled machine = false → m.Has x h
  common : ∀ (o : Nat) (b : ObjectFile) (k : Nat) (y : Symbol), x.file o = some b → b.symbols[k]? = some y → y.isGlobal = false → y.location = .common →
    m.common o k = true
  /-- No others, so each of these pointers has a use. -/
  cells : ∀ name, m.cell name = true → w.Uses x ("__imp_" ++ name) ∧ x.names ("__imp_" ++ name) = some (.cell name)
  jumps : ∀ name, m.jump name = true → m.slot name = true

/-- A section that stays has no field for a symbol of its own object in a section that COMDAT selection left out. Linkers report that. -/
def Walked.Whole (w : Walked) (x : Selected) : Prop :=
  ∀ (o : Nat) (b : ObjectFile) (n : Nat) (s : Section) (y : Symbol) (t : Nat), x.file o = some b → b.sections[n]? = some s → w.reached o n = true →
    ∀ q ∈ s.fixups.toList, b.symbols[q.target]? = some y → y.isGlobal = false → y.location = .inside t → w.chosen o t = true

variable {w : Walked} {x : Selected} {m : Marked} {machine : Machine} {l : Link} {kept : Thing → Bool}

private theorem has_of : ∀ {h : Sense}, (∀ r, x.within h = some r → m.part r.1 r.2 = true) →
    (x.within h = none → m.Has x h) → m.Has x h
  | .symbol o k, inside, outside => by
    intro b y hb hy
    cases loc : y.location with
    | inside n =>
      have := inside (o,n) (by simp [Selected.within,hb,hy,loc])
      exact this
    | common =>
      have := outside (by simp [Selected.within,hb,hy,loc]) b y hb hy
      simpa only [loc] using this
    | _ => trivial
  | .data h, inside, outside => has_of (h := h) inside outside
  | .slot _, _, outside | .jump _, _, outside | .cell _, _, outside | .number _, _, outside | .made _, _, outside | .own _, _, outside => outside rfl

/-- Whatever name is used, its section stays. -/
private theorem reached_name (closed : w.Closed x) (agrees : w.Agrees x) {name : String} (uses : w.Uses x name) :
    ∀ r, w.name name = some r → w.reached r.1 r.2 = true := by
  induction uses with
  | asked mem => exact closed.names _ mem
  | field file section_ stays mem symbol shared => exact closed.shared _ _ _ _ _ file section_ stays _ mem symbol shared
  | cell uses is ih => exact fun r h => ih r (by rw [agrees.cells _ uses is,h])

theorem Walked.Closed.used (closed : w.Closed x) (agrees : w.Agrees x) (planned : m.Planned x w machine) {name : String} {h : Sense} (uses : w.Uses x name)
    (is : x.names name = some h) (no : h.filled machine = false) : m.Has x h := by
  refine has_of (fun r inside => ?_) fun outside => planned.names name h uses is outside no
  rw [planned.part,Bool.or_eq_true]
  rcases agrees.names name h r uses is inside with found | ⟨chosen,root⟩ | spared
  · exact .inl (reached_name closed agrees uses r found)
  · exact .inl (closed.roots _ _ chosen root)
  · exact .inr spared

/-- **The marks are closed** if the walk is. -/
theorem Walked.Closed.marked (closed : w.Closed x) (agrees : w.Agrees x) (whole : w.Whole x) (planned : m.Planned x w machine) :
    m.Closed x machine where
  fields o b n s hb hs stays q mem h to no := by
    cases reached : w.reached o n with
    | false =>
      rw [planned.part,reached,Bool.false_or] at stays
      exact planned.spared o b n s hb hs reached stays q mem h to
    | true =>
    have stays := reached
    unfold Selected.to at to
    rw [hb] at to
    cases hy : b.symbols[q.target]? with
    | none => simp [hy] at to
    | some y =>
      simp only [Option.bind_eq_bind,Option.bind_some,hy] at to
      cases shared : y.isGlobal with
      | true =>
        rw [shared,ite_eq_left rfl] at to
        exact closed.used agrees planned (.field hb hs stays mem hy shared) to no
      | false =>
        simp only [shared,Bool.false_eq_true,ite_false,pure,Option.some.injEq] at to
        subst to
        refine has_of (fun r inside => ?_) fun outside => ?_
        · cases loc : y.location with
          | inside t =>
            simp only [Selected.within,hb,Option.bind_some,hy,loc,Option.some.injEq] at inside
            subst inside
            rw [planned.part,Bool.or_eq_true]
            exact .inl (closed.local_ o b n s y t hb hs stays q mem hy shared loc (whole o b n s y t hb hs stays q mem hy shared loc))
          | _ => simp [Selected.within,hb,hy,loc] at inside
        · intro b' y' hb' hy'
          cases hb.symm.trans hb'
          cases hy.symm.trans hy'
          cases loc : y.location with
          | inside => simp [Selected.within,hb,hy,loc] at outside
          | common => exact planned.common o b q.target y hb hy shared loc
          | _ => trivial
  cells name h cell is no := by
    obtain ⟨uses,made⟩ := planned.cells name cell
    exact closed.used agrees planned (.cell uses made) is no
  jumps := planned.jumps

/-! ## The roots -/

/-- What the walk knows of the sections that the claim asks for: which selection kept, and whether something else keeps them. -/
structure Walked.Knows (w : Walked) (x : Selected) (l : Link) (kept : Thing → Bool) : Prop where
  asked : ∀ name ∈ l.wanted, name ∈ w.asked
  /-- A section of a list of the C runtime stays, or goes with the section that it belongs to. -/
  listed : ∀ f i o n s, x.object f = some i → l.Needed kept f o n s → l.Used kept (tableName l.options.job s.name) → w.chosen i n = true ∧
    (w.root i n = true ∨ ∃ p, w.parent i n = some p ∧ w.reached i p = true)
  /-- Exception rows stay, or go with the section of their function. -/
  rows : ∀ f i o n s p q, x.object f = some i → l.Row kept f o n s p q → w.chosen i n = true ∧ (w.root i n = true ∨
    ∃ p, w.parent i n = some p ∧ w.reached i p = true)

/-- A section of the inputs in a list of the C runtime that is in use, in a file that is object `i` for Bald. Selection kept it. Of a list that
nothing uses, Bald may drop all, as it does with the tables of control flow guard. -/
structure Link.Bare (l : Link) (x : Selected) (kept : Thing → Bool) (f i : Nat) (o : ObjectFile) (n : Nat) (s : Section) : Prop where
  is : x.object f = some i
  object : l.object? f = some o
  section_ : o.sections[n]? = some s
  chosen : l.resolved.discarded f o n = false
  listed : listed l.options.job s.name = true
  loaded : s.dropped = false ∧ s.discardable = false ∧ s.flags &&& 0x20000000 = 0
  used : l.Used kept (tableName l.options.job s.name)

/-- The names of GCC's unwind information for a function, before the name of the function. -/
def fragments : List String := [".pdata$",".xdata$",".eh_frame$"]

/-- A section in a group whose definition names no leader, or that has no definition. -/
def Unled (s : Section) : Prop :=
  s.flags &&& 0x1000 ≠ 0 ∧ ∀ c, s.comdat = some c → c.leader = none ∧ ∀ n, c.selection ≠ .associative n

/-- **How the names of an object say what goes with a function.** Assemblers have no other way to say it for the unwind information that GCC writes. -/
structure Suffixed (o : ObjectFile) : Prop where
  /-- The name of a function leads to the first `.text$` section with that suffix. -/
  first : ∀ (n : Nat) (s : Section), o.sections[n]? = some s → Unled s → ∀ pre ∈ fragments, ∀ name, s.name = pre ++ name → ∀ p : Nat, o.leaders[name]? = some p →
    (o.sections[p]?.map (·.name)) = some (".text$" ++ name) ∧ ∀ k < p, (o.sections[k]?.map (·.name)) ≠ some (".text$" ++ name)
  /-- Without a suffix such a section goes with nothing. -/
  bare : ∀ (n : Nat) (s : Section), o.sections[n]? = some s → Unled s → s.name ∈ [".pdata",".xdata",".eh_frame"] → o.leaders[""]? = none

/-- **What selection tells the walk about such sections.** -/
structure Walked.Sees (w : Walked) (x : Selected) (l : Link) (kept : Thing → Bool) : Prop where
  chosen : ∀ f i o n s, l.Bare x kept f i o n s → w.chosen i n = true
  /-- What goes with another section in the claim does so for Bald, or stays anyway. An import slot takes the place of no such owner. -/
  parent : ∀ f i o n s p, l.Bare x kept f i o n s → s.parent o.leaders = some p → w.root i n = true ∨
    w.parent i n = some p ∧ w.spared i p = false ∧ ∀ b, x.file i = some b → p < b.sections.size
  /-- Exception rows stay, or go with the section of their function. -/
  rows : ∀ f i o n s p q, x.object f = some i → l.Row kept f o n s p q → w.chosen i n = true ∧
    (w.root i n = true ∨ ∃ p, w.parent i n = some p ∧ w.reached i p = true)

theorem Walked.Sees.knows (h : w.Sees x l kept) (hx : x.Fits l) (hm : m.Fits x l kept) (planned : m.Planned x w machine)
    (asked : ∀ name ∈ l.wanted, name ∈ w.asked)
    (root : ∀ f i o n s, l.Bare x kept f i o n s → l.fixed s = true → w.root i n = true) : w.Knows x l kept where
  asked := asked
  listed f i o n s hi needed used := by
    have bare : l.Bare x kept f i o n s := ⟨hi,needed.object,needed.section_,needed.chosen,needed.listed,needed.loaded,used⟩
    refine ⟨h.chosen _ _ _ _ _ bare,?_⟩
    have stays := needed.stays
    cases hp : s.parent o.leaders with
    | none => rw [hp] at stays; exact .inl (root _ _ _ _ _ bare stays)
    | some p =>
      rw [hp] at stays
      refine (h.parent _ _ _ _ _ p bare hp).imp_right fun ⟨parent,spared,inside⟩ => ⟨p,parent,?_⟩
      obtain ⟨b,o',hb,ho,same⟩ := hx.same f i hi
      obtain ⟨no,s',hs,own⟩ := hm.parts f p stays
      unfold Link.section? at hs
      rw [ho,Option.bind_some,same.sections p (inside b hb)] at hs
      have := (hm.part f i b p s' hi hb hs own no).symm.trans stays
      simpa [planned.part,spared] using this
  rows := h.rows

/-- **The marks have the roots** if the walk is closed. -/
theorem Walked.Closed.rooted (closed : w.Closed x) (agrees : w.Agrees x) (planned : m.Planned x w l.options.machine) 
    (knows : w.Knows x l kept) (plain : ∀ name ∈ l.wanted, ∀ h, x.names name = some h → h.filled l.options.machine = false)
    (ends : ∀ o n s, l.Needed kept 0 o n s → l.Used kept (tableName l.options.job s.name) → m.own n = true) : m.Roots x l kept where
  named name mem h is := closed.used agrees planned (.asked (knows.asked name mem)) is (plain name mem h is)
  ends := ends
  listed f i o n s hi needed used := by
    rw [planned.part,Bool.or_eq_true]
    obtain ⟨chosen,root | ⟨p,parent,there⟩⟩ := knows.listed f i o n s hi needed used
    · exact .inl (closed.roots i n chosen root)
    · exact .inl (closed.children i n p chosen parent there)
  rows f i o n s p q hi row := by
    rw [planned.part,Bool.or_eq_true]
    obtain ⟨chosen,root | ⟨p,parent,there⟩⟩ := knows.rows f i o n s p q hi row
    · exact .inl (closed.roots i n chosen root)
    · exact .inl (closed.children i n p chosen parent there)

/-- **Bald keeps everything that a program needs** if its walk is closed. The other assumptions are about the inputs, about what selection says of
them, and about the places that the linker plans for names. -/
theorem Walked.Closed.keeps (closed : w.Closed x) (agrees : w.Agrees x) (whole : w.Whole x) (planned : m.Planned x w l.options.machine)
    (hx : x.Fits l) (hm : m.Fits x l kept) (knows : w.Knows x l kept) (plain : ∀ name ∈ l.wanted, ∀ h, x.names name = some h → h.filled l.options.machine = false)
    (ends : ∀ o n s, l.Needed kept 0 o n s → l.Used kept (tableName l.options.job s.name) → m.own n = true) (known : l.Known x) (apart : l.Apart) (means : l.Means kept) (rowed : l.Rowed) :
    Keeps l kept :=
  m.keeps hx hm known apart means rowed (closed.marked agrees whole planned) (closed.rooted agrees planned knows plain ends)

end PeLink.Meaning
