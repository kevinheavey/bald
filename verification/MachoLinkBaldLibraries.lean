import MachoLinkBald
import MachoLinkLibraries

/-! Bald's list of libraries is the one that the claim about Mach-O links asks for (`Libraries`), given how requests, imports and the image fit together.
See clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Libraries
open CoreLink MachoLink.Meaning

/-- What an image says of a library's name: one letter for each byte. -/
def spelled (s : String) : String := Image.letters s.toByteArray.data.toList

def Use.loading (u : Use) : Loading := if u.reexport then .reexport else if u.upward then .upward else if u.weak then .weak else .regular

/-- A library in Bald's list is the one in the claim's. -/
structure Row.Is (r : Row) (y : Linked) : Prop where
  name : y.library.installName = spelled r.name
  current : y.library.current = r.current
  compatibility : y.library.compatibility = r.compatibility
  strippable : y.library.deadStrippable = r.strippable
  loading : y.loading = r.use.loading
  implicit : y.implicit = r.use.implicit

/-- The two lists have the same libraries. Bald sorts those that only objects ask for by name, and the claim leaves their order open. -/
structure Lists (rows : List Row) (linked : List Linked) : Prop where
  known : ∀ r ∈ rows, ∃ y ∈ linked, r.Is y
  all : ∀ y ∈ linked, ∃ r ∈ rows, r.Is y
  distinct : (linked.map (·.library.installName)).Nodup
  order : ((rows.filter (!·.use.implicit)).map fun r => spelled r.name).Sublist (linked.map (·.library.installName))

/-- An import: the place of its library in the list, and whether the link can do without it. -/
abbrev Import := Nat × Bool

def idle (imports : List Import) (k : Nat) : Bool := !imports.any (·.1 == k)

/-- Something comes from the library, and the link can do without all of that. -/
def spared (imports : List Import) (k : Nat) : Bool := !idle imports k && (imports.filter (·.1 == k)).all (·.2)

/-- A library whose names the image takes from their older home is as good as not asked for. -/
def Row.released (r : Row) (b : Bool) : Row := { r with use := { r.use with implicit := r.use.implicit || b } }

/-- What stays, with the places where it was. `gone` says whose names come from their older home. -/
def stays (all : Bool) (imports : List Import) (gone : Nat → Bool) (rows : List Row) : List (Row × Nat) :=
  (rows.zipIdx.filter fun x => !(idle imports x.2 && goes all (x.1.released (gone x.2))))

/-- How a library is loaded in the end, if `spare` says that the link can do without it. -/
def Row.settled (r : Row) (spare : Bool) : Row := { r with use := { r.use with weak := r.use.weak || !r.use.weak && spare, spared := !r.use.weak && spare } }

/-- The list in the image. -/
def final (all : Bool) (imports : List Import) (gone : Nat → Bool) (rows : List Row) : List Row :=
  (stays all imports gone rows).map fun x => (x.1.settled (spared imports x.2)).released (gone x.2)

def Row.dependency (r : Row) : Dependency := ⟨spelled r.name,r.use.loading,r.current,r.compatibility⟩

/-- **What the imports stand for.** Bald decides about a library before it leaves out unused code, so not every import has to be in the image. -/
structure Imported (all : Bool) (imports : List Import) (gone : Nat → Bool) (rows : List Row) (l : Link) (x : Seen) : Prop where
  kept : ∀ n r k, (stays all imports gone rows)[n]? = some (r,k) → ∀ u ∈ x.view.imports, u.2.1 = .library n → (k,u.2.2) ∈ imports
  /-- An import that the program can't start without is in some file. -/
  strong : ∀ k r y, (k,false) ∈ imports → rows[k]? = some r → y ∈ l.job.linked.toList → r.Is y → l.insists y = true

/-- With that, where an older home takes over, the image uses it. -/
structure Uses (all : Bool) (imports : List Import) (gone : Nat → Bool) (rows : List Row) (l : Link) (x : Seen) : Prop extends Imported all imports gone rows l x where
  older : ∀ k r y, gone k = true → rows[k]? = some r → y ∈ l.job.linked.toList → r.Is y → ∃ (j : Nat) (s : Row), rows[j]? = some s ∧ idle imports j = false ∧
    spelled s.name ∈ y.older

theorem mem_stays {all imports gone rows r k} (h : (r,k) ∈ stays all imports gone rows) : rows[k]? = some r ∧ (idle imports k && goes all (r.released (gone k))) = false := by
  unfold stays at h
  rw [List.mem_filter,List.mem_zipIdx_iff_getElem?] at h
  refine ⟨h.1,?_⟩
  have := h.2
  revert this
  cases idle imports k <;> cases goes all (r.released (gone k)) <;> simp

theorem settled_loading (r : Row) (b : Bool) : (r.settled b).use.loading = if r.use.loading = .regular then (if b then .weak else .regular) else r.use.loading := by
  unfold Row.settled Use.loading
  dsimp only
  cases r.use.reexport <;> cases r.use.upward <;> cases r.use.weak <;> cases b <;> rfl

theorem places_increase {d n : List String} (h : d.Sublist n) (distinct : n.Nodup) : (d.map fun s => n.findIdx (· == s)).Pairwise (· < ·) := by
  induction h with
  | slnil => simp
  | @cons d n a h ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp distinct
    have : (d.map fun s => (a :: n).findIdx (· == s)) = (d.map fun s => n.findIdx (· == s)).map (·+1) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro s hs
      have : (a == s) = false := by simpa using fun e : a = s => fresh (e ▸ h.subset hs)
      simp [List.findIdx_cons,this]
    rw [this,List.pairwise_map]
    exact (ih distinct).imp fun h => by omega
  | @cons_cons d n a h ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp distinct
    have : (d.map fun s => (a :: n).findIdx (· == s)) = (d.map fun s => n.findIdx (· == s)).map (·+1) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro s hs
      have : (a == s) = false := by simpa using fun e : a = s => fresh (e ▸ h.subset hs)
      simp [List.findIdx_cons,this]
    rw [List.map_cons,List.pairwise_cons,this,List.pairwise_map]
    refine ⟨fun k hk => ?_,(ih distinct).imp fun h => by omega⟩
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
    simp [List.findIdx_cons]

/-- **The libraries of the image are right.** -/
theorem right {l : Link} {x : Seen} {rows : List Row} {imports : List Import} {gone : Nat → Bool} (lists : Lists rows l.job.linked.toList)
    (deps : x.view.dependencies.toList = (final l.job.options.collectLibraries imports gone rows).map Row.dependency)
    (used : Uses l.job.options.collectLibraries imports gone rows l x) : l.Libraries x := by
  have at_ : ∀ {n : Nat} {d : Dependency}, x.view.dependencies.toList[n]? = some d → ∃ (r : Row) (k : Nat) (y : Linked), (stays l.job.options.collectLibraries imports gone rows)[n]? = some (r,k) ∧ rows[k]? = some r ∧
      y ∈ l.job.linked.toList ∧ r.Is y ∧ d = (r.settled (spared imports k)).dependency := by
    intro n d h
    rw [deps,List.getElem?_map,final,List.getElem?_map] at h
    cases s : (stays l.job.options.collectLibraries imports gone rows)[n]? with
    | none => rw [s] at h; cases h
    | some p =>
      obtain ⟨r,k⟩ := p
      rw [s] at h
      obtain ⟨there,_⟩ := mem_stays (List.mem_of_getElem? s)
      obtain ⟨y,hy,is⟩ := lists.known r (List.mem_of_getElem? there)
      exact ⟨r,k,y,rfl,there,hy,is,(Option.some.inj h).symm⟩
  have one : ∀ {y z : Linked}, y ∈ l.job.linked.toList → z ∈ l.job.linked.toList → y.library.installName = z.library.installName → y = z := by
    intro y z hy hz e
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hy
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hz
    have := (List.Nodup.getElem_inj lists.distinct (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simpa using e)
    simp only [this]
  constructor
  · intro d hd
    obtain ⟨n,less,rfl⟩ := List.getElem_of_mem hd
    obtain ⟨r,k,y,_,_,hy,is,e⟩ := at_ (List.getElem?_eq_getElem less)
    refine ⟨y,hy,?_⟩
    rw [e]
    refine ⟨is.name.symm,is.current.symm,is.compatibility.symm,?_⟩
    show (r.settled _).use.loading = _ ∨ _ ∧ (r.settled _).use.loading = _
    rw [is.loading,settled_loading]
    split
    · rename_i e; rw [e]; cases spared imports k <;> simp
    · exact .inl rfl
  · intro y hy asked
    obtain ⟨r,hr,is⟩ := lists.all y hy
    obtain ⟨k,less,rfl⟩ := List.getElem_of_mem hr
    have there : ∀ (j : Nat) (s : Row), rows[j]? = some s → (idle imports j && goes l.job.options.collectLibraries (s.released (gone j))) = false →
        ∃ d ∈ x.view.dependencies.toList, d.installName = spelled s.name := by
      intro j s s_ stay
      have : (s,j) ∈ stays l.job.options.collectLibraries imports gone rows := by
        unfold stays
        rw [List.mem_filter,List.mem_zipIdx_iff_getElem?]
        exact ⟨s_,by simp [stay]⟩
      exact ⟨_,by rw [deps]; exact List.mem_map_of_mem (List.mem_map_of_mem this),rfl⟩
    cases g : gone k with
    | true =>
      obtain ⟨j,s,s_,used_,older⟩ := used.older k _ y g (List.getElem?_eq_getElem less) hy is
      obtain ⟨d,hd,e⟩ := there j s s_ (by rw [used_]; rfl)
      exact ⟨d,hd,.inr (e ▸ older)⟩
    | false =>
      have stay : goes l.job.options.collectLibraries (rows[k].released (gone k)) = false := by
        unfold Link.loads at asked
        rw [is.loading,is.implicit,is.strippable] at asked
        rw [g]
        unfold goes Row.released
        revert asked
        unfold Use.loading
        cases rows[k].use.reexport <;> cases rows[k].use.upward <;> cases rows[k].use.weak <;> cases rows[k].use.implicit <;> cases rows[k].strippable <;>
          cases l.job.options.collectLibraries <;> simp <;> decide
      obtain ⟨d,hd,e⟩ := there k _ (List.getElem?_eq_getElem less) (by rw [stay,Bool.and_false])
      exact ⟨d,hd,.inl (e.trans is.name.symm)⟩
  · intro y hy regular n less same uses
    cases h : x.view.dependencies[n]? with
    | none => rw [h] at same; simp at same
    | some d =>
      rw [h] at same
      have same : d.installName = y.library.installName := by simpa using same
      obtain ⟨r,k,z,stay,row,hz,is,e⟩ := at_ (n := n) (d := d) (by simpa using h)
      have name_ : d.installName = z.library.installName := by rw [e]; exact is.name.symm
      obtain rfl := one hy hz (same.symm.trans name_)
      have come : ∀ u ∈ uses, (k,u.2.2) ∈ imports := by
        intro u hu
        obtain ⟨hu,from_⟩ := List.mem_filter.mp hu
        exact used.kept n r k stay u hu (by simpa using from_)
      have loading : d.loading = if spared imports k then .weak else .regular := by
        rw [e]; show (r.settled _).use.loading = _
        rw [settled_loading,ite_eq_left (is.loading.symm.trans regular)]
      cases s : spared imports k with
      | true =>
        refine .inr (.inl ?_)
        have : uses.all (·.2.2) = true := by
          rw [List.all_eq_true]
          intro u hu
          unfold spared at s
          exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp s).2 (k,u.2.2) (List.mem_filter.mpr ⟨come u hu,by simp⟩)
        rw [this,Option.any_some,loading,s]; rfl
      | false =>
        by_cases none_ : uses = []
        · exact .inl none_
        · refine .inr (.inr ⟨by rw [Option.any_some,loading,s]; rfl,?_⟩)
          obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ none_
          have busy : idle imports k = false := by
            unfold idle
            rw [Bool.not_eq_false',List.any_eq_true]
            exact ⟨_,come u hu,by simp⟩
          unfold spared at s
          rw [busy] at s
          simp only [Bool.not_false,Bool.true_and] at s
          obtain ⟨p,hp,no⟩ := List.all_eq_false.mp s
          obtain ⟨among,from_⟩ := List.mem_filter.mp hp
          obtain ⟨j,b⟩ := p
          obtain rfl : j = k := by simpa using from_
          obtain rfl : b = false := by simpa using no
          exact used.strong _ r y among row hy is
  · let place (d : Dependency) := l.job.linked.toList.findIdx (·.library.installName == d.installName)
    let shown (p : Row × Nat) := (p.1.settled (spared imports p.2)).dependency
    have found : ∀ p ∈ stays l.job.options.collectLibraries imports gone rows,
        (!(l.job.linked[place (shown p)]?).any (·.implicit)) = !p.1.use.implicit := by
      intro p hp
      obtain ⟨y,hy,is⟩ := lists.known p.1 (List.mem_of_getElem? (mem_stays (r := p.1) (k := p.2) hp).1)
      have same : (y.library.installName == (shown p).installName) = true := by rw [is.name]; exact beq_self_eq_true _
      have less := List.findIdx_lt_length_of_exists (p := fun z : Linked => z.library.installName == (shown p).installName) ⟨y,hy,same⟩
      have e := one (List.getElem_mem less) hy (by
        have := List.findIdx_getElem (w := less)
        simp only [beq_iff_eq] at this same
        rw [this,same])
      have : l.job.linked[place (shown p)]? = some y := by
        rw [← Array.getElem?_toList,List.getElem?_eq_getElem less,e]
      rw [this,Option.any_some,is.implicit]
    have inside : (((stays l.job.options.collectLibraries imports gone rows).filter fun p => !p.1.use.implicit).map fun p => spelled p.1.name).Sublist
        ((rows.filter (!·.use.implicit)).map fun r => spelled r.name) := by
      have : rows.filter (!·.use.implicit) = (rows.zipIdx.filter fun p => !p.1.use.implicit).map (·.1) := by
        conv => lhs; rw [← List.zipIdx_map_fst 0 rows]
        rw [List.filter_map]; rfl
      rw [this,List.map_map]
      exact List.Sublist.map _ (List.Sublist.filter _ List.filter_sublist)
    have := places_increase (inside.trans lists.order) lists.distinct
    rw [List.map_map] at this
    show ((x.view.dependencies.toList.map place).filter _).Pairwise _
    rw [deps,final,List.map_map,List.map_map,List.filter_map,List.filter_congr (q := fun p => !p.1.use.implicit) found]
    simp only [Function.comp_def,List.findIdx_map] at this
    exact this

end MachoLink.Libraries
