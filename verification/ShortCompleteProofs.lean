import ShortPresentProofs
import ShortLoaderConditionProofs
import SystemLinkLoadedProofs

/-! Others find every definition that they have to (`Exports.complete`). What this assumes besides the detailed description is `Agree.exported`, a test about the inputs. -/
namespace Short
open SystemLink (Key Place)
open SystemLink.Meaning
open CoreLink (letters)
open Relr

variable {x : Inputs} {l : Layout} {c : Case} {moves : Bool} {common : Nat × Nat → Option Name} {r : Request}

theorem num_small (b : ByteArray) (p : Nat) : num b p 8 < 2^64 := by
  have := SystemLink.View.number_small b p 8
  rwa [num_eq] at this

namespace Agree

theorem wins_iff {x : Inputs} {o i : Nat} : wins x o i = true ↔ Wins x o i := by
  unfold wins Wins
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true,List.mem_range,beq_iff_eq,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun p => forall_congr' fun _ => forall_congr' fun j => forall_congr' fun _ => ?_
  constructor <;> intro h <;> grind

theorem meets_sound {k : Key} {p : Place} {t : Target} (ok : meets common p t = true) : Meets (objects x) c common k p t := by
  unfold meets at ok
  split at ok
  · simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,own⟩ := ok
    exact .inside own
  · simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨rfl,own⟩ := ok
    exact .common own
  · simp only [beq_iff_eq] at ok
    subst ok
    exact .number
  · cases ok

/-- What `stands` tests. -/
structure Stands (x : Inputs) (r : Request) (c : Case) (common : Nat × Nat → Option Name) (o i : Nat) (k : Key) : Prop where
  row : ∃ f y, c.link.definition k = some (f,y) ∧ y.binding = (objects x)[o]!.symbols[i]!.bind ∧ y.kind = (objects x)[o]!.symbols[i]!.kind ∧
    let s := (objects x)[o]!.symbols[i]!
    if s.common = true then s.bind ≠ 2 ∧ s.absolute = false ∧ s.kind = 1 ∧ y.size ≠ 0 ∧ (commonSize (objects x) s.name).1 = y.size ∧ ∀ d ∈ supplied x s.name, (d.1.lld = true ∨ d.2.bind = 1) → d.2.kind = 1 → d.2.size ≤ y.size
    else y.size = s.size
  name : (objects x)[o]!.symbols[i]!.name = letters (c.label k)
  same : (objects x)[o]!.symbols[i]!.same = none
  meets : Meets (objects x) c common k (c.place k) ((objects x)[o]!.symbols[i]!.target o)
  threads : Threaded c ((objects x)[o]!.symbols[i]!.target o) ↔ (objects x)[o]!.symbols[i]!.kind = 6
  base : (splitName (objects x)[o]!.symbols[i]!.name).1 = letters (Loaded.defined c k).1
  offer : offers x r (objects x)[o]!.symbols[i]!.name = some (Loaded.shortTag (Loaded.exportTag c k))
  seen : visibility x (objects x)[o]!.symbols[i]!.name = c.plan.visibility k % 4
  key : k = c.link.key o i ∧ o < c.link.source.files.size ∧ i < c.link.source.files[o]!.symbols.size
  resolver : (objects x)[o]!.symbols[i]!.kind = 10 → resolver c k = true

theorem stands_sound {o i : Nat} {k : Key} (ok : stands (exporting x r c) c common o i k = true) : Stands x r c common o i k := by
  unfold stands exporting at ok
  simp only [Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,y⟩,def_,⟨bind,kind⟩,size⟩,name⟩,same⟩,meets⟩,thread⟩,base⟩,key⟩,file⟩,row⟩,ten⟩,offer⟩,seen⟩ := ok
  refine ⟨⟨f,y,def_,bind,kind,?_⟩,name,same,meets_sound meets,?_,base,offer,seen,⟨key,file,row⟩,fun yes => ten.resolve_left fun no => no yes⟩
  · dsimp only
    split at size
    · rename_i yes
      rw [ite_eq_left yes]
      simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Option.all_eq_true] at size
      refine ⟨size.1.1.1.1.1,by simpa using size.1.1.1.1.2,size.1.1.1.2,size.1.1.2,size.1.2,fun d md first one => ?_⟩
      have := size.2 d md
      simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne,bne_iff_ne,decide_eq_true_eq] at this
      rcases this with (⟨a,b⟩ | no) | le
      · rcases first with e | e
        · rw [e] at a; cases a
        · exact absurd e b
      · exact absurd one no
      · exact le
    · rename_i no
      rw [ite_eq_right no]
      exact beq_iff_eq.mp size
  · unfold Threaded origin_
    generalize (objects x)[o]!.symbols[i]!.target o = t at thread ⊢
    rw [← beq_iff_eq (a := (objects x)[o]!.symbols[i]!.kind),← thread]
    cases t <;> simp [and_assoc]

/-- The definition is in an object, and the layout doesn't give the name its address. -/
theorem Stands.solid {o i : Nat} {k : Key} (d : Stands x r c common o i k) : (∀ m, c.place k ≠ .layout m) ∧ ∀ m n, c.place k ≠ .shared m n := by
  have open_ : ∀ n weak, (objects x)[o]!.symbols[i]!.target o ≠ .open_ n weak := by
    intro n weak
    unfold Symbol.target
    rw [d.same]
    dsimp only
    repeat' split
    all_goals exact fun e => by cases e
  have meets := d.meets
  generalize (objects x)[o]!.symbols[i]!.target o = t at meets open_
  constructor <;> intros <;> intro at_ <;> rw [at_] at meets <;> cases meets
  exact open_ _ _ rfl

theorem Stands.plan_kind {o i : Nat} {k : Key} (d : Stands x r c common o i k) : c.plan.kind k = (objects x)[o]!.symbols[i]!.kind := by
  obtain ⟨f,y,def_,_,kind,_⟩ := d.row
  have none_ : c.plan.libraryRow k = none := by
    unfold SystemLink.Plan.libraryRow
    split
    · rename_i at_; exact absurd at_ (d.solid.2 _ _)
    · rfl
  unfold SystemLink.Plan.kind
  rw [none_,show c.plan.link.definition k = some (f,y) from def_]
  exact kind

theorem unloaded_sound {o i : Nat} (gone : unloaded (exporting x r c) o i = true) : Unloaded x o i := by
  unfold Unloaded
  have gone : (match (objects x)[o]!.symbols[i]!.target o with | .inside _ n _ => !((objects x).at_ (o,n)).loaded | _ => false) = true := gone
  have own : ∀ a n v, (objects x)[o]!.symbols[i]!.target o = .inside a n v → a = o := by
    intro a n v e
    unfold Symbol.target at e
    repeat' split at e
    all_goals cases e
    rfl
  generalize (objects x)[o]!.symbols[i]!.target o = u at gone own ⊢
  split at gone
  · obtain rfl := own _ _ _ rfl; simpa using gone
  · cases gone

end Agree

/-- **An exported row says what others have to know about the definition**, if both descriptions have the same definition. -/
theorem Loaded.presents_of (h : Loaded c moves) (same : SameVersions c.bytes c.view) (once : ((versions c.bytes).map (·.number)).Nodup) (named : ∀ v ∈ c.view.own, v.2 ≠ [])
    {o i : Nat} {k : Key} (d : Agree.Stands x r c common o i k) {row : Nat} (ok : c.exportsName k row = true) (ad : Addressed (objects x) l c common)
    (block : ∀ t ∈ c.view.template, t.1 = (template (headers c.bytes)).elim 0 (·.address))
    (flat : ∀ q, (origin_ c q).tls = true → Case.mergeable (origin_ c q) = false ∧ common q = none)
    (resolver : (objects x)[o]!.symbols[i]!.kind = 10 → ∃ g n off f, Resolver l c common k (nameRow c.bytes row) g n off f)
    (alone : let s := (objects x)[o]!.symbols[i]!; s.common = true → ∀ e ∈ l.data (objects x), e.1 = l.address (objects x) (s.target o) ∨
      e.1+e.2.1 ≤ l.address (objects x) (s.target o) ∨ l.address (objects x) (s.target o)+(nameRow c.bytes row).size ≤ e.1) :
    Presents x r c.bytes l o i (nameRow c.bytes row) := by
  obtain ⟨e,_⟩ := h.exported_row ok
  obtain ⟨f,y,def_,bind,kind,size⟩ := d.row
  have facts : (Loaded.defined c k).2 = (y.binding,y.kind,y.size) := by unfold Loaded.defined; rw [def_]
  have solid := d.solid
  have sort_ : c.plan.kind k = y.kind := d.plan_kind.trans kind.symm
  have direct : (objects x)[o]!.symbols[i]!.kind ≠ 10 → c.indirect k = false := by
    intro ne
    unfold Case.indirect
    rw [sort_,kind]
    simp [ne]
  have version := h.exported_version same once ok named
  have name := d.name
  generalize c.label k = n at name
  have offer := d.offer
  have seen := d.seen
  have base := d.base
  rw [name] at offer seen base
  refine h.presents (n := n) (y := y) ⟨name,bind,kind,?_,d.same,d.meets,d.threads,⟨f,def_⟩⟩ ok ad (num_small _ _) ?_ block flat direct resolver ?_
  · intro no
    dsimp only at size
    rwa [ite_eq_right (by rw [no]; decide)] at size
  · refine ⟨e.name.trans base.symm,?_,?_,?_,e.place⟩
    · rw [version,offer]
    · rw [e.bind,facts]
    · rw [e.visibility,seen]
  · dsimp only at size ⊢
    intro yes
    rw [ite_eq_left yes] at size
    obtain ⟨two,_,one,some_,large,library⟩ := size
    have own := direct (by omega)
    have extent : (nameRow c.bytes row).size = y.size := by
      rcases e.size with no | same | ⟨⟨m,at_⟩,_⟩ | ⟨zero,_⟩
      · rw [own] at no; cases no
      · rw [facts] at same; exact same
      · exact absurd at_ (solid.1 m)
      · rw [facts] at zero
        exact absurd zero some_
    rw [extent]
    exact ⟨two,one,Nat.le_of_eq large,library,extent ▸ alone yes⟩

/-- What the exported rows rest on besides the inputs: the addresses of the layout, and that the storage of a COMMON variable is its own. The theorems about the addresses give all of it. -/
structure Laidout (x : Inputs) (l : Layout) (c : Case) (common : Nat × Nat → Option Name) : Prop where
  addressed : Addressed (objects x) l c common
  kept : ∀ q ∈ l.kept, Agree.present c (objects x) q = true
  block : ∀ t ∈ c.view.template, t.1 = (template (headers c.bytes)).elim 0 (·.address)
  flat : ∀ q, (origin_ c q).tls = true → Case.mergeable (origin_ c q) = false ∧ common q = none
  /-- A limit of the image has the right address. -/
  edge : ∀ (n : Name) (p : Purpose) (a : Nat), (∀ i ∈ n, i < 256) → Agree.edge c (CoreLink.ofLetters n) a = true → purpose (objects x) n = some p → Serves (objects x) (.fixed c.bytes []) l (some a) p
  resolver : ∀ o i k row, (objects x)[o]!.symbols[i]!.kind = 10 → c.places.row[k]? = some row → c.exportsName k row = true → Agree.Stands x r c common o i k →
    ∃ g n off f, Resolver l c common k (nameRow c.bytes row) g n off f
  alone : ∀ o i k row, let s := (objects x)[o]!.symbols[i]!; s.common = true → c.exportsName k row = true → Agree.Stands x r c common o i k →
    ∀ e ∈ l.data (objects x), e.1 = l.address (objects x) (s.target o) ∨
      e.1+e.2.1 ≤ l.address (objects x) (s.target o) ∨ l.address (objects x) (s.target o)+(nameRow c.bytes row).size ≤ e.1

/-- **Others find every definition that they have to.** -/
theorem Loaded.complete (h : Loaded c moves) (t : PlainTables c) (hash : c.hashed = true) (ok : c.exports = true) (loaded : c.loaded = true) (asked : c.requests = true)
    (same : SameVersions c.bytes c.view) (once : ((versions c.bytes).map (·.number)).Nodup) (named : ∀ v ∈ c.view.own, v.2 ≠ [])
    (laid : Laidout (r := r) x l c common) (agree : Agree.exported (Agree.exporting x r c) c common = true) :
    ∀ o i, Wins (objects x) o i → let s := (objects x)[o]!.symbols[i]!
      (offers x r s.name).isSome = true → requiredOutside x r s.name = true →
        (∃ t ∈ tables c.bytes, ∃ j ∈ t (splitName s.name).1, Presents x r c.bytes l o i (nameRow c.bytes j)) ∨ Unloaded x o i ∨
        r.collect = true ∧ r.shared = false ∧ (ownDefinition x s.name).all (fun d => !mentioned x d.2) = true ∧ (o,s.place) ∉ l.kept := by
  intro o i wins s shown wanted
  unfold Agree.exported at agree
  simp only [List.all_eq_true,List.mem_range] at agree
  have one := agree o wins.1 i wins.2.1
  have some_ := wins.2.2.1
  have solid : ¬(s.same = none ∧ (s.bind = 0 ∨ s.place = 0)) := by
    rintro ⟨own,z⟩
    apply some_
    change strength (objects x) o s = 0
    unfold strength
    rw [own,ite_eq_left z]
    rfl
  unfold Agree.exports at one
  simp only [show (Agree.exporting x r c).objects = objects x from rfl,show (objects x)[o]!.symbols[i]! = s from rfl,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
    Bool.and_eq_true,Option.isNone_iff_eq_none] at one
  rcases one with ((((((no | no) | no) | no) | gone) | gone) | shows)
  · exact absurd no solid
  · rw [show (Agree.exporting x r c).offers s.name = offers x r s.name from rfl,shown] at no; cases no
  · rw [show (Agree.exporting x r c).required s.name = requiredOutside x r s.name from rfl,wanted] at no; cases no
  · rw [show (Agree.exporting x r c).wins o i = Agree.wins (objects x) o i from rfl,Agree.wins_iff.mpr wins] at no; cases no
  · exact .inr (.inl (Agree.unloaded_sound gone))
  · obtain ⟨⟨collects,free⟩,absent⟩ := gone
    have collects : (r.collect && !r.shared) = true := collects
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at collects
    refine .inr (.inr ⟨collects.1,collects.2,?_,fun mem => ?_⟩)
    · have free : ((ownDefinition x s.name).any fun d => mentioned x d.2) = false := free
      cases own : ownDefinition x s.name with
      | none => rfl
      | some d => rw [own] at free; simpa using free
    · rw [laid.kept _ mem] at absent; cases absent
  · obtain ⟨⟨listed,inside⟩,stands⟩ := shows
    have d := Agree.stands_sound stands
    have listed : (SystemLink.exported c.options c.link).contains (c.link.key o i) = true := listed
    refine .inl (h.complete_row hash t.tagged (t.readable loaded asked) ok loaded (List.contains_iff_mem.mp listed) ?_ fun j at_ shows => ⟨?_,?_⟩)
    · intro j at_
      have at_ := Option.mem_def.mp at_
      rw [at_] at inside
      simpa using inside
    · exact h.presents_of same once named d shows laid.addressed laid.block laid.flat (fun ten => laid.resolver o i _ _ ten at_ shows d) fun yes => laid.alone o i _ _ yes shows d
    · exact (h.exported_row shows).1.name.trans d.base.symm

/-- All tables lead to the same rows (`Exports.alike`). -/
theorem Loaded.exports_alike (h : Loaded c moves) (t : PlainTables c) (hash : c.hashed = true) (loaded : c.loaded = true) (asked : c.requests = true) :
    tables c.bytes ≠ [] ∧ ∀ t ∈ tables c.bytes, ∀ u ∈ tables c.bytes, ∀ n, ∀ i ∈ t n, (nameRow c.bytes i).place ≠ 0 ∨ (nameRow c.bytes i).value ≠ 0 → i ∈ u n := by
  have readable := t.readable loaded asked
  obtain ⟨some_,all⟩ := h.alike hash t.tagged t.count (.inr t.found) readable
  refine ⟨some_,fun u mu v mv n i mem there => all u mu v mv n i mem ?_⟩
  obtain ⟨_,rows⟩ := h.table_rows hash t.tagged t.count (.inr t.found) readable
  obtain ⟨_,_,_,range⟩ := rows u mu
  have inside := ((range n i).mp mem).2.1
  refine ⟨inside,?_⟩
  obtain ⟨s,at_⟩ := Option.isSome_iff_exists.mp (readable i inside)
  have both := linked_symbol h.mappable h.read at_
  rw [at_]
  simp only [Option.any_some,Bool.or_eq_true,bne_iff_ne]
  cases table : tag c.bytes 0x6ffffff0 with
  | none =>
    obtain ⟨_,defined,value,_⟩ := both.2 table
    rw [defined,value]
    exact there
  | some _ =>
    obtain ⟨_,row⟩ := both.1 (by rw [table]; rfl)
    rw [row.defined,row.value]
    exact there

/-- What a table leads to is a row of the file with that name. -/
theorem Loaded.led (h : Loaded c moves) (t : PlainTables c) (hash : c.hashed = true) (loaded : c.loaded = true) (asked : c.requests = true) {u : Name → List Nat}
    (mu : u ∈ tables c.bytes) {n : Name} {j : Nat} (mem : j ∈ u n) : j < c.places.count := by
  obtain ⟨_,rows⟩ := h.table_rows hash t.tagged t.count (.inr t.found) (t.readable loaded asked)
  obtain ⟨_,_,_,range⟩ := rows u mu
  exact ((range n j).mp mem).2.1

/-- **Others find nothing else**: `Exports.honest`. -/
theorem Loaded.honest (h : Loaded c moves) (t : PlainTables c) (hash : c.hashed = true) (ok : c.exports = true) (loaded : c.loaded = true) (asked : c.requests = true)
    (same : SameVersions c.bytes c.view) (once : ((versions c.bytes).map (·.number)).Nodup) (named : ∀ v ∈ c.view.own, v.2 ≠ [])
    (shared : c.shared = r.shared) (laid : Laidout (r := r) x l c common) (agree : Agree.honest (Agree.exporting x r c) c common = true) :
    ∀ t ∈ tables c.bytes, ∀ n, ∀ j ∈ t n, let q := nameRow c.bytes j
      q.place ≠ 0 →
        (∃ o i, Wins (objects x) o i ∧ (Presents x r c.bytes l o i q ∧ (wantedOutside x r (objects x)[o]!.symbols[i]!.name = true ∨ behind x = true) ∨
          Unloaded x o i ∧ (splitName (objects x)[o]!.symbols[i]!.name).1 = q.name)) ∨ (r.shared = false ∧ Shares x c.bytes q) ∨
        (∃ p ∈ purpose (objects x) q.name, ownDefinition x q.name = none ∧ Serves (objects x) (.fixed c.bytes []) l (some q.value) p) ∨
        q.place = 0xfff1 ∧ ∃ v ∈ versions c.bytes, v.version.2 = q.name := by
  intro u mu n j mem q there
  have inside := h.led t hash loaded asked mu mem
  unfold Agree.honest at agree
  simp only [List.all_eq_true,List.mem_range] at agree
  have one := agree j inside
  unfold Agree.offered at one
  simp only [show nameRow c.bytes j = q from rfl,Bool.or_eq_true,beq_iff_eq] at one
  rcases one with (((no | known) | copy) | edge) | version
  · exact absurd no there
  · left
    obtain ⟨⟨o,i⟩,won,one⟩ := List.any_eq_true.mp known
    have won : (o,i) ∈ (List.range (objects x).size).flatMap fun o => ((List.range (objects x)[o]!.symbols.size).filter fun i =>
      Agree.wins (objects x) o i && (splitName (objects x)[o]!.symbols[i]!.name).1 == q.name).map (o,·) := won
    simp only [List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq,Prod.mk.injEq] at won
    obtain ⟨_,_,_,⟨_,wins,base⟩,rfl,rfl⟩ := won
    refine ⟨_,_,Agree.wins_iff.mp wins,?_⟩
    simp only [Bool.or_eq_true,Bool.and_eq_true] at one
    rcases one with ⟨wanted,key⟩ | gone
    · refine .inl ⟨?_,wanted⟩
      obtain ⟨k,at_,stands⟩ := (Option.any_eq_true ..).mp key
      have at_ : ((SystemLink.exportable c.options c.link).find? fun k => c.places.row[k]? == some j) = some k := at_
      have row : c.places.row[k]? = some j := by simpa using List.find?_some at_
      have shows : c.exportsName k j = true := by
        have listed := List.mem_of_find?_eq_some at_
        unfold Case.exports at ok
        rw [loaded] at ok
        simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at ok
        have := ok.2 k listed
        rw [row] at this
        exact this
      have d := Agree.stands_sound stands
      exact h.presents_of same once named d shows laid.addressed laid.block laid.flat (fun ten => laid.resolver _ _ _ _ ten row shows d) fun yes => laid.alone _ _ _ _ yes shows d
    · exact .inr ⟨Agree.unloaded_sound gone,base⟩
  · right; left
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at copy
    obtain ⟨e,me,there⟩ := List.any_eq_true.mp copy.2
    have me : e ∈ (entries c.bytes).filter (·.kind == 5) := me
    simp only [List.mem_filter,beq_iff_eq] at me
    simp only [Bool.and_eq_true,beq_iff_eq] at there
    obtain ⟨site,there⟩ := there
    obtain ⟨d,at_,there⟩ := (Option.any_eq_true ..).mp there
    obtain ⟨a,ma,there⟩ := List.any_eq_true.mp there
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at there
    obtain ⟨⟨⟨⟨⟨defines,value⟩,name⟩,version⟩,kind⟩,size⟩ := there
    exact ⟨shared ▸ copy.1,e,me.1,me.2,site,d,at_,a,ma,defines,value,name,version,kind,size⟩
  · right; right; left
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at edge
    obtain ⟨p,at_⟩ := Option.isSome_iff_exists.mp edge.1.1
    have none_ : (ownDefinition x q.name).isSome = false := edge.1.2
    exact ⟨p,at_,by simpa using none_,laid.edge _ _ _ (text_small _ _) edge.2 at_⟩
  · right; right; right
    simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at version
    exact version

/-- **Others find the right names in the file.** Besides the detailed description this takes two tests about the inputs and the rows of the file, and the addresses of the layout. -/
theorem Loaded.exports_ (h : Loaded c moves) (o : OrderedCase c) (t : PlainTables c) (ok : c.exports = true) (same : SameVersions c.bytes c.view)
    (named : ∀ v ∈ c.view.own, v.2 ≠ []) (shared : c.shared = r.shared) (laid : Laidout (r := r) x l c common)
    (wanted : Agree.exported (Agree.exporting x r c) c common = true) (honest : Agree.honest (Agree.exporting x r c) c common = true) : Exports x r c.bytes l where
  alike := h.exports_alike t o.hashed o.loaded o.requests
  complete := h.complete t o.hashed ok o.loaded o.requests same t.once named laid wanted
  honest := h.honest t o.hashed ok o.loaded o.requests same t.once named shared laid honest
  hidden := fun u mu n j mem open_ _ hides => by
    rw [t.visible j (h.led t o.hashed o.loaded o.requests mu mem) open_] at hides
    cases hides

end Short
