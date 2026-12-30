import PeLinkBald

/-! What the stage of tables owes, in terms of Bald's records. See clanker-docs/pe-link-claim.md.

The lists of functions follow from the places of their sections (`tables_listed`), and each directory of the C runtime from the address that Bald has
for its name (`directed`). -/
namespace PeLink.Meaning
open CoreLink PeLink.Link Relr

/-! ## Lists of functions -/

/-- Where a member of a table isn't at the first good address after the one of its kind before, there are only zeros between them. -/
def Link.Blank (l : Link) (x : Output) (im : Image) : Prop :=
  ∀ t ∈ (l.tables im).toList, ∀ places, l.Ranked im t.1 t.2 places → ∀ kind i p q, (places.filter fun p => l.kind t.1 p.1.section_ == kind)[i]? = some p →
    (places.filter fun p => l.kind t.1 p.1.section_ == kind)[i+1]? = some q →
    q.2 ≠ up (l.align q.1.section_) (p.2+p.1.section_.size) →
      ∃ r d, x.Shows (p.2+p.1.section_.size) (q.2-(p.2+p.1.section_.size)) d r ∧ d.size = 0

private theorem follows {l : Link} {x : Output} {space : Bool} : ∀ {rest : List (Member × Nat)} {p : Member × Nat}, l.Near space (p.2+p.1.section_.size) rest →
    (∀ i q r, (p :: rest)[i]? = some q → (p :: rest)[i+1]? = some r → r.2 ≠ up (l.align r.1.section_) (q.2+q.1.section_.size) →
      ∃ s d, x.Shows (q.2+q.1.section_.size) (r.2-(q.2+q.1.section_.size)) d s ∧ d.size = 0) →
    l.Follows x space (p.2+p.1.section_.size) rest
  | [], _, _, _ => trivial
  | q :: rest, p, near, blank => by
    refine ⟨?_,follows near.2 fun i a b ha hb => blank (i+1) a b (by simpa using ha) (by simpa using hb)⟩
    by_cases next : q.2 = up (l.align q.1.section_) (p.2+p.1.section_.size)
    · exact .inl next
    · obtain ⟨wide,after⟩ := near.1.resolve_left next
      exact .inr ⟨wide,after,blank 0 p q rfl rfl next⟩

/-- **The lists are right if the places are,** and gaps are empty. -/
theorem tables_listed {l : Link} {x : Output} {im : Image} {kept : Thing → Bool} (places : Places l kept im) (blank : l.Blank x im) :
    ∀ t ∈ (l.tables im).toList, (∃ m ∈ t.2, (im.at (.part m.file m.number)).isSome = true) → ∃ places, l.Listed x im t.1 t.2 places := by
  intro t mem some_
  obtain ⟨ps,h⟩ := places.tables t mem some_
  refine ⟨ps,h.known,h.all,h.ordered,fun kind => ?_⟩
  have near := h.near kind
  have gaps := blank t mem _ h kind
  generalize ps.filter _ = ps at near gaps
  cases ps with
  | nil => trivial
  | cons p rest => exact follows near fun i q r hq hr => gaps i q r hq hr

/-! ## Directories -/

/-- What Bald puts in the directory for a name of the C runtime: its address, or zero if it isn't a place in the image. -/
def Assigned.directory (a : Assigned) (x : Selected) (name : String) : Nat :=
  match (x.names name).bind (a.meant x) with
  | some (.address v) => v
  | _ => 0

/-- **A directory is right** if Bald takes the name for what it stands for. -/
theorem directed {l : Link} {x : Selected} {a : Assigned} {im : Image} {out : Output} {kept : Thing → Bool} {i : Nat} {name : String}
    (hx : x.Fits l) (ha : a.Fits x l im) (keeps : Keeps l kept) (places : Places l kept im)
    (asked : name ∈ l.directories)
    (names : ∀ r, l.named name = .ok r → ∃ h, x.names name = some h ∧ h.Is x l r)
    (undefined : ∀ e, l.named name = .error e → (x.names name).bind (a.meant x) = none)
    (given : (out.view.directory i).1 = a.directory x name) : l.Directed out im i name := by
  unfold Link.Directed
  cases hn : l.named name with
  | error e => simp only; rw [given,Assigned.directory,undefined e hn]
  | ok r =>
    obtain ⟨held,hh,is⟩ := names r hn
    cases r with
    | place t offset =>
      have there := keeps.directories name asked t offset hn
      rw [← places.all] at there
      obtain ⟨v,at_⟩ := Option.isSome_iff_exists.mp there
      simp only
      rw [given,Assigned.directory,hh,Option.bind_some,meant_place hx ha is at_]
      unfold Image.reach
      cases t <;> simp [ha.fresh,at_]
    | number n =>
      simp only
      rw [given,Assigned.directory,hh,Option.bind_some]
      cases held with
      | symbol o k =>
        obtain ⟨f,p,s,hf,hp,hs,is⟩ := is
        obtain ⟨b,p',hb,hp',same⟩ := hx.same f o hf
        cases hp.symm.trans hp'
        obtain ⟨u,hu,_,_,kind⟩ := same.symbols k s hs
        split at is
        · rename_i loc
          rcases kind with ⟨el,_,_⟩ | ⟨_,_,_,other,_⟩
          · simp [Assigned.meant,hb,hu,el,loc]
          · rw [loc] at other; cases other
        · cases is
        · exact is.elim
      | slot | jump => obtain ⟨_,_,_,_,is⟩ := is; cases is
      | data | cell => obtain ⟨_,_,is⟩ := is; simp_all
      | number => rfl
      | made | own => cases is
    | imported t =>
      simp only
      rw [given,Assigned.directory,hh,Option.bind_some]
      cases held with
      | data inner => simp only [Assigned.meant]; rcases a.meant x inner with _ | (_ | _ | _) <;> rfl
      | symbol =>
        obtain ⟨_,_,s,_,_,_,is⟩ := is
        split at is
        · cases is
        · cases is
        · exact is.elim
      | slot | jump => obtain ⟨_,_,_,_,is⟩ := is; cases is
      | cell => obtain ⟨_,_,is⟩ := is; cases is
      | number | made | own => cases is

end PeLink.Meaning
