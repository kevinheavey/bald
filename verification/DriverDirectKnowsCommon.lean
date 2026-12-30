import DriverDirectChooseRaw

/-! No synthetic storage in the GNU reference selection when the original
objects contain no COMMON symbols. Track tentative claims through choice,
name adjustment and the allocation loop, independently of any driver report. -/
namespace LinkReference.Equivalence.DriverDirectKnows
open SystemLink SystemLink.Meaning SystemLink.Stages
open CoreLink (bind_ok)
open DriverDirectChoose (Plain)

set_option maxHeartbeats 1500000

variable {fs : List ObjectFile} {o : Options} {r : Resolved}

private theorem noRank {q : SystemLink.Request} {c : Choosing} {es : List Entered}
    (h : q.Chooses (fs.map Input.object) c es)
    (ordinary : ∀ f ∈ fs, ∀ y ∈ f.symbols, y.location ≠ .common)
    {name : String} {e : Nat × CoreLink.Offer Claim}
    (mem : e ∈ definitions q.base es name) : e.2.claim.rank ≠ 2 := by
  obtain ⟨s,hs,offer,_⟩ := CoreLink.mem_offersOf.mp (show (e.1,e.2) ∈
    CoreLink.offersOf (q.base :: es.map Entered.summary) name from mem)
  have listed := List.mem_of_getElem? hs
  rcases List.mem_cons.mp listed with rfl | rest
  · rw [h.sorted.script _ offer]
    decide
  obtain ⟨entry,m,rfl⟩ := List.mem_map.mp rest
  obtain ⟨before,after,eq⟩ := List.append_of_mem m
  obtain ⟨i,hi,x,has,enters,_⟩ := h.why before entry after eq
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hi
  cases has
  cases entry with
  | shared => cases enters
  | object a b lost =>
    have same : f = a := enters
    subst a
    obtain ⟨j,hj,_,_,_,_,_,claim⟩ := ((f.summary_exact lost).1 _).mp offer
    have lt : j < f.symbols.size := by
      simp only [List.mem_range'_1] at hj
      omega
    have no := ordinary f hf f.symbols[j]! (by
      rw [getElem!_pos f.symbols j lt]
      exact Array.getElem_mem _)
    rw [claim]
    simp only [InputSymbol.claim,beq_iff_eq,no,ite_false]
    cases f.symbols[j]!.binding == 2 <;> decide

private theorem noOwner {q : SystemLink.Request} {c : Choosing} {es : List Entered}
    (h : q.Chooses (fs.map Input.object) c es)
    (ordinary : ∀ f ∈ fs, ∀ y ∈ f.symbols, y.location ≠ .common)
    (name : String) (n a : Nat) (weak : Bool) : c.owner name ≠ (.common n a,weak) := by
  intro own
  rcases h.history.owner_wins h.sorted name with ⟨_,none_⟩ | ⟨x,wins,owns⟩
  · rw [own] at none_
    cases none_
  obtain ⟨before,e,after,eq,_,_,rank,_⟩ := wins.first
  have free := noRank h ordinary (name := name) (e := e) (by rw [eq]; simp)
  unfold Choosing.Owns at owns
  split at owns
  · rw [own] at owns; cases owns.2
  · rename_i claim
    rw [claim] at rank
    exact free rank.symm
  · obtain ⟨_,_,_,_,_,_,_,_,_,eq⟩ := owns; rw [own] at eq; cases eq
  · obtain ⟨_,_,_,_,_,_,_,eq⟩ := owns; rw [own] at eq; cases eq

private theorem owners (plain : Plain o)
    (ok : DriverDirectChoose.names o fs = .ok r)
    (k : Nat) (g : Global) (row : r.globals[k]? = some g) :
    ∃ m c es, (asking o m).Chooses (fs.map Input.object) c es ∧ c.machine = .x86 ∧
      c.files = r.files ∧ (c.owner g.name = (g.owner,g.weak) ∨ ∃ m, g.owner = .layout m) := by
  have files := (DriverDirectChoose.names_order plain ok).1
  unfold DriverDirectChoose.names at ok
  obtain ⟨c,chosen,ok⟩ := bind_ok.mp ok
  obtain ⟨_,adjust,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨m,chosen⟩ := DriverDirectChoose.tolerant_from chosen
  have direct := (DriverDirectChoose.ordered (q := asking o m) plain.machine chosen).1
  rw [← DriverDirectChoose.search (q := asking o m) plain.machine plain.script] at chosen
  obtain ⟨es,h,_⟩ := SystemLink.Request.choose_chooses chosen
  obtain ⟨_,noted,_⟩ := (request o).collect_noted c
  have start := Resolved.finish_revised (lazy := false) (defs := []) (spare := fun _ => True)
    (request o) ((request o).collect c)
  have indexed : ((request o).collect c).Indexed := fun name j hj => (noted.index name j).mp hj
  have next := Resolved.adjust_revised (lazy := false) (o := {o with interp := none}) (defs := [])
    (spare := fun _ => True) (by simp [plain.defs]) (fun _ _ => trivial)
    (start.index indexed) adjust
  refine ⟨m,c,es,h,h.settings.2.trans plain.machine,Array.toList_inj.mp (direct.trans files.symm),?_⟩
  rcases (start.trans next).globals k g row with ⟨b,hb,change⟩ | ⟨new,_⟩
  · rcases change.owner with ⟨same,weak⟩ | layout | new | ⟨no,_⟩
    · left
      rw [change.name,same,weak,(noted.marks hb).1]
    · exact .inr layout
    · cases new
    · cases no
  · cases new

theorem regularOwner (ok : DriverDirectChoose.names DriverDirectChoose.options fs = .ok r)
    {k : Nat} {g : Global} (row : r.globals[k]? = some g) {f j : Nat}
    (own : g.owner = .regular f j) (strong : g.weak = false) :
    ∃ m c es, (asking DriverDirectChoose.options m).Chooses (fs.map Input.object) c es ∧
      c.machine = .x86 ∧ c.files = r.files ∧ c.owner g.name = (.regular f j,false) := by
  obtain ⟨m,c,es,h,machine,files,same | ⟨_,layout⟩⟩ := owners DriverDirectChoose.plain ok _ _ row
  · exact ⟨m,c,es,h,machine,files,by rw [same,own,strong]⟩
  · rw [own] at layout; cases layout

theorem noGlobals (plain : Plain o)
    (ok : DriverDirectChoose.names o fs = .ok r)
    (ordinary : ∀ f ∈ fs, ∀ y ∈ f.symbols, y.location ≠ .common)
    (k : Nat) (g : Global) (row : r.globals[k]? = some g) (n a : Nat) :
    g.owner ≠ .common n a := by
  obtain ⟨_,_,_,h,_,_,same | ⟨_,layout⟩⟩ := owners plain ok k g row
  · intro eq
    exact noOwner h ordinary g.name n a g.weak (by rw [same,eq])
  · rw [layout]; simp

/-- With no tentative owner the loop never pushes even a single section
beyond the reserved null entry, so it returns the unchanged resolution. -/
theorem allocate_eq (r : Resolved)
    (free : ∀ (k : Nat) (g : Global), r.globals[k]? = some g → ∀ n a, g.owner ≠ .common n a) :
    Linkage.allocate r = r := by
  unfold Linkage.allocate
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Id.run_bind,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  generalize hp : (forIn (m := Id) (List.range' 0 r.globals.size) _ _).run = p
  have size : p.1.size = 1 := by
    rw [← hp]
    apply CoreLink.loop_run (P := fun _ (t : Array SystemLink.Contribution × Array InputSymbol ×
      Array (Option Nat) × Array Global) => t.1.size = 1)
    · rfl
    intro before k after t eq one
    have inside : k < r.globals.size := by
      have mem : k ∈ List.range' 0 r.globals.size := by rw [eq]; simp
      simpa [List.mem_range'_1] using mem
    have row : r.globals[k]? = some r.globals[k]! := by simp [getElem!_pos,inside]
    cases ho : r.globals[k]!.owner with
    | common n a => exact absurd ho (free _ _ row n a)
    | _ => exact ⟨t,rfl,one⟩
  rw [ite_eq_left (by simp [size])]
  rfl

theorem ordered_plain {ns : List Nat} {p : Selection} (plain : Plain o)
    (ok : Chosen.choose o (fs.map Input.object) ns = .ok p)
    (ordinary : ∀ f ∈ fs, ∀ y ∈ f.symbols, y.location ≠ .common) :
    p.link.source.files = fs.toArray := by
  rw [DriverDirectChoose.choose plain] at ok
  unfold DriverDirectChoose.direct at ok
  obtain ⟨t,chosen,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  change (Linkage.allocate {t with outside := []}).files = fs.toArray
  rw [allocate_eq {t with outside := []} (noGlobals (r := t) plain chosen ordinary)]
  change t.files = fs.toArray
  rw [← (DriverDirectChoose.names_order plain chosen).1,Array.toArray_toList]

theorem ordered {ns : List Nat} {p : Selection}
    (ok : Chosen.choose DriverDirectChoose.options (fs.map Input.object) ns = .ok p)
    (ordinary : ∀ f ∈ fs, ∀ y ∈ f.symbols, y.location ≠ .common) :
    p.link.source.files = fs.toArray :=
  ordered_plain DriverDirectChoose.plain ok ordinary

#print axioms regularOwner
#print axioms noGlobals
#print axioms allocate_eq
#print axioms ordered_plain
#print axioms ordered
end LinkReference.Equivalence.DriverDirectKnows
