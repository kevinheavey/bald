import LinkResolveContract
import LinkHistory

namespace LinkPlan
open LinkResolve LinkLayout

/-!
Recover calls and pointers using a positional archive certificate and
inductive live paths. The witness for a call needs neither a winner nor
the computed set of live sections as an input.
-/

def Survives (s : Source) (os : List Object) (b : Block) : Prop :=
  b ∈ s.blocks ∧ b.object ∈ os ∧ ¬Masked [] (os.flatMap Object.groups) b.id ∧ b.id ∉ s.excluded

inductive Path (s : Source) (os : List Object) : Nat → Prop
  | root {x} : x ∈ s.roots → Path s os x
  | edge {b a k d} : Path s os (Site.owner a) →
      Survives s os b → b.unwind = false → a ∈ b.sites → a.key = some k →
      Chosen (ordered os k) d → Path s os d.sectionId
  | frame {b a k d} : Path s os (Defn.sectionId d) →
      Survives s os b → b.unwind = true → a ∈ b.sites → a.key = some k →
      Chosen (ordered os k) d → Path s os a.owner
  | marker {b : Block} {m d} : Path s os b.id → Survives s os b →
      m ∈ b.markers → Chosen (ordered os m.key) d → Path s os d.sectionId
  | sibling {b : Block} {g : Group} {y} : Path s os b.id → Survives s os b →
      g ∈ b.object.sectionGroups → b.id ∈ g.sections → y ∈ g.sections → Path s os y

  | ordered {b x} : Path s os x → Survives s os b → b.linkOrder = some x → Path s os b.id

def Active (s : Source) (os : List Object) (a : Site) : Prop :=
  ∃ b, Survives s os b ∧ (s.gc = false ∨ Path s os b.id) ∧ a ∈ b.sites

variable {s : Source} {os : List Object} {a : Site} {k : Nat}

theorem survives_iff (t : s.input.extraction os) (b : Block) :
    b ∈ selected s ↔ Survives s os b := by
  rw [selected, List.mem_filter, belongs, decide_eq_true_iff]
  simp [Survives, discarded, losers_exact, (select_exact s.input _).mpr t]

theorem reference_edge_iff (t : s.input.extraction os) (x y : Nat) :
    (x, y) ∈ referenceEdges s (lookup s.input) ↔
    ∃ b a k d, Survives s os b ∧ a ∈ b.sites ∧ a.key = some k ∧
      Chosen (ordered os k) d ∧ b.edge a d = (x,y) := by
  simp only [referenceEdges, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨b, mb, a, ma, e⟩
    cases key : a.key with
    | none => simp [key] at e
    | some k =>
      cases win : lookup s.input k with
      | none => simp [key, win] at e
      | some d =>
        refine ⟨b, a, k, d, (survives_iff t b).mp mb, ma, key,
          (lookup_ordered (i := s.input) t k d).mp win, ?_⟩
        simpa [key, win] using e
  · rintro ⟨b, a, k, d, hb, ha, key, chosen, pair⟩
    have win := (lookup_ordered (i := s.input) t k d).mpr chosen
    exact ⟨b, (survives_iff t b).mpr hb, a, ha, by simp [key, win, pair]⟩

theorem path_iff (t : s.input.extraction os) (x : Nat) :
    Reach s.roots (edges s (lookup s.input)) x ↔ Path s os x := by
  constructor
  · intro h
    induction h with
    | root m => exact .root m
    | step _ e ih =>
      rcases List.mem_append.mp e with ref | peer
      · obtain ⟨b,a,k,d,hb,ha,key,win,pair⟩ := (reference_edge_iff t _ _).mp ref
        cases u : b.unwind <;> simp [Block.edge,u] at pair <;> obtain ⟨rfl,rfl⟩ := pair
        · exact .edge ih hb u ha key win
        · exact .frame ih hb u ha key win
      · rcases List.mem_append.mp peer with nop | group
        · obtain ⟨b,hb,m,row,d,win,rfl,rfl⟩ := marker_edge.mp nop
          exact .marker ih ((survives_iff t b).mp hb) row
            ((lookup_ordered (i := s.input) t m.key d).mp win)
        · rcases List.mem_append.mp group with sibling | link
          · obtain ⟨b,m,g,hg,member,rfl,siblingMember⟩ := group_edge.mp sibling
            exact .sibling ih ((survives_iff t b).mp m) hg member siblingMember
          obtain ⟨b,m,owner,rfl⟩ := ordered_edge.mp link
          exact .ordered ih ((survives_iff t b).mp m) owner
  · intro h
    induction h with
    | root m => exact .root m
    | @edge b a k d _ hb u ha key win ih | @frame b a k d _ hb u ha key win ih =>
      exact .step ih (List.mem_append_left _ ((reference_edge_iff t _ _).mpr
        ⟨b,a,k,d,hb,ha,key,win,by simp [Block.edge,u]⟩))
    | @marker b m d _ hb row win ih =>
      exact .step ih (List.mem_append_right _ (List.mem_append_left _ (marker_edge.mpr
        ⟨b,(survives_iff t b).mpr hb,m,row,d,
          (lookup_ordered (i := s.input) t m.key d).mpr win,rfl,rfl⟩)))
    | @sibling b g y _ hb hg member sibling ih =>
      exact .step ih (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (group_edge.mpr ⟨b,(survives_iff t b).mpr hb,g,hg,member,rfl,sibling⟩))))
    | @ordered b x _ hb link ih =>
      exact .step ih (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (ordered_edge.mpr ⟨b,(survives_iff t b).mpr hb,link,rfl⟩))))

theorem active_iff (t : s.input.extraction os) (site : Site) :
    site ∈ sites s (oracle s.input) ↔ Active s os site := by
  simp [sites, ← lookup_oracle, List.mem_flatMap, kept, reachable, List.mem_filter,
    survives_iff t, Bool.or_eq_true,
    live_exact, path_iff t, Active, and_assoc]

/-- Observe both classes of reference at the actual output placement. -/
def Targets (s : Source) (o : Output) (a : Site) (d : Defn) : Prop :=
  let f := place o.layout (oracle s.input) a
  f ∈ o.image.fields ∧
  ((a.kind = .pc32 ∨ a.kind = .plt32) → a.addend = -4 →
    destination o.image f = target o.layout d) ∧
  (a.kind = .abs64 → a.addend = 0 →
    Relr.value (Relr.Store.read o.image.bytes f.file 8) = target o.layout d)

theorem Correct.targets {o : Output} (h : Correct s o)
    (t : s.input.extraction os) (useSite : Active s os a)
    (name : a.key = some k)
    (demand : ⟨k, false⟩ ∈ os.flatMap Object.refs ∨ ordered os k ≠ []) :
    ∃ d, Chosen (ordered os k) d ∧
      (∀ e, Chosen (ordered os k) e → e = d) ∧ Targets s o a d := by
  have ok := (active_iff t a).mpr useSite
  have existsDef : candidates s.input k ≠ [] := by
    rcases demand with hard | provided
    · rw [← (select_exact s.input _).mpr t] at hard
      intro none
      have absent := (lookup_missing _ _).mpr none
      rw [lookup_oracle] at absent
      exact (h.missing ok name absent).2 hard
    · rw [ordered_eq (i := s.input) t]
      exact provided
  cases win : lookup s.input k with
  | none => exact False.elim (existsDef ((lookup_missing _ _).mp win))
  | some d =>
    have actual : a.key.bind (oracle s.input) = some d := by
      rw [name, ← lookup_oracle]
      exact win
    refine ⟨d, (lookup_ordered (i := s.input) t k d).mp win, ?_, h.field ok,
      fun kind add => h.call ok kind add actual, fun kind add => h.pointer ok kind add actual⟩
    intro e he
    exact Option.some.inj (((lookup_ordered (i := s.input) t k e).mpr he).symm.trans win)

theorem step_targets (st : State) (j : Revision)
    (accepted : (step st j).1 ≠ .refused)
    (t : j.source.input.extraction os) (useSite : Active j.source os a)
    (name : a.key = some k)
    (demand : ⟨k, false⟩ ∈ os.flatMap Object.refs ∨ ordered os k ≠ []) :
    ∃ d, Chosen (ordered os k) d ∧
      (∀ e, Chosen (ordered os k) e → e = d) ∧ Targets j.source (step st j).2.out a d := by
  have h := step_exact st j
  have ok : Correct j.source (step st j).2.out := by
    cases r : (step st j).1 with
    | refused => exact False.elim (accepted r)
    | patch | full => rw [r] at h; exact h.1
  exact ok.targets t useSite name demand

end LinkPlan
