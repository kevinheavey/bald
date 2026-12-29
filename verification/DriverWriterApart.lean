import DriverStaticScheduleImage
import DriverStoreBounds

/-! The static schedule has five queues. The note writer runs in job zero,
so neither notes nor edits have to be separate from the original copy.
Only the two boundaries between the three active jobs matter. -/
namespace LinkReference.Equivalence.DriverWriterApart
open LinkRoutes DriverWriters DriverWriters.Separation
open DriverStoreBounds (Share)
open DriverProductionObserve DriverEmptyDynamic DriverStaticSchedule

variable {T : Types} {c : Calls T} {x : T.Settings} {us : List T.Object}
  {b : T.Binding} {f : T.Shape} {v : T.Addresses} {w : Writers c x us b f v}

theorem partition {body tables headers : Stores} {front cut : Nat}
    (order : front ≤ cut)
    (content : ∀ x ∈ body, front ≤ x.1 ∧ x.1 < cut)
    (right : ∀ x ∈ tables, cut ≤ x.1)
    (left : ∀ x ∈ headers, x.1 < front) :
    LinkRoutes.Apart [body,[],[],tables,headers] := by
  simp [LinkRoutes.Apart,List.pairwise_cons,-Prod.forall]
  constructor
  · constructor
    · intro x mx y my
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (content x mx).2 (right y my))
    · intro x mx y my
      exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (left y my) (content x mx).1)).symm
  · intro x mx y my
    exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (left y my) (Nat.le_trans order (right x mx)))).symm

/-- Only the copied share has to be placed. The relative edits inherit
its interval from successful application, including repeated stores. -/
theorem middle {p : Plan} {u : Nat} {shares : List Share} {notes : Pieces}
    (layout : DriverExtent.Checked p.image p.rooms)
    (files : p.image.files p.rooms = true)
    (split : p.image.finish + u ≤ p.base) {n : Nat} (cap : p.base ≤ n)
    (copies : Placed p u .inputs (shares.map fun j => (j.start,j.source)))
    (applied : ∀ j ∈ shares, ∃ out, CoreLink.Patch.puts j.source j.edits = .ok out)
    (placed : Placed p u .notes notes) :
    ∀ x ∈ shares.flatMap Share.trace ++ stores notes, p.front ≤ x.1 ∧ x.1 < p.base := by
  have order : p.front ≤ p.image.finish := layout.front
  have check : ({p with size := n} : Plan).Checked :=
    ⟨files,fun _ _ => layout.fits,order,Nat.le_trans (Nat.le_add_right _ _) split,cap⟩
  have room {g i} (h : p.Room g i) : p.front ≤ i ∧ i < p.base := by
    have bounds : p.front ≤ i ∧ i < p.image.finish := Plan.bounds (p := {p with size := n}) check h
    omega
  intro x hit
  rcases List.mem_append.mp hit with input | note
  · obtain ⟨j,m,h⟩ := List.mem_flatMap.mp input
    obtain ⟨_,ok⟩ := applied j m
    obtain ⟨lo,hi⟩ := Share.interval ok h
    have pos := copies (j.start,j.source) (List.mem_map_of_mem m)
    rcases pos with ⟨r,a,mem,init,group,l,k⟩ | ⟨_,l,k⟩
    · change a.offset ≤ j.start at l
      change j.start + j.source.size ≤ a.offset + a.size at k
      exact room (g := .inputs) ⟨r,a,mem,init,group,by omega,by omega⟩
    · change p.image.finish ≤ j.start at l
      change j.start + j.source.size ≤ p.image.finish + u at k
      omega
  · exact room ((placed.byte note).resolve_right fun h => by cases h.1)

/-- Reuse the store-bound witness on the returned jobs. Its extent call
fixes the aligned split, irrespective of the mapping's spare capacity. -/
theorem ofBounds (h : DriverStoreBounds.Evidence w)
    (files : h.plan.image.files h.plan.rooms = true)
    (dyn : w.two = []) (eh : w.three = []) : LinkRoutes.Apart (queue w) := by
  have size := DriverExtent.bounds h.layout (h.extent.symm.trans w.extent)
  have split : h.plan.image.finish + h.unloaded ≤ h.plan.base := by
    rw [h.split]
    exact size.sorted.2.1
  have head : Plan.Inside 0 h.plan.front [(0,h.elf),(64,h.phdr)] := by
    intro q m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> simp [Plan.front,h.eh,h.ph]
  have tail := h.tail.inside (base := h.plan.base) (n := w.size) (unloaded := h.unloaded)
    (by rw [h.split]; exact size.exactSize)
  rw [queue,dyn,eh,h.inputs,h.note,h.tables,h.headers]
  exact partition (Nat.le_trans h.layout.front (Nat.le_trans (Nat.le_add_right _ _) split))
    (middle (n := w.size) h.layout files split (by rw [h.split]; exact size.sorted.2.2) h.copies h.applied h.placed)
    (fun _ m => (tail.bounds m).1) (fun _ m => (head.bounds m).2)

variable {ε G P R U L D F S Par I A : Type} {r : Sites T ε G P R U L}
  {p : DriverProductionObserve.Prepared c x us} {a : R} {d : U} {capture : L → Capture D F S Par I ε A}

theorem apart (e : Evidence r p a d capture) (h : DriverStoreBounds.Evidence e.jobs)
    (files : h.plan.image.files h.plan.rooms = true) : LinkRoutes.Apart (queue e.jobs) :=
  ofBounds h files e.output.staticImage e.output.noFrames

theorem result (e : Evidence r p a d capture) (h : DriverStoreBounds.Evidence e.jobs)
    (files : h.plan.image.files h.plan.rooms = true) : e.schedule.result = e.jobs.image :=
  e.result (apart e h files)

#print axioms ofBounds
#print axioms result
end LinkReference.Equivalence.DriverWriterApart
