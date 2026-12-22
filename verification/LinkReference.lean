import LinkBindingRepair
import LinkPlanIndex
import RelrByteStore

/-!
The common static linking contract at a given placement. The constructor
writes actual file bytes. The validator reads a candidate without running
the constructor. The two choose definitions in different ways.
-/
namespace LinkReference
open LinkPlan LinkLayout LinkResolve Relr Relr.Elf Relr.Store

/-- A candidate at the claimed placement, including all ordinary bytes.
Only the source and the placement decide which fields to observe. -/
def observed (s : Source) (l : Layout) (b : ByteArray) : Output :=
  ⟨l, b.size, plan s l (oracle s.input), bytes b⟩

private def indexedObservation (s : Source) (l : Layout) (b : ByteArray) : Output :=
  ⟨l, b.size, plan s l (oracleTable s.input).find, bytes b⟩

@[csimp] theorem observed_indexed : observed = indexedObservation := rfl

def ValidAt (s : Source) (l : Layout) (b : ByteArray) : Prop :=
  Correct s (observed s l b)

/-- The constraints on a placement are independent of the output contents. -/
def Feasible (s : Source) (l : Layout) (size : Nat) : Prop :=
  Sound s.input ∧ covered s l ∧ Allowed size (plan s l (oracle s.input))

def validateAt (s : Source) (l : Layout) (b : ByteArray) : Bool :=
  valid s.input && covered s l && decide (Valid (observed s l b).image)

theorem validateAt_iff (s : Source) (l : Layout) (b : ByteArray) :
    validateAt s l b = true ↔ ValidAt s l b := by
  simp only [validateAt, Bool.and_eq_true, valid_exact, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2,rfl⟩, fun h => ⟨⟨h.resolved,h.placed⟩,h.valid⟩⟩

/-- Start with the headers and metadata in place. A folded symbol lookup
constructs the writes. No reads of the new fields or output oracle. -/
def emit (s : Source) (l : Layout) (base : ByteArray) : Option ByteArray := do
  guard (valid s.input && covered s l)
  let fs := plan s l (winners s.input).find
  guard (Allowed base.size fs)
  ByteStore.batch base (fs.map Field.write)

private theorem ready {b : ByteArray} {fs : List Field} (ok : Allowed b.size fs) :
    ∃ out, ByteStore.batch b (fs.map Field.write) = some out := by
  apply ByteStore.batchTotal
  intro w hw
  obtain ⟨f,mem,rfl⟩ := List.mem_map.mp hw
  have bound := (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (ok.1 f mem)).1).1
  refine ⟨by rw [Field.length]; exact bound,?_⟩
  simpa only [Field.write,FileHistory.word,serialize,List.append_nil] using
    validBytes f.width false [f.kind.form.bits f.expression]

variable {s : Source} {l : Layout} {base out : ByteArray}

theorem emission :
    emit s l base = some out ↔ Feasible s l base.size ∧
      ByteStore.batch base ((plan s l (oracle s.input)).map Field.write) = some out := by
  by_cases legal : valid s.input && covered s l
  · obtain ⟨v,c⟩ := (Bool.and_eq_true _ _).mp legal
    by_cases fits : Allowed base.size (plan s l (oracle s.input)) <;>
      simp [emit,winners,lookup_oracle,guard,failure,Feasible,← valid_exact,v,c,fits]
  · rw [Bool.and_eq_true] at legal
    simp only [Feasible,← valid_exact,← and_assoc]
    unfold emit
    rw [guard,ite_eq_right (fun h => legal ((Bool.and_eq_true _ _).mp h))]
    simp [legal, failure]

/-- Complete for each feasible placement. This also characterizes refusal
without assuming a successful run of either implementation. -/
theorem progress :
    (∃ b, emit s l base = some b) ↔ Feasible s l base.size := by
  refine ⟨fun ⟨_,h⟩ => (emission.mp h).1, fun h => ?_⟩
  obtain ⟨b,hb⟩ := ready (b := base) h.2.2
  exact ⟨b,emission.mpr ⟨h,hb⟩⟩

theorem emit_correct (ok : emit s l base = some out) :
    ValidAt s l out ∧ out.size = base.size ∧
    bytes out = queue (bytes base) ((plan s l (oracle s.input)).map Field.write) := by
  obtain ⟨⟨resolved,covered',allowed⟩,written⟩ := emission.mp ok
  obtain ⟨sz,eq⟩ := ByteStore.batchExact _ _ _ written
  refine ⟨⟨resolved,covered',?_,rfl⟩,sz,eq⟩
  change Allowed out.size _ ∧ ∀ f ∈ plan s l (oracle s.input), Holds (bytes out) f
  rw [eq,sz]
  have h := selective (fields := plan s l (oracle s.input)) (fun _ => false)
    (bytes base) allowed.2 (by simp)
  exact ⟨allowed,by simpa [writes,List.filter_eq_self.mpr] using h⟩

theorem frame (ok : emit s l base = some out) (p n : Nat)
    (disjoint : ∀ f ∈ plan s l (oracle s.input), f.file + f.width ≤ p ∨ p+n ≤ f.file) :
    read (bytes out) p n = read (bytes base) p n := by
  rw [(emit_correct ok).2.2]
  apply read_frame
  intro w hw
  obtain ⟨f,mem,rfl⟩ := List.mem_map.mp hw
  rw [Field.length]
  exact disjoint f mem

/-- Compare with the lifted binding and relocation contracts, including
all literals. The original metadata need not be zero. -/
theorem refinement (ok : emit s l base = some out) :
    ∃ ref, LinkBindingRepair.rebuildMir s l base.size = some ref ∧
      Correct s ref ∧ ∀ f ∈ plan s l (oracle s.input),
        read (bytes out) f.file f.width = read ref.image.bytes f.file f.width := by
  obtain ⟨resolved,placed,allowed⟩ := (emission.mp ok).1
  have builds : (rebuild s l base.size).isSome := by
    simp [rebuild, LinkLayout.fresh, publish, placed, guard, allowed]
  obtain ⟨ref,h⟩ := Option.isSome_iff_exists.mp builds
  have cert := rebuild_correct resolved h
  refine ⟨ref,by rw [LinkBindingRepair.rebuild_eq,h],cert,?_⟩
  have layout : ref.layout = l := by
    simp [rebuild, LinkLayout.fresh, publish, placed, guard, allowed] at h
    rw [← h]
  intro f mem
  have m : f ∈ ref.image.fields := by rw [cert.fields,layout]; exact mem
  exact ((emit_correct ok).1.valid.2 f mem).trans (cert.valid.2 f m).symm

/-- A validator pass at a different placement gives the same observations.
Correct.targets additionally identifies the winner before normalization. -/
theorem agreement (ok : emit s l base = some out) {l' : Layout} {b : ByteArray}
    (accepted : validateAt s l' b = true) :
    observations (observed s l out) = observations (observed s l' b) :=
  equivalent (emit_correct ok).1 ((validateAt_iff ..).mp accepted)

end LinkReference
