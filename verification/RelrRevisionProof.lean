import RelrRevisionHistory
import RelrCold

/-!
Prove that compiling a series of source revisions, executing the requests
on disk, then loading the surviving image gives the observation vector of
the last accepted revision. Any fresh link accepted for that revision
has the same observations even with a different placement and load bias.
-/
namespace Relr.Revision

open Mixed Elf SourceEdit

variable {b : ByteArray} {d : Dual.Layouts} {p : Dual.Plan} {j : Job} {r : Binding}
  {v : Proposal} {s : Start} {inputs : List ByteArray}

def Safe (b : ByteArray) (d : Dual.Layouts) (e : Dual.Edit) :=
  Dual.Allowed d e ∧ RustEdit.Feasible d e ∧ Cold.Space b d e

theorem Checked.safe (h : Checked b d p j v) (mode : Mode) :
    Safe b d (patch mode p v.request) := by
  cases mode <;> rw [patch]
  · exact ⟨(Delta.allowed _ _ _).mpr h.allowed, Delta.feasible h.suitable p,
      ⟨h.space.left, h.space.right⟩⟩
  · exact ⟨h.allowed, feasible h.suitable, h.space⟩
  · split
    · rename_i cert
      exact ⟨(Planner.allowed _ _ _).mpr h.allowed,
        Planner.feasible h.suitable (Planner.certify_exact.mp cert), ⟨h.space.left,h.space.right⟩⟩
    · exact ⟨h.allowed, feasible h.suitable, h.space⟩

theorem Checked.advance (h : Checked b d p j v) (valid : Dual.Valid d p)
    (prior : Represents d p r) (mode : Mode) :
    let state := Dual.predict d p (patch mode p v.request)
    Represents d state.1 (if state.2.ok then v.binding j else r) := by
  dsimp only
  split
  · rename_i pass
    have sig : (v.request.fields.map Field.site).map
        (Pipeline.expected (Dual.predict d p (patch mode p v.request)).1 v.anchor) =
        signature 8 v.anchor v.request.fields := by
      cases mode <;> rw [patch] at pass ⊢
      · exact Delta.signature valid h.suitable h.fixed pass _
      · exact SourceEdit.signature h.suitable h.fixed pass _
      · split at pass
        · rename_i cert
          rw [ite_eq_left cert]
          exact Planner.signature valid h.suitable h.fixed (Planner.certify_exact.mp cert) pass _
        · rename_i rejected
          rw [ite_eq_right rejected]
          exact SourceEdit.signature h.suitable h.fixed pass _
    refine ⟨?_, h.prediction.trans (congrArg Except.ok sig.symm)⟩
    intro a ha
    obtain ⟨f,m,rfl⟩ := List.mem_map.mp ha
    exact h.suitable.covered f m
  · rename_i fail
    have unchanged : (Dual.predict d p (patch mode p v.request)).1 = p :=
      ite_eq_right fail
    rw [unchanged]
    exact prior

theorem compile (b : ByteArray) (choice : Choice) (n : Nat)
    (valid : Dual.Valid d p) (rep : Represents d p r) (js : List Job) :
    let program := build b d choice n p js
    let result := Dual.forecast d p program.edits
    (∀ e ∈ program.edits, Safe b d e) ∧ result.2 = reports program.events ∧
      Represents d result.1 (active r program.events) := by
  induction js generalizing n p r with
  | nil => exact ⟨by simp [build],rfl,rep⟩
  | cons j js ih =>
    rw [build]
    cases prop : propose b d p j with
    | none => exact ih (n+1) valid rep
    | some v =>
      have h := checked prop
      obtain ⟨safe,log,after⟩ := ih (n+1) (Delta.valid valid _) (h.advance valid rep (choice n))
      refine ⟨List.forall_mem_cons.mpr ⟨h.safe (choice n), safe⟩, ?_, after⟩
      exact congrArg ((Dual.predict d p (patch (choice n) p v.request)).2 :: ·) log

def seen (d : Dual.Layouts) (b : ByteArray) (r : Binding) (bias : Nat) (ops : List Action) :=
  r.sites.map (Pipeline.sample d (Elf.bytes b) r.anchor bias ops)

structure Matches (d : Dual.Layouts) (b : ByteArray) (r : Binding)
    (ops : List Action) : Prop where
  prediction : ∀ bias order, order.Perm ops →
    Raw.prediction r.inputs = .ok (seen d b r bias order)
  fresh : ∀ other strict view, Raw.inspect other r.inputs strict = .ok view →
    ∀ bias bias' order order', order.Perm ops → order'.Perm view.image.ops →
      seen d b r bias order = Raw.observations other view bias' order'

theorem matches_of_post {q : Dual.Plan} {idx : Option Nat} {final : ByteArray}
    (post : Cold.Post b d idx p q final) (rep : Represents d p r) :
    Matches d final r q.actions := by
  have pred (bias : Nat) (order : List Action) (perm : order.Perm q.actions) :
      Raw.prediction r.inputs = .ok (seen d final r bias order) := by
    rw [rep.2, seen, List.map_congr_left (fun site h =>
      (post.observe bias order perm).2 r.anchor site (rep.1 site h))]
  refine ⟨pred,?_⟩
  intro other strict view fresh bias bias' order order' perm perm'
  rw [((Raw.valid fresh).loadedAt bias' order' perm').1]
  exact Except.ok.inj ((pred bias order perm).symm.trans (Raw.predict fresh))

/-- No assumption on the proposed revisions or the later output files.
Malformed revisions are skipped and an undersized request can be retried.
The complete log and live source are fixed before either choice of writer. -/
theorem publication (init : start b inputs = some s) (clear : headers b s.layout)
    (js : List Job) (choice : Choice) (policy : Cold.Policy) :
    let events := forecast b s.layout s.plan js
    let edits := (build b s.layout choice 0 s.plan js).edits
    let live := active (s.binding inputs) events
    ∃ q final ws,
      Cold.Trace b s.layout s.count edits policy 0 final (reports events) ws ∧
      Cold.Post b s.layout s.count (Dual.forecast s.layout s.plan edits).1 q final ∧
      Matches s.layout final live q.actions := by
  have h := start_sound init
  let program := build b s.layout choice 0 s.plan js
  obtain ⟨safe,log,live⟩ := compile b choice 0 h.ready.valid h.represents js
  have eq := decisions b choice 0 h.ready.valid (q := s.plan) ⟨rfl,rfl,rfl⟩ js
  rw [eq] at log live
  obtain ⟨q,final,ws,trace,post⟩ := Cold.publication h.parsed h.wide h.size h.length h.segments
    h.region h.static h.ready h.count program.edits
    (fun e m => ⟨(safe e m).1,(safe e m).2.1⟩)
    ⟨(headers_exact _ _).mp clear,fun e m => (safe e m).2.2⟩ policy
  change (Dual.forecast s.layout s.plan program.edits).2 = _ at log
  rw [log] at trace
  exact ⟨q,final,ws,trace,post,matches_of_post post live⟩

end Relr.Revision
