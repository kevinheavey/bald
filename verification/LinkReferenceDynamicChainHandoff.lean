import LinkReferenceDynamicChainStartupRun

/-! The handoff to the freestanding entry is an actual state in the
terminating run. Forget registers on returning to the loader, keep
all the constructor writes, and use the original entry address. -/
namespace LinkReference.Dynamic.Compare.Chain.Startup
open Relr.Dynamic Relr.Elf

variable {src : Source} {files : List Source} {g : Loaded src files} {m : View g}
    {c t : Cpu g} {root : Frame g} {xs : List Event} {n : Nat}

def Fresh (c : Cpu g) (root : Frame g) :=
  c.resume = none ∧ c.frame = root ∧ c.regs = Exit.initial ∧ c.stack = [] ∧ c.pointers = []

def Waiting (c : Cpu g) (root : Frame g) :=
  c.resume = some root ∨ Fresh c root

def Successor (root : Frame g) (xs : List Event) (t : Cpu g) :=
  t.resume = some root ∨ xs = [.startup .leave] ∧ Fresh t root

private theorem nextCpu (w : Waiting c root) (busy : remaining c ≠ [])
    (h : execute m c = .ok (.more xs t)) : Successor root xs t := by
  unfold execute at h
  rcases w with active|⟨idle,frame,_⟩
  · simp only [active,Option.isNone_some,Bool.false_eq_true,ite_false] at h
    obtain ⟨_,_,h⟩ := Dir.bound h
    split at h
    · obtain ⟨_,_,done⟩ := Dir.bound h
      cases done
      exact .inr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    unfold regular at h
    obtain ⟨a,_,h⟩ := Dir.bound h
    cases a with
    | halt => obtain ⟨_,_,done⟩ := Dir.bound h; cases done
    | more =>
      obtain ⟨_,_,done⟩ := Dir.bound h
      cases done
      exact .inl active
  · cases pending : c.pending with
    | nil => simp [remaining,idle,pending,phases] at busy
    | cons a rest =>
      simp only [idle,pending,Option.isNone_none,ite_true] at h
      cases h
      exact .inl (congrArg some frame)

theorem next (w : Waiting c root) (busy : remaining c ≠ [])
    (h : step m c = .ok (.more xs t)) : Successor root xs t := by
  unfold step at h
  obtain ⟨a,exec,h⟩ := Dir.bound h
  cases a with
  | halt => cases h
  | more =>
    dsimp only at h
    split at h <;> try contradiction
    cases h
    have adv := nextCpu w busy exec
    exact adv

/-- Retain the trace through the last return to the loader. -/
def before : List Event → List Event
  | [] => []
  | e::es => if ((e::es).filterMap Event.phase).isEmpty then [] else e::before es

private theorem silent (h : xs.filterMap Event.phase = []) : before xs = [] := by
  cases xs <;> simp [before,h]

private theorem append (ys : List Event) (h : xs.filterMap Event.phase ≠ []) :
    before (ys ++ xs) = ys ++ before xs := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have ne : ((y::ys) ++ xs).filterMap Event.phase ≠ [] := by
      rw [List.filterMap_append]
      exact fun eq => h (List.append_eq_nil_iff.mp eq).2
    rw [List.cons_append] at ne
    rw [List.cons_append,before,ite_eq_right (mt List.isEmpty_iff.mp ne),ih,List.cons_append]

inductive Prefix (g : Loaded src files) : Cpu g → List Event → Cpu g → Prop where
  | ready {c : Cpu g} (done : remaining c = []) : Prefix g c [] c
  | more {c t u : Cpu g} {es rest : List Event} (busy : remaining c ≠ [])
      (one : ∀ h, step (live g h) c = .ok (.more es t))
      (later : Prefix g t rest u) : Prefix g c (es++rest) u

theorem written (p : Prefix g c xs t) :
    remaining t = [] ∧ (∀ e ∈ updates xs, Approved g e) ∧
      t.heap = commit (catalog g) (updates xs) c.heap := by
  induction p with
  | ready done => simp [done,updates,commit]
  | more _ one _ ih =>
    obtain ⟨ok,eq⟩ := transition (one (fun _ => []))
    simp only [updates,List.flatMap_append,List.mem_append] at ok ih eq ⊢
    exact ⟨ih.1,fun e he => he.elim (ok e) (ih.2.1 e),
      by rw [ih.2.2,eq]; simp [commit,List.filterMap_append]⟩

private theorem fresh (w : Waiting c root) (done : remaining c = []) : Fresh c root := by
  rcases w with active|ready
  · simp [remaining,active] at done
  exact ready

theorem handoff (w : Waiting c root) (r : Run g c xs n) :
    ∃ t tail, xs = before xs ++ tail ∧ Prefix g c (before xs) t ∧ Fresh t root ∧ Run g t tail n := by
  induction r with
  | halt last =>
    have done := stepProgress (last (fun _ => []))
    exact ⟨_,[],rfl,.ready done,fresh w done,.halt last⟩
  | @next c es t rest n one later ih =>
    by_cases busy : remaining c = []
    · have ran := Run.next one later
      rw [silent ((consumed ran).trans busy)]
      exact ⟨_,_,rfl,.ready busy,fresh w busy,ran⟩
    have forward := next w busy (one (fun _ => []))
    have wait : Waiting t root := forward.imp_right And.right
    by_cases done : remaining t = []
    · have ready := fresh wait done
      have eq : es = [.startup .leave] := (forward.resolve_left (by simp [ready.1])).1
      have empty := (consumed later).trans done
      have cut : before (es ++ rest) = es := by
        rw [eq,List.singleton_append,before]
        simp [Event.phase,silent empty]
      rw [cut]
      exact ⟨_,_,rfl,by simpa using Prefix.more busy one (.ready done),ready,later⟩
    obtain ⟨u,tail,eq,p,ready,app⟩ := ih wait
    rw [append es (by rwa [consumed later])]
    exact ⟨_,_,by rw [List.append_assoc,← eq],.more busy one p,ready,app⟩

end LinkReference.Dynamic.Compare.Chain.Startup
