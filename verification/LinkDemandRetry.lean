import LinkDemandCertificate

/-! Generate the ordinary size and retirement retries from a replanning
function. The final records may differ from every earlier set of rows. -/
namespace LinkDemand
open LinkAdoption LinkReaders LinkLayout

structure Planner where
  index : Index
  env : Env
  start : Objects
  flag : Bool
  previous : Nat → Option Nat
  definitions : LinkAdoption.State → List Definition

namespace Planner
abbrev State := LinkAdoption.State

def attempt (p : Planner) (s : State) : Attempt := ⟨p.definitions s,p.previous,p.flag⟩

def pending (p : Planner) (s : State) := ask (p.attempt s) s.names

def context (p : Planner) := service p.env p.index p.start

def retry (ks : List Nat) : Round := ⟨.addresses ks,fun _ => false,fun _ => false⟩

/-- Each successful retry grows the movable set. A fourth request refuses. -/
def loop (p : Planner) (s : State) : Nat → Option (List Round × State)
  | 0 => if (p.pending s).isSome then none else some ([],s)
  | n+1 =>
    match p.pending s with
    | none => some ([],s)
    | some ks => do
      let u ← advance p.context s (retry ks)
      let (rs,t) ← p.loop u n
      return (retry ks :: rs,t)

def evidence (p : Planner) (rs : List Round) (s : State) : Evidence :=
  ⟨p.index,p.env,p.start,rs,p.definitions s,p.previous⟩

def drive (p : Planner) (a b : Snapshot) (old : Image) : Option Image := do
  let (rs,t) ← p.loop (initial p.start) 3
  execute a b p.flag (p.evidence rs t) old

variable {p : Planner} {s t : State} {ks : List Nat} {rs : List Round} {n : Nat}

/-- A pending request cannot be paid for by a previously visited key.
This holds even if replanning changed the row order, sizes or pins. -/
theorem new_keys (request : p.pending s = some ks) :
    ks ≠ [] ∧ ∀ k ∈ ks, k ∉ s.names := by
  unfold pending ask at request
  dsimp only at request
  split at request
  · rename_i nonempty
    cases request
    refine ⟨by simpa using ((Bool.and_eq_true _ _).mp nonempty).2,?_⟩
    exact fun k m => ((pending_iff _ _ _).mp m).2
  · unfold LinkPrefilter.Mir.request at request
    dsimp only at request
    split at request
    · contradiction
    · rename_i nonempty
      cases request
      refine ⟨by simpa using nonempty,?_⟩
      intro k mem
      simpa using (List.mem_filter.mp mem).2

theorem trace (ok : p.loop s n = some (rs,t)) :
    run p.context s rs = some t ∧ p.pending t = none := by
  induction n generalizing s rs with
  | zero =>
    unfold loop at ok
    cases ask : p.pending s with
    | some ks => simp [ask] at ok
    | none =>
      simp [ask] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨rfl,ask⟩
  | succ n ih =>
    rw [loop] at ok
    cases ask : p.pending s with
    | none =>
      simp [ask] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨rfl,ask⟩
    | some ks =>
      simp only [ask,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨u,step,⟨tail,z⟩,rest,h⟩ := ok
      cases h
      obtain ⟨ran,done⟩ := ih rest
      exact ⟨by rw [run,step]; exact ran,done⟩

theorem finished (coherent : Coherent p.index)
    (ok : p.loop (initial p.start) 3 = some (rs,t)) :
    finish p.index p.env p.start rs (p.attempt t) = some t := by
  obtain ⟨ran,done⟩ := trace ok
  exact (accepts coherent).mpr ⟨coherent,ran,(ask_none _ _).mp done⟩

inductive Reached (p : Planner) : State → Prop
  | start : Reached p (initial p.start)
  | step {s t : State} {ks : List Nat} (before : Reached p s) (request : p.pending s = some ks)
      (advanced : advance p.context s (retry ks) = some t) : Reached p t

def Room (p : Planner) : Prop :=
  ∀ s, p.Reached s → s.rounds < 3 → ∀ ks, p.pending s = some ks →
    (∀ k ∈ ks, k ∉ p.env.required) ∧ p.index.unreadable (s.names ++ ks) = false ∧
    budget p.context s.toObjects (remaining p.index p.start (s.names ++ ks)) = .iterate

private theorem advances (room : p.Room) (visited : p.Reached s)
    (space : s.rounds < 3) (req : p.pending s = some ks) :
    ∃ u, advance p.context s (retry ks) = some u := by
  obtain ⟨permitted,reads,fits⟩ := room s visited space ks req
  have found : p.context.users (s.names ++ (retry ks).move.keys) =
      some (remaining p.index p.start (s.names ++ ks)) := by
    simp [context,service,users,retry,Move.keys,reads]
  rw [← Option.isSome_iff_exists]
  apply (succeeds (distinct _ _ _)).mpr
  refine ⟨⟨Nat.ne_of_lt space,permitted,True.intro⟩,_,found,
    (budget_exact _ _ _).mp fits |>.1,(budget_exact _ _ _).mp fits |>.2,?_⟩
  intro i _
  simp [readable,retry]

/-- The batches can have arbitrary length. Only one fresh witness per
batch is needed to bound the number of successful retries. -/
def Meets (p : Planner) (keys : List Nat) :=
  ∀ s, p.Reached s → ∀ ks, p.pending s = some ks → ∃ k ∈ keys, k ∈ ks

private theorem reaches_end {keys left : List Nat} (hits : p.Meets keys) (room : p.Room)
    (visited : p.Reached s) (space : s.rounds + n ≤ 3) (bound : left.length ≤ n)
    (covers : ∀ k ∈ keys, k ∉ s.names → k ∈ left) :
    ∃ rs t, p.loop s n = some (rs,t) ∧ p.Reached t := by
  induction n generalizing s left with
  | zero =>
    cases req : p.pending s with
    | none => exact ⟨[],s,by simp [loop,req],visited⟩
    | some ks =>
      obtain ⟨k,known,m⟩ := hits s visited ks req
      have held := covers k known ((new_keys req).2 k m)
      have nil : left = [] := List.length_eq_zero_iff.mp (by omega)
      simp [nil] at held
  | succ n ih =>
    cases req : p.pending s with
    | none => exact ⟨[],s,by simp [loop,req],visited⟩
    | some ks =>
      obtain ⟨k,known,m⟩ := hits s visited ks req
      have held := covers k known ((new_keys req).2 k m)
      obtain ⟨u,step⟩ := advances room visited (by omega) req
      obtain ⟨_,_,_,_,_,count,names,_⟩ := advance_exact.mp step
      change u.names = s.names ++ ks at names
      have fewer : (left.erase k).length ≤ n := by rw [List.length_erase_of_mem held]; omega
      have coversNext : ∀ j ∈ keys, j ∉ u.names → j ∈ left.erase k := by
        intro j hj fresh
        rw [names,List.mem_append] at fresh
        have diff : j ≠ k := fun eq => fresh (.inr (eq.symm ▸ m))
        exact (List.mem_erase_of_ne diff).mpr (covers j hj (fun h => fresh (.inl h)))
      obtain ⟨tail,z,done,reached⟩ := ih (.step visited req step) (by omega) fewer coversNext
      exact ⟨retry ks :: tail,z,by simp [loop,req,step,done],reached⟩

/-- Three names meeting every outstanding batch suffice for successful
completion under the production round limit. New rows may introduce new
requests. No particular sequence of adoptions is assumed. -/
theorem terminates {keys : List Nat} (hits : p.Meets keys) (bound : keys.length ≤ 3)
    (room : p.Room) :
    ∃ rs t, p.loop (initial p.start) 3 = some (rs,t) ∧ p.Reached t :=
  reaches_end hits room .start (by simp [initial]) bound (fun _ m _ => m)

theorem successful {a b : Snapshot} {old : Image} {keys}
    (prior : History a p.flag old) (coherent : Coherent p.index) (hits : p.Meets keys)
    (bound : keys.length ≤ 3) (room : p.Room) (allowed : Allowed b.length b.fields)
    (inputs : ∀ t, p.Reached t → settled (p.attempt t) t.names →
      producers a b p.index p.start (p.attempt t) t) :
    (p.drive a b old).isSome := by
  obtain ⟨rs,t,ok,reached⟩ := terminates hits bound room
  have done := finished coherent ok
  have checks := inputs t reached ((accepts coherent).mp done).done
  have cert := certifies (w := p.evidence rs t) (flag := p.flag) coherent done checks
  obtain ⟨step,hs⟩ := Option.isSome_iff_exists.mp cert
  simp only [drive,ok,Option.bind_eq_bind,Option.bind,execute_eq (history prior),hs]
  rw [LinkRepair.repairs_eq]
  exact (repair_iff _ _ _).mpr allowed

theorem sound {a b : Snapshot} {old now : Image}
    (prior : History a p.flag old) (ok : p.drive a b old = some now) :
    History b p.flag now ∧ ∃ clean, LinkLayout.fresh b.length b.fields = some clean ∧
      ∀ f ∈ b.fields, Relr.Store.read now.bytes f.file f.width =
        Relr.Store.read clean.bytes f.file f.width := by
  simp only [drive,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨rs,t⟩,_,ran⟩ := ok
  exact ⟨commit prior ran,(no_stale prior ran).2⟩

end Planner
end LinkDemand
