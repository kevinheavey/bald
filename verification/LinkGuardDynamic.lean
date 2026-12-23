import LinkHistoryClientsProofs

/-! Check each fast link before its file is used. If the check fails for any reason, our own link of
the same inputs takes its place. Here both linkers read the same installed libraries. -/
namespace LinkGuardDynamic
open LinkDelta.Planned LinkHistoryClients
open LinkObjects.Observed (Kind Plan Produced)
open LinkObjects (bind_read)

variable {α : Type} (p : Policy α)

/-- What a command would publish. The policy says how to link its recipe ourselves and how to compare. -/
abbrev Proposal (α : Type) := Change α

def edit (e : Change α) : Edit := e.recipe.edit p

/-- The file compares equal to our own link `ref` with the same libraries. -/
def View (fs : Files) (e : Change α) (b ref : ByteArray) : Prop :=
  rebuild fs (edit p e) = .ok ref ∧ p.compare e.recipe ⟨e.recipe.scope fs,e.recipe.scope fs⟩ ref b = .ok ()

def attempt (fs : Files) (e : Change α) : Except String ByteArray := do
  let b ← e.plan.apply (fs e.recipe.dst) e.kind
  let ref ← rebuild fs (edit p e)
  p.compare e.recipe ⟨e.recipe.scope fs,e.recipe.scope fs⟩ ref b
  return b

structure Image where
  file : ByteArray
  recovery : Option (String × LinkDelta.Patch)

/-- Missing, malformed, stale and unsupported proposals use the
canonical sparse writer on precisely the same provider snapshot. -/
def repair (fs : Files) (e : Change α) : Except String Image :=
  match attempt p fs e with
  | .ok b => .ok ⟨b,none⟩
  | .error why => (update fs (edit p e)).map fun u => ⟨u.file,some (why,u.patch)⟩

def next (fs : Files) (e : Change α) (out : Except String Image) :=
  publish fs e.recipe.dst (out.map Image.file)

def run : Files → List (Change α) → List (Except String Image) × Files
  | fs, [] => ([],fs)
  | fs, e::es =>
    let out := repair p fs e
    let tail := run (next fs e out) es
    (out::tail.1,tail.2)

variable {p} {fs : Files} {b ref : ByteArray} {e : Change α}

theorem accepted (hit : attempt p fs e = .ok b) :
    Produced (fs e.recipe.dst) e.kind e.plan b ∧ ∃ ref, View p fs e b ref := by
  obtain ⟨file,made,rest⟩ := bind_read hit
  obtain ⟨ref,linked,rest⟩ := bind_read rest
  obtain ⟨_,same,done⟩ := bind_read rest
  cases done
  exact ⟨LinkObjects.Observed.produced made,ref,linked,same⟩

variable (p) in
inductive Step (fs : Files) (e : Change α) : Except String Image → Except String ByteArray → Prop where
  | refused (msg) : Step fs e (.error msg) (.error msg)
  | native {file fresh} (wrote : Produced (fs e.recipe.dst) e.kind e.plan file)
      (verified : View p fs e file fresh) : Step fs e (.ok ⟨file,none⟩) (.ok fresh)
  | recovered {why} (miss : attempt p fs e = .error why) (u : LinkDelta.Update (old fs (edit p e)))
      (wrote : update fs (edit p e) = .ok u) :
      Step fs e (.ok ⟨u.file,some (why,u.patch)⟩) (.ok u.file)

/-- The result is a refusal with our own message, a checked file or the exact bytes of our own link. -/
theorem correct (p : Policy α) (fs : Files) (e : Change α) :
    Step p fs e (repair p fs e) (rebuild fs (edit p e)) := by
  rw [repair]
  cases h : attempt p fs e with
  | ok file =>
    obtain ⟨made,_,v⟩ := accepted h
    rw [v.1]
    exact .native made v
  | error why =>
    rw [← writers]
    unfold incremental LinkDelta.result
    cases made : update fs (edit p e) with
    | error msg => exact .refused msg
    | ok u => exact .recovered h u made

theorem error_iff {msg : String} :
    repair p fs e = .error msg ↔ rebuild fs (edit p e) = .error msg := by
  have rel := correct p fs e
  generalize repair p fs e = a at rel ⊢
  generalize rebuild fs (edit p e) = b at rel ⊢
  cases rel <;> simp

/-- Includes exact rollback on a refusal and preservation of every
other destination on either kind of successful update. -/
theorem unrelated (fs : Files) (e : Change α) (i : Nat) (other : i ≠ e.recipe.dst) :
    next fs e (repair p fs e) i = fs i := by
  cases repair p fs e <;> simp [next,Except.map,publish,install,other]

theorem refused {msg} (err : rebuild fs (edit p e) = .error msg) :
    next fs e (repair p fs e) = fs := by
  rw [error_iff.mpr err]
  rfl

theorem recovered {why q} (ran : repair p fs e = .ok ⟨b,some (why,q)⟩) :
    attempt p fs e = .error why ∧ q.run ((fs e.recipe.dst).getD ByteArray.empty) = some b ∧
    rebuild fs (edit p e) = .ok b ∧
    ∃ l own, (edit p e).prepare fs = .ok l ∧ l.image.write = .ok own ∧ (∃ c, l.image.audit own = .ok c) ∧ l.Finishes own b ∧
      (q.writes = [] ↔ b = LinkDelta.resize (old fs (edit p e)).input b.size) := by
  have rel := correct p fs e
  rw [ran] at rel
  generalize eq : rebuild fs (edit p e) = a at rel
  cases rel with
  | recovered miss u wrote =>
    obtain ⟨v,updated,_,_,built⟩ := LinkDelta.Planned.installed fs (edit p e) eq
    cases Except.ok.inj (updated.symm.trans wrote)
    exact ⟨miss,u.wrote,rfl,built⟩

/-! ## Histories -/

/-- The last output of this path that was published. -/
def latest (start : Option ByteArray) (path : Nat) (entries : List (Change α × Except String Image)) :=
  entries.foldl (fun prev (e,out) =>
    match out with
    | .error _ => prev
    | .ok u => if path = e.recipe.dst then some u.file else prev) start

theorem last (fs : Files) (es : List (Change α)) (path : Nat) :
    (run p fs es).2 path = latest (fs path) path (es.zip (run p fs es).1) := by
  induction es generalizing fs with
  | nil => rfl
  | cons e es ih =>
    simp only [run,List.zip_cons_cons]
    rw [ih]
    cases repair p fs e <;> simp [latest,next,publish,Except.map,install]

/-- The comparison for every position is relative to the actual inputs
at this step. It does not require the prefix or the proposal to pass a
separate replay. -/
theorem at_edit (p : Policy α) (fs : Files) (xs : List (Change α)) (e : Change α) (ys : List (Change α)) :
    let prior := (run p fs xs).2
    let out := repair p prior e
    (run p fs (xs ++ e :: ys)).1[xs.length]? = some out ∧
    Step p prior e out (rebuild prior (edit p e)) ∧
    (run p fs (xs ++ e :: ys)).2 = (run p (next prior e out) ys).2 := by
  induction xs generalizing fs with
  | nil => exact ⟨rfl,correct p fs e,rfl⟩
  | cons x xs ih =>
    simp only [List.cons_append,run,List.length_cons,List.getElem?_cons_succ]
    exact ih _

theorem native (ok : repair p fs e = .ok ⟨b,none⟩) :
    Produced (fs e.recipe.dst) e.kind e.plan b ∧
      ∃ ref, rebuild fs (edit p e) = .ok ref ∧ View p fs e b ref := by
  have rel := correct p fs e
  rw [ok] at rel
  generalize rebuild fs (edit p e) = a at rel ⊢
  cases rel with
  | native made v => exact ⟨made,_,rfl,v⟩

open Relr Relr.Elf Relr.Store in
/-- A fast link that was accepted changed the last published output of its path, and compares equal to
our own link with the libraries of that moment. -/
theorem fast {xs ys : List (Change α)}
    (emitted : (run p fs (xs ++ e :: ys)).1[xs.length]? = some (.ok ⟨b,none⟩))
    (warm : e.kind.warm) :
    let prior := (run p fs xs).2
    ∃ before ws ref, latest (fs e.recipe.dst) e.recipe.dst (xs.zip (run p fs xs).1) = some before ∧
      ByteStore.batch (LinkDelta.resize before b.size) ws = some b ∧
      bytes b = queue (bytes (LinkDelta.resize before b.size)) ws ∧
      rebuild prior (edit p e) = .ok ref ∧ View p prior e b ref := by
  obtain ⟨nth,_,_⟩ := at_edit p fs xs e ys
  obtain ⟨made,ref,linked,v⟩ := native (Option.some.inj (nth.symm.trans emitted))
  obtain ⟨before,ws,prev,_,wrote,exactBytes⟩ := made.fast warm
  exact ⟨before,ws,ref,(last fs xs e.recipe.dst).symm.trans prev,wrote,exactBytes,linked,v⟩

end LinkGuardDynamic
