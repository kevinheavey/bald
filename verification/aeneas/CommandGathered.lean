import CommandOpens

/-! A static link of the reference first puts the objects between `--start-lib` and `--end-lib` into archives. So
a command that it links has a tree of inputs, whatever the finishing stage does to these objects later. -/
open LinkReference LinkReference.Command LinkReference.ScriptSource CommandFiles CommandOpens
open CoreLink (Files Snapshot Disk)
namespace CommandGathered

private instance : LawfulMonad Snapshot := LawfulMonad.mk' _
  (id_map := fun x => by
    change (⟨fun files => x.run files >>= fun v => .ok v,_⟩ : Snapshot _) = x
    have : (fun files => x.run files >>= fun v => .ok v) = x.run := by
      funext files
      cases x.run files <;> rfl
    cases x
    congr)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by
    change (⟨_,_⟩ : Snapshot _) = ⟨_,_⟩
    congr 1
    funext files
    change ((x.run files >>= fun v => (f v).run files) >>= fun v => (g v).run files) = _
    cases x.run files <;> rfl)

theorem file_there {files : Files} {p : String} {b : ByteArray} (h : (Disk.read p : Snapshot _).run files = .ok b) :
    files.read p = some b := by
  change (if files.known p then (match files.read p with | some b => .ok b | none => .error _) else .error _ : LinkObjects.ResultOf ByteArray) = _ at h
  split at h
  · split at h
    · cases h
      assumption
    · cases h
  · cases h

theorem object_there {files : Files} {p : String} {b : ByteArray} (h : (openInput p false : Snapshot _).run files = .ok (.object b)) :
    files.read p = some b := by
  unfold openInput at h
  obtain ⟨c,read,h⟩ := run_bind h
  split at h
  · obtain ⟨_,_,h⟩ := run_bind h
    cases h
  · obtain ⟨_,_,h⟩ := run_bind h
    split at h
    · cases h
    · cases h
      exact file_there read

theorem members {files : Files} (f : String × Flags → Snapshot (String × ByteArray))
    (one : ∀ x m, (f x).run files = .ok m → m.1 = x.1 ∧ files.read m.1 = some m.2) {fs : List (String × Flags)}
    {ms : List (String × ByteArray)} (h : (fs.mapM f).run files = .ok ms) :
    fs.map Prod.fst = ms.map Prod.fst ∧ ∀ m ∈ ms, files.read m.1 = some m.2 := by
  induction fs generalizing ms with
  | nil =>
    rw [List.mapM_nil] at h
    cases h
    simp
  | cons x fs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨m,first,h⟩ := run_bind h
    obtain ⟨ms,more,h⟩ := run_bind h
    cases h
    obtain ⟨names,reads⟩ := ih more
    exact ⟨by simp [names,(one x m first).1],List.forall_mem_cons.mpr ⟨(one x m first).2,reads⟩⟩

theorem unique {files : Files} : ∀ {xs ys : List (String × ByteArray)}, xs.map Prod.fst = ys.map Prod.fst →
    (∀ m ∈ xs, files.read m.1 = some m.2) → (∀ m ∈ ys, files.read m.1 = some m.2) → xs = ys
  | [],[],_,_,_ => rfl
  | [],_::_,h,_,_ => by cases h
  | _::_,[],h,_,_ => by cases h
  | x::xs,y::ys,h,a,b => by
    obtain ⟨same,rest⟩ := List.cons.inj h
    have e := (a x (by simp)).symm.trans ((congrArg files.read same).trans (b y (by simp)))
    rw [unique rest (fun m i => a m (by simp [i])) (fun m i => b m (by simp [i])),Prod.ext same (Option.some.inj e)]

theorem joint {files : Files} {xs : List Argument} (h : (StaticLink.gathered xs : Snapshot Unit).run files = .ok ()) : Joint files xs := by
  induction xs with
  | nil => exact fun _ m => by cases m
  | cons x xs ih =>
    cases x with
    | lib ys =>
      unfold StaticLink.gathered at h
      obtain ⟨ms,made,h⟩ := run_bind h
      obtain ⟨a,fits,h⟩ := run_bind h
      obtain ⟨names,reads⟩ := members _ (fun x m one => by
        obtain ⟨c,opened,one⟩ := run_bind one
        cases c with
        | object b =>
          cases one
          exact ⟨rfl,object_there opened⟩
        | archive => cases one
        | shared => cases one) made
      intro zs mem ns same there
      rcases List.mem_cons.mp mem with e | mem
      · cases e
        cases unique (same.symm.trans names) there reads
        cases c : LinkEdit.Archives.collect ms with
        | ok b => exact ⟨b,rfl⟩
        | error e =>
          rw [c] at fits
          cases fits
      · exact ih h zs mem ns same there
    | file => exact fun zs mem => ih h zs (by simpa using mem)
    | group => exact fun zs mem => ih h zs (by simpa using mem)

/-- A link that the reference prepares as a static image has read all inputs. -/
theorem prepared {files : Files} {j : Job} {p : Planned} {src : ScriptSource.State} {script : Option String}
    (read : (j.read : Snapshot _).run files = .ok (src,script)) (h : (j.freestanding : Snapshot Planned).run files = .ok p) {t}
    (static : p.image = .static (.image t)) : Joint files src.files := by
  have system : ∀ q : Planned, (Job.prepare.system j : Snapshot Planned).run files = .ok q → q.image ≠ .static (.image t) := by
    intro q h
    unfold Job.prepare.system at h
    obtain ⟨⟨x,stage,notes⟩,_,h⟩ := run_bind h
    cases h
    simp
  unfold Job.freestanding at h
  split at h
  · obtain ⟨s,_,h⟩ := run_bind h
    split at h
    · exact (system p h static).elim
    obtain ⟨⟨target,stage,notes⟩,made,h⟩ := run_bind h
    cases h
    unfold StaticLink.prepare at made
    split at made
    · obtain ⟨⟨a,b⟩,joined,made⟩ := run_bind made
      cases made
      unfold StaticLink.join at joined
      obtain ⟨⟨_,_,_⟩,_,joined⟩ := run_bind joined
      obtain ⟨_,_,joined⟩ := run_bind joined
      obtain ⟨_,_,joined⟩ := run_bind joined
      cases joined
      cases static
    obtain ⟨q,planned,_⟩ := run_bind made
    unfold StaticLink.plan at planned
    obtain ⟨_,_,planned⟩ := run_bind planned
    dsimp only at planned
    split at planned
    · obtain ⟨_,bad,_⟩ := run_bind planned
      cases bad
    obtain ⟨⟨src',script'⟩,again,planned⟩ := run_bind planned
    cases read.symm.trans again
    obtain ⟨_,done,_⟩ := run_bind planned
    exact joint done
  all_goals exact (system p h static).elim

#print axioms prepared
end CommandGathered
