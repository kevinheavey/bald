import LinkReferenceCaptureRecord

/-! Run a Snapshot one lookup at a time. Each operation has a pure meaning and an
IO implementation that must establish that meaning on every matching disk. The
witnesses to reads live in proofs only, so they do not keep file contents alive. -/
namespace LinkReference.Captured
open CoreLink

/-- Why there is no agreement. Only `wrong` speaks against the linker. -/
inductive Fault where
  | wrong (reason : String)
  | unsupported (reason : String)
  | evidence (reason : String)
  | usage (reason : String)

abbrev Try := ExceptT Fault IO

structure Source where
  directory : String
  table : Table
  fetch : (digest : String) → Try (Blob digest)

/-- Match presence even for probes that never read the file. For reads match the
exact bytes, without inferring byte equality from equality of two digests. -/
structure Matches (s : Source) (seen : List (Sigma Blob)) (disk : Files) : Prop where
  lookup : ∀ path found, s.table[normal s.directory path]? = some found →
    disk.known path = true ∧ disk.canonical path = normal s.directory path ∧
      (disk.read path).isSome = found.isSome
  contents : ∀ path d (b : Blob d), s.table[normal s.directory path]? = some (some d) →
    Sigma.mk d b ∈ seen → disk.read path = some b.val

def Supported (s : Source) (spec : Snapshot α) (x : α) : Prop :=
  ∃ seen, ∀ disk, Matches s seen disk → spec.run disk = .ok x

theorem Matches.restrict {s : Source} {xs ys disk} (h : Matches s ys disk) (sub : xs ⊆ ys) : Matches s xs disk :=
  ⟨h.lookup,fun path d b hit mem => h.contents path d b hit (sub mem)⟩

structure Demand (α : Type) where
  spec : Snapshot α
  run : (s : Source) → Try {x // Supported s spec x}

instance : Monad Demand where
  pure x := ⟨pure x,fun _ => pure ⟨x,[],fun _ _ => rfl⟩⟩
  bind a f := {
    spec := a.spec >>= fun x => (f x).spec
    run := fun s => do
      let ⟨x,hx⟩ ← a.run s
      let ⟨y,hy⟩ ← (f x).run s
      return ⟨y,by
        obtain ⟨xs,hx⟩ := hx
        obtain ⟨ys,hy⟩ := hy
        refine ⟨xs ++ ys,fun disk h => bind_ok.mpr ⟨x,?_,?_⟩⟩
        · exact hx disk (h.restrict (List.subset_append_left xs ys))
        · exact hy disk (h.restrict (List.subset_append_right xs ys))⟩}

private def lookup (s : Source) (path : String) : Try {found // s.table[normal s.directory path]? = some found} :=
  match s.table[normal s.directory path]? with
  | none => throw (.evidence (Files.unknown ++ path))
  | some found => pure ⟨found,rfl⟩

instance : Disk Demand where
  fail e := ⟨Disk.fail e,fun _ => throw (.unsupported e)⟩
  present path := ⟨Disk.present path,fun s => do
    let ⟨found,hit⟩ ← lookup s path
    return ⟨found.isSome,[],by
      intro disk h
      obtain ⟨known,_,present⟩ := h.lookup path found hit
      change (if disk.known path then Except.ok (disk.read path).isSome else Except.error _) = _
      rw [ite_eq_left known,present]⟩⟩
  canonical path := ⟨Disk.canonical path,fun s => do
    let ⟨found,hit⟩ ← lookup s path
    return ⟨normal s.directory path,[],by
      intro disk h
      obtain ⟨known,name,_⟩ := h.lookup path found hit
      change (if disk.known path then Except.ok (disk.canonical path) else Except.error _) = _
      rw [ite_eq_left known,name]⟩⟩
  read path := ⟨Disk.read path,fun s => do
    let ⟨found,hit⟩ ← lookup s path
    match eq : found with
    | none => throw (.unsupported s!"cannot read {path}")
    | some d =>
      let b ← s.fetch d
      return ⟨b.val,[⟨d,b⟩],by
        intro disk h
        have known := (h.lookup path _ hit).1
        have read := h.contents path d b (hit.trans (congrArg some eq)) (by simp)
        change (if disk.known path then match disk.read path with
          | some bytes => Except.ok bytes
          | none => Except.error _ else Except.error _) = _
        rw [ite_eq_left known,read]⟩⟩

end LinkReference.Captured
