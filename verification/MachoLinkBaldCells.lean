import MachoLinkBaldPlaces

/-! The stage `Cells`: what each field refers to is there, and its cells and stub lead to its symbol. -/
namespace MachoLink.Bald
open CoreLink MachoLink.Meaning

variable {l : Link} {s : Seen} {im : Image} {a : Assigned} {x : Selected}

/-- One more step can only help. -/
theorem leads_more {r : Referent} {via : Option String} : ∀ {n m t : Nat}, n ≤ m → l.Leads s im r n t via → l.Leads s im r m t via
  | 0, _, _, _, h => h.elim
  | n+1, 0, _, le, _ => absurd le (by omega)
  | n+1, m+1, t, le, h => by
    have more {t : Nat} := leads_more (r := r) (via := via) (n := n) (m := m) (t := t) (by omega)
    unfold Link.Leads at h ⊢
    rcases h with h | h | ⟨p,hp,u,hu,arch,h⟩ | ⟨u,hu,h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨p,hp,u,hu,arch,more h⟩))
    · exact .inr (.inr (.inr ⟨u,hu,more h⟩))

/-- **A thunk** at `v` jumps to `t`, which is the symbol or its stub. -/
theorem thunk_leads {r : Referent} {via : Option String} {v t at_ : Nat} (there : s.view.position v Layout.thunkSize = some at_) (jumps : Thunks.target s.bytes v at_ = some t)
    (arch : s.view.arch ≠ .x64) (leads : l.Leads s im r 2 t via) : l.Leads s im r 3 v via := by
  unfold Link.Leads
  exact .inr (.inr (.inl ⟨at_,there,t,jumps,arch,leads⟩))

/-- What a field uses: the cells and the stub that Bald gives out for its symbol, or a thunk. -/
def Uses (a : Assigned) (l : Link) (s : Seen) (im : Image) (k : Key) (r : Referent) (call : Bool) (c : Choice) : Prop :=
  c = a.choice k ∧ (call = true → l.shared r (k.via l) = true → ∃ n, k = .name n ∧ (a.stub n).isSome = true) ∨
    ∃ v, c = { a.choice k with stub := some v } ∧ l.Leads s im r 3 v (k.via l)

/-- **Cells.** Bald's liveness keeps what fields refer to, and the writers of cells, stubs and thunks owe the rest. -/
theorem cells_stage (written : a.Written x l s im) {kept : Nat → Prop} (keeps : l.Keeps kept) (all : ∀ i, (im.at i).isSome = true ↔ kept i)
    (uses : ∀ i b file, im.at i = some b → l.pieces.all[i]!.file = some file → ∀ q m, (q,m) ∈ l.pieces.all[i]!.fixups.toList.zipIdx → ∀ j ∈ Link.symbolOf q,
      ∃ k : Key, k.Is x l (l.job.resolved.referent file j) ∧ k.via l = l.aliased (im.choice i m) file j ∧ Uses a l s im k (l.job.resolved.referent file j) (l.calls q) (im.choice i m)) : l.Cells s im := by
  intro i b at_ p file file_ y mem
  obtain ⟨q,m⟩ := y
  refine ⟨fun t lead => (all t).mpr (keeps.fields i ((all i).mp (by rw [at_]; rfl)) file file_ q ?_ t lead),fun j is => ?_⟩
  · obtain ⟨_,_,same⟩ := List.mem_zipIdx mem
    exact same ▸ List.getElem_mem _
  · obtain ⟨k,key,alias_,⟨same,asks⟩ | ⟨v,same,leads⟩⟩ := uses i b file at_ file_ q m mem j is
    · show Link.Choice.Fits _ _ _ _ (l.aliased _ _ _) _ _
      rw [← alias_,same]; exact choice_fits written key asks
    · show Link.Choice.Fits _ _ _ _ (l.aliased _ _ _) _ _
      rw [← alias_,same]
      have fits := choice_fits (call := false) written key nofun
      exact ⟨fits.slot,fits.thread,fun u h => by cases h; exact leads,fun _ _ => rfl⟩

#print axioms leads_more
#print axioms thunk_leads
#print axioms cells_stage

end MachoLink.Bald
