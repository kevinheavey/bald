import LinkGuardAgreement
import LinkHistoryFootprint

/-! A native hit and a sparse retry may use different placements and
queue formats. In either case every live byte must be accounted for by
the last write at that position, or by the actual prior publication. -/
namespace LinkGuard
open LinkPlan LinkObjects Relr Relr.Elf Relr.Store
open LinkHistoryNative (Supplies supplies_iff)

def Recorded (s : LinkGuard.State) (e : Edit) (u : Image) (p : LinkDelta.Patch) : Prop :=
  (∃ why, u.writer = .sparse why p) ∨
  (u.writer = .native ∧ ∃ old, s.file = some old ∧ p.size = u.file.size ∧
    ((e.plan = .unchanged ∧ e.kind = .nullHit ∧ p.writes = [] ∧ old = u.file) ∨
     (∃ data, e.plan = .patch old data ∧ e.kind = .patch ∧
       LinkPatch.program data old.size = .ok p.writes ∧ u.file.size = old.size) ∨
     (∃ data, e.plan = .replace (LinkDelta.resize old u.file.size) data ∧
       e.kind = .replace ∧ LinkStores.decode data u.file.size = .ok p.writes)))

variable {s : LinkGuard.State} {e : Edit} {j : Job} {u : Image} {b : ByteArray}

theorem Installed.stores (ok : Installed s e j u b) :
    (u.writer = .native ∧ (e.kind = .cold ∨ e.kind = .retry) ∧ e.plan = .expanded u.file) ∨
    ∃ p, Recorded s e u p ∧ p.run s.input = some u.file ∧
      ∀ f ∈ plan j.source u.cache.placement (oracle j.source.input),
        Supplies (bytes (LinkDelta.resize s.input p.size)) p.writes f := by
  have goal (p : LinkDelta.Patch) (ran : p.run s.input = some u.file) :
      ∀ f ∈ plan j.source u.cache.placement (oracle j.source.input),
        Supplies (bytes (LinkDelta.resize s.input p.size)) p.writes f := by
    intro f m
    rw [supplies_iff,← (ByteStore.batchExact _ _ _ ran).2]
    exact ok.valid.2.valid.2 f m
  have wrote := ok.wrote
  unfold Written at wrote
  cases writer : u.writer with
  | sparse why p =>
    rw [writer] at wrote
    have ran := wrote.2.1
    exact .inr ⟨p,.inl ⟨why,writer⟩,ran,goal p ran⟩
  | native =>
    rw [writer] at wrote
    have made := wrote.2
    by_cases warm : e.kind.warm
    · obtain ⟨old,ws,last,ops,ran,_⟩ := made.fast warm
      let p : LinkDelta.Patch := ⟨u.file.size,ws⟩
      have recorded : Recorded s e u p := .inr ⟨writer,old,last,rfl,ops⟩
      have started : s.input = old := by simp [LinkDelta.State.input,last]
      have applied : p.run s.input = some u.file := by rw [started]; exact ran
      exact .inr ⟨p,recorded,applied,goal p applied⟩
    · left
      refine ⟨rfl,?_⟩
      generalize e.kind = k at made warm ⊢
      generalize e.plan = q at made ⊢
      cases made with
      | full good => exact ⟨good,rfl⟩
      | hit | patch | replace => contradiction

end LinkGuard
