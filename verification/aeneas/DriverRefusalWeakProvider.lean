import DriverRefusalWeakInputs

/-! The binding half holds for the entire vector. The provider half
holds on IDs with an input occurrence. GNU synthetic rows are outside it. -/
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
namespace LinkReference.Equivalence.DriverRefusalWeak
open DriverProductionRefusal DriverDiagClosed
open bald_resolve_walk (Inputs Contents places spelling nameAt)
open bald_resolve_assign (Tabled At Three)
open Relr.Elf.Objects (FileInfo)
open bald_undefined_diagnose DriverDiagLive
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {α δ ρ σ : Type} [SharedTypes.Foreign α] [bald_undefined_diagnose.Foreign δ]
  [bald_resolve_walk.Foreign ρ] [bald_resolve_assign.Foreign σ]
  {p : BaldStage.Program α} {j : Job δ}
open bald_input_types (GlobalId)
variable {b : Batch ρ p} {f i : Nat} {z : ElfRow}


open DriverGnuDomain.MissingPair

theorem Pair.binding (x : Pair b) (t : Tables σ b j) (id : GlobalId) g
    (hit : j.res.globals.val[(show Std.U32 from id).val]? = some g)
    (small : g.strong.val < 3) (sym) (o : Occurs j.res j.args id sym)
    (undef : sym.st_shndx = 0#u16) : sym.st_info ≠ 0x10#u8 := by
  obtain ⟨a,row,_,zero,num⟩ := t.origin x.ordered o
  have missing := zero.mpr undef
  rcases x.all _ _ _ row with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · exact absurd missing (by decide)
  · obtain ⟨_,here,_,_,_,large⟩ := t.weak row x.absent short.1 short.2 num
    cases Option.some.inj (here.symm.trans hit)
    exact absurd large (Nat.not_le.mpr small)
  · exact absurd missing (by decide)

theorem Pair.provider (x : Pair b) (t : Tables σ b j) (id : GlobalId) g
    (hit : j.res.globals.val[(show Std.U32 from id).val]? = some g)
    (defined : g.rank ≠ 0#u8 ∨ g.def ≠ .WeakUndef)
    {sym} (o : Occurs j.res j.args id sym) : sym.st_shndx ≠ 0#u16 := by
  obtain ⟨a,row,_,zero,num⟩ := t.origin x.ordered o
  intro undef
  have missing := zero.mpr undef
  rcases x.all _ _ _ row with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · exact absurd missing (by decide)
  · obtain ⟨_,here,rank,tag,_⟩ := t.weak row x.absent short.1 short.2 num
    cases Option.some.inj (here.symm.trans hit)
    exact defined.elim (· rank) (· tag)
  · exact absurd missing (by decide)

/-- Retain the winning input indices on the Bald side. The diagnostic
projection only compares rank and the WeakUndef tag. -/
def Retained (p : BaldStage.Program α) (j : Job δ) (f i : Nat) :=
  ∃ id sym, ∃ o : Occurs j.res j.args id sym, o.file = f ∧ o.index.val = i ∧
    (∃ y, j.res.globals.val[(show Std.U32 from id).val]? = some y ∧ y.rank = 3#u8 ∧ y.def ≠ .WeakUndef) ∧
    ∃ u s, p.binding.globals[(show Std.U32 from id).val]? = some u ∧ u.def = .Section s ∧
      (show Std.U32 from s.file).val = f ∧ (show Std.U32 from s.sym).val = i

theorem retained (t : Tables σ b j) (h : b.AtRow f i z) (one : z.binding = 1)
    (nz : z.sect ≠ 0) (free : ¬ Three z.name)
    (sole : ∀ a k, DriverStrongHome.Strong b.fs (CoreLink.ofLetters z.name) a k → a = f ∧ k = i) :
    Retained p j f i := by
  obtain ⟨id,sym,o,file,index,_,_,found⟩ := t.slot h
  have lt := b.small z.name
  have occ := b.occurs _ lt
  obtain ⟨q,place,_,_,sp⟩ := place_of occ h.1 h.2.1 h.2.2 rfl
  have d := b.direct _ lt
  have job := (b.job _ lt).reached
  obtain ⟨g,s,hg,rank,defn,sf,si⟩ := d.walk occ job b.gnu place h.2.1 sp one nz
    (by rw [d.size]; exact h.1) sole
  obtain ⟨⟨a,old,tag,level,_⟩,_⟩ := spelt t.joined occ t.tabled job.called t.done place hg
  rw [sp] at old
  obtain ⟨v,read,vd,vr⟩ := t.done.object _ _ (fun _ => free) rfl old (by rw [level,rank]; decide)
  rw [At,t.done.numbers _ _ found,Option.bind_some] at read
  obtain ⟨y,hy,yr,_,yw⟩ := t.copy read
  obtain ⟨u,hu,_⟩ := t.same.globals _ _ hy
  obtain ⟨ud,_⟩ := t.carried.global _ _ _ read hu
  rw [vd] at ud yw
  rw [defn] at tag
  generalize a.def = ad at tag ud yw
  cases tag with
  | placed a1 a2 =>
    exact ⟨id,sym,o,file,index,⟨y,hy,yr.trans (vr.trans (level.trans rank)),
      fun eq => by have := yw.mp eq; cases this⟩,u,_,hu,ud,by rw [a1]; exact sf,by rw [a2]; exact si⟩

theorem Pair.retains (x : Pair b) (t : Tables σ b j) :
    Retained p j 0 1 ∧ Retained p j 1 1 := by
  have d := b.direct 0 (by decide)
  constructor
  · apply retained t x.entry rfl (by decide) (by unfold Three; decide)
    intro a k h
    obtain ⟨z,row,bind,_,_,eq,_⟩ := d.rows.provider h
    rcases x.all a k z ⟨by rw [← d.size]; exact h.file,row,by rw [bind]; decide⟩ with
      ⟨ha,hk,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
    · exact ⟨ha,hk⟩
    · exact absurd eq (by decide +kernel)
    · exact absurd eq (by decide +kernel)
  · apply retained t x.callee rfl (by decide) (by unfold Three; decide)
    intro a k h
    obtain ⟨z,row,bind,_,_,eq,_⟩ := d.rows.provider h
    rcases x.all a k z ⟨by rw [← d.size]; exact h.file,row,by rw [bind]; decide⟩ with
      ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨ha,hk,rfl⟩
    · exact absurd eq (by decide +kernel)
    · exact absurd eq (by decide +kernel)
    · exact ⟨ha,hk⟩

#print axioms Pair.binding
#print axioms Pair.provider
#print axioms Pair.retains
end LinkReference.Equivalence.DriverRefusalWeak
