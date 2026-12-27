import DriverRefusalWeakSlot

/-! Local provider exclusion suffices. The global provider condition
would rule out an executable's synthetic GNU image bounds. -/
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


namespace Tables
variable (t : Tables σ b j)

theorem sameName {i n m} (a : t.look t.initial n = some i) (c : t.look t.initial m = some i) :
    n = m := by
  obtain ⟨_,atA,na⟩ := (t.tabled _ _).mp a
  obtain ⟨_,atB,nb⟩ := (t.tabled _ _).mp c
  cases Option.some.inj (atA.symm.trans atB)
  exact na.symm.trans nb

theorem synthetic (t : Tables σ b j) (few : j.res.globals.val.length < 2^32) (ordered : Ordered b) {n} (reserved : Three n)
    (outside : ∀ f i z, b.AtRow f i z → z.name ≠ n) :
    ¬ Consistent j.res j.args := by
  intro all
  obtain ⟨g,found,_,rank⟩ := t.done.own rfl _ reserved
  obtain ⟨i,get,slot⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨y,here,eq,_⟩ := t.copy slot
  by_cases large : 2^32 ≤ i
  · have bound := (List.getElem?_eq_some_iff.mp here).1
    exact False.elim (by omega)
  let id : GlobalId := (⟨BitVec.ofNat 32 i⟩ : Std.U32)
  have val : (show Std.U32 from id).val = i :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (show i < 2^32 by omega))
  obtain ⟨_,⟨o⟩,_⟩ := all.provider id y (by rw [val]; exact here)
    (.inl (by rw [eq,rank]; decide))
  obtain ⟨z,h,_,_,before⟩ := t.origin ordered o
  rw [val] at before
  obtain ⟨_,a,na⟩ := (t.done.tabled _ _).mp (t.done.numbers _ _ before)
  obtain ⟨_,c,nc⟩ := (t.done.tabled _ _).mp get
  cases Option.some.inj (a.symm.trans c)
  exact outside _ _ z h (na.symm.trans nc)

theorem weak (row : b.AtRow f i z) (absent : b.Unprovided z.name)
    (plain : Short z.name) (free : ¬ Three z.name) {k}
    (found : t.look t.initial z.name = some k) :
    ∃ g, j.res.globals.val[k]? = some g ∧ g.rank = 0#u8 ∧
      g.def = .WeakUndef ∧ g.def ≠ .DeferredUndef ∧ 3 ≤ g.strong.val := by
  have lt := b.small z.name
  have occ := b.occurs _ lt
  obtain ⟨q,place,_,_,sp⟩ := place_of occ row.1 row.2.1 row.2.2 rfl
  obtain ⟨h,hg,hr,hd,hs⟩ := b.missing row absent place sp
  obtain ⟨g,atG,d,r,text,_⟩ := t.joined.placed _ _ _ hg
  obtain ⟨w,mem,num,read⟩ := (b.job _ lt).reached.called _ _ hg
  have named := (text.trans read).trans (((occ.numbers w mem q place).mp num).trans sp)
  have numEq := (t.tabled z.name _).mpr ⟨g,atG,named⟩
  have strong := t.encoded _ _ _ _ hg atG
  cases Option.some.inj (numEq.symm.trans found)
  have old : At t.look t.initial t.before z.name = some g := by rw [At,numEq]; exact atG
  obtain ⟨a,hit,defn,s⟩ := t.kept _ _ plain free old
  have zero := (t.done.rest _ _ (fun _ => free) rfl (by
    intro x hx
    cases Option.some.inj (old.symm.trans hx)
    exact r.trans hr) hit).1
  rw [At,t.done.numbers _ _ numEq,Option.bind_some] at hit
  obtain ⟨y,here,yr,ys,tag⟩ := t.copy hit
  have weak : y.def = .WeakUndef := by
    apply tag.mpr
    rw [defn]
    rw [hd] at d
    generalize g.def = a at d ⊢
    cases d
    rfl
  exact ⟨y,here,yr.trans zero,weak,by rw [weak]; nofun,by rw [ys,s,strong]; exact hs⟩

end Tables

structure Flag (j : Job δ) (f i : Nat) where
  id : GlobalId
  ref : Reference j.res j.args id
  file : ref.source.file = f
  index : ref.source.index.val = i
  chosen : ∃ g, j.res.globals.val[(show Std.U32 from id).val]? = some g ∧
    g.rank = 0#u8 ∧ g.def = .WeakUndef ∧ g.def ≠ .DeferredUndef ∧ 3 ≤ g.strong.val

theorem reference (t : Tables σ b j) (ordered : Ordered b) (row : b.AtRow f i z)
    (absent : b.Unprovided z.name) (plain : Short z.name) (free : ¬ Three z.name) :
    Nonempty (Flag j f i) := by
  obtain ⟨id,sym,o,file,index,info,_,found⟩ := t.slot row
  have result := t.weak row absent plain free found
  have inside : (show Std.U32 from id).val < j.res.globals.val.length := by
    obtain ⟨_,here,_⟩ := result
    exact (List.getElem?_eq_some_iff.mp here).1
  refine ⟨id,⟨sym,o,UScalar.eq_of_val_eq (info.trans (absent _ _ _ row rfl).1),?_,
    inside⟩,file,index,result⟩
  intro s c
  obtain ⟨x,h,_,zero,num⟩ := t.origin ordered c
  exact zero.mp (absent _ _ x h (t.sameName num found)).2

#print axioms Tables.synthetic
#print axioms Tables.weak
#print axioms reference
end LinkReference.Equivalence.DriverRefusalWeak
