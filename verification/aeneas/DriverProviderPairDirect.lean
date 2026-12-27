import DriverProviderPairRows

/-! Identity edits and actual occurrence indices for both PC inputs. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverProviderPair
open DriverBoundPair DriverBindTables
open DriverProductionCarry (Kept)
open DriverPositiveExample.PC (first files)
open LinkReference.Edited (Moved)
open bald_resolve_walk (OneObject Together Contents maskOf)
set_option maxHeartbeats 1500000

def positions : BaldStage.Match := ⟨[0,1],none,fun _ => id,fun _ => id⟩

variable {σ : Type} [Foreign σ] [Calls σ] {r : DriverReadJoin.Reader σ (Kept σ)}
  {settings i tail strip} {us : Slice (Object σ)}

theorem count (h : Reached r settings i tail strip us) :
    us.val.length = 2 ∧ (walk us).files.val.length = 2 := by
  obtain ⟨raw,batch,val⟩ := h.joined.batch
  have len : us.val.length = 2 := by
    rw [val,List.length_map]
    exact (DriverProductionRoot.expand_iff.mp batch.run).1
  exact ⟨len,by simp [walk,DriverPassKeep.fast,DriverProductionCarry.across,len]⟩

theorem one (laws : DriverReadJoin.Contracts r) (h : Reached r settings i tail strip us)
    (on : bald_resolve_walk.Contents) {a : Nat} (lt : a < 2) :
    ∃ u b, us.val[a]? = some u ∧ reg[a]? = some b ∧
      (walk us).files.val[a]? = some (walkFile u) ∧
      OneObject (walkFile u) u b b (infos a) (infos a) id id a [] (maskOf (walk us) a) (on.leaves a) := by
  have bound : a < paths.length := lt
  obtain ⟨b,f,u,disk,good,given,pos,_,file⟩ := h.joined.atFile a bound
  have at_ : reg[a]? = some b ∧ Relr.Elf.Objects.readInfoAs 8 1 b = .ok (infos a) := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · change some first = some b at disk
      cases Option.some.inj disk
      exact ⟨rfl,left.read⟩
    · change some LinkShared.second = some b at disk
      cases Option.some.inj disk
      exact ⟨rfl,right.read⟩
  cases Except.ok.inj (good.2.1.symm.trans at_.2)
  obtain ⟨_,_,db,regular⟩ :=
    (DriverDomainOpen.directOfDomain (commands strip).1 _ (List.getElem_mem bound)).read
  cases Option.some.inj (db.symm.trans disk)
  have no := noExtra laws regular given
  refine ⟨u,_,pos,at_.1,file,symbols u,given.1.toReadsTables,Moved.refl at_.2,
    ⟨fun _ _ g => (bytes lt g.1).2,fun _ _ g => (bytes lt g.1).2⟩,
    fun _ _ g => housed lt g,?_,?_,?_⟩
  · intro j x k _ _ slot
    simp [no] at slot
  · intro sec c _ _ _ _
    rw [h.joined.pass.noLoss]
    cases e : (walkFile u).sections.val[sec]? with
    | none => simp
    | some s =>
      have clear := h.joined.pass.clear _ (List.mem_of_getElem? file) s (List.mem_of_getElem? e)
      simp [clear]
  · simp

theorem together (laws : DriverReadJoin.Contracts r) (h : Reached r settings i tail strip us)
    (on : bald_resolve_walk.Contents) : Together (walk us) on us.val positions reg [] infos infos := by
  refine ⟨(count h).2.symm,by rw [(count h).2]; decide,by decide,by simp [positions],?_⟩
  intro a n v slot file
  have lt : a < 2 := (count h).2 ▸ (List.getElem?_eq_some_iff.mp file).1
  have same : n = a := by
    change (List.range 2)[a]? = some n at slot
    exact Option.some.inj (slot.symm.trans (List.getElem?_range lt))
  subst n
  obtain ⟨u,b,pos,at_,here,obj⟩ := one laws h on lt
  cases Option.some.inj (here.symm.trans file)
  exact ⟨u,b,b,pos,at_,obj.reads.read,small lt,obj⟩

#print axioms count
#print axioms one
#print axioms together
end LinkReference.Equivalence.DriverProviderPair
