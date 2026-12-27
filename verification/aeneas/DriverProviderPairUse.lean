import DriverProviderPairDirect

/-! Locate the one PC32 use in the materialized parser output. Separate
the two remaining schedule laws from the file and spelling bounds. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverProviderPair
open DriverBoundPair DriverBindTables
open DriverProductionCarry (Kept)
open DriverPositiveExample.PC (first files)
open bald_resolve_walk (Occurs spots places nameAt spelling)
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def pc : LinkCrel.Record := ⟨3,2,2,2^64-4⟩

private theorem code :
    ∃ s ∈ (infos 0).sections.toList, s.index = 1 ∧ s.flags &&& 2 ≠ 0 ∧
      s.flags &&& 0x800 = 0 ∧ Edited.rowsFor first (infos 0) s = some [pc] := by
  have check : (match Relr.Elf.Objects.readInfoAs 8 1 first with
    | .error _ => false
    | .ok f => f.sections.toList.any fun s => decide (s.index = 1 ∧ s.flags &&& 2 ≠ 0 ∧
        s.flags &&& 0x800 = 0 ∧ Edited.rowsFor first f s = some [pc])) = true := by decide +kernel
  rw [left.read] at check
  simpa only [List.any_eq_true,decide_eq_true_eq] using check

theorem reference : (infos 0).symbols[pc.symbol]? = some demand := by
  rw [← Array.getElem?_toList,left.symbols]; rfl

theorem definition : (infos 1).symbols[1]? = some provider := by
  rw [← Array.getElem?_toList,right.symbols]; rfl

theorem startRow : (infos 0).symbols[1]? = some DriverBoundPair.entry := by
  rw [← Array.getElem?_toList,left.symbols]; rfl

variable {σ : Type} [Foreign σ] [Calls σ] {r : DriverReadJoin.Reader σ (Kept σ)}
  {settings i tail strip} {us : Slice (Object σ)}

/-- No relocation or lookup premise. The second global of file zero
is undefined. Even its raw index is zero, not an extended index. -/
theorem callerRow (laws : DriverReadJoin.Contracts r) (h : Reached r settings i tail strip us) :
    ∃ u rel x, us.val[0]? = some u ∧ u.rows 1 = [rel] ∧ BaldStage.record rel = pc ∧
      (walkFile u).symbols.val[pc.symbol]? = some x ∧
      BaldStage.SameSymbol u.file pc.symbol (bald_resolve_walk.sym x) demand ∧
      x.st_shndx.val = 0 ∧ x.st_info.val = 16 ∧
      ∀ bit, (bald_resolve_walk.look (walkFile u) (bald_resolve_walk.maskOf (walk us) 0)
        bit 0 pc.symbol).live = false := by
  obtain ⟨b,f,u,at_,good,given,pos,_,_⟩ := h.joined.atFile 0 (by decide)
  change some first = some b at at_
  cases Option.some.inj at_
  cases Except.ok.inj (good.2.1.symm.trans left.read)
  obtain ⟨s,mem,idx,alloc,plain,read⟩ := code
  have rels := given.1.relocations s mem alloc plain _ read
  rw [idx,List.map_eq_singleton_iff] at rels
  obtain ⟨rel,slot,eq⟩ := rels
  obtain ⟨x,row,same⟩ := bald_resolve_walk.reading given.1.toReadsTables (symbols u) reference
  have undef : x.st_shndx.val = 0 := by
    rcases bald_resolve_walk.placed (symbols u) row same with ⟨_,k,get,_⟩ | bad | low
    · rw [noExtra laws DriverGnuDomain.caller given] at get
      simp at get
    · have := bad.2.2.2
      simp [demand,LinkIndex.inputLargeCommon] at this
    · exact low.2.symm
  refine ⟨u,rel,x,pos,slot,eq,row,same,undef,same.info,fun bit => ?_⟩
  simp [bald_resolve_walk.look,bald_resolve_walk.Visit.live,row,undef]

structure Schedule (on : bald_resolve_walk.Contents) (route : List Nat → Nat) (sh : Nat) : Prop where
  listed : ∀ a < 2, ((spots a (on.span a).1 (on.span a).2).map fun p => (on.at_ p.1 p.2).symbol.val) =
    ((infos a).symbols.toList.indexed.filter fun x => x.2.binding != 0 && route x.2.name == sh).map Prod.fst
  numbers : ∀ p ∈ places on 2, ∀ q ∈ places on 2,
    nameAt on p = nameAt on q ↔ spelling infos on p = spelling infos on q

theorem occurs (laws : DriverReadJoin.Contracts r) (h : Reached r settings i tail strip us)
    {on route sh} (schedule : Schedule on route sh) : Occurs (walk us) on infos route sh := by
  have len := (count h).2
  refine ⟨?_,?_,by rw [len]; exact schedule.listed,by rw [len]; exact schedule.numbers⟩
  · intro a v file
    have lt := (List.getElem?_eq_some_iff.mp file).1
    rw [len] at lt
    obtain ⟨_,_,_,_,here,obj⟩ := one laws h on lt
    cases Option.some.inj (here.symm.trans file)
    have sz := obj.reads.symbols.1
    rw [obj.carried.symbols,List.length_map] at sz
    exact sz
  · intro a j s lt row
    rw [len] at lt
    exact (bytes lt row).1

#print axioms reference
#print axioms definition
#print axioms startRow
#print axioms callerRow
#print axioms occurs
end LinkReference.Equivalence.DriverProviderPair
