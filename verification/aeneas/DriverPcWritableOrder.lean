import DriverPcWritableAssign
import LayoutExample

/-! Recover RX, RW, BSS order from arrange, independent of the order
of the output vector. GNU places writable sections last and sorts
their keys by rank. -/
open Aeneas Aeneas.Std Result
namespace DriverPcWritable
open LoadStage

def ranked (now : Bool) (s : Step.Section) : Step.Section :=
  {s with rank := ⟨BitVec.ofNat 16 (RankFits.ranking now s)⟩}

def Before (a b : Step.Section) : Prop :=
  a.flags &&& 1#u64 ≠ 0#u64 → b.flags &&& 1#u64 ≠ 0#u64 ∧
    RelroOrder.place (OrderStage.sorted a) ≤ RelroOrder.place (OrderStage.sorted b)

theorem orderedHosts {xs : Slice Step.Section} {ids : alloc.vec.Vec OrderCalls.Given.Id}
    {ss : List Step.Section} (row : LoadBody.Ordered xs ids.slice ss)
    (all_ : ∀ s ∈ ss, loaded s)
    (pairs : RankFits.Placed (over OrderStage.sorted xs) ids.val)
    (behind : OrderNotes.Behind (over OrderStage.sorted xs) ids.val) :
    ss.Pairwise Before := by
  have at_ (i : Nat) (hi : i < ss.length) :
      ∃ id ∈ ids.val, ids.val[i]? = some id ∧
        (over OrderStage.sorted xs).val[UScalar.val (ty := .U32) id]? = some (OrderStage.sorted ss[i]) := by
    have lt : i < ids.val.length := by change i < ids.slice.val.length; rwa [row.length]
    have e := congrArg (·[i]?) row.row
    change (ids.val.map _)[i]? = _ at e
    simp only [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem hi,Option.map_some,
      Option.some.injEq] at e
    refine ⟨_,List.getElem_mem lt,List.getElem?_eq_getElem lt,?_⟩
    simp only [over,Slice.from_val,List.getElem?_map]
    exact congrArg (Option.map OrderStage.sorted) e
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  obtain ⟨_,_,ei,si⟩ := at_ i hi
  obtain ⟨_,_,ej,sj⟩ := at_ j hj
  obtain ⟨a,ea⟩ := List.getElem?_eq_some_iff.mp ei
  obtain ⟨b,eb⟩ := List.getElem?_eq_some_iff.mp ej
  rw [← ea] at si
  rw [← eb] at sj
  intro w
  have wt := List.pairwise_iff_getElem.mp behind i j a b lt _ _ si sj
    ((OrderStage.memory _).mpr (all_ _ (List.getElem_mem hi)))
    ((OrderStage.memory _).mpr (all_ _ (List.getElem_mem hj))) w
  exact ⟨wt,List.pairwise_iff_getElem.mp pairs i j a b lt _ _ si sj w wt⟩

theorem hostOrder {x y z : Step.Section} {ss : List Step.Section} (perm : ss.Perm [x,y,z])
    (before : ss.Pairwise Before) (rx : x.flags = 6#u64) (rw : y.flags = 3#u64)
    (tail : z.flags = 3#u64) (file : y.sh_type = 1#u32)
    (data : y.rank.val = 36) (bss : z.rank.val = 40) : ss = [x,y,z] := by
  have a : x.flags &&& 1#u64 = 0#u64 := by rw [rx]; decide
  have b : y.flags &&& 1#u64 ≠ 0#u64 := by rw [rw]; decide
  have c : z.flags &&& 1#u64 ≠ 0#u64 := by rw [tail]; decide
  have u : RelroOrder.place (OrderStage.sorted y) = 144 := by
    have no : ¬RelroOrder.orphan (OrderStage.sorted y) := fun bad =>
      absurd (file.symm.trans (SortLevels.orphan_tail bad).1) (by decide)
    rw [RelroOrder.place,ite_eq_right no]
    change y.rank.val * 4 = _
    rw [data]
  have v : RelroOrder.place (OrderStage.sorted z) = 160 := by
    unfold RelroOrder.place
    split
    · rfl
    · change z.rank.val * 4 = _
      rw [bss]
  have xy : Before x y := fun w => absurd a w
  have xz : Before x z := fun w => absurd a w
  have yz : Before y z := fun _ => ⟨c,by rw [u,v]; decide⟩
  have yx : ¬ Before y x := fun e => (e b).1 a
  have zx : ¬ Before z x := fun e => (e c).1 a
  have zy : ¬ Before z y := fun e => by have := (e c).2; omega
  refine perm.eq_of_pairwise ?_ before (by simp [xy,xz,yz])
  intro s t ms mt
  have ms := perm.subset ms
  simp at ms mt
  rcases ms with rfl|rfl|rfl <;> rcases mt with rfl|rfl|rfl <;> simp_all

theorem arrange {now : Bool} {raw : Slice Step.Section} {x y z : Step.Section}
    (inputs : DefaultOrder.Inputs now raw) (hosts : raw.val.Perm [x,y,z])
    (rx : x.flags = 6#u64) (rw : y.flags = 3#u64) (tail : z.flags = 3#u64) (file : y.sh_type = 1#u32)
    (data : (ranked now y).rank.val = 36) (bss : (ranked now z).rank.val = 40) :
    ∃ (ids : alloc.vec.Vec OrderCalls.Given.Id) (xs : Slice Step.Section),
      bald_layout_default_order.arrange (σ := Unit) LayoutExample.ranks (over OrderCalls.given raw)
        (LayoutExample.link now) 62#u16 false () = ok (ids,over OrderCalls.given xs) ∧
      LoadBody.Ordered xs ids.slice [ranked now x,ranked now y,ranked now z] ∧
      ∀ (k : Nat) s, xs.val[k]? = some s → k ∈ ids.val.map LoadBody.number := by
  obtain ⟨T,_,tests⟩ := RelroTests.tests now
  let traits : DefaultCalls.Rules :=
    { pages := ⟨4096#u64,4096#u64⟩, separate := .Loadable, relro := true, lazy := 0#u64,
      bss := none, word := 8#u64, apart := true }
  obtain ⟨ids,out,_,run,perm,len,each,good,final_,pairs,behind,_⟩ :=
    DefaultOrder.arranged (σ := Unit) ⟨⟨_,rfl⟩⟩ (link := LayoutExample.link now) ⟨rfl,rfl,rfl,rfl,rfl⟩
      (traits := traits) rfl tests inputs LayoutExample.ranks () ⟨_,rfl⟩ false
  obtain ⟨ss,row,_,_,whole⟩ := DefaultOrder.usable perm len (fun s m => (good s m).2) final_
  have val : out.val = raw.val.map (ranked now) := by
    apply List.ext_getElem (by simp [len])
    intro k hk _
    have lt := hk
    rw [len] at lt
    obtain ⟨s,e,p⟩ := each _ _ (List.getElem?_eq_getElem lt)
    have free : raw.val[k].flags &&& 1024#u64 = 0#u64 := by
      have m := hosts.subset (List.getElem_mem lt)
      simp at m
      rcases m with m|m|m <;> rw [m] <;> simp only [rx,rw,tail] <;> decide
    have al := p.align.resolve_right (fun bad => bad free)
    rw [List.getElem_map,(List.getElem?_eq_some_iff.mp e).2,p.same,al]
    unfold ranked
    rw [← show s.rank.val = RankFits.ranking now raw.val[k] from p.rank]
    simp
  have sections : ss.Perm out.val := by
    have idx : (ids.val.map LoadBody.number).Perm (List.range out.val.length) := by rw [len]; exact perm
    have mapped := idx.map (fun i => out.val[i]?)
    have range : (List.range out.val.length).map (fun i => out.val[i]?) = out.val.map some := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.length_map,List.length_range] at hi
      simp [hi]
    rw [List.map_map,range] at mapped
    apply (List.map_perm_map_iff (f := some) (fun _ _ => Option.some.inj)).mp
    rw [← row.row]
    exact mapped
  have outperm : out.val.Perm [ranked now x, ranked now y, ranked now z] := by
    rw [val]; exact hosts.map (ranked now)
  have all_ := sections.trans outperm
  have live : ∀ s ∈ ss, loaded s := by
    intro s m
    have h := all_.subset m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rw [allocated_bit]
    rcases h with rfl|rfl|rfl <;> simp only [ranked,rx,rw,tail] <;> decide
  have eq := hostOrder all_ (orderedHosts row live pairs behind) rx rw tail file data bss
  subst ss
  exact ⟨ids,out,run,row,fun k s e => whole k (by rw [← len]; exact (List.getElem?_eq_some_iff.mp e).1)⟩

#print axioms orderedHosts
#print axioms hostOrder
#print axioms arrange
end DriverPcWritable
