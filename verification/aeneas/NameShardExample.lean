import NameLists
import NameMember
import NameShardCases

/-! Members 1 and 4 are from two archives, and both define the name with hash 8. -/
open Aeneas Aeneas.Std Result bald_resolve_lazy_shard
open bald_resolve_lazy_shard.bald_resolve_lazy_providers bald_resolve_lazy_shard.bald_resolve_extract_types
open bald_resolve_lazy_shard.bald_input_facts.member
namespace NameShardExample
open NameShard NameMember NameLists
open NameShardCases (order row hears both)

private theorem archives : NameHeads.Rowed (NameProviders.start order) := by
  have least : ∀ i < 5, NameProviders.start order i ≤ i ∧ ∀ n ≤ i, NameProviders.start order i ≤ n →
      NameProviders.start order n = NameProviders.start order i := by decide
  have alone : ∀ i, ¬ i < 5 → NameProviders.start order i = i := fun i h => by
    have : order.start.val[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt h)
    simp [NameProviders.start,this]
  constructor
  · intro i
    by_cases h : i < 5
    · exact (least i h).1
    · exact (alone i h).le
  · intro i n low high
    by_cases h : i < 5
    · exact (least i h).2 n high low
    · rw [alone i h] at low
      rw [Nat.le_antisymm high low]

/-- The definitions of a shard, one after another. -/
theorem five_names : ∃ s t after, Shard.new 0#usize 0#usize 9#usize = ok s ∧
    whole order both (s,(Array.repeat 5#usize none).to_slice) = ok (t,after) ∧ Filled order both t after.val := by
  obtain ⟨s,t,after,new,run,filled,_⟩ := whole_exact archives both 0#usize 0#usize 9#usize (Array.repeat 5#usize none).to_slice (by decide)
    (by decide) (by decide) (by change (0+5)*4 ≤ _; scalar_tac)
  exact ⟨s,t,after,new,run,filled⟩

private theorem fits : Fits order 0#usize 5 5 := ⟨archives,Nat.le_refl _,by change (0+5)*4 ≤ _; scalar_tac⟩

/-- Member 1 defines two names, the first of them for real and with a version. -/
def routes : Slice Route := (Array.make 2#usize [⟨7#u64,1#u32,3221225477#u32⟩,⟨8#u64,1#u32,6#u32⟩]).to_slice
/-- Member 4 refers to the first name, and defines the second and another. -/
def rows4 : Slice GsymMeta := (Array.make 3#usize [row 7#u64 0#u32,row 8#u64 1#u32,row 9#u64 0#u32]).to_slice
def kinds (i : Nat) : Option LazyKind := some (if i = 0 then .StrongUndef else if i = 1 then .Def else .StrongDef)

/-- The table that the two members fill, and its lists of the members that define each name. -/
theorem two_members : ∃ (s t u : Shard) (slots after last : Slice (Option Metadata)) (ls : alloc.vec.Vec Item) (one : alloc.vec.Vec (alloc.vec.Vec Item)) (table : _),
    Shard.new 0#usize 0#usize 9#usize = ok s ∧ s.add_routes order slots 1#usize routes = ok (t,after) ∧
    Shard.add_rows (σ := Unit) hears t order after 4#usize (.Deferred (),rows4) () = ok (u,last) ∧ lists u.names u.providers = ok ls ∧
    one.val = [ls] ∧ joined (σ := Unit) one 1#usize = ok table ∧ ∀ k v, under table k = some v ↔ (k,v) ∈ ls.val := by
  obtain ⟨s,t,after,new,run,filled,later,start_⟩ := whole_exact archives [] 0#usize 0#usize 9#usize (Array.repeat 5#usize none).to_slice (by simp)
    (by simp) (by simp) (by change (0+5)*4 ≤ _; scalar_tac)
  obtain ⟨rfl,rfl⟩ : s = t ∧ (Array.repeat 5#usize none).to_slice = after := by simpa [whole] using run
  have versions : s.versioned.val = [] := by
    simp [Shard.new,hashbrown_1.table.HashTableTGlobal.with_capacity,std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at new
    rw [← new]
    simp
  obtain ⟨t,after,m,a,more,run1,_,_,held,upto,_,few⟩ := routes_exact (records := routes) (file := 1#usize) fits ⟨filled,later,versions,start_,rfl⟩ (Nat.le_refl _)
    (by decide) ⟨by simp,by simp⟩ (by decide) (by decide)
  obtain ⟨u,last,m',a',more',run2,_,_,held',_⟩ := rows_exact (σ := Unit) hears (mark := ()) (fun _ => rfl) (syms := .Deferred ()) (gs := rows4)
    (file := 4#usize) (n := 3#usize) (kind := kinds) rfl (fun i _ => rfl) fits held (by simpa using few) (by simp [routes,rows4]) ⟨upto.1,fun d m => ⟨(upto.2 d m).1.trans (by decide),by decide⟩⟩ (by decide) (by decide)
  have room : u.providers.entries.length ≤ Usize.max := by
    have inside : u.providers.entries.map (·.1) ⊆ u.names.map NameRow.key := fun k m => by
      by_contra no
      obtain ⟨p,mem,rfl⟩ := List.mem_map.mp m
      have := (row_mem held'.filled.lists p.1 p.2).mpr mem
      rw [held'.filled.bare _ no] at this
      cases this
    have := (held'.filled.lists.subperm inside).length_le
    have := held'.filled.few
    have := rows_few kinds order.lld m' a' (rows4.val.take 3) 0
    have : rows4.val.length = 3 := rfl
    simp [routes] at *
    scalar_tac
  obtain ⟨ls,run3,listing⟩ := lists_exact held'.filled room
  obtain ⟨one,run4,is⟩ : ∃ one : alloc.vec.Vec (alloc.vec.Vec Item), one.val = [ls] ∧ True := ⟨.from [ls] (by simp; scalar_tac),rfl,trivial⟩
  obtain ⟨table,run5,has⟩ := joined_exact (σ := Unit) one 1#usize (by
    rw [run4,List.flatMap_singleton]
    exact List.Nodup.of_map (·.val) (by simpa [List.map_map,Function.comp_def] using listing.once))
  exact ⟨s,t,u,_,after,last,ls,one,table,new,run1,run2,run3,run4,run5,fun k v => by rw [has,run4,List.flatMap_singleton]⟩

#print axioms five_names
#print axioms two_members
end NameShardExample
