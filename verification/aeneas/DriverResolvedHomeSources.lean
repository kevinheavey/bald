import DriverResolvedHomeWalk
import DriverResolvedHomeSettle
import DriverBindingOffers

/-! Recover provenance from the input symbols and the translated tables.
No assumption about the winner or the final spelling of any input row. -/
namespace DriverResolvedHome
open DriverBindingOffers BaldStage BindFinish
open Relr.Elf.Objects (FileInfo)
open bald_resolve_walk (Called Contents Inputs Occurs Place places spelling nameAt)
open bald_resolve_assign (Tabled Three)
set_option maxRecDepth 8192

variable {σ ρ α : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_walk.Foreign ρ]
  [bald_output_apply_types.Foreign α]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {inputs : Inputs (σ := ρ)} {on : Nat → Contents}
  {infos : Nat → FileInfo} {route : List Nat → Nat}
  {d : Demand} {raw : List ByteArray} {us : List (Parsed α)} {m : Match}
  {b : Binding α}
  {read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat}
  {shown : Nat → Nat → Option (Walk.Global (σ := ρ))} {base : Nat → Nat}

open private occurrence from BindVisits in
/-- The number in a finished file row is the index at which we started.
The argument runs from a shard place back to the raw ELF row. -/
theorem sourceAt (a : Direct d raw us m)
    {gs : List (Assign.Global (σ := σ))} (carried : Carried spell gs inputs on base us b)
    (len : m.slots.length = inputs.files.val.length)
    (decoded : ∀ f old, f < inputs.files.val.length → raw[f]? = some old →
      Relr.Elf.Objects.readInfoAs 8 1 old = .ok (infos f))
    (named : Named infos raw.length) {sh} (small : sh < 16)
    (occurs : Occurs inputs (on sh) infos route sh) {p : Place}
    (place : p ∈ places (on sh) inputs.files.val.length) {u}
    (hit : b.globals[base sh + nameAt (on sh) p]? = some u) :
    ∃ f j z, SameUse d raw m f j z ∧ z.binding ≠ 0 ∧ z.name ≠ [] ∧ b.of us f j = some u := by
  obtain ⟨f,inside,spot⟩ := List.mem_flatMap.mp place
  have lt := List.mem_range.mp inside
  obtain ⟨file,z,row,glob,_⟩ := occurrence occurs lt spot
  subst f
  rw [a.slots,List.length_range] at len
  have parsed : p.1 < us.length := len.symm ▸ lt
  have present : p.1 < raw.length := by rwa [a.length]
  have bytes := List.getElem?_eq_getElem present
  have info := decoded _ _ lt bytes
  have index := (Array.getElem?_eq_some_iff.mp row).1
  have valid := (List.getElem?_eq_some_iff.mp hit).1
  rw [carried.size] at valid
  obtain ⟨v,of_,at_,_⟩ := carried.of small place (List.getElem?_eq_getElem parsed)
    (List.getElem?_eq_getElem valid)
  obtain rfl := Option.some.inj (at_.symm.trans hit)
  refine ⟨p.1,_,z,?_,glob,named _ present _ _ row glob,of_⟩
  exact ⟨⟨raw,_,_,_,_,p.1,a.contents,bytes,by rw [a.slots,List.getElem?_range parsed],
    bytes,info,info,index,by rw [a.symbol]; exact row⟩⟩

/-- Trace a final slot to its input shard, except for the GNU image
bounds. Forced names must already be interned before settlement. -/
theorem sources [bald_resolve_assign.Calls σ]
    (len : m.slots.length = inputs.files.val.length)
    (decoded : ∀ f old, f < inputs.files.val.length → raw[f]? = some old →
      Relr.Elf.Objects.readInfoAs 8 1 old = .ok (infos f))
    (occurs : ∀ sh < 16, Occurs inputs (on sh) infos route sh)
    (a : Direct d raw us m) (named : Named infos raw.length)
    {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
    {keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := σ)}
    (finds : bald_resolve_assign.Finds look spell keys)
    {O : Type} {inst : bald_resolve_assign.order.Others (σ := σ) O}
    (idle : bald_resolve_assign.Idle inst) {may required}
    (binds : bald_resolve_assign.Binds inst spell may required)
    {plan : bald_resolve_assign.order.Plan} {arena shards values s r}
    {gs : Aeneas.Std.alloc.vec.Vec (Assign.Global (σ := σ))}
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell shards gs.val)
    (joined : Joined spell read base shown gs.val)
    (called : ∀ sh < 16, Called (on sh) (fun p x => read x = spelling infos (on sh) p)
      (shown sh) (places (on sh) inputs.files.val.length))
    (within : ∀ sh n h, shown sh n = some h → sh < 16)
    (free : plan.numbers.val = [])
    (forced : ∀ n ∈ plan.forced.val.map bald_resolve_assign.written, ∃ k, look shards n = some k)
    (ran : bald_resolve_assign.order.settle inst arena shards gs values keys plan s = .ok r)
    (carried : Carried spell r.2.2.1.val inputs on base us b) :
    DriverBindingOffers.Sources d raw us m b := by
  have done_ := (bald_resolve_assign.settled finds idle binds few tabled ran).1
  intro u mem
  obtain ⟨j,hit⟩ := List.getElem?_of_mem mem
  have valid := (List.getElem?_eq_some_iff.mp hit).1
  rw [carried.size] at valid
  have row := List.getElem?_eq_getElem valid
  generalize r.2.2.1.val[j] = g at row
  by_cases image : Three (spell g.name)
  · exact .inr ⟨_,image,(carried.global j g u row hit).2.2.2⟩
  have found := (done_.tabled (spell g.name) j).mpr ⟨g,row,rfl⟩
  have old : look shards (spell g.name) = some j := by
    by_cases asked : spell g.name ∈ plan.forced.val.map bald_resolve_assign.written
    · obtain ⟨k,old⟩ := forced _ asked
      exact old.trans ((done_.numbers _ _ old).symm.trans found)
    exact original finds idle binds few tabled ran (fun _ => image) (by rw [free]; rfl) asked found
  obtain ⟨v,at_,_⟩ := (tabled _ _).mp old
  obtain ⟨sh,n,h,rfl,here⟩ := joined.all _ _ at_
  have small := within _ _ _ here
  obtain ⟨p,place,rfl,_⟩ := called sh small n h here
  exact .inl (sourceAt a carried len decoded named small (occurs sh small) place hit)

#print axioms sourceAt
#print axioms sources
end DriverResolvedHome
