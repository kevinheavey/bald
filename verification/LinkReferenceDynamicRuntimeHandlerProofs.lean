import LinkReferenceDynamicRuntimeDispatchProofs
import LinkReferenceDynamicRuntimeEdgeProofs
import LinkReferenceDynamicCatchCompare
import LinkReferenceDynamicSearch
import LinkReferenceDynamicRustPersonality

/-! Every planned LSDA has a paired frame. Look up both instructions
at the same original PC offset and recover a common CFA rule, call
site, landing pad offset, action chain and symbolic type requests. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Dynamic.Runtime (Call)

variable {x : Subject} {b : ByteArray} {a : Source} {m : Correspondence}

theorem handlerFor (p : Agreement x b) (input : a ∈ sources x) :
    ∃ m ∈ p.ranges.hits, sourceFor x m = some a := by
  obtain ⟨unique,coverage,_⟩ := p.allHandlers
  obtain ⟨m,live,eq⟩ := List.mem_map.mp (coverage _ (List.mem_map_of_mem input))
  refine ⟨m,live,?_⟩
  have found : (sourceFor x m).isSome := List.find?_isSome.mpr
    ⟨a,input,beq_iff_eq.mpr eq.symm⟩
  obtain ⟨u,h⟩ := Option.isSome_iff_exists.mp found
  unfold sourceFor at h
  have valid := List.find?_some h
  have same : u.body.row = a.body.row := (beq_iff_eq.mp valid).trans eq
  obtain ⟨i,hi⟩ := List.getElem?_of_mem input
  obtain ⟨j,hj⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some h)
  have lt := (List.getElem?_eq_some_iff.mp hi).choose
  have ij : i = j := (List.Nodup.getElem?_inj (by simpa) unique).mp
    (by simp [List.getElem?_map,hi,hj,same])
  subst j
  rw [hi] at hj
  exact h.trans hj.symm

theorem compared (p : Agreement x b) (live : m ∈ p.ranges.hits)
    (src : sourceFor x m = some a)
    (l : Schedule p.left) (r : Schedule p.right) (lc rc : List Call)
    {lb rb : Nat} {le re : Import → Nat} {ll rl : Name → Nat}
    (left : Resolution p.left (l.mem lc) lb le ll)
    (right : Resolution p.right (r.mem rc) rb re rl) :
    ∃ t : Exceptions.Table, a.Valid t ∧
      Loaded p.referenceTypes true a m.first.frame t (l.mem lc) lb le ll ∧
      Loaded p.otherTypes false a m.second.frame t (r.mem rc) rb re rl ∧
      ∀ k ∈ a.body.types, weakType p.left m.first.frame a k = weakType p.right m.second.frame a k := by
  have same := p.same m live
  simp only [Same,src] at same
  obtain ⟨⟨t,_,valid⟩,first,second,types⟩ := same
  obtain ⟨v,w,_⟩ := matched p.ranges live
  exact ⟨t,valid,loadedHandler l lc left valid v.2.1 first,
    loadedHandler r rc right valid w.2.1 second,types⟩

theorem atPC (p : Agreement x b) (live : m ∈ p.ranges.hits)
    (src : sourceFor x m = some a) (off : Nat) (inside : off < m.first.frame.row.span.size)
    (l : Schedule p.left) (r : Schedule p.right) (lc rc : List Call) (lb rb : Nat) :
    ∃ rule t, a.Valid t ∧
      m.first.frame.rule (l.mem lc) off = some rule ∧
      m.second.frame.rule (r.mem rc) off = some rule ∧
      inspectSite a m.first.frame.lsda (l.mem lc) off = select t off ∧
      inspectSite a m.second.frame.lsda (r.mem rc) off = select t off := by
  have same := p.same m live
  simp only [Same,src] at same
  obtain ⟨⟨t,_,valid⟩,first,second,_⟩ := same
  obtain ⟨_,_,_,_,rule,one,two⟩ := rulesAt p.ranges live off inside l r lc rc lb rb
  have site {b : ByteArray} {s : Scan x b} {c : Catalog s} {ds : Classes s} {ref f}
      (ok : Attached c ds ref f a) (u : Schedule s) (history : List Call) :
      inspectSite a f.lsda (u.mem history) off = select t off := by
    unfold Attached at ok
    split at ok
    · have decode := (loadedTable ok.2.2.2.1 valid u history).2.1
      simp only [inspectSite,decode,Option.bind_some]
    · contradiction
  exact ⟨rule,t,valid,one,two,site first l lc,site second r rc⟩

open Rtti (conversion)

/-- The classes recovered from both images yield the same decision
and the same sequence of base rows. This covers both a failed search
and rejection of an ambiguous or inaccessible conversion. -/
theorem sameConversion {x : Subject} {b : ByteArray} (p : Agreement x b) (src name : Name) :
    (conversion p.referenceTypes.nodes src name).map (Option.map route) =
    (conversion p.otherTypes.nodes src name).map (Option.map route) :=
  conversionSame (p.referenceTypes.same.trans p.otherTypes.same.symm) src name

namespace Search

theorem placement (p : Agreement x b) (src : Name) (data : List Nat) (off : Nat) :
    dispatch a data p.referenceTypes.nodes src off = dispatch a data p.otherTypes.nodes src off := by
  have present := congrArg Option.isSome (sameConversion p src src)
  simp only [Option.isSome_map] at present
  have eq : matchesType p.referenceTypes.nodes src = matchesType p.otherTypes.nodes src := by
    funext dst
    have h := congrArg (Option.map Option.isSome) (sameConversion p src dst)
    simp only [Option.map_map,Function.comp_def,Option.isSome_map] at h
    unfold matchesType
    rw [h]
  unfold dispatch
  rw [present,eq]

/-- Independent loader histories and addresses lead to the same
handler index and relative landing pad, or the same non-handler
result. The shared input type indices have separately checked
indirections in each image. -/
theorem loaded (p : Agreement x b) (live : m ∈ p.ranges.hits) (input : sourceFor x m = some a)
    (l : Schedule p.left) (r : Schedule p.right) (lc rc : List Call) (src : Name) (off : Nat) :
    dispatch a (a.loaded m.first.frame.lsda (l.mem lc)) p.referenceTypes.nodes src off =
    dispatch a (a.loaded m.second.frame.lsda (r.mem rc)) p.otherTypes.nodes src off := by
  have same := p.same m live
  simp only [Same,input] at same
  obtain ⟨⟨t,_,valid⟩,left,right,_⟩ := same
  rw [attachedData left valid l lc,attachedData right valid r rc]
  exact placement p src a.data off

end Search

namespace RustPersonality

theorem loaded {off : Nat}
    (p : Agreement x b) (live : m ∈ p.ranges.hits) (input : sourceFor x m = some a)
    (l : Schedule p.left) (r : Schedule p.right) (lc rc : List Call) (phase : Phase) :
    run a (a.loaded m.first.frame.lsda (l.mem lc)) off phase =
    run a (a.loaded m.second.frame.lsda (r.mem rc)) off phase := by
  have same := p.same m live
  simp only [Same,input] at same
  obtain ⟨⟨t,_,valid⟩,left,right,_⟩ := same
  rw [attachedData left valid l lc,attachedData right valid r rc]

end RustPersonality

end LinkReference.Dynamic.RuntimeCompare.Unwind
