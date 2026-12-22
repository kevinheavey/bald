import LinkReferenceDynamicRuntimeDispatchProofs
import LinkReferenceDynamicRuntimeEdgeProofs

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

end LinkReference.Dynamic.RuntimeCompare.Unwind
