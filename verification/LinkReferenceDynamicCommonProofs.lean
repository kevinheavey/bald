import LinkReferenceDynamicZeroProofs
import LinkReferenceDynamicGcOrdinaryProofs
import LinkResolveCommon

namespace LinkReference.Dynamic.Batch.Common
open Relr.Elf Relr.Dynamic

variable {fs : List ObjectFile} {gs out : List Group} {ds : List Objects.Symbol}
    {q : LinkResolve.Common}

theorem requirements (mem : q ∈ allocations fs) :
    ¬LinkResolve.Superseded (declarations fs) q.key ∧
    LinkResolve.Greatest (LinkResolve.requests (declarations fs) q.key) LinkResolve.Defn.size q.size ∧
    LinkResolve.Greatest (LinkResolve.requests (declarations fs) q.key) LinkResolve.Defn.value q.alignment := by
  unfold allocations at mem
  split at mem
  · contradiction
  exact ⟨(LinkResolve.allocation_iff.mp mem).2.1,LinkResolve.maxima mem⟩

theorem planned (ok : install fs gs = .ok (out,ds)) (mem : q ∈ allocations fs) :
    ∃ g ∈ out, Layout (allocations fs) (storage fs gs).piece.sec.size g.piece ds ∧
      g.slots = (storage fs gs).slots := by
  unfold install at ok
  dsimp only at ok
  split at ok
  · rename_i empty
    simp [List.isEmpty_iff.mp empty] at mem
  split at ok <;> try contradiction
  rename_i good
  cases ok
  exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),good,rfl⟩

/-- Even after arbitrary lazy calls, each requested byte of the
allocated definition is in memory only, aligned and initially zero. -/
theorem loaded {j : Job} {b : ByteArray} (c : Certificate j b)
    (ok : install fs gs = .ok (out,ds)) (mem : q ∈ allocations fs)
    (kept : ∀ g ∈ out, g.piece.label = ".bss" → g.piece ∈ j.pieces) :
    ∃ d ∈ ds, d.name = q.name ∧ d.info = 0x11 ∧ d.size = q.size ∧
      let base := addr (plan j).spots ".bss" + d.value
      base % q.alignment = 0 ∧
      ∀ calls i, i < q.size → Relr.Mapping.offsetOf c.obj.dir.ss (base+i) = none ∧
        Relr.Mapping.loadedByte c.obj.dir.ss (bytes b) (base+i) = some 0 ∧
        (c.group.after c.obj calls).mem (base+i) = 0 := by
  obtain ⟨g,hg,⟨name,_,_,_,_,_,_,_,each,_⟩,_⟩ := planned ok mem
  obtain ⟨d,hd,eq,info,_,size,_,div,al,_,bound⟩ := each q mem
  obtain ⟨s,_,pos,aligned,_,_,zero⟩ := c.covered g.piece (kept g hg name)
  rw [pos,name] at aligned
  have start := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero div) (Nat.dvd_of_mod_eq_zero aligned)
  refine ⟨d,hd,eq,info,size,Nat.mod_eq_zero_of_dvd (Nat.dvd_add start (Nat.dvd_of_mod_eq_zero al)),?_⟩
  intro calls i lt
  have tail := zero name
  rw [pos,name] at tail
  rw [Nat.add_assoc]
  exact zeroAfter c.group tail calls (by omega)

theorem swept {f : ObjectFile} {s : Objects.Symbol} (a : s ∈ globals f)
    (tentative : LinkIndex.isCommon s.sect) (g : Gc.Graph) :
    s ∈ globals (sweep (Gc.mark g) f) ↔ Gc.Reach g (commonId s.name) := by
  have member : commonId s.name ∈ (requests [f]).map (commonId ·.name) :=
    List.mem_map.mpr ⟨s,by simp [requests,a,tentative],rfl⟩
  have ha := List.mem_filter.mp a
  simp [tentative] at ha
  simp [globals,sweep,ha.1,ha.2.1,ha.2.2,tentative,member,(Gc.fixed g).2]

end LinkReference.Dynamic.Batch.Common
