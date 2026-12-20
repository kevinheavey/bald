import DynProof

/-! Trace a physical output row back to a selected object occurrence,
its original relocation section and entry, including the input offset. -/
namespace Relr.Dynamic.ProofInput
open Elf Flow.Input Link Link.Complete

theorem bytesAt {j gs x} (ok : input j gs = .ok x) :
    x.bodies = (occurrences j gs).map Occurrence.b := by
  unfold input at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  cases ok
  rfl

theorem readAt {b n o} (ok : Gc.readUnit b n true = .ok o) : o.b = b ∧ o.id = n := by
  unfold Gc.readUnit at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  cases ok
  exact ⟨rfl,rfl⟩

theorem object {j gs x c p} (ok : input j gs = .ok x)
    (plan : Planned c x p) {o} (mem : o ∈ p.os) :
    ∃ f ∈ (extract c x).chosen, ∃ a, (occurrences j gs)[f.id-1]? = some a ∧
      o.id = f.id-1 ∧ o.b = a.b ∧ Gc.readUnit a.b o.id true = .ok o := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  have hchosen := plan.chosen
  unfold units at hchosen
  obtain ⟨len,all⟩ := point hchosen
  have lt : i < (population c x).length := by rw [len]; apply Classical.byContradiction; intro z; rw [List.getElem?_eq_none (by omega)] at hi; contradiction
  have pos := List.getElem?_eq_getElem lt
  obtain ⟨u,hu,h⟩ := all i _ pos
  rw [hi] at hu
  cases hu
  refine ⟨_,plan.members.mem_iff.mp (List.mem_iff_getElem?.mpr ⟨i,pos⟩),?_⟩
  rw [bytesAt ok,List.getElem?_map] at h
  split at h
  · rename_i b hb
    cases ha : (occurrences j gs)[(population c x)[i].id-1]? with
    | none => rw [ha] at hb; contradiction
    | some a =>
      rw [ha] at hb
      cases hb
      obtain ⟨a1,a2⟩ := readAt h
      exact ⟨a,rfl,a2,a1,by rw [a2]; exact h⟩
  · contradiction

theorem provenance {j : Job} {b : ByteArray} {e : Evidence} (ok : check j b = .ok e)
    {text : String} (mir : MirExec.validate text)
    {i : Nat} {q} (atIndex : e.result.records[i]? = some q) :
    let p := e.result.plan
    let os := p.os
    let c := Publish.command j.opts os
    let xs := Link.slots c os
    ∃ f ∈ (extract c e.inputs).chosen, ∃ (a : Occurrence) (o : Gc.UnitFile),
      (occurrences j e.groups)[f.id-1]? = some a ∧ o ∈ os ∧
      Gc.readUnit a.b (f.id-1) true = .ok o ∧
      ∃ (t : Link.Source) (s : Backend.Site), t.table ∈ o.headers ∧ t.table.kind = 4 ∧ t.index < t.table.size/24 ∧
        slotAt xs (Gc.node o.id t.table.info) = some t.slot ∧
        translate c.imports os xs p.row o t = .ok s ∧
        s.address = p.row.v+t.slot.start+(relAt a.b t.table t.index).offset ∧
        q.ordinal = i ∧ q.plt = false ∧ Wire.Decoded (Wire.layout .X86_64).t (expected s) q := by
  intro p os c xs
  obtain ⟨ha,_,perm,_,every,_⟩ := publication ok mir
  obtain ⟨_,_,_,_,plan,_,_,len,_⟩ := Publish.verified ha.verified
  let rs := rows .X86_64 c.options c.mode e.result.image p.files
  have lt : i < rs.length := by
    change e.result.records.length = rs.length at len
    rw [← len]
    apply Classical.byContradiction
    intro z
    rw [List.getElem?_eq_none (by omega)] at atIndex
    contradiction
  have pos := List.getElem?_eq_getElem lt
  obtain ⟨r,hr,ord,plt,dec⟩ := every i _ pos
  rw [atIndex] at hr
  cases hr
  obtain ⟨o,ho,raw⟩ := List.mem_flatMap.mp (perm.mem_iff.mp (List.mem_iff_getElem?.mpr ⟨i,pos⟩))
  obtain ⟨f,hf,a,atFile,eq,bytes,read⟩ := object ha.index plan ho
  refine ⟨f,hf,a,o,atFile,ho,eq ▸ read,?_⟩
  obtain ⟨t,ht,h⟩ := List.mem_filterMap.mp raw
  obtain ⟨mem,kind,slot,index⟩ := (present _ _ _).mp ht
  change projection c os xs p.row o t = some rs[i] at h
  unfold projection at h
  cases he : translate c.imports os xs p.row o t with
  | error err => rw [he] at h; contradiction
  | ok s =>
    have addr := (emitted c os xs p.row o t s he).1
    rw [bytes] at addr
    rw [he] at h
    have same : expected s = rs[i] := Option.some.inj h
    exact ⟨t,s,mem,kind,index,slot,he,addr,ord,plt,by rw [same]; exact dec⟩

end Relr.Dynamic.ProofInput
