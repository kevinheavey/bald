import IndexedList
import DynProofInput

/-! A single result from raw input bytes, archive groups, rustc text
and output bytes. All library indices are constructed by position. -/
namespace Relr.Dynamic.ProofInput
open Elf Select Link.Complete

structure Evidence where
  groups : Groups
  inputs : Link.Input
  providers : List Mixed.Image
  result : Publish.Result

def check (j : Job) (b : ByteArray) : Except String Evidence := do
  let gs ← j.archives.mapM (readGroup j.opts.cmd.lld)
  let x ← input j gs
  let images ← j.libraries.mapM decode
  need (images.length ≤ 2^32) "too many DSOs"
  let r ← Publish.verify j.opts x (libs images) b
  return ⟨gs,x,images,r⟩

structure Accepted (j : Job) (b : ByteArray) (e : Evidence) : Prop where
  groups : Prepared j e.groups
  index : input j e.groups = .ok e.inputs
  inventory : j.libraries.mapM decode = .ok e.providers
  bound : (libs e.providers).length ≤ 2^32
  verified : Publish.verify j.opts e.inputs (libs e.providers) b = .ok e.result

theorem accepted {j : Job} {b : ByteArray} {e : Evidence}
    (h : check j b = .ok e) : Accepted j b e := by
  unfold check at h
  obtain ⟨gs,hg,h⟩ := Dir.bound h
  obtain ⟨x,hx,h⟩ := Dir.bound h
  obtain ⟨images,hi,h⟩ := Dir.bound h
  obtain ⟨_,hn,h⟩ := Dir.bound h
  obtain ⟨r,hr,h⟩ := Dir.bound h
  cases h
  exact ⟨armap hg,hx,hi,by simpa [libs,List.indexed_length] using Thin.passed hn,hr⟩

private theorem fromFold (xs acc : List Library) (d : Library)
    (hd : d ∈ xs.foldl keep acc) : d ∈ acc ∨ d ∈ xs := by
  induction xs generalizing acc with
  | nil => exact .inl hd
  | cons x xs ih =>
    rcases ih (keep acc x) hd with h|h
    · unfold keep at h
      split at h
      · rcases List.mem_append.mp h with h|h
        · exact .inl h
        · exact .inr (List.mem_cons.mpr (.inl (by simpa using h)))
      · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

theorem source {c : Demand.Options} {os : List Gc.UnitFile} {images : List Mixed.Image}
    {q : Query} {d : Library} {s : Export}
    (hit : Select.resolve (Demand.scope c os (libs images)) q = some (d,s)) :
    ∃ img, images[d.id]? = some img ∧ img.dir.soname = d.soname ∧ Physical img s := by
  obtain ⟨defn,pre,post,eq,_⟩ := (Select.winner _ _ _ _).mp hit
  have mem : d ∈ Demand.scope c os (libs images) := by rw [eq]; simp
  have sub := (fromFold _ [] d mem).resolve_left (by simp)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp sub
  obtain ⟨⟨i,img⟩,hi,rfl⟩ := List.mem_map.mp hu
  exact ⟨img,List.mem_indexed_iff_getElem?.mp hi,rfl,physical (id := i) (used := false) defn⟩

theorem publication {j : Job} {b : ByteArray} {e : Evidence} (ok : check j b = .ok e)
    {text : String} (mir : MirExec.validate text) :
    let os := e.result.plan.os
    let ds := libs e.providers
    let seq := Demand.marked j.opts os ds
    let cmd := Publish.command j.opts os
    let slots := Link.slots cmd os
    let rows := Link.rows .X86_64 cmd.options cmd.mode e.result.image e.result.plan.files
    Accepted j b e ∧
    (∃ ids, MirExec.execute text ds.length (MirExec.usage seq) (MirExec.keys seq) = some ids ∧
      MirExec.namesAt seq ids = some e.result.mixed.dir.needed) ∧
    rows.Perm (os.flatMap (raw cmd os slots e.result.plan.row)) ∧
    e.result.records.length = (os.flatMap (Link.references slots)).length ∧
    (∀ i r, rows[i]? = some r → ∃ q, e.result.records[i]? = some q ∧ q.ordinal = i ∧
      q.plt = false ∧ Wire.Decoded (Wire.layout .X86_64).t r q) ∧
    ∀ (i : Nat) n, cmd.imports[i]? = some n →
      ∃ d s img, Select.resolve (Demand.scope j.opts os ds) (Demand.query j.opts n) = some (d,s) ∧
        e.providers[d.id]? = some img ∧ img.dir.soname = d.soname ∧ Physical img s ∧
        Publish.Bound j.opts (Demand.scope j.opts os ds) e.result.mixed (i,n) := by
  intro os ds seq cmd slots rows
  have h := accepted ok
  have ids : (ds.map Library.id).Nodup := by rw [numbered e.providers]; exact List.nodup_range
  obtain ⟨perm,num,_,all⟩ := versioned h.verified Rust.Nested.compiled ids
  obtain ⟨_,_,_,_,_,_,_,_,decoded⟩ := Publish.verified h.verified
  refine ⟨h,MirExec.published h.verified (numbered _) h.bound mir,perm,num,
    fun i r hi => (decoded i r hi).2,?_⟩
  intro i n hi
  have bind := (all i n hi).1
  obtain ⟨d,s,_,_,hit,_⟩ := bind
  obtain ⟨img,row,soname,phy⟩ := source hit
  exact ⟨d,s,img,hit,row,soname,phy,(all i n hi).1⟩

end Relr.Dynamic.ProofInput
