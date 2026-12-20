import DynBackend
import DynOrder
import DynGcElf
import DynArchiveInput
import DynMergeImage

/-! A single check for selection, all four producer lanes, final ordering
and mapped ELF publication. The witness for a published row points back
to a particular input site, including if the same row occurs twice. -/
namespace Relr.Dynamic.Link
open Wire Portable Elf

def pool (a : Arch) (o : Backend.Options) (sites : List (List Backend.Site)) : Order.Pool :=
  { files := Backend.runs a o sites }

def symbols (img : Image) := img.raw.map (fun s => (s.info%16,s.shndx))

def rows (a : Arch) (o : Backend.Options) (m : Order.Mode) (img : Image)
    (sites : List (List Backend.Site)) :=
  Order.reorder a m (symbols img) (pool a o sites).records

theorem multiplicity (a : Arch) (o : Backend.Options) (m : Order.Mode) (img : Image)
    (sites : List (List Backend.Site)) :
    (rows a o m img sites).Perm ((Backend.runs a o sites).flatten.map Prod.snd) := by
  have h := Order.exact_pool a (pool a o sites) m (symbols img)
  change (rows a o m img sites).Perm ((Backend.runs a o sites).flatten.map Prod.snd ++ []) at h
  rwa [List.append_nil] at h

def Origin (a : Arch) (o : Backend.Options) (sites : List (List Backend.Site)) (r : Record) :=
  ∃ file ∈ sites, ∃ s ∈ file, ∃ req, Backend.emit a o s = .write req ∧ req.record = r

theorem origin (a : Arch) (o : Backend.Options) (m : Order.Mode) (img : Image)
    (sites : List (List Backend.Site)) (r : Record) :
    r ∈ rows a o m img sites ↔ Origin a o sites r := by
  rw [(multiplicity a o m img sites).mem_iff]
  constructor
  · intro h
    obtain ⟨⟨lane,x⟩,hm,rfl⟩ := List.mem_map.mp h
    have inLane : x ∈ Order.inLane lane (Backend.runs a o sites) := by
      rw [Order.file_order]
      exact List.mem_map.mpr ⟨(lane,x),List.mem_filter.mpr ⟨hm,by simp⟩,rfl⟩
    obtain ⟨f,hf,s,hs,req,e,_,eq⟩ := (Backend.selected ..).mp inLane
    exact ⟨f,hf,s,hs,req,e,eq⟩
  · rintro ⟨f,hf,s,hs,req,e,eq⟩
    have hit := (Backend.selected a o sites req.lane r).mpr ⟨f,hf,s,hs,req,e,rfl,eq⟩
    rw [Order.file_order] at hit
    obtain ⟨pair,mem,hr⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨pair,(List.mem_filter.mp mem).1,hr⟩

def writable (a : Arch) (r : Record) :=
  decide (r.site < 2^64 ∧ r.info < 2^64 ∧ -(2^63) ≤ r.addend ∧ r.addend < 2^63) &&
    (Wire.Mir.issue (layout a).t r).isNone

def accepts (a : Arch) (o : Backend.Options) (m : Order.Mode) (img : Image)
    (sites : List (List Backend.Site)) : Except String (List Parity.Request) := do
  let p := pool a o sites
  let tab ← span img.src img.hdr false
  let result := rows a o m img sites
  need (img.hdr.arch == (layout a).t && p.records.all (writable a) &&
    tab.size == p.records.length * (layout a).step &&
    Store.read (bytes img.src.bytes) tab.base (data a result).length == data a result)
    "dynamic table differs from selected input sites"
  Parity.requests img false

private theorem passed {test : Bool} {err : String} {x : Unit}
    (ok : need test err = .ok x) : test := by
  cases test
  · cases ok
  · rfl

theorem publication {a : Arch} {o : Backend.Options} {m : Order.Mode} {img : Image}
    {sites : List (List Backend.Site)} {qs : List Parity.Request}
    (ok : accepts a o m img sites = .ok qs) :
    let rs := rows a o m img sites
    rs.Perm ((Backend.runs a o sites).flatten.map Prod.snd) ∧ qs.length = rs.length ∧
      ∀ i r, rs[i]? = some r → Origin a o sites r ∧
        ∃ q, qs[i]? = some q ∧ q.ordinal = i ∧ q.plt = false ∧ Decoded (layout a).t r q := by
  unfold accepts at ok
  obtain ⟨tab,ht,ok⟩ := Dir.bound ok
  obtain ⟨_,h,ok⟩ := Dir.bound ok
  have tests := passed h
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at tests
  obtain ⟨⟨⟨arch,fit⟩,size⟩,file⟩ := tests
  have valid : ∀ r ∈ (pool a o sites).records, Typed r ∧ Fits (layout a).t r := by
    intro r hr
    have hr' := fit r hr
    simpa only [writable,Typed,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,
      acceptance] using hr'
  obtain ⟨perm,count,exactAt⟩ := Order.published a (pool a o sites) m (symbols img)
    img tab valid arch file ht size qs ok
  refine ⟨multiplicity ..,count.trans perm.length_eq.symm,?_⟩
  intro i r hr
  exact ⟨(origin ..).mp (List.mem_iff_getElem?.mpr ⟨i,hr⟩),exactAt i r hr⟩

theorem complete {a : Arch} {o : Backend.Options} {m : Order.Mode} {img : Image}
    {sites : List (List Backend.Site)} {qs : List Parity.Request}
    (ok : accepts a o m img sites = .ok qs) (r : Record) (src : Origin a o sites r) :
    ∃ i q, qs[i]? = some q ∧ q.ordinal = i ∧ q.plt = false ∧ Decoded (layout a).t r q := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ((origin a o m img sites r).mpr src)
  exact ⟨i,((publication ok).2.2 _ _ hi).2⟩

end Relr.Dynamic.Link
