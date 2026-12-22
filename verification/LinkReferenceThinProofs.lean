import LinkReferenceThin
import LinkReferenceTables

/-! Relate each thin member to its physical 60-byte header, its external
file and the declarations used to validate the archive map. -/
namespace LinkReference.Thin
open LinkObjects Relr.Elf

private theorem nested_header {b names origin fuel pos data}
    (ok : nested b names origin fuel pos = .ok data) :
    ∃ next label, Ar.headerAt b origin (.member names) = .ok (data,next,label) := by
  induction fuel generalizing pos with
  | zero => contradiction
  | succ fuel ih =>
    rw [nested] at ok
    obtain ⟨_,_,more⟩ := bind_read ok
    obtain ⟨⟨_,next,label⟩,read,more⟩ := bind_read more
    dsimp only at more
    split at more
    · rename_i eq
      cases more
      exact ⟨next,label,by rwa [← beq_iff_eq.mp eq]⟩
    exact ih more

def External (fs : Files) (h : Header) (data : ByteArray) : Prop :=
  ∃ src, fs.lookup h.path = some src ∧
    match h.origin with
    | none => src = data
    | some pos => isArchive src ∧
        ∃ names next label, Ar.headerAt src pos (.member names) = .ok (data,next,label)

theorem external_file {fs h data} (ok : fetch fs h = .ok data) : External fs h data := by
  unfold fetch at ok
  split at ok <;> try contradiction
  rename_i src hit
  refine ⟨src,hit,?_⟩
  split at ok
  · rename_i pos origin
    obtain ⟨_,magic,more⟩ := bind_read ok
    obtain ⟨_,_,more⟩ := bind_read more
    obtain ⟨⟨names,start⟩,_,read⟩ := bind_read more
    rw [origin]
    exact ⟨checked magic,names,nested_header read⟩
  · rename_i absent
    have empty : h.origin = none := by
      cases eq : h.origin with
      | none => rfl
      | some n => exact False.elim (absent n eq)
    rw [empty]
    cases ok
    rfl

def Physical (b : ByteArray) (fs : Files) (whole : Bool) (i : Nat) (data : ByteArray) :=
  ∃ d h, directory b whole = .ok d ∧
    d.start + (i+1)*60 ≤ b.size ∧ header b d.names (d.start+i*60) = .ok h ∧
    External fs h data

/-- The same ordered list supplies both the map and the contents.
Every header occupies one slot, independently of its external file size. -/
theorem table {decode b fs base whole mode slots}
    (ok : indexedMembers b fs base whole mode decode = .ok slots) :
    ∃ d, directory b whole = .ok d ∧
      d.start + slots.length*60 = b.size ∧
      (∀ es, d.index = some es → es = Ar.expected slots) ∧
      ∀ i m, slots[i]? = some m →
        m.offset = d.start + i*60 ∧ Physical b fs whole i m.data ∧
        ∃ u, decode (base+i) m.data mode = .ok u ∧
          m.object = Ar.published mode u.object := by
  obtain ⟨d,dir,more⟩ := bind_read ok
  obtain ⟨ps,offsets,more⟩ := bind_read more
  obtain ⟨ms,read,more⟩ := bind_read more
  obtain ⟨_,valid,last⟩ := bind_read more
  cases last
  obtain ⟨_,extent,eq⟩ := bind_read offsets
  cases eq
  have bounds := checked extent
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at bounds
  obtain ⟨len,rows⟩ := read_slots read
  rw [List.length_map,List.length_range] at len
  refine ⟨d,dir,by omega,?_,?_⟩
  · intro es indexed
    simpa [indexed] using checked valid
  intro i m slot
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  obtain ⟨x,atRow,memberOk⟩ := rows i (d.start+i*60)
    (by simp [show i < (b.size-d.start)/60 by omega])
  rw [slot] at atRow
  cases atRow
  obtain ⟨h,head,more⟩ := bind_read memberOk
  obtain ⟨data,external,more⟩ := bind_read more
  obtain ⟨u,unit,last⟩ := bind_read more
  cases last
  exact ⟨rfl,⟨d,h,dir,by omega,head,external_file external⟩,
    u,by simpa using unit,rfl⟩

theorem providers {decode b fs base whole mode files} (ok : members b fs base whole mode decode = .ok files) :
    ∃ d ms, directory b whole = .ok d ∧ files = ms.map Ar.Member.data ∧
      d.start + files.length*60 = b.size ∧
      (∀ es, d.index = some es → es = Ar.expected ms) ∧
      ∀ i m, ms[i]? = some m →
        m.offset = d.start + i*60 ∧ Physical b fs whole i m.data ∧
        ∃ u, decode (base+i) m.data mode = .ok u ∧
          m.object = Ar.published mode u.object := by
  obtain ⟨ms,read,last⟩ := bind_read ok
  cases last
  obtain ⟨d,dir,len,index,physical⟩ := table read
  exact ⟨d,ms,dir,rfl,by simpa using len,index,physical⟩

theorem occurrence {decode b fs base whole mode files i data}
    (ok : members b fs base whole mode decode = .ok files) (slot : files[i]? = some data) :
    Physical b fs whole i data ∧ ∃ u, decode (base+i) data mode = .ok u := by
  obtain ⟨_,ms,_,rfl,_,_,rows⟩ := providers ok
  rw [List.getElem?_map] at slot
  obtain ⟨m,atRow,rfl⟩ := Option.map_eq_some_iff.mp slot
  obtain ⟨_,whereFrom,u,unit,_⟩ := rows i m atRow
  exact ⟨whereFrom,u,unit⟩

end LinkReference.Thin
