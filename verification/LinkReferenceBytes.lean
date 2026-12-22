import LinkReferenceRows
import LinkReferenceRuntime

/-! Every byte in the memory image of a retained section comes from an
input byte, a specific RELA field or NOBITS zero initialization. -/
namespace LinkReference
open LinkPlan LinkObjects LinkLayout Relr.Elf Relr.Elf.Objects Relr.Mapping
set_option maxRecDepth 4096

variable {j : Job} {l : Layout} {out : ByteArray}

def ReadsFields (j : Job) (l : Layout) (out : ByteArray) :=
  ∀ a ∈ sites j.source (oracle j.source.input),
    let f := place l (oracle j.source.input) a
    memory out f.place f.width = f.write.bytes.map some

theorem fieldByte_of_load {a : Site} (load : ReadsFields j l out)
    (site : a ∈ sites j.source (oracle j.source.input)) {i : Nat}
    (hit : coversByte a i) :
    let f := place l (oracle j.source.input) a
    ∃ v, loadedByte (segments out) (bytes out) ((atId l a.owner).address + i) = some v ∧
      f.write.bytes[i - a.offset]? = some v := by
  intro f
  have span : a.offset ≤ i ∧ i < a.offset + f.width := of_decide_eq_true hit
  have lt : i - a.offset < f.width := by omega
  have fits : i - a.offset < f.write.bytes.length := by rw [Field.length]; exact lt
  have pos : (atId l a.owner).address + i = f.place + (i - a.offset) := by
    change _ = (atId l a.owner).address + a.offset + _
    omega
  rw [pos]
  refine ⟨_,?_,List.getElem?_eq_getElem fits⟩
  have m : memory out f.place f.width = f.write.bytes.map some := load a site
  have len : i - a.offset < (memory out f.place f.width).length := by simp [memory,lt]
  exact (by simpa only [memory,List.getElem_map,List.getElem_range] using
    List.getElem_of_eq m len)

theorem fieldByte {a : Site} (ok : Implements j l out) (scope : Supported j)
    (site : a ∈ sites j.source (oracle j.source.input)) {i : Nat}
    (hit : coversByte a i) :
    let f := place l (oracle j.source.input) a
    ∃ v, loadedByte (segments out) (bytes out) ((atId l a.owner).address + i) = some v ∧
      f.write.bytes[i - a.offset]? = some v :=
  fieldByte_of_load (fun _ m => (loaded ok scope m).2) site hit

theorem literalByte (b : ByteArray) (s : Section) (id i : Nat)
    (inside : s.start+i < b.size) :
    (place l (oracle j.source.input) (literal b s id i)).write.bytes = [bytes b (s.start+i)] := by
  have lt : bytes b (s.start+i) < 256 := by
    simp only [bytes,dite_eq_left inside]
    exact UInt8.toNat_lt _
  simp [literal,place,Field.write,Field.expression,Field.base,Field.width,
    Kind.form,Form.width,Form.bits,Relr.FileHistory.word,Relr.order,Relr.octets]
  omega

/-- On ordinary initialized sections the ordered RELA fields determine
which bytes to replace. An uncovered byte must equal its input byte. -/
def Initialized (j : Job) (l : Layout) (out : ByteArray) (p : Part)
    (idx : Nat) (b : ByteArray) (f : FileInfo) (s : Section) :=
  LinkArrays.initialized s.kind ∧ s.start + s.size ≤ b.size ∧
  ∃ rs, Rows idx b f s p.block.id rs ∧
    (∀ a ∈ rs, a ∈ sites j.source (oracle j.source.input)) ∧
    ∀ i < p.size, ∃ v,
      loadedByte (segments out) (bytes out) ((atId l p.block.id).address+i) = some v ∧
      match rs.find? (fun a => coversByte a i) with
      | none => v = bytes b (s.start+i)
      | some a =>
        let field := place l (oracle j.source.input) a
        field.write.bytes[i - a.offset]? = some v

theorem initialized_of_load {inputs p idx b f s} (load : ReadsFields j l out)
    (live : p.block ∈ kept j.source (oracle j.source.input))
    (src : Origin inputs p idx b f s) (init : p.zeroFill = false) :
    Initialized j l out p idx b f s := by
  obtain ⟨kind,extent,rs,fill,rows⟩ := exact_rows src init
  have all (a : Site) (m : a ∈ rs) : a ∈ sites j.source (oracle j.source.input) := by
    refine List.mem_flatMap.mpr ⟨p.block,live,?_⟩
    rw [fill]
    exact List.mem_append_left _ m
  refine ⟨kind,extent,rs,rows,all,?_⟩
  intro i hi
  have inside : i < s.size := by rw [← src.2.2.2.2.1]; exact hi
  cases h : rs.find? (fun a => coversByte a i) with
  | some a =>
    have mem := List.mem_of_find?_eq_some h
    obtain ⟨_,_,record⟩ := rows.record mem
    have owner := record.owner
    have hit := List.find?_some h
    obtain ⟨v,read,byte⟩ := fieldByte_of_load load (all a mem) hit
    rw [owner] at read
    exact ⟨v,read,byte⟩
  | none =>
    have missing : (rs.any fun a => coversByte a i) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨a,m,hit⟩ := List.any_eq_true.mp yes
      exact List.find?_eq_none.mp h a m hit
    let a := literal b s p.block.id i
    have site : a ∈ sites j.source (oracle j.source.input) := by
      refine List.mem_flatMap.mpr ⟨p.block,live,?_⟩
      rw [fill]
      exact List.mem_append_right _ (List.mem_map.mpr
        ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr inside,by simp [missing]⟩,rfl⟩)
    have hit : coversByte a i := by
      simp [coversByte,a,literal,Kind.form,Form.width]
    obtain ⟨v,read,byte⟩ := fieldByte_of_load load site hit
    rw [show a = literal b s p.block.id i from rfl,literalByte b s _ i (by omega)] at byte
    exact ⟨v,read,by simpa [a,literal] using byte.symm⟩

theorem initialized {inputs p idx b f s} (ok : Implements j l out) (scope : Supported j)
    (live : p.block ∈ kept j.source (oracle j.source.input))
    (src : Origin inputs p idx b f s) (init : p.zeroFill = false) :
    Initialized j l out p idx b f s :=
  initialized_of_load (fun _ m => (loaded ok scope m).2) live src init

def ZeroStorage (l : Layout) (out : ByteArray) (p : Part) :=
  ∀ i < p.size,
    let addr := (atId l p.block.id).address + i
    offsetOf (segments out) addr = none ∧ loadedByte (segments out) (bytes out) addr = some 0

def Payload (r : Request) (j : Job) (l : Layout) (out : ByteArray) : Prop :=
  ∃ ms, r.members = .ok ms ∧ j.parts.map Part.block = kept j.source (oracle j.source.input) ∧
    Accounted (r.regular ++ ms) j ∧
    ∀ p ∈ j.parts, (Allocated j p ∧ ZeroStorage l out p) ∨
      ∃ idx b f s, Origin (r.regular ++ ms) p idx b f s ∧
      if p.zeroFill then
        s.kind = 8 ∧ ZeroStorage l out p
      else Initialized j l out p idx b f s

theorem payload {r : Request} (read : prepare r = .ok j)
    (ok : Implements j l out) : Payload r j l out := by
  obtain ⟨ms,archive,plan,complete,origin⟩ := prepared read
  refine ⟨ms,archive,plan,complete,?_⟩
  intro p m
  rcases origin p m with common | ⟨idx,b,f,s,src⟩
  · refine .inl ⟨common,fun _ hi => zero_loaded ok m ?_ hi⟩
    obtain ⟨_,_,rfl⟩ := common
    rfl
  right
  refine ⟨idx,b,f,s,src,?_⟩
  split
  · rename_i z
    exact ⟨by simpa [z] using src.2.2.2.2.2.2.1,fun _ hi => zero_loaded ok m z hi⟩
  · rename_i h
    have live : p.block ∈ kept j.source (oracle j.source.input) := by
      rw [← plan]
      exact List.mem_map_of_mem m
    exact initialized ok (supported read) live src (Bool.eq_false_iff.mpr h)

theorem link_payload {r : Request} (built : link r = .ok out) :
    ∃ j, prepare r = .ok j ∧ Payload r j (layout j) out := by
  obtain ⟨j,h,ok⟩ := linked built
  exact ⟨j,h,payload h ok⟩

theorem audit_payload {r : Request} (read : prepare r = .ok j)
    (ok : auditImage j out = .ok l) : Payload r j l out :=
  payload read ((auditImage_iff ..).mp ok).2

end LinkReference
