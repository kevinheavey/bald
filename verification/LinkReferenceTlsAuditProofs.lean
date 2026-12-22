import LinkReferenceFrameAudit
import LinkReferenceBytes
import DynTlsLayout

/-! Recover local-exec access in an independently linked static image.
Each certificate has its own template and per-variable offsets. -/
namespace LinkReference.Tls.Audit
open LinkObjects LinkPlan LinkLayout LinkResolve Relr.Elf Relr.Dynamic.TlsLayout
open Frames.Audit (Certificate)

variable {x : Frames.Audit.Input} {b : ByteArray} {p : Part} {a : Site} {h : Mir.Header}

/-- The live input site before subtraction of the candidate TP. -/
def Uses (j : Job) (ps : List Part) (a : Site) :=
  ∃ q ∈ ps, belongs j.source q.block ∧ a ∈ q.block.sites

private theorem lowered {j : Job} {ps : List Part} (u : Uses j ps a) (tpl : Template) :
    lower (lookup j.source.input) (pointer tpl) a ∈
      sites (withParts j ps tpl).source (oracle j.source.input) := by
  obtain ⟨q,m,chosen,site⟩ := u
  apply List.mem_flatMap.mpr
  refine ⟨lowerBlock (lookup j.source.input) (pointer tpl) q.block, ?_,List.mem_map_of_mem site⟩
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_map_of_mem m,chosen⟩,rfl⟩

/-- A TLS load address comes from the script replayed against the
observed program table, or from the VMA for a default template. -/
theorem physical (c : Certificate x b) (block : c.block = some h) :
    (Frames.Audit.Script.tlsLoad x.reserved c.regions b).getD h.vaddr = h.paddr := by
  have ok := c.template
  rw [block] at ok
  exact ok.2.1

theorem alignment (c : Certificate x b) (block : c.block = some h) :
    h.align = max (Frames.Audit.Script.tlsAlignment x.reserved c.regions b)
      ((x.tls.map (fun p => max 1 p.alignment)).foldl max 1) := by
  have ok := c.template
  rw [block] at ok
  exact ok.2.2.2.2.1

/-- The PT_TLS inspected by the audit uniquely determines the smallest
aligned TP beyond all contributions, even if the start is unaligned. -/
theorem envelope (c : Certificate x b) (block : c.block = some h) :
    headerRows b = [(4,h)] ∧ h.filesz ≤ h.memsz ∧ Extent h c.layout x.tls ∧
    h.vaddr+h.memsz ≤ Mir.threadPointer h ∧ Mir.threadPointer h % h.align = 0 ∧
    ∀ y, h.vaddr+h.memsz ≤ y → y % h.align = 0 → Mir.threadPointer h ≤ y := by
  have ok := c.template
  rw [block] at ok
  obtain ⟨row,_,_,pow,_,size,width,_,_,extent⟩ := ok
  obtain ⟨low,_,aligned,_,least⟩ := placement h pow width
  exact ⟨row,size,extent,low,aligned,least⟩

theorem template_byte (c : Certificate x b) (block : c.block = some h)
    (part : p ∈ x.tls) {i : Nat} (inside : i < p.size) :
    let pos := atId c.layout p.block.id
    (Relr.Dynamic.Tls.template b (segment h))[pos.address-h.vaddr+i]? =
      some (if p.zeroFill then 0 else bytes b (pos.file+i)) := by
  intro pos
  obtain ⟨_,_,_,lo,hi,span⟩ := (envelope c block).2.2.1.2.2.2.1 p part
  rw [Relr.Dynamic.Tls.template_exact b _ _ (by simp only [segment,pos]; omega)]
  cases z : p.zeroFill
  · rw [z,ite_eq_right (by decide)] at span
    have fit : pos.address-h.vaddr+i < (segment h).filesz := by simp only [pos,segment]; omega
    rw [ite_eq_left fit]
    simp only [segment,Bool.false_eq_true,ite_false,pos,span.2,Nat.add_assoc]
  · rw [z,ite_eq_left rfl] at span
    have fit : ¬pos.address-h.vaddr+i < (segment h).filesz := by simp only [pos,segment]; omega
    rw [ite_eq_right fit,ite_eq_left rfl]

/-- Read the actual mapped field. Sign extension for TPOFF32 and the
full-width TPOFF64 calculation both give the same address formula. -/
theorem local_exec (c : Certificate x b) (used : Uses x.job x.job.parts a)
    {d : Defn} (winner : a.key.bind (oracle x.job.source.input) = some d)
    (tls : d.kind = 6) (address : a.kind.isSize = false) (actual : Nat) :
    let j := code x.job c.block
    let f := place c.layout (oracle x.job.source.input)
      (lower (lookup x.job.source.input) (pointer c.block) a)
    memory b f.place f.width = f.write.bytes.map some ∧
    (LinkLayout.loaded (observed j.source c.layout b).image f + actual) % modulus =
      ((target c.layout d : Int) + a.addend + actual - pointer c.block) % modulus := by
  intro j f
  have live := lowered used c.block
  refine ⟨(LinkReference.loaded c.implements c.supported live).2,?_⟩
  have field : f ∈ (observed j.source c.layout b).image.fields := c.implements.2.field live
  rw [loaded_ok (image := (observed j.source c.layout b).image) c.implements.2.valid field]
  simp [f,lower,lookup_oracle,winner,tls,address,place,targetFor,signed64,modulus]
  split <;> omega

/-- A source byte whose initial value is independent of layout. The
general template_byte theorem also covers fields that need relocation. -/
def Initial (x : Frames.Audit.Input) (p : Part) (i v : Nat) : Prop :=
  if p.zeroFill then v = 0 else
    ∃ (src : ByteArray) (s : Objects.Section), s.start+i < src.size ∧
      Uses x.job x.tls (literal src s p.block.id i) ∧ v = bytes src (s.start+i)

theorem source_byte (c : Certificate x b) (block : c.block = some h)
    (part : p ∈ x.tls) {i v : Nat} (inside : i < p.size) (init : Initial x p i v) :
    (Relr.Dynamic.Tls.template b (segment h))[(atId c.layout p.block.id).address-h.vaddr+i]? =
      some v := by
  rw [template_byte c block part inside]
  unfold Initial at init
  split at init
  · rw [ite_eq_left (by assumption),init]
  · rename_i nz
    obtain ⟨src,s,bound,used,rfl⟩ := init
    have live : literal src s p.block.id i ∈ sites (withParts x.job x.tls c.block).source
        (oracle x.job.source.input) := lowered used c.block
    have read := c.fields.valid.2 _ (c.fields.field live)
    change Relr.Store.read (bytes b) ((atId c.layout p.block.id).file+i) 1 =
      (place c.layout (oracle x.job.source.input) (literal src s p.block.id i)).write.bytes at read
    rw [literalByte src s p.block.id i bound] at read
    simpa [Relr.Store.read,nz] using read

open Relr.Dynamic.Tls (Block.base initialMemory)

/-- Execute a local-exec access after installing any collection of
non-overlapping TLS blocks. Neither TP, the placement of the winning
section nor the position of the initializer has to match the linker. -/
theorem delivered (c : Certificate x b) (block : c.block = some h)
    (used : Uses x.job x.job.parts a) {d : Defn}
    (winner : a.key.bind (oracle x.job.source.input) = some d) (tls : d.kind = 6)
    (addr : a.kind.isSize = false) (part : p ∈ x.tls) (id : d.sectionId = p.block.id)
    {i v : Nat} (delta : (d.value : Int) + a.addend = i)
    (inside : i < p.size) (init : Initial x p i v)
    {bs : List Relr.Dynamic.Tls.Block} {t : Relr.Dynamic.Tls.Block}
    (ok : Relr.Dynamic.Tls.layout bs) (mem : t ∈ bs)
    (tpl : t.init = Relr.Dynamic.Tls.template b (segment h))
    (pos : t.delta = Mir.threadPointer h - h.vaddr) (m : Relr.Store.File) :
    let j := code x.job c.block
    let f := place c.layout (oracle x.job.source.input)
      (lower (lookup x.job.source.input) (pointer c.block) a)
    let value := LinkLayout.loaded (observed j.source c.layout b).image f
    initialMemory m bs ((value + t.tp) % modulus).toNat = v := by
  intro j f value
  have eq := (local_exec c used winner tls addr t.tp).2
  change (value + t.tp) % modulus = _ at eq
  rw [eq,target,id,block]
  have get := source_byte c block part inside init
  rw [← tpl,← Relr.Dynamic.Tls.initialized ok mem m] at get
  obtain ⟨lt,hit⟩ := List.getElem?_eq_some_iff.mp get
  rw [Relr.Store.read_at] at hit
  rw [Relr.Store.read_length] at lt
  obtain ⟨_,_,_,_,lo,_⟩ := (envelope c block).2.2.1.2.2.2.1 p part
  simp only [Relr.Dynamic.Tls.layout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨_,_,tp,room,len⟩ := (ok.2 t mem).1
  have index :
      (((↑((atId c.layout p.block.id).address+d.value) : Int) + a.addend + t.tp -
        pointer (some h)) % modulus).toNat =
      t.base + ((atId c.layout p.block.id).address-h.vaddr+i) := by
    simp only [Relr.Dynamic.Tls.Block.base,pointer,Option.map_some,Option.getD_some,modulus]
    omega
  rw [index,hit]

end LinkReference.Tls.Audit
