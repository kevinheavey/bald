import LinkReferenceDynamicTlsMemory

/-! A shared object may use ordinary bindings, imported TLS, and its own
module. Each local access reaches its own private tuple, through
either resolver convention. -/
namespace LinkReference.Dynamic.TlsLocal
open Relr.Elf Relr.Elf.Objects Relr.Dynamic.PltX86
open Relr.Dynamic.Runtime (Record records Config Modules lower word)
open Relr.Dynamic.Tls (Block dtpmod dtpoff gd template)
open TlsUse (Image requests loader resolverName indexOf viaGot)

variable {x : Image} {b : ByteArray} {u : Access}

/-- The exact input rows include the call kind, offset and addend.
Only the LD form changes size for an indirect call. -/
theorem input_exact {f : FileInfo} {gs : List Batch.Group} {text : Section}
    {locate : Objects.Symbol → Except String Location} {rs : List Record}
    {helper : Nat} {us : List Access} (ok : accesses b f gs text locate rs helper = .ok us) :
    rs = us.flatMap (·.input helper) ∧
    us.Pairwise (fun a b => a.stop ≤ b.start ∨ b.stop ≤ a.start) := by
  unfold accesses at ok
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,paired,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,disjoint,ok⟩ := LinkObjects.bind_read ok
  cases ok
  exact ⟨beq_iff_eq.mp (LinkObjects.checked paired),of_decide_eq_true (LinkObjects.checked disjoint)⟩

theorem linked (ok : TlsUse.link x = .ok b) (active : x.localSites.isEmpty = false) :
    x.layout.Present b ∧ ∃ c, TlsUse.audit x b = .ok c ∧
      records c.obj = .ok (requests x) ∧
      c.obj.dir.ss.filter (·.kind == 7) = [segment c.obj] ∧
      (segment c.obj).vaddr = tlsBase x.layout.spots := by
  obtain ⟨present,c,checked,rows⟩ := TlsUse.linked ok
  obtain ⟨unique,base,_⟩ := c.privateTls active
  exact ⟨present,c,checked,rows,unique,base⟩

theorem active (hu : u ∈ x.localSites) : x.localSites.isEmpty = false := by
  simp [List.ne_nil_of_mem hu]

theorem installed (c : TlsUse.Certificate x b) (hu : u ∈ x.localSites) :
    u.Installed x c.obj b :=
  (c.privateTls (active hu)).2.2.2.2.2.2 u hu

theorem moduleRow (hu : u ∈ x.localSites) :
    Record.mk (tuple x u) 16 0 0 false ∈ requests x := by
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  simp only [TlsUse.moduleRows,TlsUse.privateSlots,List.map_map,List.mem_map,
    List.mem_eraseDups,Function.comp_apply,TlsUse.row,tuple]
  exact ⟨_,⟨u,hu,rfl⟩,rfl⟩

/-- Every use reaches the local module tuple and the same versioned
service. The second word is a private GD offset or zero for LD.
Other TLS and ordinary relocations
do not touch that word. -/
theorem resolver (c : TlsUse.Certificate x b) (hu : u ∈ x.localSites) (lookup : u.lookup = true)
    (bias : Nat) :
    let m := x.layout.spots
    let i := indexOf x.job.imports resolverName
    let p := addr m ".text" + u.field
    rip (bias+(p+4)) (number b p 4) = bias+tuple x u ∧
    number b (tuple x u+8) 8 = u.value m ∧
    c.obj.raw[i]? = some ⟨resolverName,0x12,0,0,0⟩ ∧
    c.obj.ver.entries[i]? = some (some ⟨ascii "GLIBC_2.3",false,some loader⟩) ∧
    ∃ rs, records c.obj = .ok rs ∧ Record.mk (tuple x u) 16 0 0 false ∈ rs := by
  have h := (installed c hu).2
  simp only [lookup,ite_true] at h
  obtain ⟨_,fit,lea,value,_⟩ := h
  obtain ⟨_,_,_,_,sym,ver,_⟩ := c.privateTls (active hu)
  exact ⟨by rw [lea]; exact displacement fit bias,value,sym,ver,requests x,c.relocated,moduleRow hu⟩

theorem directCall (c : TlsUse.Certificate x b) (hu : u ∈ x.localSites) (lookup : u.lookup = true)
    (direct : viaGot u.callKind = false) (bias : Nat) :
    let m := x.layout.spots
    let i := indexOf x.job.imports resolverName
    let k := x.job.jumps.idxOf i
    let p := addr m ".text" + u.callField
    bytes b (p-1) = 0xe8 ∧
    rip (bias+(p+4)) (number b p 4) = bias+entryPC (bases m) k x.job.ibt ∧
    Record.mk (slot (bases m) k) 7 i 0 true ∈ requests x := by
  have h := (installed c hu).2
  simp only [lookup,direct,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨_,_,_,_,_,op,member⟩ := h
  obtain ⟨call,row⟩ := TlsUse.pltTarget c member bias
  refine ⟨op,?_,row⟩
  exact call

theorem indirectCall (c : TlsUse.Certificate x b) (hu : u ∈ x.localSites) (lookup : u.lookup = true)
    (got : viaGot u.callKind) (bias : Nat) :
    let m := x.layout.spots
    let i := indexOf x.job.imports resolverName
    let p := addr m ".text" + u.callField
    let site := x.job.fixups.target m (u.indirect i)
    GotOperand.call.Intact b p ∧ rip (bias+(p+4)) (number b p 4) = bias+site ∧
    site+8 ≤ tuple x u ∧ Record.mk site 6 i 0 false ∈ requests x := by
  have h := (installed c hu).2
  simp only [lookup,got,ite_true] at h
  obtain ⟨_,_,_,_,_,_,_,member⟩ := h
  obtain ⟨op,call,bound,row⟩ := TlsUse.gotTarget c member bias
  exact ⟨op,call,Nat.le_trans bound (by unfold tuple TlsUse.privateOffset TlsUse.moduleOffset; omega),row⟩

/-- The DTPMOD64 row with symbol zero uses this object's own module
number independently of symbol lookup or earlier definitions. -/
theorem moduleId (c : TlsUse.Certificate x b) (hu : u ∈ x.localSites)
    (cfg : Config) (os : List Relr.Dynamic.Mixed.Image)
    {mods : Modules} {w : Block} (found : mods.lookup c.obj.dir.soname = some w) :
    ∃ rs, records c.obj = .ok rs ∧ ∃ r ∈ rs, r.offset = tuple x u ∧
      lower cfg os mods c.obj r = .ok (.data (word (dtpmod w))) := by
  refine ⟨requests x,c.relocated,_,moduleRow hu,rfl,?_⟩
  simp [lower,Relr.Dynamic.Runtime.recipe,Relr.Dynamic.Runtime.tlsAction,need,found]
  rfl

theorem address (c : TlsUse.Certificate x b) (hu : u ∈ x.localSites) (lookup : u.lookup = false)
    {xs : List Block} {w : Block} (ok : Relr.Dynamic.Tls.layout xs) (hw : w ∈ xs)
    (init : w.init = template b (segment c.obj)) :
    let m := x.layout.spots
    let off := number b (addr m ".text"+u.field) 4
    off = u.offset m ∧ w.init[off]? = some u.initial ∧
    (gd xs w.tp (dtpmod w) 0).map (·+off) =
      some (w.base+u.offset m) := by
  have h := (installed c hu).2
  simp only [lookup,Bool.false_eq_true,ite_false] at h
  obtain ⟨field,_,small,initial⟩ := h
  obtain ⟨_,_,size,_⟩ := c.privateTls (active hu)
  have len : w.init.length = (segment c.obj).memsz := by
    rw [init,Relr.Dynamic.Tls.template_size size]
  have base := (Relr.Dynamic.Tls.addresses ok hw 0 0 0 (by simp [dtpoff,len]; omega)).1
  simp only [field]
  refine ⟨trivial,?_,?_⟩
  · rw [init,Relr.Dynamic.Tls.template_exact b _ _ small,initial]
  · simp [dtpoff] at base
    rw [base]
    rfl

theorem initialized (c : TlsUse.Certificate x b) (hu : u ∈ x.localSites) (lookup : u.lookup = false)
    {xs : List Block} {w : Block} (ok : Relr.Dynamic.Tls.layout xs) (hw : w ∈ xs)
    (init : w.init = template b (segment c.obj)) (mem : Relr.Store.File) :
    let m := x.layout.spots
    let off := number b (addr m ".text"+u.field) 4
    (gd xs w.tp (dtpmod w) 0).map
      (fun base => Relr.Dynamic.Tls.initialMemory mem xs (base+off)) = some u.initial := by
  obtain ⟨field,byte,location⟩ := address c hu lookup ok hw init
  rw [field,← Relr.Dynamic.Tls.initialized ok hw mem] at byte
  obtain ⟨_,value⟩ := List.getElem?_eq_some_iff.mp byte
  rw [Relr.Store.read_at] at value
  have read := congrArg (Option.map (Relr.Dynamic.Tls.initialMemory mem xs)) location
  rw [Option.map_map,Option.map_some,value] at read
  exact read

end LinkReference.Dynamic.TlsLocal
