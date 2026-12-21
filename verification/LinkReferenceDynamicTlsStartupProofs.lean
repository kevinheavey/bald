import LinkReferenceDynamicTlsStartup
import LinkReferenceDynamicExecTlsProofs
import LinkReferenceDynamicTlsConsumerProofs

/-! The entry sequence and static offsets in a PIE survive a relocation
pass containing both ordinary 8-byte writes and 16-byte descriptors. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Dynamic.PltX86 LinkLayout

namespace TlsUse

theorem source {x : Image} {b : ByteArray} (c : Certificate x b) :
    c.obj.src = x.job.root b := by
  have h := c.decoded
  unfold Relr.Dynamic.Mixed.image at h
  obtain ⟨_,_,h⟩ := LinkObjects.bind_read h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := LinkObjects.bind_read h
  repeat' first | contradiction | split at h
  all_goals exact congrArg Relr.Dynamic.Mixed.Image.src (Except.ok.inj h).symm

/-- The relocation schedule is object-relative. It can choose any
ordering of the physical sites and must respect their widths. -/
def Schedule (x : Image) (cs : List Relr.Dynamic.Runtime.Cell) :=
  (cs.map fun c => (c.site,c.size)).Perm
    ((requests x).map fun r => (r.offset,width r))

def initial {x : Image} {b : ByteArray} (c : Certificate x b) :=
  Relr.Dynamic.memory c.obj.src c.obj.dir

end TlsUse

namespace TlsStartup

variable {x : Image} {b : ByteArray} {cs : List Relr.Dynamic.Runtime.Cell}

theorem linked (ok : link x = .ok b) :
    x.consumer.layout.Present b ∧ ∃ c, audit x b = .ok c ∧
      Relr.Dynamic.Runtime.records c.tls.obj = .ok (TlsUse.requests x.consumer) := by
  unfold link at ok
  split at ok
  · rename_i image made
    obtain ⟨c,read,ok⟩ := LinkObjects.bind_read ok
    cases ok
    exact ⟨built made,c,read,c.tls.relocated⟩
  · contradiction

/-- The first PLT entry belongs to glibc even in the presence of
additional GD calls into the dynamic loader. -/
theorem startup (c : Certificate x b) (bias : Nat) :
    let pc := number b 24 8
    let j := x.consumer.job
    let m := x.consumer.layout.spots
    rip (bias+(pc+Libc.mainPC)) (number b (pc+Libc.prologue.length) 4) = bias+x.main ∧
    c.tls.obj.raw[j.imports.length+1]? = some ⟨ascii "main",0x12,0,index m ".text",x.main⟩ ∧
    rip (bias+(pc+Libc.call.offset+4)) (number b (pc+Libc.call.offset) 4) =
      bias+entryPC (bases m) 0 false ∧
    j.jumps[0]? = some 1 ∧
    c.tls.obj.raw[1]? = some ⟨Libc.start.name,0x12,0,0,0⟩ ∧
    c.tls.obj.ver.entries[1]? = some (some ⟨ascii "GLIBC_2.34",false,some Libc.soname⟩) :=
  Libc.startupAt c.installed.1 c.tls.calls bias

theorem preserved (c : Certificate x b) (plan : TlsUse.Schedule x.consumer cs)
    (calls : List Relr.Dynamic.Runtime.Call) {p n : Nat} (ok : Safe x.consumer c.tls.obj b.size p n) :
    Relr.Store.read (Relr.Dynamic.Runtime.loaded (TlsUse.initial c.tls) cs calls) p n =
      Relr.Store.read (bytes b) p n := by
  have src : c.tls.obj.src.bytes = b := by rw [TlsUse.source c.tls]; rfl
  have loads := (Relr.Dynamic.header_sound c.tls.obj.directory).loads
  rw [src] at loads
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  have byte := (Relr.Mapping.loaded_range loads ok.1 (bytes b) i lt).2
  rw [Relr.Dynamic.Runtime.preserved]
  · simp [TlsUse.initial,Relr.Dynamic.memory,src,byte]
  intro cell hc
  obtain ⟨r,hr,e⟩ := List.mem_map.mp (plan.mem_iff.mp (List.mem_map_of_mem hc))
  have away := ok.2 r hr
  simp only [Prod.mk.injEq] at e
  omega

theorem field (c : Certificate x b) (plan : TlsUse.Schedule x.consumer cs)
    (calls : List Relr.Dynamic.Runtime.Call) {f : Field}
    (mem : f ∈ ExecTls.fields x.tls x.consumer.layout.spots (Libc.threadPointer x.consumer.layout)) :
    let actual := Relr.Dynamic.Runtime.loaded (TlsUse.initial c.tls) cs calls
    (f.kind.form.extend (peek f.width actual f.file) + f.base) % modulus =
      ((f.target : Int) + f.addend) % modulus := by
  obtain ⟨recorded,safe⟩ := c.installed.2.2.1 f mem
  have holds := LinkLayout.loaded_ok c.installed.2.1 recorded
  have eq := congrArg Relr.value (preserved c plan calls safe)
  unfold LinkLayout.loaded at holds
  intro actual
  change (f.kind.form.extend (Relr.value (Relr.Store.read actual f.file f.width)) + f.base) %
    modulus = _
  rw [eq]
  exact holds

/-- Local-exec and initial-exec accesses to a regular definition
agree on the TP-relative address, in the presence of imported TLS. -/
theorem localAddress (c : Certificate x b) (plan : TlsUse.Schedule x.consumer cs)
    (calls : List Relr.Dynamic.Runtime.Call) {r : ExecTls.Direct}
    (member : ExecTls.Use.direct r ∈ x.tls) (tp : Nat) :
    let m := x.consumer.layout.spots
    let f := r.field m (Libc.threadPointer x.consumer.layout)
    let mem := Relr.Dynamic.Runtime.loaded (TlsUse.initial c.tls) cs calls
    (f.kind.form.extend (peek f.width mem f.file) + tp) % modulus =
      ((tp : Int) + r.anchor.address m + r.addend - Libc.threadPointer x.consumer.layout) %
        modulus := by
  intro m f mem
  have fam : f ∈ ExecTls.fields x.tls m (Libc.threadPointer x.consumer.layout) :=
    List.mem_append_left _ (List.mem_map_of_mem member)
  have eq := field c plan calls fam
  have zero : f.base = 0 := by cases w : r.wide <;> simp [f,ExecTls.Direct.field,w,Field.base]
  have target : f.target = r.anchor.address m := rfl
  have addend : f.addend = signed64 (r.addend-Libc.threadPointer x.consumer.layout) := rfl
  simp only [zero,Int.add_zero,target,addend] at eq
  dsimp only [mem]
  unfold signed64 modulus at *
  split at eq <;> omega

theorem initialAddress (c : Certificate x b) (plan : TlsUse.Schedule x.consumer cs)
    (calls : List Relr.Dynamic.Runtime.Call) {r : ExecTls.Indirect}
    (member : ExecTls.Use.indirect r ∈ x.tls) (bias tp : Nat) :
    let m := x.consumer.layout.spots
    let p := addr m ".text"+r.offset
    let mem := Relr.Dynamic.Runtime.loaded (TlsUse.initial c.tls) cs calls
    let dest := ExecTls.slot x.tls m r.anchor
    Relr.Store.read mem (p-3) 3 = r.opcode ∧
    rip (bias+(p+4)) (peek 4 mem p) = bias+dest ∧
    ((peek 8 mem dest : Int) + tp) % modulus =
      ((tp : Int) + r.anchor.address m - Libc.threadPointer x.consumer.layout) % modulus := by
  intro m p mem dest
  obtain ⟨opcode,pre,reach,disp⟩ := c.installed.2.2.2 r (ExecTls.present member)
  let f := ExecTls.slotField x.tls m (Libc.threadPointer x.consumer.layout) r.anchor
  have fam : f ∈ ExecTls.fields x.tls m (Libc.threadPointer x.consumer.layout) :=
    List.mem_append_right _ (List.mem_map_of_mem (ExecTls.hasSlot member))
  have ins : r.field x.tls m ∈ ExecTls.fields x.tls m (Libc.threadPointer x.consumer.layout) :=
    List.mem_append_left _ (List.mem_map_of_mem member)
  have word : peek 4 mem p = number b p 4 :=
    congrArg Relr.value (preserved c plan calls (c.installed.2.2.1 _ ins).2)
  refine ⟨(preserved c plan calls pre).trans opcode,?_,?_⟩
  · rw [word,disp]
    exact displacement reach bias
  have eq := field c plan calls fam
  change ((peek 8 mem dest : Int) + 0) % modulus =
    ((r.anchor.address m : Int) + -(Libc.threadPointer x.consumer.layout : Int)) % modulus at eq
  unfold modulus at *
  omega

end TlsStartup
end LinkReference.Dynamic
