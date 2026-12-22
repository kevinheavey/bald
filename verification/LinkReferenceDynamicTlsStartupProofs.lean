import LinkReferenceDynamicTlsStartup
import LinkReferenceDynamicExecTlsProofs
import LinkReferenceDynamicTlsMemory

/-! The entry sequence and static offsets in a PIE survive a relocation
pass containing both ordinary 8-byte writes and 16-byte descriptors. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Dynamic.PltX86 LinkLayout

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
      bias+entryPC (bases m) 0 j.ibt ∧
    j.jumps[0]? = some 1 ∧
    c.tls.obj.raw[1]? = some ⟨Libc.start.name,0x12,0,0,0⟩ ∧
    c.tls.obj.ver.entries[1]? = some (some ⟨ascii "GLIBC_2.34",false,some Libc.soname⟩) :=
  Libc.startupAt c.installed.1 c.tls.calls bias

/-- The call's relocation names symbol one. In the cold state PLT0
passes the image cookie and ordinal zero to the resolver. In the hot
state this same entry jumps to the address cached by the loader. -/
theorem firstSlot (c : Certificate x b) (bias : Nat) (mem : Nat → Nat) (stack : List Nat) :
    let j := x.consumer.job
    let v := bases x.consumer.layout.spots
    let target := mem (bias+slot v 0)
    Relr.Store.read (bytes b) v.rel 24 = Relr.serialize 8 false [slot v 0,2^32+7,0] ∧
    dispatch (atFile v (bytes b) 0 j.ibt) bias (bias+entryPC v 0 j.ibt) j.ibt mem stack =
      if target == bias+landing v 0 j.ibt then
        some (mem (bias+v.got+16),mem (bias+v.got+8)::0::stack)
      else some (target,stack) := by
  have row := (startup c bias).2.2.2.1
  have h := c.tls.calls.1 (by intro h; simp [h] at row)
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.one_mul,Bool.false_eq_true,ite_false] using
    dispatch_exact h c.tls.calls.2.1 row bias mem stack

theorem field (c : Certificate x b) (plan : TlsUse.Schedule x.consumer cs)
    (calls : List Relr.Dynamic.Runtime.Call) {f : Field}
    (mem : f ∈ ExecTls.fields x.tls x.consumer.layout.spots (Libc.threadPointer x.consumer.layout)) :
    let actual := Relr.Dynamic.Runtime.loaded (TlsUse.initial c.tls) cs calls
    (f.kind.form.extend (peek f.width actual f.file) + f.base) % modulus =
      ((f.target : Int) + f.addend) % modulus := by
  obtain ⟨recorded,safe⟩ := c.installed.2.2.1 f mem
  have holds := LinkLayout.loaded_ok c.installed.2.1 recorded
  have eq := congrArg Relr.value (TlsUse.unchanged c.tls plan calls safe)
  rw [LinkLayout.loaded,ExecTls.decode_field mem] at holds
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
  obtain ⟨opcode,pre,reach,disp⟩ := c.installed.2.2.2.1 r (ExecTls.present member)
  let f := ExecTls.slotField x.tls m (Libc.threadPointer x.consumer.layout) r.anchor
  have fam : f ∈ ExecTls.fields x.tls m (Libc.threadPointer x.consumer.layout) :=
    List.mem_append_right _ (List.mem_map_of_mem (ExecTls.hasSlot member))
  have ins : r.field x.tls m ∈ ExecTls.fields x.tls m (Libc.threadPointer x.consumer.layout) :=
    List.mem_append_left _ (List.mem_map_of_mem member)
  have word : peek 4 mem p = number b p 4 :=
    congrArg Relr.value (TlsUse.unchanged c.tls plan calls (c.installed.2.2.1 _ ins).2)
  refine ⟨(TlsUse.unchanged c.tls plan calls pre).trans opcode,?_,?_⟩
  · rw [word,disp]
    exact displacement reach bias
  have eq := field c plan calls fam
  change ((peek 8 mem dest : Int) + 0) % modulus =
    ((r.anchor.address m : Int) + -(Libc.threadPointer x.consumer.layout : Int)) % modulus at eq
  unfold modulus at *
  omega

end TlsStartup
end LinkReference.Dynamic
