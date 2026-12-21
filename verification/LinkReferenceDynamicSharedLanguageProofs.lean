import LinkReferenceDynamicSharedLanguage
import LinkReferenceDynamicTlsRtti

/-! The shared image has no process entry. Its frame index, CIE
backlinks and LSDA bytes use the same dispatch and exceptionTable
theorems as a PIE. The type word can be preempted independently. -/
namespace LinkReference.Dynamic.SharedLanguage
open Relr.Elf (peek number)
open Relr.Dynamic.Runtime (Config Call Record word)
open TlsUse (requests)
open TlsUse.Runtime (Trace)

variable {x : TlsStartup.Image} {b : ByteArray} {c : TlsStartup.Certificate x b true}
  {cfg : Config}

/-- Excluding a library's relocation from application lookup requires
an actual undefined ABI row, including its type and provider version. -/
theorem external {y : TlsUse.Image} {o : Relr.Dynamic.Mixed.Image} {i : Nat}
    (ok : TlsUse.Dependencies.external y o i) :
    ∃ s a, o.raw[i]? = some s ∧ s.shndx = 0 ∧ s.visibility = 0 ∧ s.value = 0 ∧ a ∈ y.abi ∧
      a.name = s.name ∧ s.info = 0x10+a.kind ∧ a.provider ∈ o.dir.needed ∧
      o.ver.entries[i]? = some (a.version.map fun v => ⟨v,false,some a.provider⟩) := by
  unfold TlsUse.Dependencies.external at ok
  cases h : o.raw[i]? with
  | none => simp [h] at ok
  | some s =>
    simp only [h,Option.any_some,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,
      List.contains_iff_mem] at ok
    obtain ⟨⟨⟨undef,vis⟩,val⟩,a,mem,⟨⟨name,ty⟩,dep⟩,ver⟩ := ok
    exact ⟨s,a,rfl,undef,vis,val,mem,name,ty,dep,ver⟩

theorem linked (ok : link x = .ok b) :
    x.consumer.layout.Present b ∧ ∃ cert, audit x b = .ok cert ∧
      x.consumer.job.startup = none ∧ number b 24 8 = 0 ∧
      (cert.tls.obj.dir.ss.any (·.kind == 3)) = false := by
  unfold link at ok
  split at ok
  · rename_i image made
    obtain ⟨cert,read,ok⟩ := LinkObjects.bind_read ok
    cases ok
    obtain ⟨empty,_,_,pc,interp⟩ := cert.installed.1
    exact ⟨built made,cert,read,empty,pc,interp⟩
  · contradiction

/-- Follow a catch field to the weak definition's symbolic relocation
or a locally bound pointer. For a symbolic relocation this works for
every ABI address, including an overriding definition in the caller. -/
theorem handler (t : Trace c.tls cfg) (calls : List Call) (bias : Nat)
    {e : Exceptions.Expected} (has : e ∈ x.exceptions) {r : Exceptions.Placed}
    (member : r ∈ e.records) {a : Exceptions.TypeEntry} (typed : a ∈ r.types)
    (user : Cxx.imported a.name = false) :
    let mem := t.mem calls
    Relr.Dynamic.PltX86.rip (bias+r.typeField a) (peek 4 mem (r.typeField a)) = bias+a.slot ∧
    ∃ d ∈ x.classes, d.name = a.name ∧
      (Record.mk a.slot 8 0 d.address false ∈ requests x.consumer ∨
        ∃ i s, c.tls.obj.raw[i]? = some s ∧ s.info = 0x21 ∧ s.shndx ≠ 0 ∧ s.visibility = 0 ∧
          s.value = d.address ∧ Record.mk a.slot 1 i 0 false ∈ requests x.consumer ∧
          ∀ v, t.other ⟨a.slot,1,i,0,false⟩ = .data (word v) →
            peek 8 mem a.slot = v % 2^64) := by
  obtain ⟨_,⟨_,_,_,rows⟩,_,safe⟩ := c.language.1 e has
  obtain ⟨_,_,_,_,_,types,_⟩ := rows r member
  obtain ⟨_,_,fit,disp,_,target⟩ := types a typed
  have live : peek 4 (t.mem calls) (r.typeField a) = number b (r.typeField a) 4 :=
    congrArg Relr.value (TlsUse.unchanged c.tls t.schedule calls ((safe r member).2.2 a typed))
  simp only [user,Bool.false_eq_true,ite_false] at target
  obtain ⟨d,hd,name,localOrWeak⟩ := target
  refine ⟨by rw [live,disp]; exact Relr.Dynamic.PltX86.displacement fit bias,d,hd,name,?_⟩
  rcases localOrWeak with localRow|⟨⟨i,s⟩,hs,info,sec,vis,value,_,row⟩
  · exact Or.inl localRow
  exact Or.inr ⟨i,s,List.mk_mem_indexed_iff_getElem?.mp hs,info,sec,vis,value,row,
    fun _ eq => TlsStartup.ordinaryWord (q := ⟨a.slot,1,i,0,false⟩) t calls row rfl eq⟩

/-- For local winners in the dynamic lookup scope, both encodings
recover the same descriptor graph at any load bias. -/
theorem loaded (t : Trace c.tls cfg) (calls : List Call) (bias : Nat)
    (localRows : ∀ p v, Record.mk p 8 0 v false ∈ requests x.consumer →
      t.other ⟨p,8,0,v,false⟩ = .data (word (bias+v)))
    (weakRows : ∀ i s, (i,s) ∈ c.tls.obj.raw.indexed → s.info = 0x21 → s.shndx ≠ 0 →
      ∀ p, Record.mk p 1 i 0 false ∈ requests x.consumer →
      t.other ⟨p,1,i,0,false⟩ = .data (word (bias+s.value))) :
    Rtti.Loaded x.classes (TlsStartup.pointers x.consumer c.tls.obj b.size true) (t.mem calls) bias := by
  refine Rtti.loaded c.language.2.1 ?_ ?_
  · intro p v row
    have eq : peek 8 (t.mem calls) p = number b p 8 :=
      congrArg Relr.value (TlsUse.unchanged c.tls t.schedule calls row.2)
    have value : number c.tls.obj.src.bytes p 8 = v := row.1
    rw [TlsUse.source c.tls] at value
    exact eq.trans value
  intro p v row
  rcases row with localRow|⟨⟨i,s⟩,hs,info,sec,_,value,_,req⟩
  · exact TlsStartup.ordinaryWord (q := ⟨p,8,0,v,false⟩) t calls localRow rfl (localRows p v localRow)
  change s.value = v at value
  rw [← value]
  exact TlsStartup.ordinaryWord (q := ⟨p,1,i,0,false⟩) t calls req rfl
    (weakRows i s hs info sec p req)

end LinkReference.Dynamic.SharedLanguage
