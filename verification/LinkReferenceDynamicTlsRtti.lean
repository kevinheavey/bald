import LinkReferenceDynamicRttiPath
import LinkReferenceDynamicTlsLanguageProofs

/-! A loaded class graph in the presence of TLS writes. Use the ordinary
runtime's RELATIVE rule at the chosen load bias for all local pointers.
Imported function and object addresses remain external. -/
namespace LinkReference.Dynamic.TlsStartup
open Relr.Elf (number peek)
open Relr.Dynamic.Runtime (Call Config Modules Record word)
open TlsUse (requests)
open TlsUse.Runtime (Trace)

variable {x : Image} {b : ByteArray} {c : Certificate x b} {cfg : Config}

/-- Only the relative relocations are needed to traverse a base graph. -/
def Rebased (t : Trace c.tls cfg) (bias : Nat) :=
  ∀ p v, Record.mk p 8 0 v false ∈ requests x.consumer →
    t.other ⟨p,8,0,v,false⟩ = .data (word (bias+v))

theorem rebased (t : Trace c.tls cfg) (o : Relr.Dynamic.Mixed.Image)
    {os : List Relr.Dynamic.Mixed.Image} {mods : Modules}
    (abi : ∀ r ∈ requests x.consumer, r.kind = 8 →
      Relr.Dynamic.Runtime.lower cfg os mods o r = .ok (t.other r)) :
    Rebased t o.src.bias := by
  intro p v present
  have rule := abi _ present rfl
  have lower : Relr.Dynamic.Runtime.lower cfg os mods o ⟨p,8,0,v,false⟩ =
      .ok (.data (word ((o.src.bias+v) % 2^64))) := rfl
  rw [lower] at rule
  simpa only [word,Nat.mod_mod] using (Except.ok.inj rule).symm

theorem loaded (t : Trace c.tls cfg) (h : List Call) {bias : Nat} (abi : Rebased t bias) :
    Rtti.Loaded x.classes (pointers x.consumer c.tls.obj b.size) (t.mem h) bias := by
  refine Rtti.loaded c.language.2.1 ?_ ?_
  · intro p v row
    have eq : peek 8 (t.mem h) p = number b p 8 :=
      congrArg Relr.value (TlsUse.unchanged c.tls t.schedule h row.2)
    have value : number c.tls.obj.src.bytes p 8 = v := row.1
    rw [TlsUse.source c.tls] at value
    exact eq.trans value
  · intro p v row
    exact ordinaryWord (q := ⟨p,8,0,v,false⟩) t h row rfl (abi p v row)

/-- The LSDA field, relocated catch pointer and every intermediate
base pointer come from the very memory used by the TLS instructions. -/
theorem handlerPath (t : Trace c.tls cfg) (h : List Call) {bias : Nat} (abi : Rebased t bias)
    {e : Exceptions.Expected} (has : e ∈ x.exceptions) {r : Exceptions.Placed}
    (member : r ∈ e.records) {a : Exceptions.TypeEntry} (typed : a ∈ r.types)
    (user : Cxx.imported a.name = false) {d z : Rtti.Entry} {hops n}
    (path : Rtti.Path x.classes d hops z n) (matchName : z.name = a.name) :
    let m := t.mem h
    let site := Relr.Dynamic.PltX86.rip (bias+r.typeField a) (peek 4 m (r.typeField a))
    Rtti.adjust m bias (peek 8 m (site-bias)) hops ((bias+d.address) % 2^64) = some n := by
  obtain ⟨field,target⟩ := handler t h has member typed bias
  simp only [user,Bool.false_eq_true,ite_false] at target
  obtain ⟨base,mem,name,ptr,atSlot⟩ := target
  have g := loaded t h abi
  have same := g.address mem path.live.2 (name.trans matchName.symm)
  have addr := atSlot (abi _ _ ptr)
  rw [same] at addr
  dsimp only
  rw [field,Nat.add_sub_cancel_left,addr]
  exact g.basePath path

end LinkReference.Dynamic.TlsStartup
