import LinkReferenceDynamicRuntimeBindings

/-! Compare private dependency records in either direction, including
the byte supplied from the file or the zero-filled tail. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application.PrivateTls
open Relr.Dynamic
open Relr.Dynamic.Runtime (Record)
open Crt (View)
open TlsLocal (segment)

def data (v : View) := Relr.Dynamic.Tls.template v.obj.src.bytes (segment v.obj)

theorem sameTemplate {l r : View} (h : Compatible l r) : data l = data r := by
  obtain ⟨_,_,size,file,init⟩ := h
  dsimp only [TlsUse.Public.self] at size file init
  unfold data Relr.Dynamic.Tls.template
  rw [init,size,file]

theorem sameByte {l r : View} {x y : Record} (h : Compatible l r)
    (e : SameTarget l r x y) :
    ∃ value, (data l)[offset l x]? = some value ∧ (data r)[offset r y]? = some value := by
  have a := Relr.Dynamic.Tls.template_exact l.obj.src.bytes (segment l.obj) (offset l x) e.2.2.2
  refine ⟨_,a,?_⟩
  rw [← sameTemplate h,← e.2.2.1]
  exact a

theorem sameUse {l r : View} {x y : Record} {u} (h : Compatible l r)
    (e : Corresponds l r x y) (caller : u ∈ uses l x) :
    ∃ z ∈ r.rows, u ∈ uses r z ∧ owns z = true ∧ offset l x = offset r z ∧
      ∃ value, (data l)[offset l x]? = some value ∧ (data r)[offset r z]? = some value := by
  obtain ⟨z,row,atSite,hit⟩ := e.2 u caller
  exact ⟨z,row,atSite,hit.1,hit.2.2.1,sameByte h hit⟩

theorem changedModel {l r : View} {x y : Record}
    (e : SameTarget l r x y) (changed : x.kind ≠ y.kind) :
    (x.kind = 18 ∨ y.kind = 18) ∧ Common l r x y :=
  e.2.1.resolve_left changed

/-- Without a common exported use, a model change has witnesses
in two independently decoded functions at the same startup position. -/
theorem callbackUse {l r : View} {x y : Record}
    (e : SameTarget l r x y) (changed : x.kind ≠ y.kind)
    (privateOnly : ¬ ∃ u ∈ uses l x, u ∈ uses r y) :
    ∃ f ∈ callbacks l, ∃ g ∈ callbacks r, f.tag = g.tag ∧ f.index = g.index ∧
      ∃ n, ∃ a b : Routines.Operation, a.Valid l f.pc n ∧ At l x f n a ∧
        b.Valid r g.pc n ∧ At r y g n b ∧ a.key = b.key := by
  obtain ⟨f,hf,g,hg,tag,idx,n,_,_,a,ha,first,b,hb,second,eq⟩ :=
    (changedModel e changed).2.resolve_left privateOnly
  exact ⟨f,hf,g,hg,tag,idx,n,a,b,of_decide_eq_true (List.mem_filter.mp ha).2,first,
    of_decide_eq_true (List.mem_filter.mp hb).2,second,eq⟩

private theorem physical {os : List Mixed.Image} {v : View} (member : v ∈ views os) :
    v.obj ∈ os ∧ Runtime.records v.obj = .ok v.rows := by
  obtain ⟨o,ho,h⟩ := List.mem_filterMap.mp member
  cases read : Runtime.records o with
  | error => simp [read,Except.toOption,guard] at h
  | ok rs =>
    simp [read,Except.toOption,guard] at h
    split at h <;> first | contradiction | skip
    split at h <;> first | contradiction | skip
    change some (View.mk o rs) = some v at h
    cases h
    exact ⟨ho,read⟩

def Preserved (a b : List Mixed.Image) :=
  ∀ l : View, l.obj ∈ a → Runtime.records l.obj = .ok l.rows →
    l.obj.dir.ss.any (·.kind == 7) = true →
    ∀ x ∈ l.rows, owns x = true →
      ∃ r : View, r.obj ∈ b ∧ Runtime.records r.obj = .ok r.rows ∧
        l.obj.dir.soname = r.obj.dir.soname ∧ Compatible l r ∧
        ∃ y ∈ r.rows, Corresponds l r x y ∧
          ∃ value, (data l)[offset l x]? = some value ∧ (data r)[offset r y]? = some value

theorem preserved {a b} (check : Covers a b) : Preserved a b := by
  intro l member read tls x row own
  have ok : l ∈ views a := by
    apply List.mem_filterMap.mpr
    refine ⟨l.obj,member,?_⟩
    simp [tls,read,Except.toOption,guard,show ∃ x ∈ l.rows, owns x = true from ⟨x,row,own⟩]
  obtain ⟨r,hr,eq,rows⟩ := check _ ok
  obtain ⟨y,hy,same⟩ := rows _ row own
  exact ⟨r,(physical hr).1,(physical hr).2,eq.1,eq,y,hy,same,sameByte eq same.1⟩

theorem both {z : Subject} {b : ByteArray} {p : Pair z b} (c : Agreement p) :
    Preserved c.left.libs c.right.libs ∧ Preserved c.right.libs c.left.libs :=
  ⟨preserved c.privateTls.1,preserved c.privateTls.2⟩

end LinkReference.Dynamic.RuntimeCompare.Application.PrivateTls
