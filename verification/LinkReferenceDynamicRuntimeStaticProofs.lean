import LinkReferenceDynamicRuntimePrivateProofs
import LinkReferenceDynamicTlsStaticProofs

/-! Independent shared objects can number their modules differently,
place their slots in a different order, and put descriptors in different
relocation tables. Each private IE or descriptor access still uses
the same offset within the calling thread's own block. -/
namespace LinkReference.Dynamic.RuntimeCompare.Shared
open Relr.Elf
open Relr.Dynamic.Runtime (Config Call)
open Relr.Dynamic.Tls (Block initialMemory)
open TlsLocal (StaticAccess)
open TlsCompare (initial)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {v : Template} {ref : Bool}
  {keys : List Variable} {cfg : Config} {u : StaticAccess} {p : Position}

theorem staticSite (c : Sites s v ref) (live : u ∈ x.staticSites) :
    ∃ p, (u,p) ∈ c.fixed ∧ Static s v ref u p := by
  rw [← c.allFixed] at live
  obtain ⟨⟨_,p⟩,h,rfl⟩ := List.mem_map.mp live
  exact ⟨p,h,c.installed _ h⟩

theorem pairedStatic (c : Comparison x b) (live : u ∈ x.staticSites) :
    ∃ l r, Static c.left c.block.value true u l ∧ Static c.right c.block.value false u r := by
  obtain ⟨l,_,a⟩ := staticSite c.first live
  obtain ⟨r,_,d⟩ := staticSite c.second live
  exact ⟨l,r,a,d⟩

def Run.block (t : Run s v keys cfg) (tp : Nat) :=
  (TlsUse.Public.self b s.obj t.own t.delta).block tp

theorem staticBinding (o : Relr.Dynamic.Mixed.Image) (p : Position) (u : StaticAccess) :
    (staticUse o p u).direct = u.direct ∧ (staticUse o p u).key.target = u.key.target := by
  unfold staticUse
  split <;> rename_i h
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    simp [StaticAccess.direct,h.1.1]
    decide
  · exact ⟨rfl,rfl⟩

theorem staticRead (t : Run s v keys cfg) (calls : List Call) (bias : Nat)
    (correct : v.Correct x) (image : v.Installed s.obj s.rows)
    (h : Static s v ref u p) {bs : List Block} {tp : Nat}
    (ok : Relr.Dynamic.Tls.layout bs) (live : t.block tp ∈ bs)
    (base : Option Nat) (ready : u.direct = true → base = some (t.block tp).base) :
    (staticUse s.obj p u).execute (t.mem calls) (p.pc u.field) bias bs tp cfg.descriptor base =
      some ((t.block tp).base+u.offset x.layout.spots) := by
  obtain ⟨_,_,code,inside,_,op⟩ := h
  have mapped := code.2.2.2.2
  cases direct : u.direct <;>
    simp only [StaticAccess.execute,(staticBinding s.obj p u).1,direct,Bool.false_eq_true,↓reduceIte] at op ⊢
  · obtain ⟨_,_,_,target,⟨r,mem,eq⟩,_⟩ := op
    rw [relative t.toSchedule calls bias mapped (Nat.le_refl _) (Nat.le_refl _) target,
      Nat.add_sub_cancel_left]
    have size : v.size ≠ 0 := by omega
    have owner : TlsUse.Public.self b s.obj t.own t.delta ∈ t.scopeOf := by
      simp [Run.scopeOf,scope,size]
    have length : (t.block tp).init.length = v.size := by
      change (Relr.Dynamic.Tls.template b (TlsLocal.segment s.obj)).length = _
      rw [(imageBytes (s := s) image (by omega)).1]
      simp only [Template.init,List.length_append,List.length_replicate,correct.2.2.1]
      have := correct.2.1
      omega
    rw [eq] at mem
    exact TlsLocal.staticWords (m := TlsUse.Public.self b s.obj t.own t.delta)
      (k := (staticUse s.obj p u).key) (w := t.block tp) (v := u.offset x.layout.spots)
      t.compiled t.safe (initial s.obj) calls t.ordered.2.2.2.2.2.1 owner mem t.bound.2
      ok live rfl (by rwa [length])
  · have addend : peek 4 (t.mem calls) (p.pc u.field) = u.offset x.layout.spots :=
      (congrArg Relr.value (preserved t.toSchedule calls mapped
        (Nat.le_refl _) (Nat.le_refl _))).trans op.1
    rw [ready direct,addend]
    rfl

/-- Use the loaded descriptor result as the base of the DTP-relative
instruction. The caller supplies no intermediate address. -/
theorem descriptorOffset (t : Run s v keys cfg) (calls : List Call) (bias : Nat)
    (correct : v.Correct x) (image : v.Installed s.obj s.rows)
    {d : StaticAccess} {q : Position} (base : Static s v ref d q) (module : d.key.target = none)
    (h : Static s v ref u p) (direct : u.direct = true) {bs : List Block} {tp : Nat}
    (ok : Relr.Dynamic.Tls.layout bs) (live : t.block tp ∈ bs) :
    let start := (staticUse s.obj q d).execute (t.mem calls) (q.pc d.field) bias bs tp cfg.descriptor
    start.map (·+peek 4 (t.mem calls) (p.pc u.field)) =
      some ((t.block tp).base+u.offset x.layout.spots) := by
  intro start
  have kind := base.2.2.2.2.1
  simp only [module,Option.isSome_none,Bool.false_eq_true,ite_false] at kind
  have origin : start = some (t.block tp).base := by
    have read := staticRead t calls bias correct image base ok live none
      (by simp [StaticAccess.direct,kind.1])
    rw [kind.2,Nat.add_zero] at read
    exact read
  have address := staticRead t calls bias correct image h ok live start (fun _ => origin)
  simpa only [StaticAccess.execute,(staticBinding s.obj p u).1,direct,ite_true] using address

theorem staticInitial (t : Run s v keys cfg) (correct : v.Correct x)
    (image : v.Installed s.obj s.rows) (h : Static s v ref u p) (named : u.key.target.isSome)
    {bs : List Block} {tp : Nat} (ok : Relr.Dynamic.Tls.layout bs) (live : t.block tp ∈ bs) :
    let w := t.block tp
    let addr := w.base+u.offset x.layout.spots
    Libc.Isolated bs w addr ∧ ∀ f : Relr.Store.File, initialMemory f bs addr = u.initial := by
  obtain ⟨_,_,_,inside,value,_⟩ := h
  rw [ite_eq_left named] at value
  have byte : (t.block tp).init[u.offset x.layout.spots]? = some u.initial := by
    change (Relr.Dynamic.Tls.template b (TlsLocal.segment s.obj))[_]? = _
    rw [(imageBytes (s := s) image (by omega)).1]
    exact templateByte correct ⟨inside,value⟩
  refine ⟨Libc.isolated_at ok live (List.getElem?_eq_some_iff.mp byte).1,?_⟩
  intro f
  rw [← Relr.Dynamic.Tls.initialized ok live f] at byte
  obtain ⟨_,value⟩ := List.getElem?_eq_some_iff.mp byte
  rw [Relr.Store.read_at] at value
  exact value

/-- A private GD sequence rewritten to load TP and add a private IE
word reaches the same module-relative byte as the original tuple. -/
theorem relaxedGD (t : Run s v keys cfg) (calls : List Call) (bias : Nat)
    (correct : v.Correct x) (image : v.Installed s.obj s.rows)
    {a : TlsLocal.Access} (h : Static s v ref (gdAccess a) p)
    {bs : List Block} {tp : Nat} (ok : Relr.Dynamic.Tls.layout bs) (live : t.block tp ∈ bs) :
    Matches x a bs (t.block tp)
      ((gdAccess a).execute (t.mem calls) (p.pc (a.field+8)) bias bs tp cfg.descriptor) := by
  have same : staticUse s.obj p (gdAccess a) = gdAccess a := by
    unfold staticUse
    have ne : ((gdAccess a).key.form == .desc) = false := by rfl
    simp [ne]
  have eq := staticRead t calls bias correct image h ok live none (by intro e; contradiction)
  rw [same] at eq
  exact ⟨eq,staticInitial t correct image h rfl ok live⟩

end LinkReference.Dynamic.RuntimeCompare.Shared
