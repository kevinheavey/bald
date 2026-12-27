import IncrementalElfRetainedSettle
import ObjectLaid

/-! From the settled bits to the actual laid rows. This adapter is separate
from the reference walker because the catalog extracts the ELF types
independently. -/
open Aeneas Aeneas.Std Result bald_elf_replace_plan ReplacedRooms ObjectPlaces ObjectLaid
namespace IncrementalElfRetained

def Addressed (laid : Laid) (i : Nat) : Prop :=
  ∃ a, laid.address.val[i]? = some (some a)

section
variable {σ : Type} [Foreign σ] [Calls σ] {T : Type} (inst : core.ops.function.Fn T (Std.U64 × Std.U64) Bool)

/-- Successful layout supplies the address, including for newly added objects. -/
theorem addressed {land : Land} {R : ∀ held, Rests (σ := σ) (once inst) (had inst) held land}
    {arrays : Slice (Relaid σ)} (par : bald_par.Par)
    (o : ObjectLaid.Object (σ := σ)) (old : Old) (pinned) (definitions : bald_elf_replace_plan_definitions.Definitions)
    (live : alloc.vec.Vec Bool) (eh) (areas : Areas) (plan : Plan (σ := σ)) (taken : bald_elf_replace_spans.Taken)
    (image : Image (σ := σ)) (elf) (options) (released : T) {k l s}
    (ready : Ready inst R arrays k l s areas plan taken)
    (recorded : Recorded inst R arrays image released k o old definitions)
    {laid areas' plan' taken'}
    (run : lay_out inst par (o,old) pinned definitions live eh areas plan taken (image,elf,options,released) =
      ok (.Ok laid,areas',plan',taken')) :
    ∀ i < o.elf.sections.val.length, laid.live.val[i]? = some true → Addressed laid i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,site,d,origin,mask,addr,_,each⟩ :=
    laid_known inst par o old pinned definitions live eh areas plan taken image elf options released ready recorded _ run laid rfl
  intro i lt bit
  rw [mask] at bit
  obtain ⟨a,get,_⟩ := each i lt o.elf.sections.val[i] (by rw [origin.object,List.getElem?_eq_getElem lt]) bit
  exact ⟨a,by rw [addr]; exact get⟩
end

def placed (rows : List Laid) (k i : Nat) : Prop :=
  ∃ laid, rows[k]? = some laid ∧ laid.live.val[i]? = some true ∧ Addressed laid i

/-- An explicit bit comparison at the handoff. The present, folded and
ignored paths can change bits, so settlement alone does not certify it.
The last premise is supplied by addressed with the object's header count. -/
theorem layout {t : Tables} {T : Type} {g : SettledObjects.Rules T} {out : List (Option T)}
    {rows : List Laid} {count : Nat → Nat}
    (bits : Exact t (marked g out))
    (headers : ∀ k o, t.batch[k]? = some o → ∀ i ∈ o.eligible, i < count k)
    (transfer : ∀ k o, t.batch[k]? = some o → ∃ laid, rows[k]? = some laid ∧
      ∀ i, laid.live.val[i]? = some true ↔ marked g out k i)
    (addresses : ∀ k laid, rows[k]? = some laid → ∀ i < count k, laid.live.val[i]? = some true → Addressed laid i) :
    Exact t (placed rows) := by
  intro k o get i
  obtain ⟨laid,atSlot,mask⟩ := transfer k o get
  constructor
  · rintro ⟨r,h,bit,_⟩
    rw [atSlot] at h
    cases h
    exact (bits k o get i).mp ((mask i).mp bit)
  · intro mem
    have bit := (mask i).mpr ((bits k o get i).mpr mem)
    exact ⟨laid,atSlot,bit,addresses k laid atSlot i (headers k o get i mem) bit⟩

#print axioms addressed
#print axioms layout
/-- When an unchanged object participates in layout, a hit on its saved
section table installs the remapped address and *clears* the work bit. -/
theorem carried {σ : Type} [Foreign σ] [Calls σ] (par : bald_par.Par)
    (i : Std.Usize) (site : Site (σ := σ)) (d : Placed) (plan : Plan (σ := σ))
    (saved : Std.U64)
    (hit : ∀ m, core.option.Option.as_ref site.old.present = ok m →
      core.option.Option.and_then
        given.closure.Insts.CoreOpsFunctionFnOnceTupleShared6HashMapUsizeU64FxBuildHasherGlobalOptionShared7U64
        m i = ok (some saved)) :
    PartialLoop.Gives (given par i site d plan) fun r =>
      r.1 = .Ok true ∧ r.2.1.live.val[i.val]? = some false ∧
      ∃ a, bald_elf_replace_arrays.now (alloc.vec.Vec.deref plan.arrays) saved = ok a ∧
        r.2.1.address.val[i.val]? = some (some a) := by
  unfold given
  refine PartialLoop.Gives.step fun m get => ?_
  rw [hit m get]
  refine PartialLoop.Gives.step fun o h => ?_
  obtain rfl := ParseRun.same h
  refine PartialLoop.Gives.step fun a now => PartialLoop.Gives.step fun ⟨x,back⟩ h =>
    PartialLoop.Gives.step fun ⟨y,back1⟩ h1 => PartialLoop.Gives.ret ?_
  obtain ⟨here,set⟩ := PartialLoop.got_mut _ h
  obtain ⟨here1,set1⟩ := PartialLoop.got_mut _ h1
  exact ⟨rfl,by simp only [set1]; exact set_here _ here1,a,now,by simp only [set]; exact set_here _ here⟩

#print axioms carried
end IncrementalElfRetained
