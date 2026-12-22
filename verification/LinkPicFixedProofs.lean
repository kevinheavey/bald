import LinkPicFixed
import LinkReferenceSectionProofs

/-! Account for every extra linker assignment. The ordinary reader
still checks all selected inputs. Even when a provisional assignment
is required, no archive file can be silently substituted. -/
namespace LinkReference.Pic.Fixed
open LinkObjects LinkResolve Relr.Elf

def Derived (r : Request) (relax : Bool) (v : SectionBounds.View) (src : Resolution)
    (opt : LinkOptions) : Prop :=
  (opt = r.options ∧ src.weakDynamic = false ∧ src.supplied = [] ∧ src.groups = [] ∧ src.omitted = []) ∨
  ∃ ms i ps abs segments,
    r.options.script = none ∧
    archiveGroup r.regular.length r.archives .pic = .ok ms ∧
    decodeWith r.regular ms r.options .pic = .ok (i,ps,abs) ∧
    (select src.raw.source.input).map Object.fileSlot = (select i).map Object.fileSlot ∧
    src.weakDynamic = WeakDynamic.missing r.options i ∧
    WeakDynamic.check v src.weakDynamic ∧
    src.supplied = Boundaries.missing r i ps ∧
    src.groups.map SectionBounds.Binding.edge = (ranges r i ps).enabled ∧
    src.omitted = (ranges r i ps).omitted ∧
    SectionBounds.Absent.check v (ranges r i ps).absent ∧
    Sections.Stable v src.raw relax (ranges r i ps).ignored src.groups ∧
    opt = (Boundaries.supply
      (SectionBounds.supply (WeakDynamic.supply r src.weakDynamic) src.omitted src.groups)
      src.supplied segments).options ∧
    ∀ s ∈ src.supplied, Boundaries.defined segments s ∧
      Boundaries.value segments s.kind = Boundaries.value (loadMap v relax src.raw) s.kind

variable {r : Request} {relax : Bool} {v : SectionBounds.View} {src : Resolution}

theorem direct_input (ok : direct r = .ok src) :
    input r = .ok src.raw ∧ src.weakDynamic = false ∧ src.supplied = [] ∧ src.groups = [] ∧ src.omitted = [] := by
  obtain ⟨j,read,same⟩ := bind_read ok
  cases same
  exact ⟨read,rfl,rfl,rfl,rfl⟩

theorem resolved (ok : resolve r relax v = .ok src) :
    ∃ opt, input {r with options := opt} = .ok src.raw ∧ Derived r relax v src opt := by
  unfold resolve at ok
  split at ok
  · rename_i s read
    cases ok
    have h := direct_input read
    exact ⟨r.options,h.1,.inl ⟨rfl,h.2⟩⟩
  split at ok <;> try contradiction
  rename_i plain
  obtain ⟨ms,members,more⟩ := bind_read ok
  obtain ⟨⟨i,ps,abs⟩,decoded,more⟩ := bind_read more
  dsimp only at more
  split at more <;> try contradiction
  obtain ⟨trial,_,more⟩ := bind_read more
  obtain ⟨_,defined,more⟩ := bind_read more
  obtain ⟨groups,bound,more⟩ := bind_read more
  obtain ⟨final,read,more⟩ := bind_read more
  obtain ⟨_,same,more⟩ := bind_read more
  obtain ⟨_,weak,more⟩ := bind_read more
  obtain ⟨_,stable,more⟩ := bind_read more
  obtain ⟨_,absent,more⟩ := bind_read more
  obtain ⟨_,placed,last⟩ := bind_read more
  cases last
  simp only [Bool.or_eq_true,not_or,Option.isSome_iff_ne_none] at plain
  let base := WeakDynamic.supply r (WeakDynamic.missing r.options i)
  let opt := (Boundaries.supply (SectionBounds.supply base (ranges r i ps).omitted groups)
    (Boundaries.missing r i ps) (loadMap v relax trial)).options
  refine ⟨opt,read,.inr ⟨ms,i,ps,abs,_,by simpa using plain.1,members,decoded,of_decide_eq_true (checked same),rfl,
    checked weak,rfl,SectionBounds.bound_edges bound,rfl,checked absent,
    of_decide_eq_true (checked placed),rfl,?_⟩⟩
  intro s mem
  exact ⟨List.all_eq_true.mp (checked defined) s mem,
    beq_iff_eq.mp (List.all_eq_true.mp (checked stable) s mem)⟩

theorem missing_dynamic (ok : resolve r relax v = .ok src) (absent : src.weakDynamic) :
    (∃ ms i ps abs, archiveGroup r.regular.length r.archives .pic = .ok ms ∧
      decodeWith r.regular ms r.options .pic = .ok (i,ps,abs) ∧
      (select src.raw.source.input).map Object.fileSlot = (select i).map Object.fileSlot ∧
      WeakDynamic.missing r.options i) ∧
    WeakDynamic.check v true ∧
    (∀ a ∈ src.job.options.definitions, a.name.bytes ≠ WeakDynamic.name.bytes) := by
  obtain ⟨_,_,origin⟩ := resolved ok
  rcases origin with ⟨_,no,_⟩ | ⟨ms,i,ps,abs,_,_,read,decoded,same,dyn,checked,_⟩
  · simp [absent] at no
  refine ⟨⟨ms,i,ps,abs,read,decoded,same,dyn ▸ absent⟩,absent ▸ checked,?_⟩
  intro a member
  simp [Resolution.job,absent,WeakDynamic.omitted] at member
  exact member.2.2

end LinkReference.Pic.Fixed
