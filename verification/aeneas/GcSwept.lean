import GcRings
import LinkOrderSweep

/-! Stage 82: the masks at the end of section GC drop what `Marking` says, if those before the last step do. -/
namespace BaldStage
open LinkObjects LinkReference Relr.Elf Relr.Elf.Objects
open LinkOrderSweep (Has Goes)
variable {τ : Type} [bald_gc_closure.Foreign τ] {raw : List ByteArray} {dropped collectable marked : Place → Prop}

/-- A loaded section with this number. -/
def LoadedAt (f : FileInfo) (n : Nat) : Prop := ∃ s, f.sections[n]? = some s ∧ s.flags &&& 2 ≠ 0

/-- The masks of a file around the last step, which drops what describes a dropped section. Those before it hold the losers of the groups and
what the marks leave out. Nothing is said about sections that are not loaded, since other rules drop these too. -/
structure Masked (obj : GcFile τ) (f : FileInfo) (dropped collectable marked : Place → Prop) (file : Nat) (before after : List Bool) : Prop where
  first : ∀ n, LoadedAt f n → (Has before n ↔ dropped (file,n) ∨ collectable (file,n) ∧ ¬marked (file,n))
  last : ∀ n, Has after n ↔ Goes obj.sections.val (Has before) n

private theorem owner_of {obj : GcFile τ} {old : ByteArray} {f : FileInfo} (l : Listed obj old f) {n : Nat} {s : Objects.Section}
    (at_ : f.sections[n]? = some s) {o : Nat} :
    LinkOrderSweep.owner obj.sections.val n = some o ↔ s.flags &&& 0x80 ≠ 0 ∧ s.link ≠ 0 ∧ s.link < f.sections.size ∧ s.link = o := by
  have inside := (Array.getElem?_eq_some_iff.mp at_).choose
  have len := l.headers.length_eq
  simp only [Array.length_toList] at len
  have low : n < obj.sections.val.length := by omega
  have both := (List.forall₂_iff_get.mp l.headers).2 n low (by simpa using inside)
  simp only [List.get_eq_getElem,Array.getElem_toList,(Array.getElem?_eq_some_iff.mp at_).choose_spec] at both
  unfold LinkOrderSweep.owner
  rw [List.getElem?_eq_getElem low]
  simp only [Option.bind_some,both.1,both.2,len]
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    exact fun h' => h ⟨h'.1,h'.2.1,h'.2.2.1⟩

/-- `Marking.swept` for a file whose loaded sections describe only loaded ones, which the reference checks. -/
theorem Masked.dead {obj : GcFile τ} {old : ByteArray} {f : FileInfo} {file : Nat} {before after : List Bool} (l : Listed obj old f)
    (holds : Holds raw file old f) (m : Masked obj f dropped collectable marked file before after)
    (owners : ∀ s ∈ f.sections.toList, s.flags &&& 2 ≠ 0 → s.flags &&& 0x80 ≠ 0 → s.link ≠ 0 →
      ∃ o, f.sections[s.link]? = some o ∧ o.flags &&& 2 ≠ 0 ∧ Edited.lasting o = true) {n : Nat} (loaded : LoadedAt f n) :
    Has after n ↔ Dead dropped collectable marked (Describes raw) (file,n) := by
  have start {n} (loaded : LoadedAt f n) (h : dropped (file,n) ∨ collectable (file,n) ∧ ¬marked (file,n)) :
      Dead dropped collectable marked (Describes raw) (file,n) := h.elim .lost fun h => .unmarked h.1 h.2
  rw [m.last]
  constructor
  · intro goes
    induction goes with
    | first h => exact start loaded ((m.first _ loaded).mp h)
    | @follows n o one _ ih =>
      obtain ⟨s,at_,flag⟩ := loaded
      have ms : s ∈ f.sections.toList := by rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_
      obtain ⟨order,some_,_,rfl⟩ := (owner_of l at_).mp one
      obtain ⟨w,there,on,lasts⟩ := owners s ms flag order some_
      have mw : w ∈ f.sections.toList := by rw [← Array.getElem?_toList] at there; exact List.mem_of_getElem? there
      exact .follower ⟨old,f,s,holds,ms,Edited.read_sections holds.2 at_,order,rfl,old,f,w,holds,mw,Edited.read_sections holds.2 there,lasts⟩
        (ih ⟨w,there,on⟩)
  · intro dead
    generalize same : (file,n) = p at dead
    induction dead generalizing n with
    | lost h => subst same; exact .first ((m.first _ loaded).mpr (.inl h))
    | unmarked h h' => subst same; exact .first ((m.first _ loaded).mpr (.inr ⟨h,h'⟩))
    | follower one _ ih =>
      subst same
      obtain ⟨old',f',s,holds',ms,index,order,rfl,solid⟩ := one
      obtain ⟨rfl,rfl⟩ := holds.same holds'
      have low := numbered holds.2 ms
      dsimp only at index
      have at_ : f.sections[n]? = some s := by rw [← index]; exact low.2.1
      have flag : s.flags &&& 2 ≠ 0 := by
        obtain ⟨s',at',flag⟩ := loaded
        obtain rfl := Option.some.inj (at_.symm.trans at')
        exact flag
      have some_ : s.link ≠ 0 := by
        obtain ⟨_,_,w,_,_,is,lasts⟩ := solid
        intro zero
        dsimp only at is
        rw [zero] at is
        simp [Edited.lasting,is] at lasts
      obtain ⟨w,there,on,_⟩ := owners s ms flag order some_
      exact .follows ((owner_of l at_).mpr ⟨order,some_,l.links s ms order,rfl⟩) (ih ⟨w,there,on⟩ rfl)

#print axioms Masked.dead
end BaldStage
