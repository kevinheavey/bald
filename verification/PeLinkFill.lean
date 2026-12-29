import PeLinkBald
import CoreLinkFill

/-! What a linker owes for the contents of a section, in terms of how it fills them in. See clanker-docs/pe-link-claim.md.

Bald copies a section and then writes one field after another. If each number is what the rule of the relocation gives for what Bald computes
the field for, the section holds what the claim asks for (`copied`). -/
namespace PeLink.Meaning
open CoreLink CoreLink.Patch PeLink.Link Relr

/-! ## A section -/

namespace Link
variable (l : Link)

/-- How many bytes a relocation replaces, if it does anything. -/
def width (q : Fixup) : Option Nat := (l.rule? q).toOption.join.map (·.field.width)

/-- And which ones. -/
def span (q : Fixup) : Option (Nat × Nat) := (l.width q).map (q.offset,·)

/-- The alignment in the directory for thread-local storage, which the linker fills in after the fields. -/
def finishing (f n : Nat) : List (Nat × Nat) :=
  match l.named l.threads with
  | .ok (.place (.part g m) p) => if g = f ∧ m = n then [(p+4*l.options.machine.width+4,4)] else []
  | _ => []

/-- `v` may replace `old` in a field of a section that is at `a`. The fields for the list of exception handlers have a stage of their own. -/
def Gives (x : Output) (im : Image) (f a : Nat) (q : Fixup) (old v : Nat) : Prop :=
  l.lists f q = true ∨ ∃ rule t c, l.rule? q = .ok (some rule) ∧ l.target x im f q = .ok (t,c) ∧ Field.Holds x a ⟨q.offset,rule,t,q.addend,old,c,l.absent f q.target⟩ v

/-- What the fields of a section have to be like for any contents to be right. -/
structure Tidy (f n : Nat) (s : Section) : Prop where
  known : ∀ q ∈ s.fixups.toList, ∃ rule, l.rule? q = .ok rule
  apart : (s.fixups.toList.filterMap l.span).Pairwise Apart
  finishing : ∀ t ∈ l.finishing f n, ∀ u ∈ s.fixups.toList.filterMap l.span, Apart u t

end Link

private theorem width_rule {l : Link} {q : Fixup} {rule : Reloc.Rule} (h : l.rule? q = .ok (some rule)) : l.width q = some rule.field.width := by
  simp [Link.width,h,Except.toOption]

private theorem i386_width (d : Reloc.Dialect) (k : Nat) (r : Reloc.Rule) (h : Reloc.i386 d k = .rule r) : r.field.width ≤ 4 := by
  have small : ∀ d, ∀ k < 21, (match Reloc.i386 d k with | .rule r => decide (r.field.width ≤ 4) | _ => true) = true := by
    intro d; cases d <;> decide
  by_cases lt : k < 21
  · have := small d k lt
    rw [h] at this
    exact of_decide_eq_true this
  · obtain ⟨j,rfl⟩ : ∃ j, k = j+21 := ⟨k-21,by omega⟩
    cases d <;> cases h

private theorem lists_width {l : Link} {f : Nat} {q : Fixup} {rule : Reloc.Rule} (own : l.lists f q = true) (h : l.rule? q = .ok (some rule)) :
    rule.field.width ≤ 4 ∧ l.options.machine = .i386 := by
  have machine : l.options.machine = .i386 := by
    unfold Link.lists at own
    simp only [Bool.and_eq_true,beq_iff_eq] at own
    exact own.1
  refine ⟨?_,machine⟩
  unfold Link.rule? at h
  rw [machine] at h
  split at h <;> cases h
  rename_i e
  exact i386_width _ _ _ e

/-- The fields of a section, if each of them has a target and room. -/
private theorem fields_exist {l : Link} {x : Output} {im : Image} {f a : Nat} {s : Section} {to : Fixup → Nat} : ∀ {qs : List Fixup},
    (∀ q ∈ qs, ∃ rule, l.rule? q = .ok rule) →
    (∀ q ∈ qs, ∀ n, l.width q = some n → q.offset+n ≤ s.data.size ∧ l.Gives x im f a q (Elf.number s.data q.offset n) (to q)) →
    ∃ fs, (qs.filterMapM (m := Except String) (α := Fixup) (β := Field) fun q => do
      match ← l.rule? q with
      | none => return none
      | some rule =>
        if l.lists f q then return none
        let (target,correction) ← label s!"field at {q.offset}" (l.target x im f q)
        return some ⟨q.offset,rule,target,q.addend,← CoreLink.field s.data q.offset rule.field.width,correction,l.absent f q.target⟩) = .ok fs ∧
      (fs.map (·.span)).Sublist (qs.filterMap l.span) ∧
      (∀ g ∈ fs, ∃ q ∈ qs, l.rule? q = .ok (some g.rule) ∧ g.offset = q.offset ∧ g.Holds x a (to q)) ∧
      ∀ q ∈ qs, ∀ rule, l.rule? q = .ok (some rule) → l.lists f q = false → (q.offset,rule.field.width) ∈ fs.map (·.span)
  | [], _, _ => ⟨[],rfl,.slnil,by simp,by simp⟩
  | q :: qs, known, right => by
    obtain ⟨fs,run,sub,each,all⟩ := fields_exist (qs := qs) (fun q mem => known q (.tail _ mem)) (fun q mem => right q (.tail _ mem))
    obtain ⟨rule,hr⟩ := known q (.head _)
    cases rule with
    | none =>
      refine ⟨fs,?_,?_,fun g mem => ?_,fun p mem => ?_⟩
      · rw [List.filterMapM_cons]
        simp only [hr,bind,Except.bind,pure,Except.pure] at run ⊢
        exact run
      · have none_ : l.span q = none := by simp [Link.span,Link.width,hr,Except.toOption]
        rw [List.filterMap_cons,none_]; exact sub
      · obtain ⟨p,hp,rest⟩ := each g mem; exact ⟨p,.tail _ hp,rest⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · intro rule h; rw [hr] at h; cases h
        · exact all p mem
    | some rule =>
      obtain ⟨room,gives⟩ := right q (.head _) _ (width_rule hr)
      have span : List.filterMap l.span (q :: qs) = (q.offset,rule.field.width) :: qs.filterMap l.span := by
        simp [Link.span,width_rule hr]
      cases own : l.lists f q with
      | true =>
        refine ⟨fs,?_,?_,fun g mem => ?_,fun p mem => ?_⟩
        · rw [List.filterMapM_cons]
          simp only [hr,own,bind,Except.bind,pure,Except.pure,ite_true] at run ⊢
          exact run
        · rw [span]; exact sub.cons _
        · obtain ⟨p,hp,rest⟩ := each g mem; exact ⟨p,.tail _ hp,rest⟩
        · rcases List.mem_cons.mp mem with rfl | mem
          · intro _ _ h; rw [own] at h; cases h
          · exact all p mem
      | false =>
        obtain h | ⟨rule',t,c,hr',ht,holds⟩ := gives
        · rw [own] at h; cases h
        cases hr.symm.trans hr'
        refine ⟨⟨q.offset,rule,t,q.addend,Elf.number s.data q.offset rule.field.width,c,l.absent f q.target⟩ :: fs,?_,?_,fun g mem => ?_,fun p mem => ?_⟩
        · rw [List.filterMapM_cons]
          have field_ : CoreLink.field s.data q.offset rule.field.width = .ok (Elf.number s.data q.offset rule.field.width) := by
            unfold CoreLink.field; rw [ite_eq_left_iff.mpr fun h => absurd room h]
          simp only [hr,own,ht,field_,label,Except.mapError,bind,Except.bind,pure,Except.pure,Bool.false_eq_true,ite_false] at run ⊢
          rw [run]
        · rw [span]; exact sub.cons_cons _
        · rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨q,.head _,hr,rfl,holds⟩
          · obtain ⟨p,hp,rest⟩ := each g mem; exact ⟨p,.tail _ hp,rest⟩
        · rcases List.mem_cons.mp mem with rfl | mem
          · intro r h _; cases hr.symm.trans h; exact .head _
          · exact fun r h no => .tail _ (all p mem r h no)

/-- **A section whose fields were filled in one after another holds what the claim asks for.** Afterwards only the alignment of thread-local storage
may have been changed. -/
theorem copied {l : Link} {x : Output} {im : Image} {f n a : Nat} {s : Section} {d' d : ByteArray} (tidy : l.Tidy f n s)
    (filled : Filled l.span (l.Gives x im f a) s.fixups.toList s.data d') (size : d.size = d'.size)
    (later : ∀ j, (∀ t ∈ l.finishing f n, j < t.1 ∨ t.1+t.2 ≤ j) → d.data[j]? = d'.data[j]?) : Copied l x im f n s a d := by
  have each := filled.each tidy.apart
  obtain ⟨fs,run,sub,holds,all⟩ := fields_exist (x := x) (im := im) (a := a) (s := s) (to := fun q => Elf.number d' q.offset ((l.width q).getD 0))
    tidy.known fun q mem n is => by simpa [is] using each q mem _ n (by simp [Link.span,is])
  have full : d.size = s.data.size := size.trans filled.size
  refine ⟨full,fs,run,wipe_same full fun j out => ?_,tidy.apart.sublist sub,fun g mem => ?_⟩
  · rw [later j fun t mem => out t (List.mem_append_right _ (List.mem_append_left _ mem))]
    refine filled.others fun t mem => ?_
    obtain ⟨q,hq,is⟩ := List.mem_filterMap.mp mem
    obtain ⟨rule,hr⟩ := tidy.known q hq
    cases rule with
    | none => simp [Link.span,Link.width,hr,Except.toOption] at is
    | some rule =>
      simp only [Link.span,width_rule hr,Option.map_some,Option.some.injEq] at is
      subst is
      cases own : l.lists f q with
      | false => exact out _ (List.mem_append_left _ (all q hq rule hr own))
      | true =>
        obtain ⟨small,machine⟩ := lists_width own hr
        have := out (q.offset,4) (List.mem_append_right _ (List.mem_append_right _ (by
          simp only [machine,ite_true]
          exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,own⟩,rfl⟩)))
        dsimp only at this ⊢
        omega
  · obtain ⟨q,hq,hr,offset,ok⟩ := holds g mem
    obtain ⟨room,_⟩ := each q hq _ _ (by rw [Link.span,width_rule hr]; rfl)
    rw [offset]
    refine ⟨by omega,?_⟩
    rw [number_same (b := d') fun i lo hi => later i fun t ht => ?_]
    · simpa [width_rule hr] using ok
    · have := tidy.finishing t ht (q.offset,g.rule.field.width) (List.mem_filterMap.mpr ⟨q,hq,by simp [Link.span,width_rule hr]⟩)
      simp only [Apart] at this
      omega

end PeLink.Meaning
