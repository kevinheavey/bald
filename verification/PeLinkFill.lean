import PeLinkBald

/-! What a linker owes for the contents of a section, in terms of how it fills them in. See clanker-docs/pe-link-claim.md.

Bald copies a section and then writes one field after another. If each number is what the rule of the relocation gives for what Bald computes
the field for, the section holds what the claim asks for (`copied`). -/
namespace PeLink.Meaning
open CoreLink CoreLink.Patch PeLink.Link Relr

/-! ## One field after another -/

/-- `c` is `b` with the number `v` in the `n` bytes from `p`. -/
structure Put (b c : ByteArray) (p n v : Nat) : Prop where
  room : p+n ≤ b.size
  size : c.size = b.size
  value : Elf.number c p n = v
  others : ∀ i, i < p ∨ p+n ≤ i → c.data[i]? = b.data[i]?

/-- `d` is `b` after a number for each fixup that `width` knows, in this order. `gives` says which may replace the one that was there. -/
inductive Filled (width : Fixup → Option Nat) (gives : Fixup → Nat → Nat → Prop) : List Fixup → ByteArray → ByteArray → Prop
  | done {b} : Filled width gives [] b b
  | skip {q qs b d} (none_ : width q = none) (rest : Filled width gives qs b d) : Filled width gives (q :: qs) b d
  | field {q qs b c d n v} (some_ : width q = some n) (put : Put b c q.offset n v) (right : gives q (Elf.number b q.offset n) v)
      (rest : Filled width gives qs c d) : Filled width gives (q :: qs) b d

/-- The bytes that a fixup replaces. -/
def spanOf (width : Fixup → Option Nat) (q : Fixup) : Option (Nat × Nat) := (width q).map (q.offset,·)

private theorem bytes_same {b c : ByteArray} {i : Nat} (h : c.data[i]? = b.data[i]?) : Elf.bytes c i = Elf.bytes b i := by
  have e : ∀ d : ByteArray, Elf.bytes d i = (d.data[i]?.map UInt8.toNat).getD 0 := by
    intro d
    unfold Elf.bytes
    split
    · rename_i lt
      rw [Array.getElem?_eq_getElem (show i < d.data.size from lt)]
      rfl
    · rename_i ge
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt ge)]
      rfl
  rw [e,e,h]

/-- A number only depends on its own bytes. -/
theorem number_same {b c : ByteArray} : ∀ {n p : Nat}, (∀ i, p ≤ i → i < p+n → c.data[i]? = b.data[i]?) → Elf.number c p n = Elf.number b p n := by
  intro n p h
  unfold Elf.number
  congr 1
  unfold Store.read
  exact List.map_congr_left fun i mem => bytes_same (h (p+i) (by omega) (by have := List.mem_range.mp mem; omega))

section
variable {width : Fixup → Option Nat} {gives : Fixup → Nat → Nat → Prop}

theorem Filled.size {qs : List Fixup} {b d : ByteArray} (h : Filled width gives qs b d) : d.size = b.size := by
  induction h with
  | done => rfl
  | skip _ _ ih => exact ih
  | field _ put _ _ ih => exact ih.trans put.size

/-- Bytes that no field covers stay. -/
theorem Filled.others {qs : List Fixup} {b d : ByteArray} (h : Filled width gives qs b d) {i : Nat}
    (out : ∀ t ∈ qs.filterMap (spanOf width), i < t.1 ∨ t.1+t.2 ≤ i) : d.data[i]? = b.data[i]? := by
  induction h with
  | done => rfl
  | skip none_ _ ih => exact ih fun t mem => out t (by simp only [List.filterMap_cons,spanOf,none_,Option.map_none]; exact mem)
  | field some_ put _ _ ih =>
    have e : ∀ q qs n, width q = some n → List.filterMap (spanOf width) (q :: qs) = (q.offset,n) :: qs.filterMap (spanOf width) := by
      intro q qs n h; simp [spanOf,h]
    rw [e _ _ _ some_] at out
    exact (ih fun t mem => out t (.tail _ mem)).trans (put.others i (out _ (.head _)))

/-- If no two fields share a byte, each holds what it should for the number that was there at first. -/
theorem Filled.each {qs : List Fixup} {b d : ByteArray} (h : Filled width gives qs b d) (apart : (qs.filterMap (spanOf width)).Pairwise Apart) :
    ∀ q ∈ qs, ∀ n, width q = some n → q.offset+n ≤ b.size ∧ gives q (Elf.number b q.offset n) (Elf.number d q.offset n) := by
  induction h with
  | done => simp
  | skip none_ _ ih =>
    intro q mem n is
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [none_] at is; cases is
    · exact ih (by simpa only [List.filterMap_cons,spanOf,none_,Option.map_none] using apart) q mem n is
  | @field q₀ qs b c d n₀ v some_ put right rest ih =>
    have e : List.filterMap (spanOf width) (q₀ :: qs) = (q₀.offset,n₀) :: qs.filterMap (spanOf width) := by simp [spanOf,some_]
    rw [e,List.pairwise_cons] at apart
    intro q mem n is
    rcases List.mem_cons.mp mem with rfl | mem
    · cases some_.symm.trans is
      refine ⟨put.room,?_⟩
      rw [number_same fun i lo hi => rest.others fun t ht => ?_,put.value]
      · exact right
      · have := apart.1 t ht
        simp only [Apart] at this
        omega
    · obtain ⟨room,ok⟩ := ih apart.2 q mem n is
      have far := apart.1 (q.offset,n) (List.mem_filterMap.mpr ⟨q,mem,by simp [spanOf,is]⟩)
      simp only [Apart] at far
      rw [put.size] at room
      rw [number_same fun i lo hi => put.others i (by omega)] at ok
      exact ⟨room,ok⟩

theorem Filled.weaken {other : Fixup → Nat → Nat → Prop} {qs : List Fixup} {b d : ByteArray} (h : Filled width gives qs b d)
    (all : ∀ q ∈ qs, ∀ old v, gives q old v → other q old v) : Filled width other qs b d := by
  induction h with
  | done => exact .done
  | skip none_ _ ih => exact .skip none_ (ih fun q mem => all q (.tail _ mem))
  | field some_ put right _ ih => exact .field some_ put (all _ (.head _) _ _ right) (ih fun q mem => all q (.tail _ mem))

end

/-! ## Comparing contents outside of fields -/

private theorem set_get (d : ByteArray) (i j : Nat) (v : UInt8) :
    (d.set! i v).data[j]? = if i = j then d.data[j]?.map fun _ => v else d.data[j]? := by
  change (d.data.set! i v)[j]? = _
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
  split
  · subst i
    split
    · rename_i h; rw [Array.getElem?_eq_getElem h]; rfl
    · rename_i h; rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl
  · rfl

private theorem wiped (is : List Nat) (d : ByteArray) (p j : Nat) : (is.foldl (fun d i => d.set! (p+i) 0) d).data[j]? =
    if ∃ i ∈ is, p+i = j then d.data[j]?.map fun _ => 0 else d.data[j]? := by
  induction is generalizing d with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons,ih,set_get]
    by_cases here : p+i = j <;> by_cases later : ∃ i ∈ is, p+i = j <;> simp_all [Function.comp_def]

private theorem wipe_get (spans : List (Nat × Nat)) (d : ByteArray) (j : Nat) : (wipe d spans).data[j]? =
    if ∃ t ∈ spans, t.1 ≤ j ∧ j < t.1+t.2 then d.data[j]?.map fun _ => 0 else d.data[j]? := by
  induction spans generalizing d with
  | nil => simp [wipe]
  | cons t rest ih =>
    unfold wipe at ih ⊢
    rw [List.foldl_cons,ih,wiped]
    have e : (∃ i ∈ List.range t.2, t.1+i = j) ↔ t.1 ≤ j ∧ j < t.1+t.2 := by
      constructor
      · rintro ⟨i,h,rfl⟩; have := List.mem_range.mp h; omega
      · intro h; exact ⟨j-t.1,List.mem_range.mpr (by omega),by omega⟩
    have cons : (∃ u ∈ t :: rest, u.1 ≤ j ∧ j < u.1+u.2) ↔ (t.1 ≤ j ∧ j < t.1+t.2) ∨ ∃ u ∈ rest, u.1 ≤ j ∧ j < u.1+u.2 := by simp
    simp only [e,cons]
    by_cases here : t.1 ≤ j ∧ j < t.1+t.2 <;> by_cases later : ∃ u ∈ rest, u.1 ≤ j ∧ j < u.1+u.2 <;>
      simp only [here,later,and_self,or_true,or_self,or_false,ite_true,ite_false,Option.map_map,Function.comp_def]

/-- Contents that agree outside of some spans are equal without these. -/
theorem wipe_same {b d : ByteArray} {spans : List (Nat × Nat)} (size : d.size = b.size)
    (same : ∀ j, (∀ t ∈ spans, j < t.1 ∨ t.1+t.2 ≤ j) → d.data[j]? = b.data[j]?) : (wipe d spans).data = (wipe b spans).data := by
  apply Array.ext_getElem?
  intro j
  rw [wipe_get,wipe_get]
  split
  · have size : d.data.size = b.data.size := size
    by_cases lt : j < b.data.size
    · rw [Array.getElem?_eq_getElem lt,Array.getElem?_eq_getElem (size ▸ lt)]; rfl
    · rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]
  · rename_i no
    exact same j fun t mem => by
      by_cases h : t.1 ≤ j ∧ j < t.1+t.2
      · exact absurd ⟨t,mem,h⟩ no
      · omega

/-! ## A section -/

namespace Link
variable (l : Link)

/-- How many bytes a relocation replaces, if it does anything. -/
def width (q : Fixup) : Option Nat := (l.rule? q).toOption.join.map (·.field.width)

/-- The alignment in the directory for thread-local storage, which the linker fills in after the fields. -/
def finishing (f n : Nat) : List (Nat × Nat) :=
  match l.named l.threads with
  | .ok (.place (.part g m) p) => if g = f ∧ m = n then [(p+4*l.options.machine.width+4,4)] else []
  | _ => []

/-- `v` may replace `old` in a field of a section that is at `a`. The fields for the list of exception handlers have a stage of their own. -/
def Gives (x : Output) (im : Image) (f a : Nat) (q : Fixup) (old v : Nat) : Prop :=
  l.lists f q = true ∨ ∃ rule t c, l.rule? q = .ok (some rule) ∧ l.target x im f q = .ok (t,c) ∧ Field.Holds x a ⟨q.offset,rule,t,q.addend,old,c⟩ v

/-- What the fields of a section have to be like for any contents to be right. -/
structure Tidy (f n : Nat) (s : Section) : Prop where
  known : ∀ q ∈ s.fixups.toList, ∃ rule, l.rule? q = .ok rule
  apart : (s.fixups.toList.filterMap (spanOf l.width)).Pairwise Apart
  finishing : ∀ t ∈ l.finishing f n, ∀ u ∈ s.fixups.toList.filterMap (spanOf l.width), Apart u t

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
        return some ⟨q.offset,rule,target,q.addend,← CoreLink.field s.data q.offset rule.field.width,correction⟩) = .ok fs ∧
      (fs.map (·.span)).Sublist (qs.filterMap (spanOf l.width)) ∧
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
      · have none_ : spanOf l.width q = none := by simp [spanOf,Link.width,hr,Except.toOption]
        rw [List.filterMap_cons,none_]; exact sub
      · obtain ⟨p,hp,rest⟩ := each g mem; exact ⟨p,.tail _ hp,rest⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · intro rule h; rw [hr] at h; cases h
        · exact all p mem
    | some rule =>
      obtain ⟨room,gives⟩ := right q (.head _) _ (width_rule hr)
      have span : List.filterMap (spanOf l.width) (q :: qs) = (q.offset,rule.field.width) :: qs.filterMap (spanOf l.width) := by
        simp [spanOf,width_rule hr]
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
        refine ⟨⟨q.offset,rule,t,q.addend,Elf.number s.data q.offset rule.field.width,c⟩ :: fs,?_,?_,fun g mem => ?_,fun p mem => ?_⟩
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
    (filled : Filled l.width (l.Gives x im f a) s.fixups.toList s.data d') (size : d.size = d'.size)
    (later : ∀ j, (∀ t ∈ l.finishing f n, j < t.1 ∨ t.1+t.2 ≤ j) → d.data[j]? = d'.data[j]?) : Copied l x im f n s a d := by
  have each := filled.each tidy.apart
  obtain ⟨fs,run,sub,holds,all⟩ := fields_exist (x := x) (im := im) (a := a) (s := s) (to := fun q => Elf.number d' q.offset ((l.width q).getD 0))
    tidy.known fun q mem n is => by simpa [is] using each q mem n is
  have full : d.size = s.data.size := size.trans filled.size
  refine ⟨full,fs,run,wipe_same full fun j out => ?_,tidy.apart.sublist sub,fun g mem => ?_⟩
  · rw [later j fun t mem => out t (List.mem_append_right _ (List.mem_append_left _ mem))]
    refine filled.others fun t mem => ?_
    obtain ⟨q,hq,is⟩ := List.mem_filterMap.mp mem
    obtain ⟨rule,hr⟩ := tidy.known q hq
    cases rule with
    | none => simp [spanOf,Link.width,hr,Except.toOption] at is
    | some rule =>
      simp only [spanOf,width_rule hr,Option.map_some,Option.some.injEq] at is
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
    obtain ⟨room,_⟩ := each q hq _ (width_rule hr)
    rw [offset]
    refine ⟨by omega,?_⟩
    rw [number_same (b := d') fun i lo hi => later i fun t ht => ?_]
    · simpa [width_rule hr] using ok
    · have := tidy.finishing t ht (q.offset,g.rule.field.width) (List.mem_filterMap.mpr ⟨q,hq,by simp [spanOf,width_rule hr]⟩)
      simp only [Apart] at this
      omega

end PeLink.Meaning
