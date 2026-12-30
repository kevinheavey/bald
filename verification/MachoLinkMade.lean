import MachoLinkLive
import CoreLinkLoop

/-! Which pieces there are. `Pieces.make` puts the atoms of each section one after another in one list, and keeps where those of a section begin. -/
namespace MachoLink
open CoreLink

/-- The piece of atom `a` in section `k` of file `file`. -/
def Piece.ofAtom (file k : Nat) (s : Section) (a : Atom) : Piece where
  file := some file
  section_ := k
  segment := s.segment
  name := s.name
  flags := s.flags
  align := if s.type == 0x13 then max s.align 8 else if Read.isFrames s then 1 else s.align
  start := a.start
  address := s.address+a.start
  size := a.size
  data := if Read.zeroFilled s.flags then .empty else s.data.extract a.start (a.start+a.size)
  fixups := a.fixups
  symbols := a.symbols

/-- A section with pieces of its own. Those for linkers and debuggers have none, and only the file that the linker made says something about compilers. -/
def Loaded (made : Option Nat) (file : Nat) (s : Section) : Prop := s.dropped = false ∧ (isInfo s = true → made = some file)

namespace Pieces

/-- **What `make` makes** of the first `n` files. -/
structure Lists (r : Resolved) (n : Nat) (x : Pieces) : Prop where
  files : x.atoms.size = n ∧ x.first.size = n
  atoms : ∀ (f : Nat) (o : ObjectFile), f < n → r.files[f]? = some o → ∃ a, o.divide = .ok a ∧ x.atoms[f]? = some a
  /-- The atoms of a section are pieces in their order. -/
  each : ∀ (f k m : Nat) (o : ObjectFile) (s : Section) a, r.files[f]? = some o → o.sections[k]? = some s → x.atoms[f]? = some a →
    ((x.first[f]?).bind (·[k]?)).join = some m → ∀ (j : Nat) t, (a[k]!)[j]? = some t → x.all[m+j]? = some (.ofAtom f k s t)
  /-- No others are. -/
  only : ∀ (i : Nat) p f, x.all[i]? = some p → p.file = some f → ∃ (k m j : Nat) (o : ObjectFile) (s : Section) (a : Array (Array Atom)) (t : Atom), f < n ∧ r.files[f]? = some o ∧
    o.sections[k]? = some s ∧ x.atoms[f]? = some a ∧ ((x.first[f]?).bind (·[k]?)).join = some m ∧ (a[k]!)[j]? = some t ∧ i = m+j ∧ p = .ofAtom f k s t
  loaded : ∀ (f k m : Nat) (o : ObjectFile) (s : Section), r.files[f]? = some o → o.sections[k]? = some s → ((x.first[f]?).bind (·[k]?)).join = some m → Loaded r.made f s
  commons : ∀ (name : String) (i : Nat), x.commons[name]? = some i → ∃ p, x.all[i]? = some p ∧ p.file = none
  /-- Tentative storage has one name. -/
  one : ∀ (a b : String) (i : Nat), x.commons[a]? = some i → x.commons[b]? = some i → a = b

/-- What the loop over the sections of file `n` keeps. It has gone through `count` of them, and appends to the pieces of `x`. -/
private structure Sections (made : Option Nat) (x : Pieces) (n : Nat) (o : ObjectFile) (atoms : Array (Array Atom)) (count : Nat) (all : Array Piece) (first : Array (Option Nat)) : Prop where
  size : first.size = count
  grown : ∃ more, all = x.all ++ more
  each : ∀ (k m : Nat) (s : Section), o.sections[k]? = some s → (first[k]?).join = some m → ∀ (j : Nat) t, (atoms[k]!)[j]? = some t → all[m+j]? = some (.ofAtom n k s t)
  only : ∀ (i : Nat) p, all[i]? = some p → x.all[i]? = some p ∨ ∃ (k m j : Nat) (s : Section) (t : Atom), o.sections[k]? = some s ∧ (first[k]?).join = some m ∧
    (atoms[k]!)[j]? = some t ∧ i = m+j ∧ p = .ofAtom n k s t
  loaded : ∀ (k m : Nat) (s : Section), o.sections[k]? = some s → (first[k]?).join = some m → Loaded made n s

/-- Pushing the atoms of one section. -/
private theorem pushed {f : Atom → Piece} {as : Array Atom} {all d : Array Piece} (ran : forIn as all (fun a c => (pure (ForInStep.yield (c.push (f a))) : Result _)) = .ok d) :
    d = all ++ as.map f := by
  rw [← Array.forIn_toList] at ran
  have := loop_ok (P := fun before c => c = all ++ (before.map f).toArray) ran (by simp) (by
    intro before a after b s _ h step
    cases step
    exact ⟨_,rfl,by simp [h]⟩)
  rw [this]
  apply Array.ext'
  simp

private theorem at_old {α : Type} {a b : Array α} {i : Nat} {x : α} (h : a[i]? = some x) : (a ++ b)[i]? = some x := by
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp h
  rw [Array.getElem?_append_left lt,h]

private theorem at_push {α : Type} {a : Array α} {i : Nat} {x y : α} (h : a[i]? = some x) : (a.push y)[i]? = some x := by
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp h
  rw [Array.getElem?_push_lt lt,← h,Array.getElem?_eq_getElem lt]

private theorem push_at {α : Type} {a : Array α} {i : Nat} {x y : α} (h : (a.push y)[i]? = some x) : a[i]? = some x ∨ i = a.size ∧ x = y := by
  rw [Array.getElem?_push] at h
  split at h
  · rename_i e; cases h; exact .inr ⟨e,rfl⟩
  · exact .inl h

private theorem first_new {first : Array (Option Nat)} {v : Option Nat} {k m : Nat} (h : ((first.push v)[k]?).join = some m) :
    (first[k]?).join = some m ∨ k = first.size ∧ v = some m := by
  rw [Array.getElem?_push] at h
  split at h
  · rename_i e; exact .inr ⟨e,by simpa using h⟩
  · exact .inl h

/-- One section more. -/
private theorem Sections.next {made : Option Nat} {x : Pieces} {n : Nat} {o : ObjectFile} {atoms : Array (Array Atom)} {count : Nat} {all : Array Piece} {first : Array (Option Nat)}
    (h : Sections made x n o atoms count all first) {s : Section} (at_ : o.sections[count]? = some s) :
    Sections made x n o atoms (count+1) all (first.push none) ∧ (Loaded made n s →
      Sections made x n o atoms (count+1) (all ++ (atoms[count]!).map (.ofAtom n count s)) (first.push (some all.size))) := by
  have old : ∀ {k m : Nat} {v}, (first[k]?).join = some m → ((first.push v)[k]?).join = some m := by
    intro k m v e
    rw [Array.getElem?_push]
    split
    · rename_i same; rw [same,Array.getElem?_eq_none (Nat.le_refl _)] at e; cases e
    · exact e
  constructor
  · refine ⟨by simp [h.size],h.grown,fun k m s hs e => ?_,fun i p hp => (h.only i p hp).imp id ?_,fun k m s hs e => ?_⟩
    · rcases first_new e with e | ⟨_,e⟩
      · exact h.each k m s hs e
      · cases e
    · rintro ⟨k,m,j,s,t,hs,e,rest⟩
      exact ⟨k,m,j,s,t,hs,old e,rest⟩
    · rcases first_new e with e | ⟨_,e⟩
      · exact h.loaded k m s hs e
      · cases e
  · intro plain
    obtain ⟨more,grown⟩ := h.grown
    refine ⟨by simp [h.size],⟨more ++ _,by rw [grown,Array.append_assoc]⟩,fun k m s' hs e j t ht => ?_,fun i p hp => ?_,fun k m s' hs e => ?_⟩
    · rcases first_new e with old_ | ⟨rfl,new⟩
      · exact at_old (h.each k m s' hs old_ j t ht)
      · cases new
        rw [h.size] at hs ht ⊢
        cases hs.symm.trans at_
        rw [Array.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,Array.getElem?_map,ht]
        rfl
    · rcases Nat.lt_or_ge i all.size with lt | ge
      · rw [Array.getElem?_append_left lt] at hp
        exact (h.only i p hp).imp id fun ⟨k,m,j,s,t,hs,e,rest⟩ => ⟨k,m,j,s,t,hs,old e,rest⟩
      · rw [Array.getElem?_append_right ge,Array.getElem?_map] at hp
        obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hp
        exact .inr ⟨count,all.size,i-all.size,s,t,at_,by rw [← h.size,Array.getElem?_push_size]; rfl,ht,by omega,rfl⟩
    · rcases first_new e with old_ | ⟨rfl,_⟩
      · exact h.loaded k m s' hs old_
      · rw [h.size] at hs
        cases hs.symm.trans at_
        exact plain

/-- One file more. -/
private theorem Lists.next {r : Resolved} {n : Nat} {x : Pieces} (h : Lists r n x) (none_ : x.commons = {}) {o : ObjectFile} (at_ : r.files[n]? = some o) {atoms : Array (Array Atom)}
    (divided : o.divide = .ok atoms) {all : Array Piece} {first : Array (Option Nat)} {count : Nat} (sections : Sections r.made x n o atoms count all first) :
    Lists r (n+1) { x with all, first := x.first.push first, atoms := x.atoms.push atoms } := by
  obtain ⟨a1,a2⟩ := h.files
  obtain ⟨more,grown⟩ := sections.grown
  have old : ∀ {i p}, x.all[i]? = some p → all[i]? = some p := fun e => by rw [grown]; exact at_old e
  -- A file before this one, or this one.
  have which : ∀ {f a}, (x.atoms.push atoms)[f]? = some a → f < n ∧ x.atoms[f]? = some a ∨ f = n ∧ a = atoms := by
    intro f a e
    rw [Array.getElem?_push] at e
    split at e
    · rename_i same; cases e; exact .inr ⟨same.trans a1,rfl⟩
    · exact .inl ⟨a1 ▸ (Array.getElem?_eq_some_iff.mp e).1,e⟩
  have firsts : ∀ {f}, f < n → (x.first.push first)[f]? = x.first[f]? := fun lt => by rw [Array.getElem?_push,ite_eq_right (by omega)]
  have now : (x.first.push first)[n]? = some first := by rw [← a2]; simp
  refine ⟨by simp [a1,a2],fun f o' lt ho => ?_,fun f k m o' s a ho hs ha e j t ht => ?_,fun i p f hp hf => ?_,fun f k m o' s ho hs e => ?_,fun name i e => by simp [none_] at e,fun a b i e => by simp [none_] at e⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · obtain ⟨a,d,e⟩ := h.atoms f o' lt ho
      exact ⟨a,d,by show (x.atoms.push atoms)[f]? = _; rw [Array.getElem?_push,ite_eq_right (by omega),e]⟩
    · cases at_.symm.trans ho
      exact ⟨atoms,divided,by show (x.atoms.push atoms)[f]? = _; rw [← a1]; simp⟩
  · rcases which ha with ⟨lt,ha⟩ | ⟨rfl,rfl⟩
    · have e : (((x.first.push first)[f]?).bind (·[k]?)).join = some m := e
      rw [firsts lt] at e
      exact old (h.each f k m o' s a ho hs ha e j t ht)
    · cases at_.symm.trans ho
      have e : (((x.first.push first)[f]?).bind (·[k]?)).join = some m := e
      rw [now] at e
      exact sections.each k m s hs e j t ht
  · rcases sections.only i p hp with hp | ⟨k,m,j,s,t,hs,e,ht,is,rfl⟩
    · obtain ⟨k,m,j,o',s,a,t,lt,ho,hs,ha,e,rest⟩ := h.only i p f hp hf
      refine ⟨k,m,j,o',s,a,t,Nat.lt_succ_of_lt lt,ho,hs,?_,?_,rest⟩
      · show (x.atoms.push atoms)[f]? = _
        rw [Array.getElem?_push,ite_eq_right (by omega),ha]
      · show (((x.first.push first)[f]?).bind (·[k]?)).join = _
        rw [firsts lt,e]
    · cases hf
      refine ⟨k,m,j,o,s,atoms,t,Nat.lt_succ_self _,at_,hs,?_,?_,ht,is,rfl⟩
      · show (x.atoms.push atoms)[n]? = _
        rw [← a1]; simp
      · show (((x.first.push first)[n]?).bind (·[k]?)).join = _
        rw [now]; exact e
  · have e : (((x.first.push first)[f]?).bind (·[k]?)).join = some m := e
    rcases Nat.lt_trichotomy f n with lt | rfl | gt
    · rw [firsts lt] at e
      exact h.loaded f k m o' s ho hs e
    · cases at_.symm.trans ho
      rw [now] at e
      exact sections.loaded k m s hs e
    · rw [Array.getElem?_eq_none (by simp; omega)] at e
      cases e

theorem make_lists {r : Resolved} {x : Pieces} (made : make r = .ok x) : Lists r r.files.size x := by
  unfold make at made
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at made
  obtain ⟨y,files,made⟩ := bind_ok.mp made
  obtain ⟨z,commons,made⟩ := bind_ok.mp made
  obtain ⟨x',functions,made⟩ := bind_ok.mp made
  cases made
  -- The files.
  have one : Lists r r.files.size y ∧ y.commons = {} := by
    have := loop_ok (P := fun before (x : Pieces) => Lists r before.length x ∧ x.commons = {}) files
      ⟨⟨⟨rfl,rfl⟩,fun f o lt => by simp at lt,fun f k m o s a _ _ ha => by simp at ha,fun i p f hp => by simp at hp,fun f k m o s _ _ e => by simp at e,fun name i e => by simp at e,fun a b i e => by simp at e⟩,rfl⟩ (by
      intro before n after x st place ⟨lists,none_⟩ step
      obtain ⟨len,at_⟩ : before.length = n ∧ n < r.files.size := by
        have := congrArg (fun l : List Nat => l[before.length]?) place
        simp only [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero] at this
        obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp this
        simp only [List.getElem_range',List.length_range',Std.Legacy.Range.size] at lt is
        omega
      subst len
      have here : r.files[before.length]? = some r.files[before.length]! := by rw [Array.getElem?_eq_getElem at_,getElem!_pos r.files _ at_]
      obtain ⟨_,_,step⟩ := bind_ok.mp step
      obtain ⟨atoms,divided,step⟩ := bind_ok.mp step
      obtain ⟨⟨all,first⟩,walked,step⟩ := bind_ok.mp step
      cases step
      refine ⟨_,rfl,?_⟩
      have sections : Sections r.made x before.length r.files[before.length]! atoms (List.range' 0 [:r.files[before.length]!.sections.size].size).length all first := by
        refine loop_ok (P := fun gone (c : Array Piece × Array (Option Nat)) => Sections r.made x before.length r.files[before.length]! atoms gone.length c.1 c.2) walked
          ⟨rfl,⟨#[],by simp⟩,fun k m s _ e => by simp at e,fun i p hp => .inl hp,fun k m s _ e => by simp at e⟩ ?_
        intro gone k rest c st place h step
        obtain ⟨len,at_⟩ : gone.length = k ∧ k < r.files[before.length]!.sections.size := by
          have := congrArg (fun l : List Nat => l[gone.length]?) place
          simp only [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero] at this
          obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp this
          simp only [List.getElem_range',List.length_range',Std.Legacy.Range.size] at lt is
          omega
        subst len
        have here : r.files[before.length]!.sections[gone.length]? = some r.files[before.length]!.sections[gone.length]! := by
          rw [Array.getElem?_eq_getElem at_,getElem!_pos r.files[before.length]!.sections _ at_]
        have more := h.next here
        rw [List.length_append,List.length_singleton]
        split at step
        · cases step; exact ⟨_,rfl,more.1⟩
        · rename_i kept
          obtain ⟨d,ran,step⟩ := bind_ok.mp step
          cases step
          refine ⟨_,rfl,?_⟩
          rw [pushed ran]
          refine more.2 ⟨?_,fun info => ?_⟩
          · simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at kept; exact kept.1
          · exact (by simpa [info] using kept : _ ∧ _).2
      rw [List.length_append,List.length_singleton]
      exact ⟨lists.next none_ here divided sections,none_⟩)
    simpa [Std.Legacy.Range.size] using this
  -- Tentative storage.
  have two : Lists r r.files.size z := by
    rw [← Array.forIn_toList] at commons
    refine loop_ok (P := fun _ (x : Pieces) => Lists r r.files.size x) commons one.1 ?_
    intro before g after x st _ h step
    split at step
    · cases step
      refine ⟨_,rfl,h.files,h.atoms,fun f k m o s a ho hs ha e j t ht => at_push (h.each f k m o s a ho hs ha e j t ht),fun i p f hp hf => ?_,h.loaded,fun name i e => ?_,fun a b i ha hb => ?_⟩
      · rcases push_at hp with hp | ⟨_,rfl⟩
        · exact h.only i p f hp hf
        · cases hf
      · rw [Std.HashMap.getElem?_insert] at e
        split at e
        · cases e; exact ⟨_,Array.getElem?_push_size,rfl⟩
        · obtain ⟨p,hp,none_⟩ := h.commons name i e
          exact ⟨p,at_push hp,none_⟩
      · -- The new one is after all others.
        have old : ∀ c, x.commons[c]? = some i → i < x.all.size := fun c e => by
          obtain ⟨p,hp,_⟩ := h.commons c i e
          exact (Array.getElem?_eq_some_iff.mp hp).1
        rw [Std.HashMap.getElem?_insert] at ha hb
        split at ha <;> split at hb
        · rename_i ea eb; exact (eq_of_beq ea).symm.trans (eq_of_beq eb)
        · cases ha; exact absurd (old b hb) (Nat.lt_irrefl _)
        · cases hb; exact absurd (old a ha) (Nat.lt_irrefl _)
        · exact h.one a b i ha hb
    · cases step; exact ⟨_,rfl,h⟩
  -- Unwind records change none of this.
  refine loop_ok (P := fun _ (x : Pieces) => Lists r r.files.size x) functions two ?_
  intro before file after x st _ h step
  obtain ⟨_,_,step⟩ := bind_ok.mp step
  obtain ⟨_,_,step⟩ := bind_ok.mp step
  obtain ⟨_,_,step⟩ := bind_ok.mp step
  cases step
  exact ⟨_,rfl,h.files,h.atoms,h.each,h.only,h.loaded,h.commons,h.one⟩

end Pieces
end MachoLink
