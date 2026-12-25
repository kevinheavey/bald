/-! Which copy of a COMDAT group a patch keeps.

Many files can have a copy of the same inline function. A full link keeps the copy of the first file. A patch may keep a
later one, the *holder's*, if it is equal, so that the callers in all other files stay as they are. It then notes which
files stand *ahead* of the holder. `Noted` says what these notes promise, and `noted_right` that the program has the copy
that a full link keeps, or an equal one. `Patch` lists what Bald does for a group when files change, and `patched` proves
that the notes are right again afterwards. In every other case Bald links in full.

This is about one group and any kind of output. Which files take part, and that two files which stay keep their order, is
checked in `bald-elf-replace-demand-order`. -/
namespace FirstCopy
variable {File Copy : Type}

/-- The copies that files have of one group. -/
abbrev Copies (File Copy : Type) := File → Option Copy

/-- What does not change: the order of the files in the link, and which copies are equal (`bald-elf-replace-same-copies`). -/
structure Order (File Copy : Type) where
  place : File → Nat
  apart : ∀ f g, place f = place g → f = g
  alike : Copy → Copy → Prop
  equal : Equivalence alike

/-- The files have equal copies. -/
def Order.Same (o : Order File Copy) (a b : Copies File Copy) (f g : File) : Prop :=
  ∃ x y, a f = some x ∧ b g = some y ∧ o.alike x y

/-- `f` is the first of the files `among` that has a copy. A full link keeps that of the first of all. -/
def Order.First (o : Order File Copy) (c : Copies File Copy) (among : File → Prop) (f : File) : Prop :=
  among f ∧ c f ≠ none ∧ ∀ g, among g → c g ≠ none → o.place f ≤ o.place g

/-- **What the notes promise.** The holder has a copy, those ahead have equal ones, and no other file is before all of these. -/
structure Noted (o : Order File Copy) (c : Copies File Copy) (holder : File) (ahead : File → Prop) : Prop where
  held : c holder ≠ none
  same : ∀ f, ahead f → o.Same c c f holder
  rest : ∀ g, c g ≠ none → ∃ f, (f = holder ∨ ahead f) ∧ c f ≠ none ∧ o.place f ≤ o.place g

/-- **What Bald does** for a group. `edited` files have the copies `old` before and `new` after the edit. Each condition
is what the function named with it checks.

`unmasked` occurs in three cases: if a file ahead of the holder loses its copy, the next one could be a file that was
behind it and before the holder. Bald then links in full. (Only a file that a patch has laid out can be there: when a
file becomes the holder, all others are behind it.) -/
inductive Patch (o : Order File Copy) (old new : Copies File Copy) (edited : File → Prop) (holder : File) (ahead : File → Prop) :
    File → (File → Prop) → Prop where
  /-- The holder is not edited, and stays. Each edited file with a copy is behind a file that is the holder or ahead of it
  (`any_before`), or its copy is equal to the holder's, and it is `noted` as ahead (`settle`, `beat`). -/
  | stays {noted : File → Prop} (quiet : ¬edited holder)
      (noted_same : ∀ e, noted e → edited e ∧ o.Same new new e holder)
      (others : ∀ e, edited e → new e ≠ none → ¬noted e →
        ∃ u, (u = holder ∨ noted u ∨ ahead u ∧ ¬edited u) ∧ o.place u ≤ o.place e)
      (unmasked : (∀ u, ahead u → new u ≠ none) ∨ ∀ g, ¬edited g → ¬ahead g → new g ≠ none → o.place holder ≤ o.place g) :
      Patch o old new edited holder ahead holder (fun f => noted f ∨ ahead f ∧ ¬edited f)
  /-- The first of several files gets the name (`first_copies`): of the edited ones, the holder, and one ahead of it if
  that has another copy now (`overtaken`). None that is left out is before all of these. If the holder is not edited, an
  edited file with another copy is before those ahead (`settle`). -/
  | taken {among : File → Prop} {k} (first : o.First new among k)
      (cover : ∀ f, edited f ∨ f = holder ∨ ahead f → new f ≠ none → ∃ g, among g ∧ new g ≠ none ∧ o.place g ≤ o.place f)
      (has : new holder ≠ none)
      (unmasked : (∀ u, ahead u → new u ≠ none) ∨ ∀ g, ¬edited g → ¬ahead g → new g ≠ none → o.place holder ≤ o.place g) :
      Patch o old new edited holder ahead k (fun _ => False)
  /-- The holder is edited and keeps a copy, and the first file ahead of it that is not edited still has an equal one
  (`overtaken`). The first edited file is the holder, or it comes before that file (`handed_over`). -/
  | keeps {u k} (edits : edited holder) (stands : ahead u ∧ ¬edited u) (equal : o.Same new new u holder)
      (first : o.First new edited k)
      (handed_over : k = holder ∨ ∀ v, ahead v → ¬edited v → o.place k ≤ o.place v)
      (unmasked : (∀ u, ahead u → new u ≠ none) ∨ ∀ g, ¬edited g → ¬ahead g → new g ≠ none → o.place holder ≤ o.place g) :
      Patch o old new edited holder ahead k (fun f => k = holder ∧ ahead f ∧ ¬edited f)
  /-- The holder has no copy any more, or there was none. The first of all files that have one gets the name (`heirs`,
  `overtaken`). -/
  | first {k} (first : o.First new (fun _ => True) k) : Patch o old new edited holder ahead k (fun _ => False)

theorem Order.Same.symm {o : Order File Copy} {a b : Copies File Copy} {f g : File} (h : o.Same a b f g) : o.Same b a g f :=
  let ⟨x,y,p,q,r⟩ := h; ⟨y,x,q,p,o.equal.symm r⟩

theorem Order.Same.trans {o : Order File Copy} {a b c : Copies File Copy} {f g i : File} (h : o.Same a b f g) (k : o.Same b c g i) :
    o.Same a c f i := by
  obtain ⟨x,y,p,q,r⟩ := h
  obtain ⟨y',z,q',s,t⟩ := k
  cases Option.some.inj (q.symm.trans q')
  exact ⟨x,z,p,s,o.equal.trans r t⟩

theorem Order.Same.has {o : Order File Copy} {a b : Copies File Copy} {f g : File} (h : o.Same a b f g) : a f ≠ none ∧ b g ≠ none := by
  obtain ⟨x,y,p,q,_⟩ := h
  simp [p,q]

/-- **The program has the copy that a full link keeps, or an equal one.** -/
theorem noted_right {o : Order File Copy} {c : Copies File Copy} {holder : File} {ahead : File → Prop} (n : Noted o c holder ahead)
    {f : File} (full : o.First c (fun _ => True) f) : o.Same c c holder f := by
  obtain ⟨u,is,has,before⟩ := n.rest f full.2.1
  cases o.apart _ _ (Nat.le_antisymm before (full.2.2 u trivial has))
  rcases is with rfl | is
  · obtain ⟨x,h⟩ := Option.ne_none_iff_exists'.mp has
    exact ⟨x,x,h,h,o.equal.refl x⟩
  · exact (n.same _ is).symm

/-- The file that a full link takes needs no notes. -/
theorem first_noted {o : Order File Copy} {c : Copies File Copy} {k : File} (h : o.First c (fun _ => True) k) :
    Noted o c k (fun _ => False) :=
  ⟨h.2.1,fun _ h => h.elim,fun g has => ⟨k,Or.inl rfl,h.2.1,h.2.2 g trivial has⟩⟩

/-- **After a patch the notes are right again**, for the holder and the files ahead of it that the patch notes. -/
theorem patched {o : Order File Copy} {old new : Copies File Copy} {edited ahead ahead' : File → Prop} {holder k : File}
    (before : Noted o old holder ahead) (same : ∀ f, ¬edited f → old f = new f)
    (patch : Patch o old new edited holder ahead k ahead') : Noted o new k ahead' := by
  -- An unedited file with a copy has one of the first files at or before it, which may have lost its copy to the edit.
  have rest : ((∀ u, ahead u → new u ≠ none) ∨ ∀ g, ¬edited g → ¬ahead g → new g ≠ none → o.place holder ≤ o.place g) →
      ∀ g, ¬edited g → new g ≠ none → ∃ u, (u = holder ∨ ahead u ∧ new u ≠ none) ∧ o.place u ≤ o.place g := by
    intro unmasked g quiet has
    by_cases is : ahead g
    · exact ⟨g,Or.inr ⟨is,has⟩,Nat.le_refl _⟩
    · rcases unmasked with all | behind
      · obtain ⟨u,is,_,le⟩ := before.rest g (same g quiet ▸ has)
        exact ⟨u,is.imp id fun h => ⟨h,all u h⟩,le⟩
      · exact ⟨holder,Or.inl rfl,behind g quiet is has⟩
  have still : ∀ u, ¬edited holder → ahead u → ¬edited u → o.Same new new u holder := by
    intro u quiet is fixed
    have h := before.same u is
    unfold Order.Same at h ⊢
    rwa [same u fixed,same holder quiet] at h
  cases patch with
  | first h => exact first_noted h
  | stays quiet noted_same others unmasked =>
    rename_i noted
    have held : new holder ≠ none := same holder quiet ▸ before.held
    -- An edited file is noted, or behind a file that is.
    have edits : ∀ e, edited e → new e ≠ none → ∃ f, (f = holder ∨ noted f ∨ ahead f ∧ ¬edited f) ∧ new f ≠ none ∧ o.place f ≤ o.place e := by
      intro e comes has
      by_cases is : noted e
      · exact ⟨e,Or.inr (Or.inl is),has,Nat.le_refl _⟩
      · obtain ⟨u,is,le⟩ := others e comes has is
        refine ⟨u,is,?_,le⟩
        rcases is with rfl | is | ⟨is,fixed⟩
        · exact held
        · exact (noted_same u is).2.has.1
        · exact (still u quiet is fixed).has.1
    refine ⟨held,fun f is => is.elim (fun h => (noted_same f h).2) fun h => still f quiet h.1 h.2,fun g has => ?_⟩
    by_cases comes : edited g
    · exact edits g comes has
    · obtain ⟨u,is,le⟩ := rest unmasked g comes has
      rcases is with rfl | ⟨is,there⟩
      · exact ⟨u,Or.inl rfl,held,le⟩
      · by_cases moved : edited u
        · obtain ⟨f,is,there,lt⟩ := edits u moved there
          exact ⟨f,is,there,Nat.le_trans lt le⟩
        · exact ⟨u,Or.inr (Or.inr ⟨is,moved⟩),there,le⟩
  | taken first cover has unmasked =>
    have least : ∀ f, edited f ∨ f = holder ∨ ahead f → new f ≠ none → o.place k ≤ o.place f := fun f is there =>
      let ⟨g,is,there,le⟩ := cover f is there; Nat.le_trans (first.2.2 g is there) le
    refine first_noted ⟨trivial,first.2.1,fun g _ there => ?_⟩
    by_cases moved : edited g
    · exact least g (Or.inl moved) there
    · obtain ⟨u,is,le⟩ := rest unmasked g moved there
      refine Nat.le_trans (least u (Or.inr (is.imp id And.left)) ?_) le
      exact is.elim (fun is => is ▸ has) And.right
  | keeps edits stands equal first handed_over unmasked =>
    rename_i u
    have lead := first.2.2 holder edits equal.has.2
    -- All that were ahead had copies equal to the one of `u`, which did not change.
    have alike : ∀ f, ahead f → ¬edited f → o.Same new new f holder := by
      intro f is fixed
      have h := (before.same f is).trans (before.same u stands.1).symm
      have h : o.Same new new f u := by
        unfold Order.Same at h ⊢
        rwa [same f fixed,same u stands.2] at h
      exact h.trans equal
    refine ⟨first.2.1,fun f ⟨eq,is,fixed⟩ => eq ▸ alike f is fixed,fun g has => ?_⟩
    by_cases moved : edited g
    · exact ⟨k,Or.inl rfl,first.2.1,first.2.2 g moved has⟩
    · obtain ⟨v,is,le⟩ := rest unmasked g moved has
      rcases is with rfl | ⟨is,there⟩
      · exact ⟨k,Or.inl rfl,first.2.1,Nat.le_trans lead le⟩
      · by_cases moved : edited v
        · exact ⟨k,Or.inl rfl,first.2.1,Nat.le_trans (first.2.2 v moved there) le⟩
        · rcases handed_over with eq | before
          · exact ⟨v,Or.inr ⟨eq,is,moved⟩,there,le⟩
          · exact ⟨k,Or.inl rfl,first.2.1,Nat.le_trans (before v is moved) le⟩
/-! The assumptions hold together. Files 0 and 2 have equal copies, and 2 is the holder. An edit gives file 1 another copy
(`stays`). The program keeps that of file 2, which is equal to the first one. -/
namespace Example

def order : Order Nat Bool := ⟨id,fun _ _ h => h,Eq,⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩
def old : Copies Nat Bool | 0 | 2 => some true | _ => none
def new : Copies Nat Bool | 0 | 2 => some true | 1 => some false | _ => none

theorem noted : Noted order old 2 (· = 0) where
  held := by simp [old]
  same f h := by subst h; exact ⟨true,true,rfl,rfl,rfl⟩
  rest g h := ⟨0,.inr rfl,by simp [old],Nat.zero_le _⟩

theorem stays : Patch order old new (· = 1) 2 (· = 0) 2 fun f => False ∨ f = 0 ∧ ¬f = 1 :=
  .stays (by simp) (fun _ h => h.elim) (fun e is _ _ => ⟨0,.inr (.inr ⟨rfl,by simp⟩),is ▸ Nat.zero_le 1⟩)
    (.inl fun u is => by subst is; simp [new])

example : ∃ f, order.First new (fun _ => True) f ∧ order.Same new new 2 f :=
  have first : order.First new (fun _ => True) 0 := ⟨trivial,by simp [new],fun _ _ _ => Nat.zero_le _⟩
  ⟨0,first,noted_right (patched noted (fun f h => by match f with
    | 0 | 1 | 2 | _ + 3 => simp_all [old,new]) stays) first⟩

end Example

end FirstCopy

#print axioms FirstCopy.noted_right
#print axioms FirstCopy.patched
