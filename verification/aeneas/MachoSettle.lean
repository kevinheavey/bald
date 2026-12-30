import MachoAppend
import MachoRoutes
import MachoSlotRoom

/-! `settle` in `bald-macho-section-merge`: each atom gets a place in a section that may hold it, and the table of placements says where. -/
open Aeneas Aeneas.Std Result bald_macho_section_merge
open LoopInverse (step got rounds indexed)
open MachoLink.Bald (Part Packed)
open MachoAppend (Holds listed append_keeps pushed)
open MachoRoutes
open MachoRows (look)
namespace MachoSettle
-- Some steps below are needed in only one of the two overflow modes.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The type of a section, such as code or zeros. -/
def kind (flags : Std.U32) : Std.U32 := flags &&& bald_macho_types.SECTION_TYPE

/-- **An atom in a section that may hold it.** `sec` is the input, `s` the output section and `x` the atom's place there. -/
structure Suits (separate : Bool) (routing : bald_macho_section_renames.Routing) (sec : bald_macho_input.MachoSection) (s : bald_macho_core.OutSec) (x : Part) : Prop where
  room : sec.size.val ≤ x.room
  align : x.align = sec.align_pow2.val
  /-- C strings only ask for an aligned address. The others keep their place between two multiples of the alignment. -/
  modulus : x.modulus%2^x.align = (if kind sec.flags = bald_macho_types.S_CSTRING_LITERALS then 0 else sec.alignment_offset.val)%2^x.align
  names : ∃ n, section_names sec separate routing = ok n ∧ Bears s n
  type : kind sec.flags = kind s.flags ∨ ∃ f, kind f = kind s.flags ∧ bald_macho_input.MachoSection.compatible_type sec f = ok true
  code : (sec.flags &&& ATTRIBUTES) &&& s.flags = sec.flags &&& ATTRIBUTES

/-- An incremental image has room to grow for atoms that are not absurdly large. -/
def Modest (room : Room) (sec : bald_macho_input.MachoSection) : Prop := room.incremental = true → sec.size.val < 2^50 ∧ room.slack.frames.val ≤ 1000

theorem slot_is {room : Room} {out : bald_macho_core.OutSec} {sec : bald_macho_input.MachoSection} {b v} (modest : Modest room sec)
    (grows : Room.grows room out = ok b) (run : Room.slot room b out sec.flags sec.size = ok v) : sec.size.val ≤ v.val := by
  unfold Room.slot at run
  cases b with
  | false => rw [got (show ok sec.size = ok v from run)]
  | true =>
    have on : room.incremental = true := by
      cases no : room.incremental with
      | true => rfl
      | false =>
        unfold Room.grows at grows
        simp [no] at grows
    rw [ite_eq_left rfl] at run
    obtain ⟨_,_,run⟩ := step run
    obtain ⟨_,_,run⟩ := step run
    exact MachoSlotRoom.atom_slot (modest on).1 (modest on).2 run

theorem bits_type (f g a t : BitVec 32) : (f ||| (g &&& a)) &&& t = (f &&& t) ||| (g &&& (a &&& t)) := by
  apply BitVec.eq_of_getElem_eq; intro i _
  simp only [BitVec.getElem_and,BitVec.getElem_or]
  cases f[i] <;> cases g[i] <;> cases a[i] <;> cases t[i] <;> rfl
theorem bits_own (x y : BitVec 32) : x &&& (y ||| x) = x := by
  apply BitVec.eq_of_getElem_eq; intro i _
  simp only [BitVec.getElem_and,BitVec.getElem_or]
  cases x[i] <;> cases y[i] <;> rfl
theorem bits_more {x y : BitVec 32} (z : BitVec 32) (h : x &&& y = x) : x &&& (y ||| z) = x := by
  apply BitVec.eq_of_getElem_eq; intro i _
  have := congrArg (·[i]) h
  simp only [BitVec.getElem_and,BitVec.getElem_or] at this ⊢
  revert this
  cases x[i] <;> cases y[i] <;> cases z[i] <;> simp

/-- The attributes don't change a type. -/
theorem kind_or (f g : Std.U32) : kind (f ||| (g &&& ATTRIBUTES)) = kind f := by
  apply UScalar.eq_of_val_eq
  have : ATTRIBUTES.bv &&& bald_macho_types.SECTION_TYPE.bv = 0#32 := by
    unfold ATTRIBUTES bald_macho_types.S_ATTR_PURE_INSTRUCTIONS bald_macho_types.S_ATTR_SOME_INSTRUCTIONS bald_macho_types.SECTION_TYPE; decide
  show ((f.bv ||| (g.bv &&& ATTRIBUTES.bv)) &&& bald_macho_types.SECTION_TYPE.bv).toNat = (f.bv &&& bald_macho_types.SECTION_TYPE.bv).toNat
  generalize ATTRIBUTES.bv = a at *
  generalize bald_macho_types.SECTION_TYPE.bv = t at *
  congr 1
  change BitVec 32 at a t
  rw [bits_type,‹a &&& t = 0#32›]
  simp

/-- The remainder that an atom asks for. -/
theorem modulus_is {sec : bald_macho_input.MachoSection} {m} (run : bald_macho_input.MachoSection.alignment_modulus sec = ok m) :
    m.val = if kind sec.flags = bald_macho_types.S_CSTRING_LITERALS then 0 else sec.alignment_offset.val := by
  unfold bald_macho_input.MachoSection.alignment_modulus at run
  obtain ⟨t,t_,run⟩ := step run
  obtain rfl : kind sec.flags = t := got t_
  split at run <;> rename_i c <;> rw [← got run]
  · rw [ite_eq_left c]; rfl
  · rw [ite_eq_right c]

/-- **One atom.** -/
theorem place_is {separate : Bool} {routing : bald_macho_section_renames.Routing} {s s' : bald_macho_core.OutSec} {l : List Part} (h : Holds s l) {atom : bald_macho_ids.AtomId}
    {sec : bald_macho_input.MachoSection} {room : Room} {o : Std.U64} (modest : Modest room sec) {n} (n_ : section_names sec separate routing = ok n) (bears : Bears s n)
    (run : place s atom sec room = ok (.Ok o,s')) :
    ∃ x : Part, x.object = atom.object.val ∧ x.index = atom.section.val ∧ x.offset = o.val ∧ Holds s' (l ++ [x]) ∧ Suits separate routing sec s' x ∧
      s'.segname = s.segname ∧ s'.sectname = s.sectname ∧ s'.zerofill = s.zerofill ∧ ∃ g, s'.flags = s.flags ||| (g &&& ATTRIBUTES) := by
  have go : ∀ {slot m o' b}, (kind sec.flags = kind s.flags ∨ bald_macho_input.MachoSection.compatible_type sec s.flags = ok true) → 
      Room.grows room s = ok b → Room.slot room b s sec.flags sec.size = ok slot → bald_macho_input.MachoSection.alignment_modulus sec = ok m →
      append s atom ⟨m,sec.align_pow2,sec.flags⟩ slot = ok (o',s') → core.option.Option.ok_or o' Misfit.Size = ok (.Ok o) → ∃ x : Part, x.object = atom.object.val ∧ x.index = atom.section.val ∧ x.offset = o.val ∧ Holds s' (l ++ [x]) ∧ Suits separate routing sec s' x ∧
      s'.segname = s.segname ∧ s'.sectname = s.sectname ∧ s'.zerofill = s.zerofill ∧ ∃ g, s'.flags = s.flags ||| (g &&& ATTRIBUTES) := by
    intro slot m o' b type grows room_ pad added found
    cases o' with
    | none => simp [core.option.Option.ok_or] at found
    | some o1 =>
    obtain rfl : o1 = o := by simpa [core.option.Option.ok_or] using found
    obtain ⟨holds,_,_,seg,sect,zero,flags⟩ := append_keeps h added
    refine ⟨_,rfl,rfl,rfl,holds,⟨slot_is modest grows room_,rfl,?_,⟨n,n_,by rw [Bears,seg,sect]; exact bears⟩,?_,?_⟩,seg,sect,zero,_,flags⟩
    · show m.val%2^sec.align_pow2.val = _
      rw [modulus_is pad]
    · rw [flags]
      rcases type with t | t
      · exact .inl (by rw [kind_or]; exact t)
      · exact .inr ⟨s.flags,by rw [kind_or],t⟩
    · rw [flags]
      apply UScalar.eq_of_val_eq
      show ((sec.flags.bv &&& ATTRIBUTES.bv) &&& (s.flags.bv ||| (sec.flags.bv &&& ATTRIBUTES.bv))).toNat = (sec.flags.bv &&& ATTRIBUTES.bv).toNat
      generalize ATTRIBUTES.bv = a
      congr 1
      change BitVec 32 at a
      exact bits_own ..
  unfold place at run
  simp only [lift,bind_ok] at run
  split at run
  · obtain ⟨b,agree,run⟩ := step run
    cases b with
    | false => simp at run
    | true =>
    simp only [ite_true] at run
    split at run
    · simp at run
    obtain ⟨_,grows,run⟩ := step run
    obtain ⟨_,room_,run⟩ := step run
    obtain ⟨_,pad,run⟩ := step run
    obtain ⟨⟨_,_⟩,added,run⟩ := step run
    obtain ⟨_,found,run⟩ := step run
    obtain ⟨rfl,rfl⟩ : _ = _ ∧ _ = s' := by simpa using got run
    exact go (.inr agree) grows room_ pad added found
  · rename_i same
    split at run
    · simp at run
    obtain ⟨_,grows,run⟩ := step run
    obtain ⟨_,room_,run⟩ := step run
    obtain ⟨_,pad,run⟩ := step run
    obtain ⟨⟨_,_⟩,added,run⟩ := step run
    obtain ⟨_,found,run⟩ := step run
    obtain ⟨rfl,rfl⟩ : _ = _ ∧ _ = s' := by simpa using got run
    exact go (.inl (by simp only [bne_iff_ne,ne_eq,Decidable.not_not] at same; exact same.symm)) grows room_ pad added found

/-! ## All atoms -/

variable {separate : Bool} {routing : bald_macho_section_renames.Routing} {objects : Slice bald_macho_input.MachoObject}

theorem Suits.grow {sec : bald_macho_input.MachoSection} {s s' : bald_macho_core.OutSec} {x : Part} (h : Suits separate routing sec s x) (seg : s'.segname = s.segname)
    (sect : s'.sectname = s.sectname) {g} (flags : s'.flags = s.flags ||| (g &&& ATTRIBUTES)) : Suits separate routing sec s' x := by
  obtain ⟨n,n_,bears⟩ := h.names
  have same : kind s'.flags = kind s.flags := by rw [flags,kind_or]
  refine ⟨h.room,h.align,h.modulus,⟨n,n_,by rw [Bears,seg,sect]; exact bears⟩,by rw [same]; exact h.type,?_⟩
  have old := h.code
  rw [flags]
  apply UScalar.eq_of_val_eq
  have old := congrArg UScalar.bv old
  change (sec.flags.bv &&& ATTRIBUTES.bv) &&& s.flags.bv = sec.flags.bv &&& ATTRIBUTES.bv at old
  show ((sec.flags.bv &&& ATTRIBUTES.bv) &&& (s.flags.bv ||| (g.bv &&& ATTRIBUTES.bv))).toNat = (sec.flags.bv &&& ATTRIBUTES.bv).toNat
  congr 1
  exact bits_more _ old

theorem zeros_kind {f g : Std.U32} (same : kind f = kind g) : bald_macho_types.is_zerofill_type f = bald_macho_types.is_zerofill_type g := by
  unfold bald_macho_types.is_zerofill_type
  have same : f &&& bald_macho_types.SECTION_TYPE = g &&& bald_macho_types.SECTION_TYPE := same
  rw [same]

/-- An atom's place in the list of its section. -/
def Is (atom : bald_macho_ids.AtomId) (x : Part) : Prop := x.object = atom.object.val ∧ x.index = atom.section.val

/-- **What merging has done** for the atoms `done`: the output sections `os`, their atoms `ls`, and the table `p`. -/
structure Merged (separate : Bool) (routing : bald_macho_section_renames.Routing) (objects : Slice bald_macho_input.MachoObject) (done : List bald_macho_ids.AtomId)
    (os : List bald_macho_core.OutSec) (ls : List (List Part)) (p : bald_macho_core.MachoPlacements) : Prop where
  holds : List.Forall₂ Holds os ls
  suits : ∀ (i : Nat) s l x, os[i]? = some s → ls[i]? = some l → x ∈ l → ∃ atom ∈ done, Is atom x ∧ ∃ sec, input objects atom = ok sec ∧ Suits separate routing sec s x
  /-- The table has a place for each of them, and the section there has the atom at the same offset. -/
  places : ∀ atom ∈ done, ∃ q l x, look p atom.object.val atom.section.val = some q ∧ ls[q.out_sec.val]? = some l ∧ x ∈ l ∧ Is atom x ∧ x.offset = q.offset.val
  others : ∀ o k, (∀ atom ∈ done, ¬ (o = atom.object.val ∧ k = atom.section.val)) → look p o k = none
  zeros : ∀ s ∈ os, bald_macho_types.is_zerofill_type s.flags = ok s.zerofill

theorem Merged.none {p : bald_macho_core.MachoPlacements} (empty : ∀ o k, look p o k = none) : Merged separate routing objects [] [] [] p :=
  ⟨.nil,by simp,by simp,fun o k _ => empty o k,by simp⟩

/-- An output section starts empty. -/
theorem Merged.start {done os ls p} (h : Merged separate routing objects done os ls p) {t : bald_macho_core.OutSec} (empty : Holds t [])
    (zero : bald_macho_types.is_zerofill_type t.flags = ok t.zerofill) : Merged separate routing objects done (os ++ [t]) (ls ++ [[]]) p := by
  have long := h.holds.length_eq
  refine ⟨List.rel_append h.holds (.cons empty .nil),?_,?_,h.others,?_⟩
  · intro i s l x hs hl hx
    have less : i < ls.length := by
      by_contra out
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt out) with e | e
      · subst e; simp at hl; subst hl; simp at hx
      · rw [List.getElem?_eq_none (by simp; omega)] at hl; simp at hl
    rw [List.getElem?_append_left less] at hl
    rw [List.getElem?_append_left (by omega)] at hs
    exact h.suits i s l x hs hl hx
  · intro atom m
    obtain ⟨q,l,x,h1,h2,h3⟩ := h.places atom m
    exact ⟨q,l,x,h1,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1]; exact h2,h3⟩
  · intro s m
    rcases List.mem_append.mp m with m | m
    · exact h.zeros s m
    · obtain rfl := List.mem_singleton.mp m; exact zero

/-- **One more atom.** -/
theorem Merged.more {done os ls p p'} (h : Merged separate routing objects done os ls p) {atom : bald_macho_ids.AtomId} {sec} (sec_ : input objects atom = ok sec) {i : Nat}
    {s s' : bald_macho_core.OutSec} {l : List Part} {x : Part} (hs : os[i]? = some s) (hl : ls[i]? = some l) (is : Is atom x) (holds : Holds s' (l ++ [x]))
    (suits : Suits separate routing sec s' x) (seg : s'.segname = s.segname) (sect : s'.sectname = s.sectname) (zero : s'.zerofill = s.zerofill) {g}
    (flags : s'.flags = s.flags ||| (g &&& ATTRIBUTES)) {q : bald_macho_core.Placement} (at_ : q.out_sec.val = i) (offset : x.offset = q.offset.val)
    (table : ∀ o k, look p' o k = if o = atom.object.val ∧ k = atom.section.val then some q else look p o k) :
    Merged separate routing objects (done ++ [atom]) (os.set i s') (ls.set i (l ++ [x])) p' := by
  have li := (List.getElem?_eq_some_iff.mp hs).1
  have ll := (List.getElem?_eq_some_iff.mp hl).1
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine List.forall₂_iff_get.mpr ⟨by simp [h.holds.length_eq],fun j h1 h2 => ?_⟩
    simp only [List.get_eq_getElem,List.getElem_set]
    split
    · exact holds
    · exact (List.forall₂_iff_get.mp h.holds).2 j (by simpa using h1) (by simpa using h2)
  · intro j t m y ht hm hy
    by_cases same : i = j
    · subst same
      rw [List.getElem?_set_self li] at ht
      rw [List.getElem?_set_self ll] at hm
      obtain rfl := Option.some.inj ht
      obtain rfl := Option.some.inj hm
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨a,a_,is,sec,sec_,su⟩ := h.suits i s l y hs hl hy
        exact ⟨a,List.mem_append_left _ a_,is,sec,sec_,su.grow seg sect flags⟩
      · obtain rfl := List.mem_singleton.mp hy
        exact ⟨atom,by simp,is,sec,sec_,suits⟩
    · rw [List.getElem?_set_ne same] at ht hm
      obtain ⟨a,a_,rest⟩ := h.suits j t m y ht hm hy
      exact ⟨a,List.mem_append_left _ a_,rest⟩
  · intro a m
    rw [table]
    by_cases same : a.object.val = atom.object.val ∧ a.section.val = atom.section.val
    · exact ⟨q,_,x,ite_eq_left same,by rw [at_,List.getElem?_set_self ll],by simp,⟨is.1.trans same.1.symm,is.2.trans same.2.symm⟩,offset⟩
    · rw [ite_eq_right same]
      rcases List.mem_append.mp m with m | m
      · obtain ⟨r,l',y,h1,h2,h3,h4⟩ := h.places a m
        by_cases here_ : i = r.out_sec.val
        · refine ⟨r,_,y,h1,by rw [← here_,List.getElem?_set_self ll],?_,h4⟩
          rw [← here_,hl] at h2
          obtain rfl := Option.some.inj h2
          exact List.mem_append_left _ h3
        · exact ⟨r,l',y,h1,by rw [List.getElem?_set_ne here_]; exact h2,h3,h4⟩
      · obtain rfl := List.mem_singleton.mp m; exact absurd ⟨rfl,rfl⟩ same
  · intro o k none_
    rw [table,ite_eq_right (none_ atom (by simp))]
    exact h.others o k fun a m => none_ a (List.mem_append_left _ m)
  · intro t m
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact h.zeros t m
    · rw [zero,← h.zeros s (List.mem_of_getElem? hs)]
      exact zeros_kind (by rw [flags,kind_or])

/-! ## The loop -/

/-- An element of a vector that is changed. -/
theorem picked {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} {back} (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x,back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at run
  unfold alloc.vec.Vec.index_mut_usize at run
  obtain ⟨y,y_,run⟩ := step run
  obtain ⟨rfl,rfl⟩ : y = x ∧ _ = back := by simpa using got run
  exact ⟨indexed y_,fun y => by simp [Slice.set]⟩

/-- What a slice iterator gives. -/
theorem next_is {α : Type} {it it' : core.slice.iter.Iter α} {o : Option α} (run : core.slice.iter.IteratorSliceIter.next it = ok (o,it')) :
    (o = none ∧ it.slice.val.length ≤ it.i) ∨ ∃ x, o = some x ∧ it.slice.val[it.i]? = some x ∧ it'.slice = it.slice ∧ it'.i = it.i+1 := by
  unfold core.slice.iter.IteratorSliceIter.next at run
  split at run
  · rename_i less
    obtain ⟨rfl,rfl⟩ : _ = o ∧ _ = it' := by simpa using got run
    exact .inr ⟨_,rfl,List.getElem?_eq_getElem _,rfl,rfl⟩
  · rename_i past
    obtain ⟨rfl,_⟩ : _ = o ∧ _ = it' := by simpa using got run
    exact .inl ⟨rfl,Nat.le_of_not_lt past⟩

/-- A new output section has the names and the type of its first atom. -/
theorem output_is {sec : bald_macho_input.MachoSection} {n} {t : bald_macho_core.OutSec} (run : output_section sec n = ok t) :
    Bears t n ∧ Holds t [] ∧ bald_macho_types.is_zerofill_type t.flags = ok t.zerofill := by
  unfold output_section at run
  obtain ⟨a,b⟩ := n
  obtain ⟨_,x1,run⟩ := step run
  obtain ⟨_,x2,run⟩ := step run
  obtain ⟨_,x3,run⟩ := step run
  obtain ⟨_,x4,run⟩ := step run
  obtain rfl := got run
  refine ⟨⟨x1,x2⟩,.none (by simp) ?_,x4⟩
  rw [← got x3]; rfl

/-- The number of a section. There are fewer than 2^32. -/
theorem number_is {i : Std.Usize} {n : bald_macho_ids.OutputSectionId} (run : bald_macho_ids.OutputSectionId.from_usize_unchecked i = ok n) (small : i.val < 2^32) : n.val = i.val := by
  unfold bald_macho_ids.OutputSectionId.from_usize_unchecked at run
  have : n = UScalar.cast .U32 i := by
    first
    | (obtain ⟨_,_,run⟩ := step run
       obtain ⟨_,_,run⟩ := step run
       obtain ⟨_,c,run⟩ := step run
       rw [← got run,← got c])
    | (obtain ⟨_,c,run⟩ := step run
       rw [← got run,← got c])
  rw [this,UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt small

/-- Only the names of the sections matter to `Routes`. -/
theorem _root_.MachoRoutes.Knows.kept {r : Routes} {l : List bald_macho_core.OutSec} (h : Knows Bears r separate routing l) {i : Nat} {s s' : bald_macho_core.OutSec} (hs : l[i]? = some s)
    (seg : s'.segname = s.segname) (sect : s'.sectname = s.sectname) : Knows Bears r separate routing (l.set i s') := by
  have go : ∀ {j : Nat} {t n}, l[j]? = some t → Bears t n → ∃ t, (l.set i s')[j]? = some t ∧ Bears t n := by
    intro j t n ht b
    by_cases same : i = j
    · subst same
      obtain rfl := Option.some.inj (hs.symm.trans ht)
      exact ⟨s',List.getElem?_set_self (List.getElem?_eq_some_iff.mp hs).1,by rw [Bears,seg,sect]; exact b⟩
    · exact ⟨t,by rw [List.getElem?_set_ne same]; exact ht,b⟩
  refine ⟨by rw [List.length_set]; exact h.count,?_,?_,?_⟩
  · intro n j m
    obtain ⟨t,ht,b⟩ := h.names n j m
    exact go ht b
  · intro k j m sec fits key
    obtain ⟨n,t,n_,ht,b⟩ := h.inputs k j m sec fits key
    obtain ⟨t,ht,b⟩ := go ht b
    exact ⟨n,t,n_,ht,b⟩
  · intro k j m sec fits key
    obtain ⟨n,t,n_,ht,b⟩ := h.last k j m sec fits key
    obtain ⟨t,ht,b⟩ := go ht b
    exact ⟨n,t,n_,ht,b⟩

/-- **Placing the atoms.** Each of `kept` has a place in a section that may hold it, and the table says where. -/
theorem settle_is {kept : Slice bald_macho_ids.AtomId} {room : Room} {out : alloc.vec.Vec bald_macho_core.OutSec} {p : bald_macho_core.MachoPlacements}
    (few : kept.val.length < 2^32) (inputs : ∀ atom ∈ kept.val, ∀ sec, input objects atom = ok sec → Named sec ∧ Modest room sec)
    (run : settle objects kept (separate,routing) room = ok (.Ok (out,p))) : ∃ ls, Merged separate routing objects kept.val out.val ls p := by
  unfold settle at run
  obtain ⟨routes,fresh,run⟩ := step run
  obtain ⟨_,_,run⟩ := step run
  obtain ⟨_,_,run⟩ := step run
  obtain ⟨table,empty,run⟩ := step run
  obtain ⟨iter,begin_,run⟩ := step run
  obtain rfl : (⟨kept,0⟩ : core.slice.iter.Iter _) = iter := got begin_
  obtain rfl : (⟨none,⟨[]⟩,⟨[]⟩⟩ : Routes) = routes := by
    unfold Routes.Insts.CoreDefaultDefault.default at fresh
    obtain ⟨a,a_,fresh⟩ := step fresh
    obtain ⟨b,b_,fresh⟩ := step fresh
    obtain ⟨c,c_,fresh⟩ := step fresh
    rw [← got fresh,← got a_,← got b_,← got c_]
  unfold settle_loop at run
  let keeps : core.slice.iter.Iter bald_macho_ids.AtomId × alloc.vec.Vec bald_macho_core.OutSec × Routes × bald_macho_core.MachoPlacements → Prop :=
    fun (it,os,r,t) => it.slice = kept ∧ it.i ≤ kept.val.length ∧ os.val.length ≤ it.i ∧ Knows Bears r separate routing os.val ∧ ∃ ls, Merged separate routing objects (kept.val.take it.i) os.val ls t
  refine rounds (keeps := keeps) (left := fun x => kept.val.length-x.1.i)
    (post := fun r => ∀ out p, r = .Ok (out,p) → ∃ ls, Merged separate routing objects kept.val out.val ls p) ?_ ?_ _ _ ?_ run out p rfl
  · rintro ⟨it,os,r,t⟩ ⟨it',os',r',t'⟩ ⟨sl,le,small,knows,ls,merged⟩ one
    change settle_loop.body _ _ _ _ _ _ _ _ _ _ _ _ = _ at one
    unfold settle_loop.body at one
    obtain ⟨⟨o,it1⟩,next,one⟩ := step one
    rcases next_is next with ⟨rfl,_⟩ | ⟨atom,rfl,atom_,sl',i'⟩
    · simp at one
    rw [sl] at atom_
    have less := (List.getElem?_eq_some_iff.mp atom_).1
    obtain ⟨sec,sec_,one⟩ := step one
    obtain ⟨⟨index,r1⟩,find,one⟩ := step one
    obtain ⟨os1,added,one⟩ := step one
    obtain ⟨⟨s,back⟩,pick,one⟩ := step one
    obtain ⟨⟨res,s'⟩,put,one⟩ := step one
    cases res with
    | Err e =>
      obtain ⟨_,_,one⟩ := step one
      obtain ⟨_,_,one⟩ := step one
      obtain ⟨_,_,one⟩ := step one
      obtain ⟨_,_,one⟩ := step one
      obtain ⟨_,_,one⟩ := step one
      simp at one
    | Ok offset =>
    obtain ⟨number,cast,one⟩ := step one
    obtain ⟨t1,stored,one⟩ := step one
    obtain ⟨rfl,rfl,rfl,rfl⟩ : it1 = it' ∧ back s' = os' ∧ r1 = r' ∧ t1 = t' := by simpa using got one
    obtain ⟨fits,modest⟩ := inputs atom (List.mem_of_getElem? atom_) sec sec_
    obtain ⟨n,n_,find⟩ := find_is knows fits find
    -- The sections after a new one is added, if there is none for the atom.
    obtain ⟨ls1,merged1,knows1,long,s1,s1_,bears⟩ : ∃ ls1, Merged separate routing objects (kept.val.take it.i) os1.val ls1 t ∧ Knows Bears r1 separate routing os1.val ∧ os1.val.length ≤ it.i+1 ∧
        ∃ s1, os1.val[index.val]? = some s1 ∧ Bears s1 n := by
      unfold add at added
      have count : (alloc.vec.Vec.len os).val = os.val.length := by simp
      rcases find with ⟨⟨u,u_,b⟩,k⟩ | ⟨index_,k⟩
      · have below := (List.getElem?_eq_some_iff.mp u_).1
        have there : ¬ index = alloc.vec.Vec.len os := by intro e; rw [e,count] at below; omega
        rw [ite_eq_right there] at added
        obtain rfl := got added
        exact ⟨ls,merged,k,by omega,u,u_,b⟩
      · rw [ite_eq_left (UScalar.eq_of_val_eq (index_.trans count.symm))] at added
        obtain ⟨n',again,added⟩ := step added
        obtain rfl := got (n_.symm.trans again)
        obtain ⟨u,made,added⟩ := step added
        obtain ⟨b,none_,zero⟩ := output_is made
        rw [pushed added]
        exact ⟨_,merged.start none_ zero,k u b,by simp; omega,u,by rw [index_]; simp,b⟩
    obtain ⟨s_,back_⟩ := picked pick
    obtain rfl := Option.some.inj (s_.symm.trans s1_)
    have inside := (List.getElem?_eq_some_iff.mp s_).1
    have holds := merged1.holds
    obtain ⟨l,l_⟩ : ∃ l, ls1[index.val]? = some l := ⟨_,List.getElem?_eq_getElem (by rw [← holds.length_eq]; exact inside)⟩
    have holds : Holds s l := by
      obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp s_
      obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp l_
      exact (List.forall₂_iff_get.mp holds).2 index.val _ _
    obtain ⟨x,x1,x2,x3,holds',suits,seg,sect,zero,g,flags⟩ := place_is holds modest n_ bears put
    have number_ : number.val = index.val := number_is cast (by omega)
    refine ⟨⟨sl'.trans sl,by omega,?_,?_,ls1.set index.val (l ++ [x]),?_⟩,?_⟩
    · rw [back_,List.length_set,i']; exact long
    · rw [back_]
      exact knows1.kept s_ (by rw [seg]) (by rw [sect])
    · rw [back_,i',List.take_add_one,atom_]
      exact merged1.more sec_ s_ l_ ⟨x1,x2⟩ holds' suits seg sect zero flags (q := ⟨number,offset⟩) number_ x3 (MachoRows.set_is stored)
    · show kept.val.length-it1.i < kept.val.length-it.i
      omega
  · rintro ⟨it,os,r,t⟩ res ⟨sl,le,_,_,ls,merged⟩ one out p rfl
    change settle_loop.body _ _ _ _ _ _ _ _ _ _ _ _ = _ at one
    unfold settle_loop.body at one
    obtain ⟨⟨o,it1⟩,next,one⟩ := step one
    rcases next_is next with ⟨rfl,past⟩ | ⟨atom,rfl,_⟩
    · obtain ⟨rfl,rfl⟩ : os = out ∧ t = p := by simpa using got one
      rw [sl] at past
      rw [List.take_of_length_le past] at merged
      exact ⟨ls,merged⟩
    · obtain ⟨_,_,one⟩ := step one
      obtain ⟨⟨_,_⟩,_,one⟩ := step one
      obtain ⟨_,_,one⟩ := step one
      obtain ⟨⟨_,_⟩,_,one⟩ := step one
      obtain ⟨⟨res,_⟩,_,one⟩ := step one
      cases res with
      | Ok offset =>
        obtain ⟨_,_,one⟩ := step one
        obtain ⟨_,_,one⟩ := step one
        simp at one
      | Err e =>
        obtain ⟨_,_,one⟩ := step one
        obtain ⟨_,_,one⟩ := step one
        obtain ⟨_,_,one⟩ := step one
        obtain ⟨_,_,one⟩ := step one
        obtain ⟨_,_,one⟩ := step one
        simp at one
  · exact ⟨rfl,Nat.zero_le _,Nat.le_of_eq rfl,.none,[],.none (MachoRows.new_is empty)⟩

#print axioms settle_is
end MachoSettle
