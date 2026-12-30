import CopyRooms
import GotSizes
/-! Each room for a copy lies inside one output section, behind everything that the section had, and no two rooms overlap. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn bald_layout_dyn.bald_layout_dyn_copies AllPaths
set_option linter.unusedSimpArgs false
-- Sums are checked or wrap, depending on the overflow checks.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace CopyPlaces
open PayloadSections GotSizes
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The alignment is a power of two, as in every library that Bald reads. -/
def Aligned (r : Slot) : Prop := ∃ k, r.alignment.val = 2^k

/-- `.data.rel.ro` -/
def readonly_ : List Std.U8 := [46#u8,100#u8,97#u8,116#u8,97#u8,46#u8,114#u8,101#u8,108#u8,46#u8,114#u8,111#u8]

/-- The name of the section for a room: `.data.rel.ro` for an object that the program can only read, or else `.bss`, or `.dynbss` with a script. -/
def title (scripted : Bool) (r : Slot) : List Std.U8 :=
  if r.readonly then readonly_ else
    if scripted then [46#u8,100#u8,121#u8,110#u8,98#u8,115#u8,115#u8] else [46#u8,98#u8,115#u8,115#u8]

/-- The type of a new section for a room. -/
def kind (r : Slot) : Std.U32 := if r.readonly then bald_elf_types.SHT_PROGBITS else bald_elf_types.SHT_NOBITS

/-- Room `r` starts at offset `a` of section `k`. `x` is where the section ends now. -/
structure Room (scripted : Bool) (before after : OutSecs) (k : OutputSectionId) (r : Slot) (a x : Std.U64) : Prop where
  table : ∃ label : Slice Std.U8, label.val = title scripted r ∧ Table before after label 3#u64 (kind r) k x r.alignment
  ends : x.val = a.val + r.size.val
  starts : r.alignment.val ∣ a.val
  behind : ∀ s, before.secs.val[k.val]? = some s → s.size.val ≤ a.val ∧ a.val < s.size.val + r.alignment.val
  first : before.secs.val.length ≤ k.val → a.val < r.alignment.val

/-- The section where a room goes. -/
theorem home {out : OutSecs} (mode : out.append_descriptions = false) (names : Names out) (room : out.secs.val.length < 2^32) (n : Slice Std.U8) (f : Std.U64) (t : Std.U32) (kind : Flat n t) :
    Every (out.get_default_sec n f t) fun r => Found out r.2 n f t r.1 := by
  unfold OutSecs.get_default_sec
  simp only [mode,Bool.false_eq_true,ite_false]
  exact ordinary names room true n f t kind

theorem room {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (few : before.secs.val.length < 2^32) (r : Slot) (aligned : Aligned r) (scripted : Bool)
    (fits : ∀ (k : Nat) s, before.secs.val[k]? = some s → s.size.val + r.alignment.val + r.size.val < 2^64) (small : r.alignment.val + r.size.val < 2^64) :
    Every (make_room r before scripted) fun out => ∃ k x, Room scripted before out.2 k r out.1 x := by
  unfold make_room
  simp only [allocated,writable,either_,bytes_,bind_ok]
  refine Every.step fun ⟨label,type⟩ hl => ?_
  have flat_ : label.val = title scripted r ∧ Flat label type ∧ type = kind r := by
    unfold title kind
    split at hl
    · rename_i h
      cases ParseRun.same hl; exact ⟨by rw [ite_eq_left h]; rfl,flat _ (by simp) (by simp),by rw [ite_eq_left h]⟩
    · rename_i h
      obtain ⟨_,run,hl⟩ := ParseRun.bind_ok.1 hl
      cases ParseRun.same hl
      split at run <;> rename_i h2 <;> cases ParseRun.same run
      · exact ⟨by rw [ite_eq_right h,ite_eq_left h2]; rfl,flat _ (by simp) (by simp),by rw [ite_eq_right h]⟩
      · exact ⟨by rw [ite_eq_right h,ite_eq_right h2]; rfl,flat _ (by simp) (by simp),by rw [ite_eq_right h]⟩
  obtain ⟨label_,flat_,rfl⟩ := flat_
  refine Every.step fun ⟨mid,k⟩ get => ?_
  have found : Found before mid label 3#u64 (kind r) k := by
    split at get
    · split at get
      · obtain ⟨⟨_,_⟩,run,get⟩ := ParseRun.bind_ok.1 get
        cases ParseRun.same get
        exact payload mode names few _ _ _ flat_ _ run
      · obtain ⟨⟨_,_⟩,run,get⟩ := ParseRun.bind_ok.1 get
        cases ParseRun.same get
        exact plain mode names few _ _ _ flat_ _ run
    · obtain ⟨⟨_,_⟩,run,get⟩ := ParseRun.bind_ok.1 get
      cases ParseRun.same get
      exact home mode names few _ _ _ flat_ _ run
  dsimp only [uncurry]
  refine Every.step fun ⟨sec,back⟩ write => Every.step fun top ht => ?_
  cases ParseRun.same ht
  obtain ⟨here,put⟩ := changed _ _ write
  -- What the section had before.
  have old (s : OutputSection) (at_ : before.secs.val[k.val]? = some s) : sec.size = s.size := by
    obtain ⟨t,x,a,_⟩ := found.kept _ s at_
    exact (Option.some.inj (x.symm.trans here)) ▸ a
  have new (out : before.secs.val.length ≤ k.val) : sec.size = 0#u64 := by
    obtain ⟨t,x,_,fresh⟩ := found.here
    exact (Option.some.inj (x.symm.trans here)) ▸ (fresh out).1
  have space : sec.size.val + r.alignment.val + r.size.val < 2^64 := by
    by_cases inside : k.val < before.secs.val.length
    · have at_ := List.getElem?_eq_getElem inside
      rw [old _ at_]
      exact fits _ _ at_
    · rw [new (by omega)]
      show 0 + _ + _ < _
      omega
  obtain ⟨e,power⟩ := aligned
  obtain ⟨a,run,low,high,starts⟩ := CopyRooms.placed r sec.size e power (by omega)
  refine Every.known run (Every.step fun x hx => ?_)
  have x_ : x.val = a.val + r.size.val := plus (b := r.size) (c := x) rfl (by omega) (by first | exact .inl hx | exact .inr hx)
  have done_ {last : OutputSection} (h : last.name = sec.name ∧ last.size = x ∧ last.align = core.cmp.impls.OrdU64.max sec.align r.alignment ∧ last.flags = sec.flags ∧ last.sh_type = sec.sh_type) :
      ∃ k x, Room scripted before {mid with secs := back last} k r a x := by
    obtain ⟨h1,h2,h3,h4,h5⟩ := h
    refine ⟨k,x,⟨label,label_,h2 ▸ found.table here h1 h3 (.inl h4) (.inl h5) (put last)⟩,x_,starts,fun s at_ => ?_,fun out => ?_⟩
    · rw [← old s at_]; exact ⟨low,high⟩
    · rw [new out] at high
      have : (0#u64 : Std.U64).val = 0 := rfl
      omega
  refine Every.either (fun _ => Every.step fun s hs => Every.value ?_) fun _ => Every.value (done_ ⟨rfl,rfl,rfl,rfl,rfl⟩)
  obtain ⟨a1,a2,a3,a4,a5⟩ := generated hs
  refine done_ ⟨a1,a2,a3.trans ?_,a4,a5⟩
  dsimp only
  apply UScalar.eq_of_val_eq
  simp

/-- The space that the rooms take at most. -/
def need (l : List Slot) : Nat := (l.map fun r => r.alignment.val + r.size.val).sum

/-- A section keeps its name and what it had, and can only grow. -/
def Grown (s t : OutputSection) : Prop := t.name = s.name ∧ s.size.val ≤ t.size.val ∧ s.align.val ≤ t.align.val ∧ s.flags &&& t.flags = s.flags

theorem Grown.trans {s t u : OutputSection} (a : Grown s t) (b : Grown t u) : Grown s u := by
  obtain ⟨a1,a2,a3,a4⟩ := a
  obtain ⟨b1,b2,b3,b4⟩ := b
  refine ⟨b1.trans a1,a2.trans b2,a3.trans b3,?_⟩
  apply UScalar.eq_of_val_eq
  have a4 : s.flags.bv &&& t.flags.bv = s.flags.bv := congrArg UScalar.bv a4
  have b4 : t.flags.bv &&& u.flags.bv = t.flags.bv := congrArg UScalar.bv b4
  show (s.flags.bv &&& u.flags.bv).toNat = s.flags.bv.toNat
  rw [← a4,BitVec.and_assoc,b4,a4]

theorem Room.grown {scripted before after k r a x} (h : Room scripted before after k r a x) (j : Nat) (s : OutputSection) (at_ : before.secs.val[j]? = some s) : ∃ t, after.secs.val[j]? = some t ∧ Grown s t := by
  obtain ⟨label,_,table⟩ := h.table
  by_cases e : j = k.val
  · subst e
    obtain ⟨t,there,name_,size,_,old⟩ := table.here
    obtain ⟨align,flags,named⟩ := old s at_
    exact ⟨t,there,name_.trans named.symm,by rw [size,h.ends]; have := (h.behind s at_).1; omega,by rw [align]; exact Nat.le_max_left _ _,flags⟩
  · obtain ⟨t,there,⟨size,align,name_,flags⟩,_⟩ := table.others j s e at_
    exact ⟨t,there,name_,by rw [size],by rw [align],by rw [flags]; apply UScalar.eq_of_val_eq; show (s.flags.bv &&& s.flags.bv).toNat = s.flags.bv.toNat; rw [BitVec.and_self]⟩

/-- Room `i` of `l` starts at offset `at_[i]` of section `ks[i]`. -/
structure Placed (scripted : Bool) (before after : OutSecs) (l : List Slot) (ks : List OutputSectionId) (at_ : List Std.U64) : Prop where
  mode : after.append_descriptions = before.append_descriptions
  names : Names after
  many : ks.length = l.length ∧ at_.length = l.length
  grows : after.secs.val.length ≤ before.secs.val.length + l.length
  /-- The room is aligned and inside its section, behind what the section had before. -/
  inside : ∀ (i : Nat) r k a, l[i]? = some r → ks[i]? = some k → at_[i]? = some a → r.alignment.val ∣ a.val ∧
    (∃ t, after.secs.val[k.val]? = some t ∧ t.name.val = title scripted r ∧ a.val + r.size.val ≤ t.size.val ∧ r.alignment.val ≤ t.align.val) ∧
    ∀ s, before.secs.val[k.val]? = some s → s.size.val ≤ a.val
  /-- Rooms of one section follow each other. -/
  apart : ∀ (i j : Nat) r k a b, i < j → l[i]? = some r → ks[i]? = some k → at_[i]? = some a → ks[j]? = some k → at_[j]? = some b → a.val + r.size.val ≤ b.val
  kept : ∀ (j : Nat) s, before.secs.val[j]? = some s → ∃ t, after.secs.val[j]? = some t ∧ Grown s t ∧ ((∀ k ∈ ks, k.val ≠ j) → Alike s t ∧ t.sh_type = s.sh_type)
  /-- No section gets code or thread-local data for a room, and the one for objects that the program can only read has bytes in the file. -/
  kinds : ∀ (j : Nat) t, after.secs.val[j]? = some t → ((∀ s, before.secs.val[j]? = some s → s.flags &&& 1028#u64 = 0#u64) → t.flags &&& 1028#u64 = 0#u64) ∧
    (t.name.val = readonly_ → (∀ s, before.secs.val[j]? = some s → s.sh_type ≠ bald_elf_types.SHT_NOBITS) → t.sh_type ≠ bald_elf_types.SHT_NOBITS)
  bound : ∀ (j : Nat) t, after.secs.val[j]? = some t → (∃ s, before.secs.val[j]? = some s ∧ t.size.val ≤ s.size.val + need l) ∨ before.secs.val.length ≤ j ∧ t.size.val ≤ need l
  /-- An old section gets at most the permissions of data, and keeps its type unless it has to store bytes. -/
  limits : ∀ (j : Nat) s t, before.secs.val[j]? = some s → after.secs.val[j]? = some t →
    (t.flags = s.flags ∨ t.flags = s.flags ||| 3#u64) ∧ (t.sh_type = s.sh_type ∨ t.sh_type = bald_elf_types.SHT_PROGBITS)
  /-- A new section is for one of the rooms. -/
  added : ∀ (j : Nat) t, before.secs.val.length ≤ j → after.secs.val[j]? = some t → ∃ r ∈ l, t.name.val = title scripted r

private theorem data_twice (a : Std.U64) : (a ||| 3#u64) ||| 3#u64 = a ||| 3#u64 := by
  apply UScalar.eq_of_val_eq
  show ((a.bv ||| 3#64) ||| 3#64).toNat = (a.bv ||| 3#64).toNat
  rw [BitVec.or_assoc]; rfl

theorem Placed.nothing {scripted} {before : OutSecs} (names : Names before) : Placed scripted before before [] [] [] :=
  ⟨rfl,names,⟨rfl,rfl⟩,by simp,by simp,by simp,fun j s h => ⟨s,h,⟨rfl,le_refl _,le_refl _,by apply UScalar.eq_of_val_eq; show (s.flags.bv &&& s.flags.bv).toNat = s.flags.bv.toNat; rw [BitVec.and_self]⟩,fun _ => ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩⟩,
    fun j t h => ⟨fun f => f t h,fun _ f => f t h⟩,fun j t h => .inl ⟨t,h,by simp [need]⟩,
    fun j s t h g => by obtain rfl := Option.some.inj (h.symm.trans g); exact ⟨.inl rfl,.inl rfl⟩,fun j t le g => absurd (List.getElem?_eq_some_iff.mp g).1 (by omega)⟩

private theorem last {T : Type} (l : List T) (x y : T) (i : Nat) : (l++[x])[i]? = some y ↔ l[i]? = some y ∨ i = l.length ∧ y = x := by
  rcases Nat.lt_trichotomy i l.length with h | h | h
  · rw [List.getElem?_append_left h]; exact ⟨.inl,fun e => e.resolve_right (by omega)⟩
  · subst h; simp [eq_comm]
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]; simp; omega

private theorem masked_or {a : Std.U64} (h : a &&& 1028#u64 = 0#u64) : (a ||| 3#u64) &&& 1028#u64 = 0#u64 := by
  apply UScalar.eq_of_val_eq
  have h : a.bv &&& 1028#64 = 0#64 := congrArg UScalar.bv h
  show ((a.bv ||| 3#64) &&& 1028#64).toNat = (0#64).toNat
  rw [BitVec.and_or_distrib_right,h]; rfl

private theorem masked_new {a : Std.U64} (h : a &&& 1031#u64 = 3#u64 &&& 1031#u64) : a &&& 1028#u64 = 0#u64 := by
  apply UScalar.eq_of_val_eq
  have h : a.bv &&& 1031#64 = 3#64 &&& 1031#64 := congrArg UScalar.bv h
  show (a.bv &&& 1028#64).toNat = (0#64).toNat
  rw [show (1028#64) = 1031#64 &&& 1028#64 from rfl,← BitVec.and_assoc,h]; rfl

/-- The numbers of the two types. -/
private theorem bytes_or_zeros : bald_elf_types.SHT_PROGBITS ≠ bald_elf_types.SHT_NOBITS := by
  unfold bald_elf_types.SHT_PROGBITS bald_elf_types.SHT_NOBITS; decide

theorem Placed.next {scripted} {before mid after : OutSecs} {l ks at_} (h : Placed scripted before mid l ks at_) {r k a x} (room : Room scripted mid after k r a x) :
    Placed scripted before after (l++[r]) (ks++[k]) (at_++[a]) := by
  obtain ⟨label,label_,table⟩ := room.table
  obtain ⟨m1,m2⟩ := h.many
  have more : need (l++[r]) = need l + (r.alignment.val + r.size.val) := by simp [need]
  obtain ⟨t,there,name_,size,_,old⟩ := table.here
  have before_ (s : OutputSection) (y : before.secs.val[k.val]? = some s) : s.size.val ≤ a.val := by
    obtain ⟨u,z,g,_⟩ := h.kept _ s y
    exact g.2.1.trans (room.behind u z).1
  refine ⟨table.mode.trans h.mode,table.names,⟨by simp [m1],by simp [m2]⟩,by have := h.grows; have := table.grows; simp; omega,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i q j b x1 x2 x3
    rw [last] at x1 x2 x3
    rcases x1 with x1 | ⟨rfl,rfl⟩
    · have := (List.getElem?_eq_some_iff.1 x1).1
      have x2 := x2.resolve_right (by omega)
      have x3 := x3.resolve_right (by omega)
      obtain ⟨p1,⟨u,p2,p3,p4,p5⟩,p6⟩ := h.inside i q j b x1 x2 x3
      obtain ⟨v,q1,q2,q3,q4,_⟩ := room.grown _ u p2
      exact ⟨p1,⟨v,q1,by rw [q2,p3],p4.trans q3,p5.trans q4⟩,p6⟩
    · obtain ⟨_,rfl⟩ := x2.resolve_left (by rw [List.getElem?_eq_none (by omega)]; simp)
      obtain ⟨_,rfl⟩ := x3.resolve_left (by rw [List.getElem?_eq_none (by omega)]; simp)
      refine ⟨room.starts,⟨t,there,by rw [name_,label_],by rw [size,room.ends],?_⟩,before_⟩
      by_cases i : j.val < mid.secs.val.length
      · rw [(old _ (List.getElem?_eq_getElem i)).1]; exact Nat.le_max_right _ _
      · obtain ⟨_,_,_,_,new,_⟩ := table.here
        have := (new (by omega)).1
        obtain ⟨u,z,_,_,new,_⟩ := table.here
        obtain rfl : t = u := Option.some.inj (there.symm.trans z)
        rw [(new (by omega)).1]; exact Nat.le_max_right _ _
  · intro i j q n b c less x1 x2 x3 x4 x5
    rw [last] at x1 x2 x3 x4 x5
    have : i < l.length := by
      rcases x4 with x4 | ⟨e,_⟩
      · have := (List.getElem?_eq_some_iff.1 x4).1; omega
      · omega
    have x1 := x1.resolve_right (by omega)
    have x2' : ks[i]? = some n := x2.resolve_right (by omega)
    have x3' : at_[i]? = some b := x3.resolve_right (by omega)
    rcases x4 with x4 | ⟨e,rfl⟩
    · have := (List.getElem?_eq_some_iff.1 x4).1
      exact h.apart i j q n b c less x1 x2' x3' x4 (x5.resolve_right (by omega))
    · obtain ⟨_,rfl⟩ := x5.resolve_left (by rw [List.getElem?_eq_none (by omega)]; simp)
      obtain ⟨_,⟨u,p2,_,p4,_⟩,_⟩ := h.inside i q n b x1 x2' x3'
      exact p4.trans (room.behind u p2).1
  · intro j s y
    obtain ⟨u,z,g,same⟩ := h.kept j s y
    obtain ⟨v,w,g2⟩ := room.grown j u z
    refine ⟨v,w,g.trans g2,fun none_ => ?_⟩
    obtain ⟨v',w',⟨a1,a2,a3,a4⟩,a5⟩ := table.others j u (fun e => none_ k (by simp) e.symm) z
    obtain rfl : v = v' := Option.some.inj (w.symm.trans w')
    obtain ⟨⟨b1,b2,b3,b4⟩,b5⟩ := same fun n mem => none_ n (by simp [mem])
    exact ⟨⟨a1.trans b1,a2.trans b2,a3.trans b3,a4.trans b4⟩,a5.trans b5⟩
  · intro j v y
    by_cases e : j = k.val
    · subst e
      obtain rfl : t = v := Option.some.inj (there.symm.trans y)
      by_cases i : k.val < mid.secs.val.length
      · have z := List.getElem?_eq_getElem i
        obtain ⟨flags,type_⟩ := table.stays _ _ z there
        obtain ⟨p,q⟩ := h.kinds _ _ z
        refine ⟨fun f => ?_,fun n f => ?_⟩
        · rcases flags with e | e <;> rw [e]
          · exact p f
          · exact masked_or (p f)
        · rcases type_ with e | e <;> rw [e]
          · exact q (by rw [(old _ z).2.2,← name_]; exact n) f
          · exact bytes_or_zeros
      · obtain ⟨u,z,_,_,new,_⟩ := table.here
        obtain rfl : t = u := Option.some.inj (there.symm.trans z)
        obtain ⟨_,flags,type_⟩ := new (by omega)
        refine ⟨fun _ => masked_new flags,fun n _ => ?_⟩
        rw [name_,label_] at n
        rw [type_]
        unfold title at n
        unfold kind
        split
        · exact bytes_or_zeros
        · rename_i no
          rw [ite_eq_right no] at n
          split at n <;> exact absurd n (by decide)
    · by_cases i : j < mid.secs.val.length
      · have z := List.getElem?_eq_getElem i
        obtain ⟨u,w,⟨_,_,a3,a4⟩,a5⟩ := table.others j _ e z
        obtain rfl : v = u := Option.some.inj (y.symm.trans w)
        rw [a3,a4,a5]
        exact h.kinds _ _ z
      · exact absurd (table.sole j (by omega) (List.getElem?_eq_some_iff.1 y).1) e
  · intro j v y
    rw [more]
    by_cases e : j = k.val
    · subst e
      obtain rfl : t = v := Option.some.inj (there.symm.trans y)
      rw [size,room.ends]
      by_cases i : k.val < mid.secs.val.length
      · have z := List.getElem?_eq_getElem i
        have := (room.behind _ z).2
        rcases h.bound _ _ z with ⟨s,p,q⟩ | ⟨p,q⟩
        · exact .inl ⟨s,p,by omega⟩
        · exact .inr ⟨p,by omega⟩
      · have := room.first (by omega)
        have : before.secs.val.length ≤ mid.secs.val.length := by
          by_contra c
          obtain ⟨u,z,_⟩ := h.kept (before.secs.val.length-1) _ (List.getElem?_eq_getElem (by omega))
          have := (List.getElem?_eq_some_iff.1 z).1
          omega
        exact .inr ⟨by omega,by omega⟩
    · by_cases i : j < mid.secs.val.length
      · have z := List.getElem?_eq_getElem i
        obtain ⟨u,w,⟨p,_⟩,_⟩ := table.others j _ e z
        obtain rfl : v = u := Option.some.inj (y.symm.trans w)
        rw [p]
        rcases h.bound _ _ z with ⟨s,p,q⟩ | ⟨p,q⟩
        · exact .inl ⟨s,p,by omega⟩
        · exact .inr ⟨p,by omega⟩
      · exact absurd (table.sole j (by omega) (List.getElem?_eq_some_iff.1 y).1) e
  · intro j s v x y
    obtain ⟨u,z,_⟩ := h.kept j s x
    obtain ⟨f1,t1⟩ := h.limits j s u x z
    by_cases e : j = k.val
    · subst e
      obtain ⟨f2,t2⟩ := table.stays u v z y
      refine ⟨?_,t2.elim (fun e => t1.imp e.trans e.trans) .inr⟩
      rcases f2 with e | e <;> rw [e] <;> rcases f1 with e' | e' <;> rw [e']
      · exact .inl rfl
      · exact .inr rfl
      · exact .inr rfl
      · exact .inr (data_twice _)
    · obtain ⟨w,g,⟨_,_,_,a4⟩,a5⟩ := table.others j u e z
      obtain rfl := Option.some.inj (g.symm.trans y)
      rw [a4,a5]; exact ⟨f1,t1⟩
  · intro j v le y
    by_cases e : j = k.val
    · subst e
      obtain rfl : t = v := Option.some.inj (there.symm.trans y)
      exact ⟨r,by simp,by rw [name_,label_]⟩
    · by_cases i : j < mid.secs.val.length
      · have z := List.getElem?_eq_getElem i
        obtain ⟨u,w,⟨_,_,a3,_⟩,_⟩ := table.others j _ e z
        obtain rfl : v = u := Option.some.inj (y.symm.trans w)
        obtain ⟨q,mq,n⟩ := h.added j _ le z
        exact ⟨q,by simp [mq],by rw [a3]; exact n⟩
      · exact absurd (table.sole j (by omega) (List.getElem?_eq_some_iff.1 y).1) e

/-- The aliases that lead a room get a record of the loader, unless the room starts with zeros. All others stay. -/
structure Marked (l : List Slot) (before after : List bald_layout_types.CopyAlias) : Prop where
  many : after.length = before.length
  only_ : ∀ (j : Nat) a', after[j]? = some a' → ∃ a, before[j]? = some a ∧ a' = {a with copy_record := a'.copy_record}
  led : ∀ (i : Nat) (r : Slot) (j : Std.Usize), l[i]? = some r → r.largest = .Alias j → (∀ (i' : Nat) (r' : Slot), l[i']? = some r' → r'.largest = .Alias j → i' = i) →
    ∃ a', after[j.val]? = some a' ∧ a'.copy_record = !r.zero_initialized
  others : ∀ (j : Std.Usize) a, before[j.val]? = some a → (∀ r ∈ l, r.largest ≠ .Alias j) → after[j.val]? = some a

theorem Marked.nothing (l : List bald_layout_types.CopyAlias) : Marked [] l l := ⟨rfl,fun _ a h => ⟨a,h,rfl⟩,by simp,fun _ _ h _ => h⟩

/-- A room of a copy changes no alias. -/
theorem Marked.copy {l before after} (h : Marked l before after) {r : Slot} {c} (is : r.largest = .Copy c) : Marked (l++[r]) before after := by
  refine ⟨h.many,h.only_,fun i q j x y z => ?_,fun j a x y => h.others j a x fun q mem => y q (by simp [mem])⟩
  rw [last] at x
  rcases x with x | ⟨_,rfl⟩
  · exact h.led i q j x y fun i' r' a b => z i' r' ((last ..).2 (.inl a)) b
  · rw [is] at y; cases y

theorem Marked.alias_ {l before after after'} (h : Marked l before after) {r : Slot} {k : Std.Usize} {a : bald_layout_types.CopyAlias} (is : r.largest = .Alias k) (at_ : after[k.val]? = some a)
    (now : after' = after.set k.val {a with copy_record := !r.zero_initialized}) : Marked (l++[r]) before after' := by
  have inside := (List.getElem?_eq_some_iff.1 at_).1
  subst now
  refine ⟨by rw [List.length_set]; exact h.many,fun j b x => ?_,fun i q j x y z => ?_,fun j b x y => ?_⟩
  · by_cases e : k.val = j
    · subst e
      rw [List.getElem?_set_self inside] at x
      obtain ⟨c,p,q⟩ := h.only_ _ _ at_
      refine ⟨c,p,?_⟩
      rw [← Option.some.inj x,q]
    · rw [List.getElem?_set_ne e] at x
      exact h.only_ j b x
  · rw [last] at x
    rcases x with x | ⟨_,rfl⟩
    · have i_ := (List.getElem?_eq_some_iff.1 x).1
      have e : k.val ≠ j.val := fun e => by
        obtain rfl : k = j := UScalar.eq_of_val_eq e
        have := z l.length r ((last ..).2 (.inr ⟨rfl,rfl⟩)) is
        omega
      rw [List.getElem?_set_ne e]
      exact h.led i q j x y fun i' r' a b => z i' r' ((last ..).2 (.inl a)) b
    · rw [is] at y
      cases y
      exact ⟨_,List.getElem?_set_self inside,rfl⟩
  · have e : k.val ≠ j.val := fun e => by
      obtain rfl : k = j := UScalar.eq_of_val_eq e
      exact y r (by simp) is
    rw [List.getElem?_set_ne e]
    exact h.others j b x fun q mem => y q (by simp [mem])

private theorem alias_written (v : Slice bald_layout_types.CopyAlias) (k : Std.Usize) {x put} (run : Slice.index_mut_usize v k = ok (x,put)) :
    v.val[k.val]? = some x ∧ ∀ y, (put y).val = v.val.set k.val y := by
  by_cases inside : k.val < v.val.length
  · obtain ⟨⟨y,back⟩,write,now,rfl⟩ := Straight.result (Slice.index_mut_usize_spec v k inside)
    cases ParseRun.same (write.symm.trans run)
    exact ⟨by rw [List.getElem?_eq_getElem inside]; exact congrArg some now.symm,fun z => by rw [Slice.set_val_eq]⟩
  · unfold Slice.index_mut_usize Slice.index_usize at run
    rw [Slice.getElem?_Usize_eq,List.getElem?_eq_none (by omega)] at run
    obtain ⟨_,no,_⟩ := ParseRun.bind_ok.1 run
    exact (ParseRun.failed no).elim

/-- All rooms have a place, and the aliases that lead one get their records. -/
theorem rooms {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (slots : Slice Slot) (aliases : Slice bald_layout_types.CopyAlias) (scripted : Bool)
    (few : before.secs.val.length + slots.val.length < 2^32) (aligned : ∀ r ∈ slots.val, Aligned r)
    (fits : ∀ (k : Nat) s, before.secs.val[k]? = some s → s.size.val + need slots.val < 2^64) (small : need slots.val < 2^64) :
    Every (make_rooms slots aliases before scripted) fun out => (∃ ks, Placed scripted before out.2.2 slots.val ks out.1.val) ∧ Marked slots.val aliases.val out.2.1.val := by
  unfold make_rooms
  refine Every.known rfl fun out run => ?_
  unfold make_rooms_loop at run
  refine ParseRun.loop_ok (fun x : core.slice.iter.Iter Slot × Slice bald_layout_types.CopyAlias × OutSecs × alloc.vec.Vec Std.U64 => x.1.slice = slots ∧ x.1.i ≤ slots.val.length ∧
      (∃ ks, Placed scripted before x.2.2.1 (slots.val.take x.1.i) ks x.2.2.2.val) ∧ Marked (slots.val.take x.1.i) aliases.val x.2.1.val)
    (fun x => slots.val.length - x.1.i)
    (fun out => (∃ ks, Placed scripted before out.2.2 slots.val ks out.1.val) ∧ Marked slots.val aliases.val out.2.1.val) ?_ ?_
    (⟨slots,0⟩,aliases,before,alloc.vec.Vec.with_capacity Std.U64 slots.len) out ⟨rfl,Nat.zero_le _,⟨[],Placed.nothing names⟩,Marked.nothing _⟩ run
  · rintro ⟨it,al,mid,ad⟩ y ⟨sl,low,⟨ks,placed⟩,marked⟩ step
    dsimp only at sl low placed marked
    dsimp only [make_rooms_loop.body] at step
    obtain ⟨⟨o,after⟩,take,step⟩ := ParseRun.bind_ok.1 step
    rcases ParseRun.take_ok take with ⟨rfl,_⟩ | ⟨r,rfl,at_,rfl⟩
    · cases ParseRun.same step
    rw [sl] at at_
    have less := (List.getElem?_eq_some_iff.1 at_).1
    have more : slots.val.take (it.i+1) = slots.val.take it.i ++ [r] := by
      rw [List.take_add_one,at_]; rfl
    have total : need (slots.val.take it.i) + (r.alignment.val + r.size.val) ≤ need slots.val := by
      have : need slots.val = need (slots.val.take (it.i+1)) + need (slots.val.drop (it.i+1)) := by
        unfold need; rw [← List.sum_append,← List.map_append,List.take_append_drop]
      rw [this,more]; simp [need]
    obtain ⟨⟨a,mid'⟩,made,step⟩ := ParseRun.bind_ok.1 step
    obtain ⟨ad',push,step⟩ := ParseRun.bind_ok.1 step
    have len : (slots.val.take it.i).length = it.i := by simp; omega
    have wide := placed.grows
    rw [len] at wide
    obtain ⟨k,x,room⟩ := room (placed.mode.trans mode) placed.names (by omega) r (aligned r (List.mem_of_getElem? at_)) scripted
      (fun k s y => by
        rcases placed.bound k s y with ⟨s',p,q⟩ | ⟨p,q⟩
        · have := fits k s' p; omega
        · omega) (by omega) _ made
    have ad_ : ad'.val = ad.val ++ [a] := by
      unfold alloc.vec.Vec.push at push
      dsimp only at push
      split at push
      · rw [← ParseRun.same push]; simp
      · exact (ParseRun.failed push).elim
    have next := placed.next room
    rw [← more,← ad_] at next
    cases big : r.largest with
    | Copy c =>
      rw [big] at step
      cases ParseRun.same step
      exact ⟨⟨sl,by dsimp only; omega,⟨_,next⟩,by dsimp only; rw [more]; exact marked.copy big⟩,by dsimp only; omega⟩
    | «Alias» j =>
      rw [big] at step
      obtain ⟨⟨ca,back⟩,write,step⟩ := ParseRun.bind_ok.1 step
      cases ParseRun.same step
      obtain ⟨there,put⟩ := alias_written _ _ write
      exact ⟨⟨sl,by dsimp only; omega,⟨_,next⟩,by dsimp only; rw [more]; exact marked.alias_ big there (put _)⟩,by dsimp only; omega⟩
  · rintro ⟨it,al,mid,ad⟩ z ⟨sl,low,⟨ks,placed⟩,marked⟩ step
    dsimp only at sl low placed marked
    dsimp only [make_rooms_loop.body] at step
    obtain ⟨⟨o,after⟩,take,step⟩ := ParseRun.bind_ok.1 step
    rcases ParseRun.take_ok take with ⟨rfl,done_⟩ | ⟨r,rfl,at_,rfl⟩
    · cases ParseRun.same step
      rw [sl] at done_
      have all : slots.val.take it.i = slots.val := List.take_of_length_le done_
      rw [all] at placed marked
      exact ⟨⟨ks,placed⟩,marked⟩
    · obtain ⟨⟨a,mid'⟩,made,step⟩ := ParseRun.bind_ok.1 step
      obtain ⟨ad',push,step⟩ := ParseRun.bind_ok.1 step
      split at step
      · cases ParseRun.same step
      · obtain ⟨⟨ca,back⟩,write,step⟩ := ParseRun.bind_ok.1 step
        cases ParseRun.same step

#print axioms room
#print axioms rooms
end CopyPlaces
