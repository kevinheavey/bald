import BindEdits
import TurnGroups

/-! Both linkers drop the same sections with COMDAT groups. This joins the walk over the groups, the order of loading, the parser
and the edits of the reference. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_comdat
open bald_input_types (ObjectFile ComdatGroup)
open LinkResolve (Group losers select competing discarded Object)
open LinkObjects (key groupHeaders readGroup readGroupAs)
open LinkReference.Edited (Moved lasting)
open Relr.Elf.Objects (FileInfo Section readInfoAs)
variable {σ : Type} [Foreign σ] {τ : Type} [bald_output_apply_types.Foreign τ]

private theorem word_small (b : ByteArray) (p : Nat) : Relr.Elf.number b p 4 < 2^32 := by
  have small : ∀ xs : List Nat, (∀ x ∈ xs, x < 256) → Relr.value xs < 256 ^ xs.length := by
    intro xs
    induction xs with
    | nil => simp [Relr.value]
    | cons x xs ih =>
      intro h
      have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      have := h x List.mem_cons_self
      simp only [Relr.value,List.length_cons,Nat.pow_succ]
      omega
  have := small (Relr.Store.read (Relr.Elf.bytes b) p 4) fun x mem => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    unfold Relr.Elf.bytes
    split
    · exact UInt8.toNat_lt _
    · omega
  simpa [Relr.Elf.number,Relr.Store.read] using this

/-- One object: what the walk over the groups gets (`v`), what the parser made (`u`), and the file before and after the edits. -/
structure GroupFile (look : BaldStage.Lookup) (v : ObjectFile (σ := σ)) (u : BaldStage.Parsed τ) (old new : ByteArray) (f g : FileInfo)
    (place symbol : Nat → Nat) : Prop where
  indexed : BaldStage.Indexed look u old f
  carried : u.file.comdat_groups.val = v.comdat_groups.val.map grouped
  short : v.comdat_groups.val.length ≤ 2^32
  before : readInfoAs 8 1 old = .ok f
  after : readInfoAs 8 1 new = .ok g
  moved : Moved [] old new f g place symbol
  own : OwnGroups old new f g

/-- The signatures of the groups of a file. -/
def signed (old : ByteArray) (f : FileInfo) (k : Nat) : List Nat := ((f.sections.toList.filter fun s => s.kind == 17)[k]?).elim [] (signatureOf old f)

/-- All objects of a link. -/
structure GroupFiles (τ : Type) [bald_output_apply_types.Foreign τ] (look : BaldStage.Lookup) (files : Slice (ObjectFile (σ := σ))) (held : List ByteArray) (m : BaldStage.Match)
    (i : LinkResolve.Input) (old : Nat → ByteArray) (f : Nat → FileInfo) : Prop where
  few : files.val.length ≤ Std.U32.max
  length : m.slots.length = files.val.length
  once : m.slots.Nodup
  small : ∀ a j, j < 2^32 → m.place a j < 2^32
  file : ∀ (a : Nat) v n, files.val[a]? = some v → m.slots[a]? = some n → ∃ (u : BaldStage.Parsed τ) (new : ByteArray) (g : FileInfo) (symbol : Nat → Nat),
    held[n]? = some new ∧ GroupFile look v u (old a) new (f a) g (m.place a) symbol
  selected : ∀ n, some n ∈ (select i).map Object.fileSlot ↔ n ∈ m.slots ∨ m.note = some n
  single : ((select i).map Object.fileSlot).Nodup
  /-- The object with the note for a build ID has no groups. -/
  note : ∀ n, m.note = some n → ∀ o ∈ select i, o.fileSlot = some n → o.groups = []
  /-- Two signatures with one hash and length are equal. -/
  distinct : ∀ a b v w, files.val[a]? = some v → files.val[b]? = some w → ∀ k ∈ comdats v, ∀ l ∈ comdats w,
    look.hash (signed (old a) (f a) k) = look.hash (signed (old b) (f b) l) → (signed (old a) (f a) k).length = (signed (old b) (f b) l).length →
      signed (old a) (f a) k = signed (old b) (f b) l

variable {look : BaldStage.Lookup} {files : Slice (ObjectFile (σ := σ))} {m : BaldStage.Match} {i : LinkResolve.Input}
  {old : Nat → ByteArray} {f : Nat → FileInfo} {walk : List Std.Usize}

private theorem flat_alike {P : Nat → Prop} {α : Type} {xs : List α} {F G : α → List Group} (h : ∀ x ∈ xs, List.Forall₂ (Alike P) (F x) (G x)) :
    List.Forall₂ (Alike P) (xs.flatMap F) (xs.flatMap G) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact List.rel_append (h x List.mem_cons_self) (ih fun y my => h y (List.mem_cons_of_mem _ my))

open Classical in
/-- A file's mask marks a section exactly if the reference drops it with a group that lost. The walk goes through the files in
the order of `group_turns` in GroupTurns. This is for links without `.gnu.linkonce` sections, and for a section with contents. -/
theorem discards_exact {reg arc : List ByteArray} {opt mode ps xs} (static : LinkReference.Targets.Static mode)
    (decoded : LinkObjects.decodeWith reg arc opt mode = .ok (i,ps,xs)) (plain : ∀ o ∈ select i, o.linkonce.entries = [])
    (h : GroupFiles τ look files (reg ++ arc) m i old f)
    (perm : (walk.map (·.val)).Perm (List.range files.val.length))
    (turns : ((walk.map (·.val)).filter fun a => decide (BaldStage.Grouped m i a)).Pairwise fun a b => m.turn i a ≤ m.turn i b)
    (sharded : ∀ sh < 16, ∀ f ∈ files.val, Sharded f sh) (routes : ∀ n, look.route n < 16)
    (lost : List (alloc.vec.Vec LostGroup)) (count : lost.length = 16)
    (each : ∀ (sh : Nat) (v : alloc.vec.Vec LostGroup), lost[sh]? = some v → v.val.Perm (repeated [] (offered files sh walk)))
    (file : Std.U32) (v : ObjectFile) (at_ : files.val[nat file]? = some v) (n : Nat) (mask : Option (alloc.vec.Vec Bool))
    (marks : Marks v.comdat_groups n (own lost file) mask) (j : Nat) (inside : j < n) (low : j < 2^32) {c : Section}
    (there : (f (nat file)).sections[j]? = some c) (lasts : lasting c = true) :
    (mask.any fun m => m.val.getD j false) = (discarded i).contains (m.section (nat file) j) := by
  obtain ⟨rows,_,good,_,own_⟩ := LinkReference.Targets.group_rows static decoded plain
  -- The groups that the reference reads in one of Bald's files.
  let real (a : Nat) : List Group := ((m.object i a).map (·.groups)).getD []
  have one {a v n} (at_ : files.val[a]? = some v) (slot : m.slots[a]? = some n) : ∃ ideal,
      SameGroups look v (signed (old a) (f a)) (m.place a) n ideal ∧ List.Forall₂ (Alike (Placed (f a) (m.place a) n)) ideal (real a) ∧
      (∀ G ∈ ideal, ∀ x ∈ G.sections, ∃ y < 2^32, x = y + LinkIndex.stride * n) ∧ (∀ G ∈ real a, ∀ x ∈ G.sections, ∃ y < 2^32, x = y + LinkIndex.stride * n) := by
    obtain ⟨u,new,g,symbol,held_,one⟩ := h.file a v n at_ slot
    have some_ := (h.selected n).mpr (.inl (List.mem_of_getElem? slot))
    obtain ⟨o,mo,so⟩ := List.mem_map.mp some_
    have obj : ∃ o ∈ select i, o.fileSlot = some n ∧ m.object i a = some o := by
      unfold BaldStage.Match.object
      rw [slot,Option.bind_some]
      cases found : (select i).find? fun o => o.fileSlot == some n with
      | none => have := List.find?_eq_none.mp found o mo; simp [so] at this
      | some x => exact ⟨x,List.mem_of_find?_eq_some found,by simpa using List.find?_some found,rfl⟩
    obtain ⟨o,mo,so,obj⟩ := obj
    rcases own_ o mo with ⟨none_,_⟩ | ⟨x,mx,sx,gx⟩
    · rw [so] at none_; cases none_
    have slot_ : x.slot = n := by rw [so] at sx; exact (Option.some.inj sx).symm
    obtain ⟨bytes,info,groups,⟨os,ordinary⟩,_⟩ := good x mx
    rw [slot_,held_,Option.some.injEq] at bytes
    subst bytes
    rw [one.after,Except.ok.injEq] at info
    subst info
    rw [slot_] at groups ordinary
    have real_ : real a = x.groups := by simp only [real,obj,Option.map_some,Option.getD_some,gx]
    obtain ⟨ideal,keeps,alike⟩ := edited_groups one.before one.after one.moved groups ordinary one.own
    refine ⟨ideal,same_groups one.indexed one.carried keeps,real_ ▸ alike,?_,?_⟩
    · intro G mG x mx
      rw [keeps.groups] at mG
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp mG
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp mx
      exact ⟨_,h.small a _ (word_small _ _),rfl⟩
    · intro G mG x mx
      rw [real_] at mG
      obtain ⟨p,rfl⟩ := read_numbers groups G mG x mx
      exact ⟨_,word_small _ _,rfl⟩
  have slot_ {a v} (at_ : files.val[a]? = some v) : ∃ n, m.slots[a]? = some n :=
    ⟨_,List.getElem?_eq_getElem (h.length ▸ (List.getElem?_eq_some_iff.mp at_).1)⟩
  have all (a : Nat) : ∃ ideal, ∀ v n, files.val[a]? = some v → m.slots[a]? = some n →
      SameGroups look v (signed (old a) (f a)) (m.place a) n ideal ∧ List.Forall₂ (Alike (Placed (f a) (m.place a) n)) ideal (real a) ∧
      (∀ G ∈ ideal, ∀ x ∈ G.sections, ∃ y < 2^32, x = y + LinkIndex.stride * n) ∧ (∀ G ∈ real a, ∀ x ∈ G.sections, ∃ y < 2^32, x = y + LinkIndex.stride * n) := by
    cases at_ : files.val[a]? with
    | none => exact ⟨[],fun v n h => by cases h⟩
    | some v =>
      obtain ⟨n,slot⟩ := slot_ at_
      obtain ⟨ideal,facts⟩ := one at_ slot
      refine ⟨ideal,fun v' n' h h' => ?_⟩
      cases h; rw [slot] at h'; cases h'
      exact facts
  choose ideal facts using all
  have within : ∀ fi ∈ walk, fi.val < files.val.length := fun fi mem => List.mem_range.mp (perm.mem_iff.mp (List.mem_map_of_mem mem))
  have order : SameOrder files walk look (fun a => signed (old a) (f a)) m.place m.slots (walk.flatMap fun fi => ideal fi.val) := by
    refine ⟨h.few,within,fun v mem => ?_,h.once,h.length,⟨ideal,rfl,fun a v n at_ slot => (facts a v n at_ slot).1⟩,h.distinct⟩
    obtain ⟨a,ha,rfl⟩ := List.getElem_of_mem mem
    have at_ := List.getElem?_eq_getElem ha
    obtain ⟨n,slot⟩ := slot_ at_
    obtain ⟨_,_,_,_,_,one⟩ := h.file a _ n at_ slot
    exact one.short
  obtain ⟨slot,here⟩ := slot_ at_
  obtain ⟨_,_,_,_,_,mine⟩ := h.file _ v slot at_ here
  have mem : c ∈ (f (nat file)).sections.toList := by rw [← Array.getElem?_toList] at there; exact List.mem_of_getElem? there
  have index := LinkReference.Edited.read_sections mine.before there
  have number_ : m.section (nat file) j = m.place (nat file) j + LinkIndex.stride * slot := by
    simp [BaldStage.Match.section,List.getD_eq_getElem?_getD,here]
  rw [masks_exact order sharded routes h.small lost count each file v at_ n mask marks here j inside low
    (fun k eq => by have := mine.moved.own c mem lasts k (by rw [index]; exact eq); rw [this,index]),← number_]
  have total : competing (select i) = walk.flatMap fun fi => real fi.val := by
    rw [BaldStage.competing_turns (l := walk.map (·.val)) (h.length ▸ perm) h.once h.single plain ?_ turns,List.flatMap_map]
    intro o mo some_
    rcases own_ o mo with ⟨_,none_⟩ | ⟨x,_,sx,_⟩
    · exact absurd none_ some_
    rcases (h.selected x.slot).mp (sx ▸ List.mem_map_of_mem mo) with own | note
    · exact ⟨_,own,sx⟩
    · exact absurd (h.note _ note o mo sx) some_
  have alike : List.Forall₂ (Alike fun x => x = m.section (nat file) j) (walk.flatMap fun fi => ideal fi.val) (walk.flatMap fun fi => real fi.val) := by
    refine flat_alike fun fi mf => ?_
    have at' : files.val[fi.val]? = some (files.val[fi.val]'(within fi mf)) := List.getElem?_eq_getElem _
    obtain ⟨n',slot'⟩ := slot_ at'
    obtain ⟨_,same,low1,low2⟩ := facts _ _ _ at' slot'
    refine (List.forall₂_iff_get.mpr ⟨same.length_eq,fun k h1 h2 => ?_⟩)
    have pair := (List.forall₂_iff_get.mp same).2 k h1 h2
    refine ⟨pair.1,fun x is => ?_⟩
    by_cases own : fi.val = nat file
    · rw [own] at slot'
      rw [here,Option.some.injEq] at slot'
      subst slot'
      exact pair.2 x (by rw [own]; exact ⟨j,c,there,lasts,by rw [is,number_]⟩)
    · have out (y : Nat) (lt : y < 2^32) : x ≠ y + LinkIndex.stride * n' := by
        intro eq
        rw [is,number_] at eq
        have := h.small (nat file) j low
        unfold LinkIndex.stride at eq
        have same : slot = n' := by omega
        subst same
        exact own ((h.once.getElem?_inj (List.getElem?_eq_some_iff.mp slot').1).mp (slot'.trans here.symm))
      constructor
      · intro mx; obtain ⟨y,lt,eq⟩ := low1 _ (List.get_mem _ _) x mx; exact absurd eq (out y lt)
      · intro mx; obtain ⟨y,lt,eq⟩ := low2 _ (List.get_mem _ _) x mx; exact absurd eq (out y lt)
  unfold discarded
  rw [total,Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem]
  exact losers_alike alike [] _ rfl
#print axioms discards_exact
end bald_resolve_comdat
