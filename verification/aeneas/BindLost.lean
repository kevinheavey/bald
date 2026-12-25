import BaldStageNames
import BindDiscards
import Followers
import LiveSources

/-! `Bound.groups`: which sections Bald drops with COMDAT groups, in the form that stage 81 has to deliver. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_comdat
open bald_input_types (ObjectFile)
open LinkResolve (select discarded)
open LinkObjects (Part)
open LinkReference.Edited (lasting)
open Relr.Elf.Objects (FileInfo readInfoAs)
variable {σ : Type} [Foreign σ] {τ : Type} [bald_output_apply_types.Foreign τ] {look : BaldStage.Lookup} {files : Slice (ObjectFile (σ := σ))}
  {m : BaldStage.Match} {i : LinkResolve.Input} {old : Nat → ByteArray} {f : Nat → FileInfo} {walk : List Std.Usize}

private theorem row {b : ByteArray} {g : FileInfo} (read : readInfoAs 8 1 b = .ok g) {s : Relr.Elf.Objects.Section} (mem : s ∈ g.sections.toList) :
    s.index < g.sections.size ∧ g.sections[s.index]? = some s ∧ g.sections.size < 2^32 := by
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at at_
  have same := LinkReference.Edited.read_sections read at_
  have := (Array.getElem?_eq_some_iff.mp at_).choose
  exact ⟨by omega,by rw [same]; exact at_,(LinkObjects.tables read).2.1⟩

/-- The section that a part of the reference comes from has contents. -/
theorem part_lasts {reg arc : List ByteArray} {opt mode ps xs} (static : LinkReference.Targets.Static mode)
    (decoded : LinkObjects.decodeWith reg arc opt mode = .ok (i,ps,xs)) (h : GroupFiles τ look files (reg ++ arc) m i old f)
    {a n : Nat} {v} (at_ : files.val[a]? = some v) (slot : m.slots[a]? = some n) {sec : Nat} (low : sec < 2^32) {p : Part} (mem : p ∈ ps)
    (is : p.block.id = m.section a sec) : ∃ c, (f a).sections[sec]? = some c ∧ lasting c = true := by
  obtain ⟨u,new,g,symbol,held,one⟩ := h.file a v n at_ slot
  have getD : m.slots.getD a 0 = n := by rw [List.getD_eq_getElem?_getD,slot]; rfl
  unfold BaldStage.Match.section at is
  rw [getD] at is
  have small := h.small a sec low
  have fits : m.place a sec < LinkIndex.stride := by unfold LinkIndex.stride; omega
  rcases BaldStage.Sources.part_source static decoded p mem with ⟨c,_,rfl⟩ | ⟨idx,new',g',t,member,from_⟩
  · exfalso
    simp only [LinkObjects.commonPart,LinkResolve.Common.defn] at is
    have := (LinkIndex.unique (by unfold LinkIndex.stride LinkIndex.inputCommon; omega) fits).mp is
    unfold LinkIndex.inputCommon at this
    omega
  · have there := row from_.read from_.here
    rw [from_.id] at is
    obtain ⟨rfl,same⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) fits).mp is
    obtain rfl := Option.some.inj (held.symm.trans (List.mk_mem_indexed_iff_getElem?.mp member))
    obtain rfl := Except.ok.inj (one.after.symm.trans from_.read)
    obtain ⟨s,ms,ls,eq⟩ := one.moved.onto t from_.here from_.lasting
    have number := one.moved.own s ms ls sec (same.symm.trans eq)
    subst number
    exact ⟨s,(row one.before ms).2.1,ls⟩

open Classical in
/-- **Bald and the reference drop the same sections with COMDAT groups**, for every section of a file that is a part of the
reference. `n` is the number of sections of the file. -/
theorem groups_exact {reg arc : List ByteArray} {opt mode ps xs} (static : LinkReference.Targets.Static mode)
    (decoded : LinkObjects.decodeWith reg arc opt mode = .ok (i,ps,xs)) (plain : ∀ o ∈ select i, o.linkonce.entries = [])
    (h : GroupFiles τ look files (reg ++ arc) m i old f)
    (perm : (walk.map (·.val)).Perm (List.range files.val.length))
    (turns : ((walk.map (·.val)).filter fun a => decide (BaldStage.Grouped m i a)).Pairwise fun a b => m.turn i a ≤ m.turn i b)
    (sharded : ∀ sh < 16, ∀ f ∈ files.val, Sharded f sh) (routes : ∀ n, look.route n < 16)
    (lost : List (alloc.vec.Vec LostGroup)) (count : lost.length = 16)
    (each : ∀ (sh : Nat) (v : alloc.vec.Vec LostGroup), lost[sh]? = some v → v.val.Perm (repeated [] (offered files sh walk)))
    (file : Std.U32) (v : ObjectFile) (at_ : files.val[nat file]? = some v) (n : Nat) (few : n ≤ 2^32) (mask : Option (alloc.vec.Vec Bool))
    (marks : Marks v.comdat_groups n (own lost file) mask) (sec : Nat) (inside : sec < n)
    (part : ∃ p ∈ ps, p.block.id = m.section (nat file) sec) :
    (mask.any fun m => m.val.getD sec false) = (discarded i).contains (m.section (nat file) sec) := by
  obtain ⟨p,mem,is⟩ := part
  have here : nat file < m.slots.length := by rw [h.length]; exact (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨c,there,lasts⟩ := part_lasts static decoded h at_ (List.getElem?_eq_getElem here) (by omega) mem is
  exact discards_exact static decoded plain h perm turns sharded routes lost count each file v at_ n mask marks sec inside (by omega) there lasts

/-- Bald and the reference read the same flags and owners from a file. -/
def Headed (sections : List bald_elf_abi.Shdr) (f : FileInfo) : Prop :=
  List.Forall₂ (fun h c => h.sh_flags.val = c.flags ∧ h.sh_link.val = c.link) sections f.sections.toList

/-- What `drop_followers` makes of a file's mask, by `followers_exact`. A file that lost no group has no mask. -/
def Followed (sections : List bald_elf_abi.Shdr) (mask : Option (alloc.vec.Vec Bool)) (dropped : Nat → Bool) : Prop :=
  ∀ n, dropped n = true ↔ Goes sections ((mask.map (·.val)).getD []) n

open Classical in
/-- **`Bound.groups`, also for sections that follow others** (SHF_LINK_ORDER). Bald drops every section that the reference drops
with a group. All others that it drops follow one that is lost. -/
theorem groups_dropped {reg arc : List ByteArray} {opt mode ps xs} (static : LinkReference.Targets.Static mode)
    (decoded : LinkObjects.decodeWith reg arc opt mode = .ok (i,ps,xs)) (plain : ∀ o ∈ select i, o.linkonce.entries = [])
    (h : GroupFiles τ look files (reg ++ arc) m i old f)
    (perm : (walk.map (·.val)).Perm (List.range files.val.length))
    (turns : ((walk.map (·.val)).filter fun a => decide (BaldStage.Grouped m i a)).Pairwise fun a b => m.turn i a ≤ m.turn i b)
    (sharded : ∀ sh < 16, ∀ f ∈ files.val, Sharded f sh) (routes : ∀ n, look.route n < 16)
    (lost : List (alloc.vec.Vec LostGroup)) (count : lost.length = 16)
    (each : ∀ (sh : Nat) (v : alloc.vec.Vec LostGroup), lost[sh]? = some v → v.val.Perm (repeated [] (offered files sh walk)))
    (file : Std.U32) (v : ObjectFile) (at_ : files.val[nat file]? = some v) (few : v.sections.val.length ≤ 2^32)
    (headed : Headed v.sections.val (f (nat file))) (mask : Option (alloc.vec.Vec Bool))
    (marks : Marks v.comdat_groups v.sections.val.length (own lost file) mask) (dropped : Nat → Bool)
    (after : Followed v.sections.val mask dropped) (sec : Nat) (inside : sec < v.sections.val.length)
    (part : ∃ p ∈ ps, p.block.id = m.section (nat file) sec) :
    (m.section (nat file) sec ∈ discarded i → dropped sec = true) ∧
      (dropped sec = true → BaldStage.Lost i ps (m.section (nat file) sec)) := by
  have marked {n : Nat} (low : n < v.sections.val.length) (part : ∃ p ∈ ps, p.block.id = m.section (nat file) n) :
      ((mask.map (·.val)).getD [])[n]? = some true ↔ m.section (nat file) n ∈ discarded i := by
    rw [← List.contains_iff_mem,← groups_exact static decoded plain h perm turns sharded routes lost count each file v at_ _ few mask marks n low part]
    cases mask with
    | none => simp
    | some w =>
      simp only [Option.map_some,Option.getD_some,Option.any_some,List.getD_eq_getElem?_getD]
      cases w.val[n]? <;> simp
  refine ⟨fun gone => (after sec).mpr (.lost ((marked inside part).mpr gone)),fun gone => ?_⟩
  have goes := (after sec).mp gone
  clear gone
  induction goes with
  | @lost n was => exact .group ((marked inside part).mp was)
  | @follows n s here flag owned from_ ih =>
    obtain ⟨p,mem,is⟩ := part
    have slot : nat file < m.slots.length := by rw [h.length]; exact (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨u,new,g,symbol,held,one⟩ := h.file (nat file) v _ at_ (List.getElem?_eq_getElem slot)
    obtain ⟨c,there,lasts⟩ := part_lasts static decoded h at_ (List.getElem?_eq_getElem slot) (by omega) mem is
    have there' : (f (nat file)).sections.toList[n]? = some c := by rw [Array.getElem?_toList]; exact there
    have number := LinkReference.Edited.read_sections one.before there
    obtain ⟨flags,link⟩ : s.sh_flags.val = c.flags ∧ s.sh_link.val = c.link := by
      obtain ⟨low,eq⟩ := List.getElem?_eq_some_iff.mp here
      obtain ⟨low',eq'⟩ := List.getElem?_eq_some_iff.mp there'
      simpa [eq,eq'] using (List.forall₂_iff_get.mp headed).2 n low low'
    have getD : m.slots.getD (nat file) 0 = m.slots[nat file] := by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem slot]; rfl
    have small := h.small (nat file) n (by omega)
    have fits : m.place (nat file) n < LinkIndex.stride := by unfold LinkIndex.stride; omega
    have mc := List.mem_of_getElem? there'
    -- The part comes from the edited section, which has the same owner in the new numbers.
    have order : p.block.linkOrder = some (m.section (nat file) s.sh_link.val) := by
      unfold BaldStage.Match.section at is ⊢
      rw [getD] at is ⊢
      rcases BaldStage.Sources.part_source static decoded p mem with ⟨common,_,rfl⟩ | ⟨idx,new',g',t,member,from_⟩
      · exfalso
        simp only [LinkObjects.commonPart,LinkResolve.Common.defn] at is
        have := (LinkIndex.unique (by unfold LinkIndex.stride LinkIndex.inputCommon; omega) fits).mp is
        unfold LinkIndex.inputCommon at this
        omega
      · have there2 := row from_.read from_.here
        rw [from_.id] at is
        obtain ⟨rfl,same⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) fits).mp is
        obtain rfl := Option.some.inj (held.symm.trans (List.mk_mem_indexed_iff_getElem?.mp member))
        obtain rfl := Except.ok.inj (one.after.symm.trans from_.read)
        obtain ⟨t',at',_,keep⟩ := one.moved.kept c mc lasts
        rw [number,← same,there2.2.1] at at'
        obtain rfl := Option.some.inj at'
        have linked := ((one.moved.follows rfl).sections c mc lasts t (by rw [number,← same]; exact there2.2.1)).2
          (by simpa [flags] using flag)
        have tflags : t.flags = c.flags := by
          simp only [LinkReference.Edited.keeps,Bool.and_eq_true,beq_iff_eq] at keep
          exact keep.1.1.1.2
        have away : m.place (nat file) s.sh_link.val ≠ 0 := by
          have some_ := (one.moved.follows rfl).owners c mc lasts (by simpa [flags] using flag) (by rw [← link]; exact owned) t
            (by rw [number,← same]; exact there2.2.1)
          rwa [linked,← link] at some_
        rw [from_.order,LinkObjects.orderedOwner,linked,tflags,← flags,← link]
        simp [flag,away]
    by_cases kept : ∃ q ∈ ps, q.block.id = m.section (nat file) s.sh_link.val
    · obtain ⟨q,mq,own⟩ := kept
      obtain ⟨o,owner,_⟩ := part_lasts static decoded h at_ (List.getElem?_eq_getElem slot) (by
        have := s.sh_link.hBounds; simpa using this) mq own
      rw [← Array.getElem?_toList] at owner
      have low : s.sh_link.val < v.sections.val.length := by
        rw [headed.length_eq]; exact (List.getElem?_eq_some_iff.mp owner).1
      exact is ▸ .follower mem order (ih low ⟨q,mq,own⟩)
    · exact is ▸ .orphan mem order fun q mq eq => kept ⟨q,mq,eq⟩

#print axioms part_lasts
#print axioms groups_exact
#print axioms groups_dropped
end bald_resolve_comdat
