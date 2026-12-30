import SystemGroups
import SystemGroupsLink
import ComdatWalkCases
import RunForward

/-! `system_masks` for a link with two copies of a COMDAT group. The copies list section 2, and section 3 describes it from outside the group. The second file of the command was loaded first,
so the first one loses both sections. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_comdat.SystemGroupsExample
open ComdatWalkCases (list file)
open bald_input_types (ObjectFile)
open SystemGroupsLink (info)
open SystemLink (Entered)
set_option maxRecDepth 100000

instance : bald_output_apply_types.Foreign Unit := SharedTypes.units Unit

macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact Array.repeat _ 0#u32 | exact "" | exact id | constructor!)

/-- The only name, `f`, has the hash 102 and is in shard 0. -/
def look : BaldStage.Lookup := ⟨List.sum,fun _ => 0⟩

def head (flags : Std.U64) (link : Std.U32) (size : Std.U64) : bald_elf_abi.Shdr := ⟨0#u32,0#u32,flags,0#u64,0#u64,size,link,0#u32,0#u64,0#u64⟩
def offsets : Std.Array Std.U32 17#usize := Std.Array.make 17#usize (0#u32 :: List.replicate 16 1#u32) (by simp)

/-- Each copy, as the walks over the groups get it. -/
def copy : ObjectFile (σ := Unit) := { file with
  sections := list [head 0#u64 0#u32 0#u64,head 0#u64 4#u32 8#u64,head 0x206#u64 0#u32 1#u64,head 0x82#u64 2#u32 8#u64,head 0#u64 5#u32 48#u64,head 0#u64 0#u32 40#u64]
  comdat_groups := list [⟨102#u64,list [2#u32],1#u32,0#u8,true⟩], comdat_order := list [0#u32], comdat_offsets := offsets, comdat_bytes := list [1#u32], link_order_sections := list [3#u32] }

/-- The same from the parser. -/
def parsed : BaldStage.Parsed Unit := ⟨{ (by blank : bald_output_apply_types.bald_input_types.ObjectFile (σ := Unit)) with
  first_global := 1#usize, gsym_meta := list [⟨1#u32,0#u32,0#u64,102#u64⟩]
  comdat_groups := list [⟨102#u64,list [2#u32],1#u32,0#u8,true⟩], comdat_order := list [0#u32], comdat_offsets := offsets },fun _ => []⟩

def files : Slice (ObjectFile (σ := Unit)) := list [copy,copy]
def walk : List Std.Usize := [1#usize,0#usize]
def entry (a : Nat) : Nat := if a = 0 then 1 else 0

def row : LostGroup := ⟨0#u32,1#u32,0#u32⟩
def lost : List (alloc.vec.Vec LostGroup) := ⟨list [row]⟩ :: List.replicate 15 ⟨list []⟩
def first : alloc.vec.Vec Bool := ⟨list [false,false,true,false,false,false]⟩
def mask : alloc.vec.Vec Bool := ⟨list [false,false,true,true,false,false]⟩

private theorem read : ReadGroups look copy parsed SystemGroupsLink.bytes info where
  indexed := {
    shards := fun _ => (by decide : 0 < 16)
    metas := by
      have : parsed.file.gsym_meta.val = [⟨1#u32,0#u32,0#u64,102#u64⟩] := Slice.from_val _ _
      rw [this]
      exact .cons ⟨rfl,rfl,rfl⟩ .nil
    groups := by
      have : parsed.file.comdat_groups.val = [⟨102#u64,list [2#u32],1#u32,0#u8,true⟩] := Slice.from_val _ _
      rw [this,show (info.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size)) = [⟨1,17,0,0x40,8,4,1,4⟩] by rfl]
      refine .cons ⟨by kernel_rfl,?_,fun _ sym n hs hn => ?_⟩ .nil
      · have : (list [2#u32]).val = [2#u32] := Slice.from_val _ _
        change (list [2#u32]).val.map _ = _
        rw [this]; kernel_rfl
      · cases Option.some.inj hs
        have named : n = [102] := by
          rcases hn with ⟨_,own⟩ | ⟨blank,_⟩
          · exact own
          · exact absurd blank (by decide)
        subst named
        exact ⟨rfl,rfl,rfl⟩
    order := by
      intro sh lt
      have order : parsed.file.comdat_order.val = [0#u32] := Slice.from_val _ _
      have groups_ : parsed.file.comdat_groups.val = [⟨102#u64,list [2#u32],1#u32,0#u8,true⟩] := Slice.from_val _ _
      rw [order,groups_]
      interval_cases sh
      · exact ⟨0#u32,1#u32,rfl,rfl,by decide,by decide,by decide⟩
      all_goals exact ⟨1#u32,1#u32,rfl,rfl,by decide,by decide,by decide⟩ }
  carried := by simp [parsed,copy,list,grouped]
  short := by simp [copy,list]
  shape := by
    intro s ms kind
    have : s = ⟨1,17,0,0x40,8,4,1,4⟩ := by
      have := (List.mem_filter (p := fun s : Relr.Elf.Objects.Section => s.kind == 17)).mpr ⟨ms,beq_iff_eq.mpr kind⟩
      rw [show (info.sections.toList.filter fun s => s.kind == 17) = [⟨1,17,0,0x40,8,4,1,4⟩] by rfl] at this
      exact List.mem_singleton.mp this
    subst this
    exact ⟨by decide,by decide +kernel⟩
  signed := SystemGroupsLink.signed
  ordered := by decide
  heads := by simp [copy,list,head,info]
  first := ⟨fun s h => by cases Option.some.inj h; rfl,by rw [SystemGroupsLink.groups_is]; decide⟩
  inside := by rw [SystemGroupsLink.groups_is]; decide

private theorem at_file {a : Nat} {v} (h : files.val[a]? = some v) : a < 2 ∧ v = copy := by
  have : files.val = [copy,copy] := Slice.from_val _ _
  rw [this] at h
  match a with
  | 0 => exact ⟨by decide,(Option.some.inj h).symm⟩
  | 1 => exact ⟨by decide,(Option.some.inj h).symm⟩
  | n+2 => cases h

private theorem count : files.val.length = 2 := by
  have : files.val = [copy,copy] := Slice.from_val _ _
  rw [this]; rfl

theorem all (x l y m) : AllGroups Unit look files walk [.object (SystemGroupsLink.file "one.o") x l,.object (SystemGroupsLink.file "two.o") y m] entry (fun _ => SystemGroupsLink.bytes)
    fun _ => info where
  few := by rw [count,U32.max_eq]; decide
  file a v at_ := by
    obtain ⟨lt,rfl⟩ := at_file at_
    refine ⟨?_,parsed,read⟩
    interval_cases a
    · exact ⟨_,_,_,rfl⟩
    · exact ⟨_,_,_,rfl⟩
  once a b la lb e := by
    rw [count] at la lb
    interval_cases a <;> interval_cases b <;> first | rfl | cases e
  every p f _ _ at_ := by
    rw [count]
    match p with
    | 0 => exact ⟨1,by decide,rfl⟩
    | 1 => exact ⟨0,by decide,rfl⟩
    | n+2 => cases at_
  perm := by rw [count]; decide
  turns := by rw [SystemGroupsLink.groups_is]; decide
  distinct _ _ _ _ g mg h mh := by
    rw [SystemGroupsLink.groups_is] at mg mh
    cases List.mem_singleton.mp mg; cases List.mem_singleton.mp mh
    exact fun _ _ => rfl

private theorem groups_ : copy.comdat_groups.val = [⟨102#u64,list [2#u32],1#u32,0#u8,true⟩] := Slice.from_val _ _
private theorem order_ : copy.comdat_order.val = [0#u32] := Slice.from_val _ _
private theorem bytes_ : copy.comdat_bytes.val = [1#u32] := Slice.from_val _ _
private theorem sections_ : copy.sections.val.length = 6 := by simp [copy,list]

theorem sharded : ∀ sh < 16, ∀ f ∈ files.val, Sharded f sh := by
  intro sh lt f mf
  obtain ⟨a,at_⟩ := List.getElem?_of_mem mf
  obtain ⟨_,rfl⟩ := at_file at_
  unfold Sharded bound shardOf
  rw [order_,groups_]
  interval_cases sh <;> decide

/-- The first file loses its group in shard 0. -/
theorem losers : ∀ (sh : Nat) (v : alloc.vec.Vec LostGroup), lost[sh]? = some v → v.val.Perm (repeated [] (offered files sh walk)) := by
  intro sh v at_
  have two : files.val = [copy,copy] := Slice.from_val _ _
  have lt : sh < 16 := (List.getElem?_eq_some_iff.mp at_).1
  have shard : ∀ fi, claims copy fi sh = if sh = 0 then claim copy fi 0#u32 else [] := by
    intro fi
    unfold claims
    rw [order_]
    interval_cases sh
    · rw [show bound copy (0+1) = 1 from rfl,show bound copy 0 = 0 from rfl]; simp
    all_goals rfl
  have both : offered files sh walk = claims copy 1#usize sh ++ claims copy 0#usize sh := by
    simp only [offered,walk,List.flatMap_cons,List.flatMap_nil,two,List.append_nil]
    rfl
  have none_ : repeated [] (offered files sh walk) = if sh = 0 then [row] else [] := by
    rw [both,shard,shard]
    split
    · have one : ∀ fi, claim copy fi 0#u32 = [((102#u64,1#u32),⟨UScalar.cast .U32 fi,1#u32,0#u32⟩)] := by
        intro fi
        unfold claim
        rw [groups_,bytes_]
        rfl
      have zero : (UScalar.cast .U32 0#usize : Std.U32) = 0#u32 := UScalar.eq_of_val_eq (by simp)
      rw [one,one,zero]
      simp [repeated,row]
    · rfl
  rw [none_]
  interval_cases sh <;> cases Option.some.inj at_
  · exact .of_eq (Slice.from_val _ _)
  all_goals exact .of_eq (Slice.from_val _ _)

theorem marks : Marks copy.comdat_groups copy.sections.val.length (own lost 0#u32) (some first) := by
  have own_ : own lost 0#u32 = [row] := by simp [own,lost,list,row,alloc.vec.Vec.val]
  have bits : first.val = [false,false,true,false,false,false] := Slice.from_val _ _
  have mine : members copy.comdat_groups row = [2] := by simp [members,groups_,row,list]
  rw [own_,sections_]
  refine ⟨by simp,by rw [bits]; rfl,fun i lt => ?_⟩
  rw [bits]
  simp only [List.mem_singleton,exists_eq_left,mine]
  interval_cases i <;> rfl

/-- `drop_followers` runs for this file. -/
theorem follows : ∃ s d, drop_followers copy.link_order_sections copy.sections copy.sec_class first.deref none = ok (s,d) ∧ s.val = mask.val := by
  refine ⟨mask.deref,none,?_,by unfold alloc.vec.Vec.deref; exact Slice.from_val _ _⟩
  forward [drop_followers, copy, file, first, mask, list, head]

/-- So the mask of the groups becomes that of the file. -/
theorem trailed : Trailed copy (some first) (some mask) := by
  obtain ⟨s,d,ran,is⟩ := follows
  refine .inr ⟨none,s,d,ran,is.symm,.inr ⟨?_,?_⟩,?_⟩
  · intro z mz
    have : copy.link_order_sections.val = [3#u32] := Slice.from_val _ _
    rw [this] at mz
    cases List.mem_singleton.mp mz
    rw [sections_]; decide
  · intro n h at_ flag
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    rw [sections_] at lt
    have six : copy.sections.val = [head 0#u64 0#u32 0#u64,head 0#u64 4#u32 8#u64,head 0x206#u64 0#u32 1#u64,head 0x82#u64 2#u32 8#u64,head 0#u64 5#u32 48#u64,head 0#u64 0#u32 40#u64] :=
      Slice.from_val _ _
    have three : copy.link_order_sections.val = [3#u32] := Slice.from_val _ _
    rw [six] at at_
    rw [three]
    interval_cases n <;> cases Option.some.inj at_ <;> first | decide | exact absurd rfl flag
  · intro b eq
    cases eq

/-- **`system_masks` for this link.** The first file loses the section of the group and the one that describes it, for both linkers. -/
theorem same_masks : ∃ x y l m, SystemGroupsLink.chosen.History SystemGroupsLink.request.base [] [.object (SystemGroupsLink.file "one.o") x l,.object (SystemGroupsLink.file "two.o") y m] ∧
    (List.range 6).map m.contains = [false,false,true,true,false,false] := by
  obtain ⟨x,y,l,m,history⟩ := SystemGroupsLink.history
  refine ⟨x,y,l,m,history,?_⟩
  have there : files.val[nat 0#u32]? = some copy := by
    have : files.val = [copy,copy] := Slice.from_val _ _
    rw [this]; rfl
  have few : copy.sections.val.length ≤ 2^32 := by rw [sections_]; decide
  have inside (n : Nat) (lt : n < 6) : n < copy.sections.val.length := by rw [sections_]; exact lt
  have value : mask.val = [false,false,true,true,false,false] := Slice.from_val _ _
  have two : m.contains 2 = (some mask).any (·.val.getD 2 false) := system_masks (all x l y m) (SystemGroupsLink.tables x l y m) history sharded lost rfl losers 0#u32 copy there
    marks trailed (o := SystemGroupsLink.file "two.o") (tidy := y) rfl few 2 (inside 2 (by decide))
  have both := system_masks (all x l y m) (SystemGroupsLink.tables x l y m) history sharded lost rfl losers 0#u32 copy there
    marks trailed (o := SystemGroupsLink.file "two.o") (tidy := y) rfl few
  simp only [Option.any_some,value] at both two
  simp only [List.range,List.range.loop,List.map_cons,List.map_nil]
  rw [both 0 (inside 0 (by decide)),both 1 (inside 1 (by decide)),two,both 3 (inside 3 (by decide)),both 4 (inside 4 (by decide)),both 5 (inside 5 (by decide))]
  rfl

#print axioms same_masks
end bald_resolve_comdat.SystemGroupsExample
