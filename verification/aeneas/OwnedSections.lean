import GcMark
import Straight
import LoopRounds

/-! Sections with SHF_LINK_ORDER describe another section of their file, and stay with it. GC
stores them as the records of a group: a section, and a run in one list of dependents. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_unwind
open bald_input_types (InputSectionId FileId ObjectFile)
namespace OwnedSections
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- The dependents of one record. -/
def of (group : ArmedFdeGroup) (fde : Fde) : List InputSectionId :=
  (group.lsdas.val.drop fde.lsda_start.val).take fde.lsda_len.val

/-- Each section that keeps another one, with that one. -/
def pairs (group : ArmedFdeGroup) : List (InputSectionId × InputSectionId) :=
  group.fdes.val.flatMap fun fde => (of group fde).map (fde.func,·)

/-- The runs lie in the list, and the last one ends with it. -/
structure Tight (group : ArmedFdeGroup) : Prop where
  fits : ∀ fde ∈ group.fdes.val, fde.lsda_start.val + fde.lsda_len.val ≤ group.lsdas.val.length
  last : ∀ fde ∈ group.fdes.val.getLast?, fde.lsda_start.val + fde.lsda_len.val = group.lsdas.val.length

private theorem grown {T : Type} (xs : List T) (d : T) (s n : Nat) (h : s + n ≤ xs.length) :
    ((xs ++ [d]).drop s).take n = (xs.drop s).take n := by
  rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by simp; omega)]

private theorem ended {T : Type} (xs : List T) (d : T) (s n : Nat) (h : s + n = xs.length) :
    ((xs ++ [d]).drop s).take (n + 1) = (xs.drop s).take n ++ [d] := by
  rw [List.drop_append_of_le_length (by omega),List.take_of_length_le (by simp; omega),List.take_of_length_le (by simp; omega)]

theorem pair_added (group : ArmedFdeGroup) (func dependent : InputSectionId) (tight : Tight group)
    (small : group.lsdas.val.length < 2^32 - 1) (few : group.fdes.val.length < 2^32 - 1) :
    ∃ group', ArmedFdeGroup.add group func dependent = ok group' ∧ Tight group' ∧ pairs group' = pairs group ++ [(func,dependent)] ∧
      group'.lsdas.val.length = group.lsdas.val.length + 1 ∧ group'.fdes.val.length ≤ group.fdes.val.length + 1 := by
  obtain ⟨fdes,lsdas⟩ := group
  obtain ⟨fits,last⟩ := tight
  dsimp only at small few fits last
  have wide : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨lsdas',push,lsdas_is⟩ := Straight.result (alloc.vec.Vec.push_spec lsdas dependent (by scalar_tac))
  have narrow : (UScalar.cast .U32 (alloc.vec.Vec.len lsdas) : Std.U32).val = lsdas.val.length := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change lsdas.val.length < 2^32; omega)
  have keep (fde : Fde) (mem : fde ∈ fdes.val) : of ⟨fdes,lsdas'⟩ fde = of ⟨fdes,lsdas⟩ fde := by
    unfold of
    rw [lsdas_is]
    exact grown _ _ _ _ (fits fde mem)
  have fresh : ∃ fdes', alloc.vec.Vec.push fdes ⟨func,UScalar.cast .U32 (alloc.vec.Vec.len lsdas),1#u32⟩ = ok fdes' ∧
      Tight ⟨fdes',lsdas'⟩ ∧ pairs ⟨fdes',lsdas'⟩ = pairs ⟨fdes,lsdas⟩ ++ [(func,dependent)] ∧ fdes'.val.length = fdes.val.length + 1 := by
    obtain ⟨fdes',more,is⟩ := Straight.result (alloc.vec.Vec.push_spec fdes ⟨func,UScalar.cast .U32 (alloc.vec.Vec.len lsdas),1#u32⟩ (by scalar_tac))
    refine ⟨fdes',more,⟨?_,?_⟩,?_,by rw [is]; simp⟩
    · intro fde mem
      rw [is] at mem
      simp only [lsdas_is,List.length_append,List.length_singleton]
      rcases List.mem_append.mp mem with old | new
      · have := fits fde old; omega
      · cases List.mem_singleton.mp new
        rw [narrow]
        rfl
    · intro fde mem
      rw [is] at mem
      simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.mem_some_iff] at mem
      subst mem
      simp only [lsdas_is,List.length_append,List.length_singleton,narrow]
      rfl
    · unfold pairs
      simp only [is,List.flatMap_append,List.flatMap_singleton]
      congr 1
      · exact List.flatMap_congr fun fde mem => by rw [show of ⟨fdes',lsdas'⟩ fde = of ⟨fdes,lsdas'⟩ fde from rfl,keep fde mem]
      · simp [of,narrow,lsdas_is]
  have eq (a b : InputSectionId) : ∃ same, bald_input_types.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq a b = ok same ∧
      (same = true ↔ a = b) := by
    obtain ⟨f,s⟩ := a
    obtain ⟨g,t⟩ := b
    refine ⟨decide (f = g ∧ s = t),?_,by simp⟩
    by_cases one : f = g <;>
      simp [bald_input_types.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq,
        bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId.eq,one]
  obtain ⟨fdes',more,tight',grows,count⟩ := fresh
  have flat : fdes.slice.val = fdes.val := rfl
  have made (xs : List Fde) (h : xs.length ≤ Std.Usize.max) : (⟨.from xs h⟩ : alloc.vec.Vec Fde).val = xs := by simp [alloc.vec.Vec.val]
  cases ending : fdes.val.getLast? with
  | none =>
    refine ⟨⟨fdes',lsdas'⟩,?_,tight',grows,by simp [lsdas_is],by simp [count]⟩
    simp only [ArmedFdeGroup.add,alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry,core.slice.Slice.last_mut,ending]
    rw [← flat] at ending
    simp only [ending,more,bind_ok,push]
  | some final =>
    obtain ⟨b,compare,is⟩ := eq final.func func
    by_cases same : final.func = func
    · obtain ⟨init,shape⟩ : ∃ init, fdes.val = init ++ [final] := List.getLast?_eq_some_iff.mp ending
      have mem : final ∈ fdes.val := by rw [shape]; simp
      have tail := last final (by simp [ending])
      obtain ⟨len,sum,wraps,len_is⟩ := Straight.plus32 final.lsda_len 1#u32 (by have := fits final mem; simp; scalar_tac)
      have len_is : len.val = final.lsda_len.val + 1 := by rw [len_is]; rfl
      let v : alloc.vec.Vec Fde :=
        ⟨.from (fdes.slice.val.set (fdes.slice.val.length - 1) {final with lsda_len := len}) (by rw [List.length_set]; exact fdes.slice.property)⟩
      have val : v.val = init ++ [{final with lsda_len := len}] := by
        rw [made,flat,shape]; simp
      have ending : fdes.slice.val.getLast? = some final := by rw [flat]; exact ending
      refine ⟨⟨v,lsdas'⟩,?_,⟨?_,?_⟩,?_,by simp [lsdas_is],by simp [val,shape]⟩
      · simp only [ArmedFdeGroup.add,alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry,core.slice.Slice.last_mut,ending,compare,
          is.mpr same,ite_true,sum,wraps,push]
        rfl
      · intro fde old
        rw [val] at old
        simp only [lsdas_is,List.length_append,List.length_singleton]
        rcases List.mem_append.mp old with old | new
        · have := fits fde (by rw [shape]; exact List.mem_append_left _ old); omega
        · cases List.mem_singleton.mp new
          simp only [len_is]; omega
      · intro fde old
        rw [val] at old
        simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.mem_some_iff] at old
        subst old
        simp only [lsdas_is,List.length_append,List.length_singleton,len_is]; omega
      · unfold pairs
        simp only [val,shape,List.flatMap_append,List.flatMap_singleton,List.append_assoc]
        congr 1
        · exact List.flatMap_congr fun fde old => by
            rw [show of ⟨v,lsdas'⟩ fde = of ⟨fdes,lsdas'⟩ fde from rfl,keep fde (by rw [shape]; exact List.mem_append_left _ old)]
        · simp only [of,len_is,lsdas_is,ended _ _ _ _ tail,List.map_append,List.map_singleton,same]
    · refine ⟨⟨fdes',lsdas'⟩,?_,tight',grows,by simp [lsdas_is],by simp [count]⟩
      have no : b = false := by cases b with | false => rfl | true => exact absurd (is.mp rfl) same
      have back : (⟨.from (fdes.slice.val.set (fdes.slice.val.length - 1) final) (by rw [List.length_set]; exact fdes.slice.property)⟩ : alloc.vec.Vec Fde) = fdes := by
        obtain ⟨init,shape⟩ : ∃ init, fdes.val = init ++ [final] := List.getLast?_eq_some_iff.mp ending
        apply alloc.vec.Vec.ext
        rw [made,flat,shape]
        simp
      rw [← flat] at ending
      simp only [ArmedFdeGroup.add,alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry,core.slice.Slice.last_mut,ending,compare,no,
        Bool.false_eq_true,ite_false,back,more,push]

/-- The section that this one describes. Index zero is none. -/
def owner (sections : List bald_elf_abi.Shdr) (index : Nat) : Option Nat :=
  (sections[index]?).bind fun h =>
    if (h.sh_flags.val &&& 0x80 ≠ 0 ∨ h.sh_type.val = 0x70000001) ∧ h.sh_link.val ≠ 0 ∧ h.sh_link.val < sections.length
      then some h.sh_link.val else none

/-- A group can take this many more dependents. -/
structure Room (group : ArmedFdeGroup) (n : Nat) : Prop where
  lsdas : group.lsdas.val.length + n < 2^32
  fdes : group.fdes.val.length + n < 2^32

/-- The pairs that some sections add to a group. -/
def owned (file : FileId) (sections : List bald_elf_abi.Shdr) (indices : List Nat) : List (InputSectionId × InputSectionId) :=
  indices.filterMap fun index => (owner sections index).map fun link =>
    (⟨file,⟨BitVec.ofNat 32 link⟩⟩,⟨file,⟨BitVec.ofNat 32 index⟩⟩)

private theorem section_number (n : Std.Usize) (h : n.val < 2^32) :
    bald_input_types.SectionId.from_usize_unchecked n = ok ⟨BitVec.ofNat 32 n.val⟩ := by
  have top : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by simp [core.num.U32.MAX]; rfl
  have low : n ≤ UScalar.cast .Usize core.num.U32.MAX := by
    change n.val ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val
    rw [top]; omega
  have cut : UScalar.cast .U32 n = (⟨BitVec.ofNat 32 n.val⟩ : Std.U32) := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    rfl
  simp only [bald_input_types.SectionId.from_usize_unchecked,lift,bind_ok,massert,low,ite_true,cut]

theorem add_section_exact (group : ArmedFdeGroup) (file : FileId) (sections : Slice bald_elf_abi.Shdr) (index : Std.Usize)
    (inside : index.val < sections.val.length) (all : sections.val.length < 2^32) (tight : Tight group) (n : Nat) (room : Room group (n+1)) :
    ∃ group', ArmedFdeGroup.add_section group file sections index = ok group' ∧ Tight group' ∧ Room group' n ∧
      pairs group' = pairs group ++ owned file sections.val [index.val] := by
  obtain ⟨h,at_,is⟩ := Straight.result (Slice.index_usize_spec sections index inside)
  have entry : sections.val[index.val]? = some h := by rw [is]; exact List.getElem?_eq_getElem _
  have wide : (UScalar.cast .Usize h.sh_link : Std.Usize).val = h.sh_link.val := by simp
  have flag : (1#u64 <<< 7#i32 : Result Std.U64) = ok 128#u64 := by rw [Straight.shl _ _ (by decide)]; rfl
  have clear : h.sh_flags &&& 128#u64 = 0#u64 ↔ h.sh_flags.val &&& 0x80 = 0 := by
    rw [UScalar.eq_equiv,UScalar.val_and]; rfl
  have kind : h.sh_type = 1879048193#u32 ↔ h.sh_type.val = 0x70000001 := UScalar.eq_equiv _ _
  have zero : UScalar.cast .Usize h.sh_link = 0#usize ↔ h.sh_link.val = 0 := by rw [UScalar.eq_equiv,wide]; rfl
  have beyond : UScalar.cast .Usize h.sh_link ≥ Slice.len sections ↔ sections.val.length ≤ h.sh_link.val := by
    change (Slice.len sections).val ≤ (UScalar.cast .Usize h.sh_link : Std.Usize).val ↔ _
    rw [wide]; rfl
  have run : ArmedFdeGroup.add_section group file sections index = match owner sections.val index.val with
      | none => ok group
      | some link => ArmedFdeGroup.add group ⟨file,⟨BitVec.ofNat 32 link⟩⟩ ⟨file,⟨BitVec.ofNat 32 index.val⟩⟩ := by
    have link_number := section_number (UScalar.cast .Usize h.sh_link) (by rw [wide]; exact h.sh_link.bv.isLt)
    rw [wide] at link_number
    have number := section_number index (by omega)
    unfold owner ArmedFdeGroup.add_section
    simp only [entry,Option.bind_some,at_,bind_ok,bald_elf_types.SHF_LINK_ORDER,flag,lift,clear,
      ArmedFdeGroup.add_section.SHT_ARM_EXIDX,bne_iff_ne,ne_eq,kind,zero,beyond,link_number,number,bald_input_types.InputSectionId.new]
    by_cases a : h.sh_flags.val &&& 0x80 = 0 <;> by_cases b : h.sh_type.val = 0x70000001 <;> by_cases c : h.sh_link.val = 0 <;>
      by_cases d : h.sh_link.val < sections.val.length <;> simp [a,b,c,d]
  cases mine : owner sections.val index.val with
  | none =>
    rw [mine] at run
    exact ⟨group,run,tight,⟨by have := room.lsdas; omega,by have := room.fdes; omega⟩,by simp [owned,mine]⟩
  | some link =>
    rw [mine] at run
    obtain ⟨group',added,tight',grows,longer,more⟩ := pair_added group ⟨file,⟨BitVec.ofNat 32 link⟩⟩ ⟨file,⟨BitVec.ofNat 32 index.val⟩⟩ tight
      (by have := room.lsdas; omega) (by have := room.fdes; omega)
    exact ⟨group',run.trans added,tight',⟨by have := room.lsdas; omega,by have := room.fdes; omega⟩,by rw [grows]; simp [owned,mine]⟩

private theorem owned_cons (file : FileId) (sections : List bald_elf_abi.Shdr) (i : Nat) (is : List Nat) :
    owned file sections (i :: is) = owned file sections [i] ++ owned file sections is := by
  unfold owned
  rw [show i :: is = [i] ++ is from rfl,List.filterMap_append]

private theorem listed_exact (file : FileId) (sections : Slice bald_elf_abi.Shdr) (all : sections.val.length < 2^32) (indices : Slice Std.U32)
    (inside : ∀ i ∈ indices.val, i.val < sections.val.length) :
    ∀ (rest : List Std.U32) (at_ : Nat) (group : ArmedFdeGroup), indices.val.drop at_ = rest → Tight group → Room group rest.length →
      ∃ group', ArmedFdeGroup.add_listed_loop ⟨indices,at_⟩ group file sections = ok group' ∧ Tight group' ∧
        pairs group' = pairs group ++ owned file sections.val (rest.map (·.val)) := by
  intro rest
  induction rest with
  | nil =>
    intro at_ group start tight _
    refine ⟨group,LoopRounds.last ?_,tight,by simp [owned]⟩
    simp [ArmedFdeGroup.add_listed_loop.body,LoopRounds.noItem indices at_ start]
  | cons index rest ih =>
    intro at_ group start tight room
    obtain ⟨item,start,mem⟩ := LoopRounds.item indices at_ index rest start
    have wide : (UScalar.cast .Usize index : Std.Usize).val = index.val := by simp
    obtain ⟨group1,one,tight,room,first⟩ := add_section_exact group file sections (UScalar.cast .Usize index) (by rw [wide]; exact inside _ mem)
      all tight rest.length room
    obtain ⟨group',run,tight,more⟩ := ih (at_+1) group1 start tight room
    refine ⟨group',(LoopRounds.more ?_).trans run,tight,?_⟩
    · simp [ArmedFdeGroup.add_listed_loop.body,item,one,lift]
    · rw [more,first,wide,List.map_cons,List.append_assoc]
      exact congrArg (pairs group ++ ·) (owned_cons ..).symm

private theorem all_exact (file : FileId) (sections : Slice bald_elf_abi.Shdr) (all : sections.val.length < 2^32) :
    ∀ (left : Nat) (start : Std.Usize) (group : ArmedFdeGroup), start.val + left = sections.val.length → Tight group → Room group left →
      ∃ group', ArmedFdeGroup.add_all_loop ⟨start,Slice.len sections⟩ group file sections = ok group' ∧ Tight group' ∧
        pairs group' = pairs group ++ owned file sections.val (List.range' start.val left) := by
  intro left
  induction left with
  | zero =>
    intro start group sum tight _
    refine ⟨group,LoopRounds.last ?_,tight,by simp [owned]⟩
    simp [ArmedFdeGroup.add_all_loop.body,LoopRounds.noNumber start (Slice.len sections) (by simp; omega)]
  | succ left ih =>
    intro start group sum tight room
    obtain ⟨n,is,number⟩ := LoopRounds.number start (Slice.len sections) (by simp; omega)
    obtain ⟨group1,one,tight,room,first⟩ := add_section_exact group file sections start (by omega) all tight left room
    obtain ⟨group',run,tight,more⟩ := ih n group1 (by omega) tight room
    refine ⟨group',(LoopRounds.more ?_).trans run,tight,?_⟩
    · simp [ArmedFdeGroup.add_all_loop.body,number,one]
    · rw [more,first,is,List.range'_succ,List.append_assoc]
      exact congrArg (pairs group ++ ·) (owned_cons ..).symm

/-- Every pair of an owner and its dependent, in the order of the dependents. Only a file
with a section flagged so is asked, or one for 32-bit ARM, whose tables need no flag. -/
theorem group_exact (fi : Std.Usize) (obj : ObjectFile (σ := σ)) (small : fi.val < 2^32) (all : obj.sections.val.length < 2^32)
    (few : obj.link_order_sections.val.length < 2^32) (listed : ∀ i ∈ obj.link_order_sections.val, i.val < obj.sections.val.length) :
    ∃ r, link_order_group fi obj = ok r ∧ (∀ group, r = some group → Tight group) ∧ (r.map pairs).getD [] =
      if obj.may_have_link_order = false ∧ obj.e_machine.val ≠ 40 then [] else
      owned ⟨BitVec.ofNat 32 fi.val⟩ obj.sections.val (if obj.e_machine.val ≠ 40 ∧ obj.link_order_sections.val ≠ []
        then obj.link_order_sections.val.map (·.val) else List.range obj.sections.val.length) := by
  have file : bald_input_types.FileId.from_usize_unchecked fi = ok ⟨BitVec.ofNat 32 fi.val⟩ := section_number fi small
  have arm : obj.e_machine = bald_elf_types.EM_ARM ↔ obj.e_machine.val = 40 := by
    rw [UScalar.eq_equiv]; simp [bald_elf_types.EM_ARM]
  have empty (a b : Std.Usize) : Tight ⟨alloc.vec.Vec.with_capacity Fde a,alloc.vec.Vec.with_capacity InputSectionId b⟩ ∧
      pairs ⟨alloc.vec.Vec.with_capacity Fde a,alloc.vec.Vec.with_capacity InputSectionId b⟩ = [] ∧
      ∀ n < 2^32, Room ⟨alloc.vec.Vec.with_capacity Fde a,alloc.vec.Vec.with_capacity InputSectionId b⟩ n :=
    ⟨⟨by simp [alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity]⟩,by simp [pairs,alloc.vec.Vec.with_capacity],
      fun n h => ⟨by simpa [alloc.vec.Vec.with_capacity] using h,by simpa [alloc.vec.Vec.with_capacity] using h⟩⟩
  have finish (group : ArmedFdeGroup) (tight : Tight group) : ∃ r, (do
      let b ← alloc.vec.Vec.is_empty group.fdes
      core.bool.Bool.then_some (¬ b) group) = ok r ∧ (∀ g, r = some g → Tight g) ∧ (r.map pairs).getD [] = pairs group := by
    by_cases none_ : group.fdes.val = []
    · exact ⟨none,by simp [alloc.vec.Vec.is_empty,core.bool.Bool.then_some,none_],by simp,by simp [pairs,none_]⟩
    · exact ⟨some group,by simp [alloc.vec.Vec.is_empty,core.bool.Bool.then_some,none_],by rintro _ ⟨⟩; exact tight,by simp⟩
  have gathered (a b : Std.Usize) : ∃ r, (do
      let group ←
        if obj.e_machine != bald_elf_types.EM_ARM then do
          let b' ← core.slice.Slice.is_empty obj.link_order_sections
          if b' then ArmedFdeGroup.add_all ⟨alloc.vec.Vec.with_capacity Fde a,alloc.vec.Vec.with_capacity InputSectionId b⟩ ⟨BitVec.ofNat 32 fi.val⟩ obj.sections
          else ArmedFdeGroup.add_listed ⟨alloc.vec.Vec.with_capacity Fde a,alloc.vec.Vec.with_capacity InputSectionId b⟩ ⟨BitVec.ofNat 32 fi.val⟩ obj.sections obj.link_order_sections
        else ArmedFdeGroup.add_all ⟨alloc.vec.Vec.with_capacity Fde a,alloc.vec.Vec.with_capacity InputSectionId b⟩ ⟨BitVec.ofNat 32 fi.val⟩ obj.sections
      let b' ← alloc.vec.Vec.is_empty group.fdes
      core.bool.Bool.then_some (¬ b') group) = ok r ∧ (∀ g, r = some g → Tight g) ∧ (r.map pairs).getD [] =
        owned ⟨BitVec.ofNat 32 fi.val⟩ obj.sections.val (if obj.e_machine.val ≠ 40 ∧ obj.link_order_sections.val ≠ []
          then obj.link_order_sections.val.map (·.val) else List.range obj.sections.val.length) := by
    obtain ⟨tight,none_,room⟩ := empty a b
    obtain ⟨whole,run,tight1,pairs1⟩ := all_exact ⟨BitVec.ofNat 32 fi.val⟩ obj.sections all obj.sections.val.length 0#usize _ (by simp) tight (room _ all)
    obtain ⟨some_,run2,tight2,pairs2⟩ := listed_exact ⟨BitVec.ofNat 32 fi.val⟩ obj.sections all obj.link_order_sections listed _ 0 _ rfl tight
      (room _ (by simpa using few))
    rw [none_,List.nil_append] at pairs1 pairs2
    have every : ArmedFdeGroup.add_all ⟨alloc.vec.Vec.with_capacity Fde a,alloc.vec.Vec.with_capacity InputSectionId b⟩ ⟨BitVec.ofNat 32 fi.val⟩ obj.sections = ok whole := run
    have those : ArmedFdeGroup.add_listed ⟨alloc.vec.Vec.with_capacity Fde a,alloc.vec.Vec.with_capacity InputSectionId b⟩ ⟨BitVec.ofNat 32 fi.val⟩ obj.sections obj.link_order_sections = ok some_ := by
      rw [← run2]
      simp [ArmedFdeGroup.add_listed,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter]
    have numbers : List.range' (0#usize).val obj.sections.val.length = List.range obj.sections.val.length := List.range_eq_range'.symm
    rw [numbers] at pairs1
    by_cases other : obj.e_machine = bald_elf_types.EM_ARM
    · obtain ⟨r,done,ok_,is⟩ := finish whole tight1
      refine ⟨r,?_,ok_,?_⟩
      · simp only [other,bne_self_eq_false,Bool.false_eq_true,ite_false,every,bind_ok]
        exact done
      · rw [is,pairs1,ite_eq_right (by simp [arm.mp other])]
    · have ne : (obj.e_machine != bald_elf_types.EM_ARM) = true := by simpa using other
      by_cases no : obj.link_order_sections.val = []
      · obtain ⟨r,done,ok_,is⟩ := finish whole tight1
        have e : core.slice.Slice.is_empty obj.link_order_sections = ok true := by simp [core.slice.Slice.is_empty,no]
        refine ⟨r,?_,ok_,?_⟩
        · simp only [ne,ite_true,e,every,bind_ok]
          exact done
        · rw [is,pairs1,ite_eq_right (by simp [no])]
      · obtain ⟨r,done,ok_,is⟩ := finish some_ tight2
        have e : core.slice.Slice.is_empty obj.link_order_sections = ok false := by simp [core.slice.Slice.is_empty,no]
        refine ⟨r,?_,ok_,?_⟩
        · simp only [ne,ite_true,e,those,Bool.false_eq_true,ite_false,bind_ok]
          exact done
        · rw [is,pairs2,ite_eq_left ⟨mt arm.mpr other,no⟩,List.drop_zero]
  unfold link_order_group
  by_cases may : obj.may_have_link_order = true
  · simp only [may,ite_true,bind_ok,file,Bool.true_eq_false,false_and,ite_false]
    exact gathered _ _
  · have off : obj.may_have_link_order = false := by simpa using may
    by_cases other : obj.e_machine = bald_elf_types.EM_ARM
    · have eq : (obj.e_machine != bald_elf_types.EM_ARM) = false := by simpa using other
      have number := arm.mp other
      obtain ⟨r,run,rest⟩ := gathered 0#usize 0#usize
      refine ⟨r,?_,rest.1,?_⟩
      · rw [← run]
        simp only [off,Bool.false_eq_true,ite_false,eq,bind_ok,file]
      · rw [rest.2]; simp [number]
    · have ne : (obj.e_machine != bald_elf_types.EM_ARM) = true := by simpa using other
      refine ⟨none,by simp only [off,Bool.false_eq_true,ite_false,ne,ite_true],by simp,?_⟩
      rw [ite_eq_left ⟨off,mt arm.mpr other⟩]
      rfl

#print axioms pair_added
#print axioms add_section_exact
#print axioms group_exact
end OwnedSections
