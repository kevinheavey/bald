import ResolveAssign
import LoopRounds
import Straight
import NameBytes

/-! What Bald does to its names for the command line and for GNU ld's default
script. The table is a map from names to globals. A step changes the global of
one name, or adds it, and leaves all other names and all numbers alone. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_assign
open bald_resolve_types (Global Definition)
open bald_resolve_names (NameIndex)
open NameBytes (bytes literal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem bound {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

/-- What the table of names has to do. `look` gives the number that it holds for a name, and
`spell` the bytes of a stored name. A name is found by its length and hashes, so this says that no
two names of the link share those. -/
structure Finds (look : NameIndex (σ := σ) → List Nat → Option Nat) (spell : bald_global_name.ShortBytes (σ := σ) → List Nat) (keys : bald_input_name.NameHashKeys (σ := σ)) : Prop where
  find : ∀ shards n h c i o, bald_resolve_types.name_hash (σ := σ) n = ok h → bald_resolve_types.name_confirm keys n = ok c →
    bald_resolve_types.shard_of_hash h = ok i → NameIndex.find shards i h c (Slice.len n) = ok o →
      o.map (·.val) = look shards (bytes n)
  insert : ∀ shards shards' n h c i g, bald_resolve_types.name_hash (σ := σ) n = ok h → bald_resolve_types.name_confirm keys n = ok c →
    bald_resolve_types.shard_of_hash h = ok i → NameIndex.insert_new shards i c (Slice.len n) g = ok shards' →
      look shards' = Function.update (look shards) (bytes n) (some g.val)
  /-- A name keeps its bytes when it is stored. -/
  stored : ∀ n s, bald_global_name.ShortBytes.new (σ := σ) n = ok s → spell s = bytes n
  copied : ∀ arena n m arena', bald_input_storage.LinkArena.aligned_copy (σ := σ) arena n = ok (m,arena') → bytes m = bytes n

/-- The table has exactly the names of the globals. -/
def Tabled (look : NameIndex (σ := σ) → List Nat → Option Nat) (spell : bald_global_name.ShortBytes (σ := σ) → List Nat) (shards : NameIndex (σ := σ)) (gs : List (Global (σ := σ))) : Prop :=
  ∀ n i, look shards n = some i ↔ ∃ g, gs[i]? = some g ∧ spell g.name = n

/-- A global that nothing defines or needs. -/
structure Fresh (g : Global (σ := σ)) : Prop where
  «def» : g.def = .WeakUndef
  rank : g.rank = 0#u8
  strong : g.strong = 0#u32

variable {look : NameIndex (σ := σ) → List Nat → Option Nat} {spell : bald_global_name.ShortBytes (σ := σ) → List Nat} {keys : bald_input_name.NameHashKeys (σ := σ)}

/-- Bald finds the global of a name, or adds one behind all others. -/
theorem interned (finds : Finds look spell keys) {shards shards' : NameIndex (σ := σ)} {gs gs' : alloc.vec.Vec (Global (σ := σ))}
    {n : Slice Std.U8} {id : bald_input_types.GlobalId} (few : gs.val.length < 2^32) (tabled : Tabled look spell shards gs.val)
    (ran : bald_resolve_types.intern_extra shards gs keys n = ok (id,gs',shards')) :
    Tabled look spell shards' gs'.val ∧ look shards' (bytes n) = some (show Std.U32 from id).val ∧
      (gs' = gs ∧ shards' = shards ∨ look shards (bytes n) = none ∧ (show Std.U32 from id).val = gs.val.length ∧
        ∃ g, gs'.val = gs.val ++ [g] ∧ Fresh g ∧ spell g.name = bytes n) := by
  obtain ⟨h,hash,ran⟩ := bound ran
  obtain ⟨c,confirm,ran⟩ := bound ran
  obtain ⟨i,shard,ran⟩ := bound ran
  obtain ⟨o,found,ran⟩ := bound ran
  have found := finds.find _ _ _ _ _ _ hash confirm shard found
  cases o with
  | some g =>
    obtain ⟨gi,num,ran⟩ := bound ran
    cases same ran
    cases same num
    exact ⟨tabled,found.symm,.inl ⟨rfl,rfl⟩⟩
  | none =>
    obtain ⟨g,cast_,ran⟩ := bound ran
    obtain ⟨g1,made,ran⟩ := bound ran
    obtain ⟨gs1,push,ran⟩ := bound ran
    obtain ⟨sh1,insert,ran⟩ := bound ran
    obtain ⟨gi,num,ran⟩ := bound ran
    cases same ran
    cases same num
    have number : (show Std.U32 from id).val = gs.val.length := by
      simp only [lift] at cast_
      rw [← same cast_,UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simpa using few)
    have pushed : gs'.val = gs.val ++ [g1] := by
      unfold alloc.vec.Vec.push at push
      by_cases room : (decide (gs.val.length + 1 ≤ U32.max) || decide (gs.val.length + 1 ≤ Usize.max)) = true
      · rw [dite_eq_left room] at push
        rw [← same push]; simp
      · rw [dite_eq_right room] at push
        simp at push
    have named : Fresh g1 ∧ spell g1.name = bytes n := by
      obtain ⟨sb,store,made⟩ := bound made
      cases same made
      exact ⟨⟨rfl,by simp [bald_resolve_types.RANK_UNDEF],rfl⟩,finds.stored _ _ store⟩
    have grown := finds.insert _ _ _ _ _ _ _ hash confirm shard insert
    have none_ : look shards (bytes n) = none := by simpa using found.symm
    refine ⟨?_,by rw [grown,Function.update_self],.inr ⟨none_,number,g1,pushed,named⟩⟩
    intro m j
    rw [grown,pushed]
    by_cases e : m = bytes n
    · subst e
      rw [Function.update_self,Option.some.injEq,number]
      constructor
      · rintro rfl; exact ⟨g1,by simp,named.2⟩
      · rintro ⟨x,at_,nx⟩
        by_contra other
        have old : gs.val[j]? = some x := by
          rcases Nat.lt_trichotomy j gs.val.length with lt | eq | gt
          · rwa [List.getElem?_append_left lt] at at_
          · exact absurd eq.symm other
          · rw [List.getElem?_eq_none (by simp; omega)] at at_; cases at_
        rw [(tabled _ _).mpr ⟨x,old,nx⟩] at none_
        cases none_
    · rw [Function.update_of_ne e,tabled m j]
      constructor
      · rintro ⟨x,at_,nx⟩
        exact ⟨x,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_,nx⟩
      · rintro ⟨x,at_,nx⟩
        rcases Nat.lt_trichotomy j gs.val.length with lt | eq | gt
        · exact ⟨x,by rwa [List.getElem?_append_left lt] at at_,nx⟩
        · subst eq
          simp only [List.getElem?_concat_length,Option.some.injEq] at at_
          subst at_
          exact absurd (nx.symm.trans named.2) e
        · rw [List.getElem?_eq_none (by simp; omega)] at at_; cases at_

#print axioms interned

/-- **A search for a name finds its global**, or no global has the name. `Resolution::lookup_idx` is this function on the
finished table. -/
theorem looked_up (finds : Finds look spell keys) {shards : NameIndex (σ := σ)} {gs : List (Global (σ := σ))} (tabled : Tabled look spell shards gs)
    {n : Slice Std.U8} {o : Option bald_input_types.GlobalId} (ran : bald_resolve_types.lookup_gidx shards keys n = ok o) :
    match o with
    | some id => ∃ g, gs[(show Std.U32 from id).val]? = some g ∧ spell g.name = bytes n
    | none => ∀ g ∈ gs, spell g.name ≠ bytes n := by
  obtain ⟨h,hash,ran⟩ := bound ran
  obtain ⟨i,shard,ran⟩ := bound ran
  obtain ⟨c,confirm,ran⟩ := bound ran
  obtain ⟨x,found,ran⟩ := bound ran
  have found := finds.find _ _ _ _ _ _ hash confirm shard found
  cases x with
  | none =>
    have ran : (none : Option bald_input_types.GlobalId) = o := by simpa [core.option.Option.map] using ran
    subst ran
    intro g mem is
    obtain ⟨j,at_⟩ := List.getElem?_of_mem mem
    rw [(tabled _ _).mpr ⟨g,at_,is⟩] at found
    cases found
  | some g =>
    obtain ⟨id,made,ran⟩ := bound ran
    have ran := same ran
    subst ran
    have made : (show Std.U32 from id) = g := (same made).symm
    exact (tabled _ _).mp (by rw [← found]; simp [made])

#print axioms looked_up

/-- The global of a name. -/
def At (look : NameIndex (σ := σ) → List Nat → Option Nat) (shards : NameIndex (σ := σ)) (gs : List (Global (σ := σ))) (n : List Nat) :
    Option (Global (σ := σ)) := (look shards n).bind (gs[·]?)

/-- One name got the global that `change` makes of its old one, or of a new one. No other name and no number changed. -/
structure Changed (look : NameIndex (σ := σ) → List Nat → Option Nat) (spell : bald_global_name.ShortBytes (σ := σ) → List Nat)
    (shards : NameIndex (σ := σ)) (gs : List (Global (σ := σ))) (n : List Nat) (change : Global (σ := σ) → Global (σ := σ) → Prop)
    (shards' : NameIndex (σ := σ)) (gs' : List (Global (σ := σ))) : Prop where
  tabled : Tabled look spell shards' gs'
  numbers : ∀ m i, look shards m = some i → look shards' m = some i
  others : ∀ m, m ≠ n → At look shards' gs' m = At look shards gs m
  this : ∃ g g', (At look shards gs n = some g ∨ At look shards gs n = none ∧ Fresh g) ∧ spell g.name = n ∧ change g g' ∧
    At look shards' gs' n = some g'
  size : gs'.length ≤ gs.length + 1

/-- Find or add a name and store a new global of the same name in its place. -/
theorem changed (finds : Finds look spell keys) {shards shards' : NameIndex (σ := σ)} {gs gs1 : alloc.vec.Vec (Global (σ := σ))}
    {n : Slice Std.U8} {id : bald_input_types.GlobalId} (few : gs.val.length < 2^32) (tabled : Tabled look spell shards gs.val)
    (ran : bald_resolve_types.intern_extra shards gs keys n = ok (id,gs1,shards'))
    {change : Global (σ := σ) → Global (σ := σ) → Prop} {g g' : Global (σ := σ)}
    (read : gs1.val[(show Std.U32 from id).val]? = some g) (name_ : g'.name = g.name) (new : change g g') :
    Changed look spell shards gs.val (bytes n) change shards' (gs1.val.set (show Std.U32 from id).val g') := by
  obtain ⟨tabled1,here,cases_⟩ := interned finds few tabled ran
  generalize (show Std.U32 from id).val = i at read here cases_ ⊢
  have inside := (List.getElem?_eq_some_iff.mp read).1
  have own : spell g.name = bytes n := by
    obtain ⟨x,at_,nx⟩ := (tabled1 _ _).mp here
    rw [read] at at_; cases at_; exact nx
  have old : ∀ m j, look shards m = some j → look shards' m = some j := by
    intro m j h
    rcases cases_ with ⟨rfl,rfl⟩ | ⟨_,_,x,grown,_⟩
    · exact h
    · obtain ⟨y,at_,ny⟩ := (tabled _ _).mp h
      exact (tabled1 _ _).mpr ⟨y,by rw [grown,List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_,ny⟩
  have apart : ∀ m, m ≠ bytes n → ∀ j, look shards' m = some j → j ≠ i := by
    rintro m ne j h rfl
    obtain ⟨y,at_,ny⟩ := (tabled1 _ _).mp h
    rw [read] at at_; cases at_
    exact ne (ny.symm.trans own)
  refine ⟨?_,old,?_,?_,?_⟩
  · intro m j
    rw [tabled1 m j]
    by_cases e : j = i
    · subst e
      simp only [read,List.getElem?_set_self inside,Option.some.injEq,exists_eq_left',name_]
    · rw [List.getElem?_set_ne (Ne.symm e)]
  · intro m ne
    unfold At
    cases h' : look shards' m with
    | none =>
      cases h : look shards m with
      | none => rfl
      | some j => rw [old _ _ h] at h'; cases h'
    | some j =>
      have far := apart m ne j h'
      obtain ⟨y,at_,ny⟩ := (tabled1 _ _).mp h'
      have prior : gs.val[j]? = some y ∧ look shards m = some j := by
        rcases cases_ with ⟨rfl,rfl⟩ | ⟨_,last,x,grown,_⟩
        · exact ⟨at_,h'⟩
        · rw [grown] at at_
          have lt : j < gs.val.length := by
            have := (List.getElem?_eq_some_iff.mp at_).1
            simp at this; omega
          rw [List.getElem?_append_left lt] at at_
          exact ⟨at_,(tabled _ _).mpr ⟨y,at_,ny⟩⟩
      rw [prior.2]
      simp only [Option.bind_some,List.getElem?_set_ne (Ne.symm far),at_,prior.1]
  · refine ⟨g,g',?_,own,new,by simp [At,here,List.getElem?_set_self inside]⟩
    rcases cases_ with ⟨rfl,rfl⟩ | ⟨none_,last,x,grown,fresh,_⟩
    · exact .inl (by simp [At,here,read])
    · refine .inr ⟨by simp [At,none_],?_⟩
      rw [grown,last] at read
      simp only [List.getElem?_concat_length,Option.some.injEq] at read
      exact read ▸ fresh
  · rcases cases_ with ⟨rfl,_⟩ | ⟨_,_,x,grown,_⟩
    · simp
    · simp [grown]

#print axioms changed


/-! ## One name of the command line or the default script -/

omit [Calls σ] in
private theorem slot {gs : alloc.vec.Vec (Global (σ := σ))} {id : bald_input_types.GlobalId} {i : Std.Usize}
    (num : bald_input_types.GlobalId.index id = ok i) {g back}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Global (σ := σ))) gs i = ok (g,back)) :
    gs.val[(show Std.U32 from id).val]? = some g ∧ ∀ g', (back g').val = gs.val.set (show Std.U32 from id).val g' := by
  have eq : i.val = (show Std.U32 from id).val := by
    simp only [bald_input_types.GlobalId.index] at num
    rw [← same num]; simp
  rw [← eq]
  by_cases inside : i.val < gs.val.length
  · simp only [alloc.vec.Vec.index_mut_slice_index] at read
    obtain ⟨⟨x,f⟩,run,rfl,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec gs i inside)
    cases same (read.symm.trans run)
    exact ⟨List.getElem?_eq_getElem inside,fun g' => by simp⟩
  · simp only [alloc.vec.Vec.index_mut_slice_index] at read
    simp [alloc.vec.Vec.index_mut_usize,alloc.vec.Vec.index_usize,inside] at read

/-- The linker defines the name itself. -/
def Own (g g' : Global (σ := σ)) : Prop := g' = {g with «def» := .LinkerDefined, rank := 3#u8}

/-- The command line needs the name. A strong reference to a name that is defined stays as it is. -/
def Forced (g g' : Global (σ := σ)) : Prop :=
  g' = {g with strong := 1#u32} ∨ g' = g ∧ g.strong ≠ 0#u32 ∧ g.rank ≠ 0#u8

omit [Calls σ] in
private theorem force_exact {g g' : Global (σ := σ)} (ran : force g = ok g') : Forced g g' := by
  obtain ⟨o,ref,ran⟩ := bound ran
  by_cases weak : g.strong = 0#u32
  · have none_ : o = none := by
      unfold bald_resolve_types.Global.strong_ref at ref
      split at ref
      · exact (same ref).symm
      · next h => rw [weak] at h; exact absurd h (by decide)
      · next h => rw [weak] at h; exact absurd h (by decide)
      · next h _ _ => exact absurd weak h
    subst none_
    simp [bald_resolve_types.Global.set_strong_ref] at ran
    exact .inl ran.symm
  · cases o with
    | none =>
      exfalso
      unfold bald_resolve_types.Global.strong_ref at ref
      split at ref
      · next h => exact weak h
      · simp at ref
      · simp at ref
      · obtain ⟨_,_,ref⟩ := bound ref
        obtain ⟨_,_,ref⟩ := bound ref
        simp at ref
    | some r =>
      simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,bald_resolve_types.RANK_UNDEF] at ran
      split at ran
      · simp [bald_resolve_types.Global.set_strong_ref] at ran
        exact .inl ran.symm
      · next defined =>
        exact .inr ⟨(same ran).symm,weak,defined⟩

/-- _edata, __bss_start and _end belong to the linker, whatever the inputs define. -/
theorem bound_exact (finds : Finds look spell keys) {shards shards' : NameIndex (σ := σ)} {gs gs' : alloc.vec.Vec (Global (σ := σ))}
    {n : Slice Std.U8} {id} (few : gs.val.length < 2^32) (tabled : Tabled look spell shards gs.val)
    (ran : assign_bound shards gs keys n = ok (id,gs',shards')) :
    Changed look spell shards gs.val (bytes n) Own shards' gs'.val := by
  obtain ⟨⟨id1,gs1,sh1⟩,step,ran⟩ := bound ran
  simp only [uncurry] at ran
  obtain ⟨i,num,ran⟩ := bound ran
  obtain ⟨⟨g,back⟩,read,ran⟩ := bound ran
  simp only [uncurry] at ran
  obtain ⟨g1,made,ran⟩ := bound ran
  cases same ran
  obtain ⟨at_,stores⟩ := slot num read
  rw [stores]
  have made : g1 = {g with «def» := .LinkerDefined, rank := 3#u8} := by
    simp only [define_by_linker,bald_resolve_types.RANK_STRONG] at made
    exact (same made).symm
  exact changed finds few tabled step at_ (by rw [made]) made

theorem forced_exact (finds : Finds look spell keys) {shards shards' : NameIndex (σ := σ)} {gs gs' : alloc.vec.Vec (Global (σ := σ))}
    {n : Slice Std.U8} {arena arena'} (few : gs.val.length < 2^32) (tabled : Tabled look spell shards gs.val)
    (ran : force_name arena shards gs keys n = ok (arena',gs',shards')) :
    Changed look spell shards gs.val (bytes n) Forced shards' gs'.val := by
  obtain ⟨⟨m,a1⟩,copy,ran⟩ := bound ran
  simp only [uncurry] at ran
  obtain ⟨⟨id1,gs1,sh1⟩,step,ran⟩ := bound ran
  simp only [uncurry] at ran
  obtain ⟨i,num,ran⟩ := bound ran
  obtain ⟨⟨g,back⟩,read,ran⟩ := bound ran
  simp only [uncurry] at ran
  obtain ⟨g1,made,ran⟩ := bound ran
  cases same ran
  obtain ⟨at_,stores⟩ := slot num read
  rw [stores,← finds.copied _ _ _ _ copy]
  exact changed finds few tabled step at_ (by rcases force_exact made with h | ⟨h,_⟩ <;> rw [h]) (force_exact made)

#print axioms bound_exact
#print axioms forced_exact

/-- What a table has to keep between two steps. -/
structure Next (look : NameIndex (σ := σ) → List Nat → Option Nat) (spell : bald_global_name.ShortBytes (σ := σ) → List Nat)
    (shards : NameIndex (σ := σ)) (gs : List (Global (σ := σ))) (names : List (List Nat))
    (shards' : NameIndex (σ := σ)) (gs' : List (Global (σ := σ))) : Prop where
  tabled : Tabled look spell shards' gs'
  numbers : ∀ m i, look shards m = some i → look shards' m = some i
  others : ∀ m, m ∉ names → At look shards' gs' m = At look shards gs m
  size : gs'.length ≤ gs.length + names.length

omit [Calls σ] in
theorem Next.start {shards : NameIndex (σ := σ)} {gs : List (Global (σ := σ))} (tabled : Tabled look spell shards gs) :
    Next look spell shards gs [] shards gs := ⟨tabled,fun _ _ h => h,fun _ _ => rfl,by simp⟩

omit [Calls σ] in
theorem Next.step {shards sh1 sh2 : NameIndex (σ := σ)} {gs gs1 gs2 : List (Global (σ := σ))} {names n change}
    (h : Next look spell shards gs names sh1 gs1) (k : Changed look spell sh1 gs1 n change sh2 gs2) :
    Next look spell shards gs (names ++ [n]) sh2 gs2 where
  tabled := k.tabled
  numbers m i a := k.numbers _ _ (h.numbers _ _ a)
  others m out := by
    simp only [List.mem_append,List.mem_singleton,not_or] at out
    rw [k.others m out.2,h.others m out.1]
  size := by have := k.size; have := h.size; simp; omega

/-- After the three default bounds, each of these names belongs to the linker. -/
theorem bounds_exact (finds : Finds look spell keys) {shards shards' : NameIndex (σ := σ)} {gs gs' : alloc.vec.Vec (Global (σ := σ))}
    {a b c : Slice Std.U8} {ids ids'} (few : gs.val.length + 3 < 2^32) (tabled : Tabled look spell shards gs.val)
    (apart : bytes a ≠ bytes b ∧ bytes a ≠ bytes c ∧ bytes b ≠ bytes c)
    (ran : assign_image_bounds shards gs keys (a,b,c) ids = ok (gs',shards',ids')) :
    Next look spell shards gs.val [bytes a,bytes b,bytes c] shards' gs'.val ∧
      ∀ n ∈ [bytes a,bytes b,bytes c], ∃ g, At look shards' gs'.val n = some g ∧ g.def = .LinkerDefined ∧ g.rank = 3#u8 := by
  simp only [assign_image_bounds] at ran
  obtain ⟨⟨i1,gs1,sh1⟩,one,ran⟩ := bound ran
  simp only [uncurry] at ran
  obtain ⟨v1,_,ran⟩ := bound ran
  obtain ⟨⟨i2,gs2,sh2⟩,two,ran⟩ := bound ran
  simp only [uncurry] at ran
  obtain ⟨v2,_,ran⟩ := bound ran
  obtain ⟨⟨i3,gs3,sh3⟩,three,ran⟩ := bound ran
  simp only [uncurry] at ran
  obtain ⟨v3,_,ran⟩ := bound ran
  cases same ran
  have h1 := bound_exact finds (by omega) tabled one
  have s1 := h1.size
  have h2 := bound_exact finds (by omega) h1.tabled two
  have s2 := h2.size
  have h3 := bound_exact finds (by omega) h2.tabled three
  have own {n} {sh sh' : NameIndex (σ := σ)} {x y} (h : Changed look spell sh x n Own sh' y) :
      ∃ g, At look sh' y n = some g ∧ g.def = .LinkerDefined ∧ g.rank = 3#u8 := by
    obtain ⟨g,g',_,_,e,at_⟩ := h.this
    exact ⟨g',at_,by rw [e],by rw [e]⟩
  refine ⟨((Next.start tabled).step h1 |>.step h2).step h3,?_⟩
  intro n m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · obtain ⟨g,at_,r⟩ := own h1
    exact ⟨g,by rw [h3.others _ apart.2.1,h2.others _ apart.1]; exact at_,r⟩
  · obtain ⟨g,at_,r⟩ := own h2
    exact ⟨g,by rw [h3.others _ apart.2.2]; exact at_,r⟩
  · exact own h3

#print axioms bounds_exact
/-! ## --defsym -/

/-- The bytes of a string. -/
noncomputable def spelling (s : String) : List Nat :=
  open Classical in if h : ∃ b, alloc.string.String.as_bytes s = ok b then bytes h.choose else []

private theorem spelling_exact {s : String} {b : Slice Std.U8} (h : alloc.string.String.as_bytes s = ok b) :
    spelling s = bytes b := by
  have some_ : ∃ b, alloc.string.String.as_bytes s = ok b := ⟨b,h⟩
  rw [spelling,dite_eq_left some_,same (some_.choose_spec.symm.trans h)]

/-- The definitions of names. A dot is the location counter and not a name. -/
noncomputable def rows (xs : List (String × Std.U64)) : List (List Nat × Std.U64) :=
  (xs.map fun x => (spelling x.1,x.2)).filter (·.1 != [46])

/-- The last value of a name. -/
def latest : List (List Nat × Std.U64) → List Nat → Option Std.U64
  | [],_ => none
  | x :: xs,n => (latest xs n).or (if x.1 = n then some x.2 else none)

/-- The command line gives the name this value. -/
def Valued (v : Std.U64) (g : Global (σ := σ)) : Prop := g.def = .Absolute v 0#u64 0#u8 false ∧ g.rank = 3#u8

/-- What --defsym does: the last value of a name counts, whatever the inputs define. -/
structure Numbered (look : NameIndex (σ := σ) → List Nat → Option Nat) (spell : bald_global_name.ShortBytes (σ := σ) → List Nat)
    (shards : NameIndex (σ := σ)) (gs : List (Global (σ := σ))) (xs : List (List Nat × Std.U64))
    (shards' : NameIndex (σ := σ)) (gs' : List (Global (σ := σ))) : Prop where
  tabled : Tabled look spell shards' gs'
  numbers : ∀ m i, look shards m = some i → look shards' m = some i
  others : ∀ n, latest xs n = none → At look shards' gs' n = At look shards gs n
  values : ∀ n v, latest xs n = some v → ∃ g, At look shards' gs' n = some g ∧ Valued v g
  size : gs'.length ≤ gs.length + xs.length

omit [Calls σ] in
private theorem Numbered.before {shards sh1 sh2 : NameIndex (σ := σ)} {gs gs1 gs2 : List (Global (σ := σ))} {n v xs}
    (h : Changed look spell shards gs n (fun _ g' => Valued v g') sh1 gs1) (k : Numbered look spell sh1 gs1 xs sh2 gs2) :
    Numbered look spell shards gs ((n,v) :: xs) sh2 gs2 where
  tabled := k.tabled
  numbers m i a := k.numbers _ _ (h.numbers _ _ a)
  others m none_ := by
    simp only [latest,Option.or_eq_none_iff] at none_
    rw [k.others m none_.1]
    refine h.others m fun e => ?_
    simp [e] at none_
  values m w some_ := by
    simp only [latest] at some_
    cases later : latest xs m with
    | some u =>
      simp only [later,Option.some_or,Option.some.injEq] at some_
      exact k.values _ _ (some_ ▸ later)
    | none =>
      simp only [later,Option.none_or] at some_
      split at some_
      · next e =>
        cases some_
        subst e
        obtain ⟨_,g',_,_,new,at_⟩ := h.this
        exact ⟨g',by rw [k.others _ later]; exact at_,new⟩
      · cases some_
  size := by have := k.size; have := h.size; simp; omega

private theorem numbers_loop (finds : Finds look spell keys) {s : Slice (String × Std.U64)} (k : Nat) {i : Nat}
    (left : s.val.length - i = k) {arena} {shards : NameIndex (σ := σ)} {gs : alloc.vec.Vec (Global (σ := σ))} {values out}
    (few : gs.val.length + k < 2^32) (tabled : Tabled look spell shards gs.val)
    (ran : define_numbers_loop ⟨s,i⟩ arena shards gs values keys (Array.make 1#usize [46#u8]) = ok out) :
    Numbered look spell shards gs.val (rows (s.val.drop i)) ⟨out.2.1,out.2.2.1⟩ out.2.2.2.1.val := by
  induction k generalizing i arena shards gs values with
  | zero =>
    have past : s.val.drop i = [] := List.drop_eq_nil_of_le (by omega)
    have done_ := LoopRounds.noItem s i past
    rw [define_numbers_loop,LoopRounds.last (y := (arena,shards.maps,shards.keyed,gs,values)) (by
      simp [define_numbers_loop.body,done_])] at ran
    rw [← same ran,past]
    exact ⟨tabled,fun _ _ h => h,fun _ _ => rfl,fun _ _ h => by simp [rows,latest] at h,by simp⟩
  | succ k ih =>
    have inside : i < s.val.length := by omega
    obtain ⟨next,_,_⟩ := LoopRounds.item s i _ _ (List.drop_eq_getElem_cons inside)
    rw [List.drop_eq_getElem_cons inside]
    generalize s.val[i] = x at next
    obtain ⟨name_,value⟩ := x
    rw [define_numbers_loop,loop.eq_1] at ran
    simp only [define_numbers_loop.body,next,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := bound ran
    obtain ⟨n1,read,body⟩ := bound body
    have spelt : spelling name_ = bytes n1 := spelling_exact read
    obtain ⟨dot,test,body⟩ := bound body
    have test := literal test
    cases dot with
    | true =>
      simp only [ite_true] at body
      cases same body
      have dotted : rows ((name_,value) :: s.val.drop (i+1)) = rows (s.val.drop (i+1)) := by
        have : bytes n1 = [46] := (test.mp rfl).trans (by decide)
        simp [rows,spelt,this]
      rw [dotted]
      exact ih (by omega) (by omega) tabled ran
    | false =>
      simp only [Bool.false_eq_true,ite_false] at body
      have named : rows ((name_,value) :: s.val.drop (i+1)) = (bytes n1,value) :: rows (s.val.drop (i+1)) := by
        have : bytes n1 ≠ [46] := fun h => by simpa using test.mpr (h.trans (by decide))
        simp [rows,spelt,this]
      rw [named]
      obtain ⟨⟨n2,a1⟩,copy,body⟩ := bound body
      simp only [uncurry] at body
      obtain ⟨⟨id,gs1,sh1⟩,step,body⟩ := bound body
      simp only [uncurry] at body
      obtain ⟨sv,_,body⟩ := bound body
      obtain ⟨vs,_,body⟩ := bound body
      obtain ⟨j,num,body⟩ := bound body
      obtain ⟨⟨g,back⟩,get,body⟩ := bound body
      simp only [uncurry] at body
      cases same body
      obtain ⟨at_,stores⟩ := slot num get
      rw [← finds.copied _ _ _ _ copy]
      have one := changed (change := fun _ g' => Valued value g') finds (by omega) tabled step at_
        (g' := {g with «def» := .Absolute value 0#u64 0#u8 false, rank := bald_resolve_types.RANK_STRONG}) rfl
        ⟨rfl,by simp [bald_resolve_types.RANK_STRONG]⟩
      rw [← stores] at one
      have size := one.size
      exact .before one (ih (by omega) (by omega) one.tabled ran)

/-- Each --defsym gives its name the last value that the command line has for it. -/
theorem numbers_exact (finds : Finds look spell keys) {arena arena'} {shards shards' : NameIndex (σ := σ)}
    {gs gs' : alloc.vec.Vec (Global (σ := σ))} {values values'} {xs : Slice (String × Std.U64)}
    (few : gs.val.length + xs.val.length < 2^32) (tabled : Tabled look spell shards gs.val)
    (ran : define_numbers arena shards gs values keys xs = ok (arena',gs',shards',values')) :
    Numbered look spell shards gs.val (rows xs.val) shards' gs'.val := by
  obtain ⟨it,start_,ran⟩ := bound ran
  simp [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at start_
  subst start_
  obtain ⟨t,walk_,ran⟩ := bound ran
  have := numbers_loop finds _ (i := 0) rfl (by simpa using few) tabled walk_
  obtain ⟨a1,v,o,gs1,vs⟩ := t
  simp only [uncurry] at ran
  cases same ran
  simpa using this

#print axioms numbers_exact

/-! ## -u -/

/-- The bytes of a name that the command line gives. -/
noncomputable def written (s : bald_script_name.Name) : List Nat :=
  open Classical in if h : ∃ b, bald_script_name.Name.as_bytes s = ok b then bytes h.choose else []

private theorem written_exact {s : bald_script_name.Name} {b : Slice Std.U8} (h : bald_script_name.Name.as_bytes s = ok b) :
    written s = bytes b := by
  have some_ : ∃ b, bald_script_name.Name.as_bytes s = ok b := ⟨b,h⟩
  rw [written,dite_eq_left some_,same (some_.choose_spec.symm.trans h)]

/-- The names are needed. Their definitions stay, and a new name has none. -/
structure Needed (look : NameIndex (σ := σ) → List Nat → Option Nat) (spell : bald_global_name.ShortBytes (σ := σ) → List Nat)
    (shards : NameIndex (σ := σ)) (gs : List (Global (σ := σ))) (xs : List (List Nat))
    (shards' : NameIndex (σ := σ)) (gs' : List (Global (σ := σ))) : Prop where
  tabled : Tabled look spell shards' gs'
  numbers : ∀ m i, look shards m = some i → look shards' m = some i
  others : ∀ n, n ∉ xs → At look shards' gs' n = At look shards gs n
  needed : ∀ n ∈ xs, ∃ g', At look shards' gs' n = some g' ∧ g'.strong ≠ 0#u32
  kept : ∀ n g, At look shards gs n = some g → ∃ g', At look shards' gs' n = some g' ∧ g'.def = g.def ∧ g'.rank = g.rank ∧
    (g.strong ≠ 0#u32 → g'.strong ≠ 0#u32)
  added : ∀ n g', At look shards gs n = none → At look shards' gs' n = some g' → g'.def = .WeakUndef ∧ g'.rank = 0#u8
  size : gs'.length ≤ gs.length + xs.length

omit [Calls σ] in
private theorem Needed.before {shards sh1 sh2 : NameIndex (σ := σ)} {gs gs1 gs2 : List (Global (σ := σ))} {n xs}
    (h : Changed look spell shards gs n Forced sh1 gs1) (k : Needed look spell sh1 gs1 xs sh2 gs2) :
    Needed look spell shards gs (n :: xs) sh2 gs2 := by
  obtain ⟨g0,g1,was,_,force_,now⟩ := h.this
  have kind : g1.def = g0.def ∧ g1.rank = g0.rank ∧ g1.strong ≠ 0#u32 := by
    rcases force_ with rfl | ⟨rfl,strong,_⟩
    · exact ⟨rfl,rfl,by simp⟩
    · exact ⟨rfl,rfl,strong⟩
  refine ⟨k.tabled,fun m i a => k.numbers _ _ (h.numbers _ _ a),?_,?_,?_,?_,?_⟩
  · intro m out
    simp only [List.mem_cons,not_or] at out
    rw [k.others m out.2,h.others m out.1]
  · intro m mem
    by_cases later : m ∈ xs
    · exact k.needed m later
    · have e : m = n := (List.mem_cons.mp mem).resolve_right later
      subst e
      exact ⟨g1,by rw [k.others _ later]; exact now,kind.2.2⟩
  · intro m g at_
    by_cases e : m = n
    · subst e
      rcases was with was | ⟨none_,_⟩
      · rw [at_] at was; cases was
        obtain ⟨g2,at2,d,r,s⟩ := k.kept _ _ now
        exact ⟨g2,at2,d.trans kind.1,r.trans kind.2.1,fun _ => s kind.2.2⟩
      · rw [at_] at none_; cases none_
    · exact k.kept _ _ ((h.others m e).trans at_)
  · intro m g' none_ at_
    by_cases e : m = n
    · subst e
      rcases was with was | ⟨_,fresh⟩
      · rw [none_] at was; cases was
      · obtain ⟨g2,at2,d,r,_⟩ := k.kept _ _ now
        rw [at_] at at2; cases at2
        exact ⟨d.trans (kind.1.trans fresh.def),r.trans (kind.2.1.trans fresh.rank)⟩
    · exact k.added _ _ ((h.others m e).trans none_) at_
  · have := k.size; have := h.size; simp; omega

private theorem names_loop (finds : Finds look spell keys) {s : Slice bald_script_name.Name} (k : Nat) {i : Nat}
    (left : s.val.length - i = k) {arena} {shards : NameIndex (σ := σ)} {gs : alloc.vec.Vec (Global (σ := σ))} {out}
    (few : gs.val.length + k < 2^32) (tabled : Tabled look spell shards gs.val)
    (ran : force_names_loop ⟨s,i⟩ arena shards.maps shards.keyed gs keys = ok out) :
    Needed look spell shards gs.val ((s.val.drop i).map written) ⟨out.2.1,out.2.2.1⟩ out.2.2.2.val := by
  induction k generalizing i arena shards gs with
  | zero =>
    have past : s.val.drop i = [] := List.drop_eq_nil_of_le (by omega)
    have done_ := LoopRounds.noItem s i past
    rw [force_names_loop,LoopRounds.last (y := (arena,shards.maps,shards.keyed,gs)) (by
      simp [force_names_loop.body,done_])] at ran
    rw [← same ran,past]
    exact ⟨tabled,fun _ _ h => h,fun _ _ => rfl,by simp,fun _ g h => ⟨g,h,rfl,rfl,id⟩,
      fun _ _ a b => (nomatch b.symm.trans a),by simp⟩
  | succ k ih =>
    have inside : i < s.val.length := by omega
    obtain ⟨next,_,_⟩ := LoopRounds.item s i _ _ (List.drop_eq_getElem_cons inside)
    rw [List.drop_eq_getElem_cons inside,List.map_cons]
    generalize s.val[i] = x at next
    rw [force_names_loop,loop.eq_1] at ran
    simp only [force_names_loop.body,next,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := bound ran
    obtain ⟨n,read,body⟩ := bound body
    obtain ⟨⟨a1,gs1,sh1⟩,step,body⟩ := bound body
    simp only [uncurry] at body
    cases same body
    rw [written_exact read]
    have one := forced_exact finds (by omega) tabled step
    have size := one.size
    exact .before one (ih (by omega) (by omega) one.tabled ran)

/-- Every name given with -u is needed afterwards. No definition changes. -/
theorem names_exact (finds : Finds look spell keys) {arena arena'} {shards shards' : NameIndex (σ := σ)}
    {gs gs' : alloc.vec.Vec (Global (σ := σ))} {xs : Slice bald_script_name.Name}
    (few : gs.val.length + xs.val.length < 2^32) (tabled : Tabled look spell shards gs.val)
    (ran : force_names arena shards gs keys xs = ok (arena',gs',shards')) :
    Needed look spell shards gs.val (xs.val.map written) shards' gs'.val := by
  obtain ⟨it,start_,ran⟩ := bound ran
  simp [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at start_
  subst start_
  obtain ⟨t,walk_,ran⟩ := bound ran
  have := names_loop finds _ (i := 0) rfl (by simpa using few) tabled walk_
  obtain ⟨a1,v,o,gs1⟩ := t
  simp only [uncurry] at ran
  cases same ran
  simpa using this

#print axioms names_exact
end bald_resolve_assign
