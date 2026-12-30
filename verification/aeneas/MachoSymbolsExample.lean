import MachoNamesListed
import MachoNameTables
import MachoTentative
import MachoSmallNames

/-! Bald's tables for the link of `MachoSmallNames`, from the rows of its objects to the names before their aliases. -/
open Aeneas Aeneas.Std Result bald_macho_symbol_plan
open MachoLink MachoLink.Bald MachoLink.Read
open bald_macho_types (Nlist64)
open MachoNameChoice (Def Rows)
open MachoNamesRight MachoNamesListed MachoSmallNames
namespace MachoSymbolsExample

/-- The rows of `main.o`, which has one for debuggers first, and of `b.o`. -/
def rows : Nat → List (String × Nlist64)
  | 0 => [("main.c",⟨1#u32,0x64#u8,0#u8,0#u16,0#u64⟩),("_main",⟨8#u32,0x0f#u8,1#u8,0#u16,0#u64⟩),("_t",⟨14#u32,0x0f#u8,1#u8,0x80#u16,8#u64⟩),("_al2",⟨17#u32,0x0f#u8,1#u8,0x80#u16,12#u64⟩),
      ("_buf",⟨22#u32,1#u8,0#u8,0x300#u16,16#u64⟩),("_malloc",⟨27#u32,1#u8,0#u8,0#u16,0#u64⟩),(header,⟨35#u32,1#u8,0#u8,0#u16,0#u64⟩),(stub,⟨55#u32,1#u8,0#u8,0#u16,0#u64⟩)]
  | 1 => [("_t",⟨1#u32,0x0f#u8,1#u8,0#u16,4#u64⟩),("_n",⟨4#u32,3#u8,0#u8,0#u16,5#u64⟩)]
  | _ => []

def held (o : Nat) : Held where
  arch := .arm64
  atoms := mainFile.atoms
  sections := [text 16]
  records := [[]]
  rows := (rows o).map fun (n,y) => ⟨n,y.n_type.val,y.n_sect.val,y.n_desc.val,y.n_value.val,none⟩

def sym (o k : Nat) : Option Nlist64 := ((rows o)[k]?).map (·.2)

def files : List ObjectFile := [mainFile,bFile,stubs,aliases]

/-- All names begin with an underscore. -/
def letter : core.ops.function.Fn Unit Unit Std.U8 where
  FnMutInst := { FnOnceInst := { call_once := fun _ _ => ok 95#u8 }, call_mut := fun _ _ => ok (95#u8,()) }
  call _ _ := ok 95#u8

theorem means : ∀ o < 2, ∀ p, files[o]? = some p → (held o).Means p := by
  intro o lt p hp
  have cases_ : o = 0 ∧ p = mainFile ∨ o = 1 ∧ p = bFile := by
    match o, lt with
    | 0, _ => cases hp; exact .inl ⟨rfl,rfl⟩
    | 1, _ => cases hp; exact .inr ⟨rfl,rfl⟩
  rcases cases_ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨rfl,rfl,rfl,rfl,fun n s p hs hp => ?_,fun n rs p hrs hp _ => ?_,fun k r hr stab => ?_,by decide⟩
    · match n with
      | 0 => cases hs; cases hp; exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,Nat.dvd_refl _,fun _ => rfl⟩
      | n+1 => cases hs
    · match n with
      | 0 => cases hrs; cases hp; rfl
      | n+1 => cases hrs
    · match k with
      | 0 => cases hr; exact absurd stab (by decide)
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 => cases hr; exact ⟨_,_,rfl,rfl,rfl⟩
      | k+8 => cases hr
  · refine ⟨rfl,rfl,rfl,rfl,fun n s p hs hp => ?_,fun n rs p hrs hp _ => ?_,fun k r hr stab => ?_,by decide⟩
    · match n with
      | 0 => cases hs; cases hp; exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,Nat.dvd_refl _,fun _ => rfl⟩
      | n+1 => cases hs
    · match n with
      | 0 => cases hrs; cases hp; rfl
      | n+1 => cases hrs
    · match k with
      | 0 | 1 => cases hr; exact ⟨_,_,rfl,rfl,rfl⟩
      | k+2 => cases hr

theorem objects (now : String → Option Sense) : Objects (selected now) files _root_.id held sym := by
  have object {i o : Nat} (h : (selected now).object i = some o) : i = o ∧ o < 2 := by
    simp only [selected] at h
    split at h <;> cases h
    exact ⟨rfl,by assumption⟩
  refine ⟨fun i p o hp ob => ?_,fun o k y => ⟨fun h => ?_,fun ⟨_,_,_,h⟩ => h⟩,fun o k r hr => ?_,fun i j a b lt _ ha hb => ?_⟩
  · obtain ⟨rfl,lt⟩ := object ob; exact ⟨p,means i lt p hp,.refl p⟩
  · obtain ⟨⟨n,y⟩,at_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,by simp only [held,List.getElem?_map,at_]; rfl,⟨rfl,rfl⟩,h⟩
  · simp only [held,List.getElem?_map] at hr
    obtain ⟨x,at_,_⟩ := Option.map_eq_some_iff.mp hr
    simp [sym,at_]
  · obtain ⟨rfl,_⟩ := object ha; obtain ⟨rfl,_⟩ := object hb; exact lt

/-- What Bald notes of a row. -/
abbrev note (id : String → Nat) (o k : Nat) : Def := entry letter (fun _ _ => ()) held sym id o k

/-- The definitions that Bald notes. -/
def definitions (id : String → Nat) : List Def := [note id 0 1,note id 0 2,note id 0 3,note id 1 0,note id 1 1]

theorem defines_is (y : Nlist64) : choose.defines y = ok (y.n_type.val &&& 0xe0 == 0 && y.n_type.val &&& 1 != 0 && (y.n_type.val &&& 0xe == 0xe || y.n_type.val &&& 0xe == 2)) := by
  have same : MachoNameKinds.Same y ⟨"",y.n_type.val,0,y.n_desc.val,0,none⟩ := ⟨rfl,rfl⟩
  have a := MachoNameKinds.sect_is same
  have b := MachoNameKinds.absolute_is same
  simp only [Row.kind] at a b
  simp only [choose.defines,bald_macho_types.Nlist64.is_stab,bald_macho_types.Nlist64.is_ext,a,b,lift,bind_ok,MachoNameKinds.masks,MachoNameKinds.n_stab_val,MachoNameKinds.n_ext_val]
  cases h1 : y.n_type.val &&& 224 == 0 <;> cases h2 : y.n_type.val &&& 1 != 0 <;> cases h3 : y.n_type.val &&& 14 == 14 <;> simp_all

theorem counted (id : String → Nat) (now : String → Option Sense) : Counts letter (fun _ _ => ()) (selected now) files _root_.id held sym id (definitions id) := by
  intro d
  constructor
  · intro h
    simp only [definitions,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0,0,1,_,by decide,rfl,rfl,(defines_is _).trans rfl,rfl⟩
    · exact ⟨0,0,2,_,by decide,rfl,rfl,(defines_is _).trans rfl,rfl⟩
    · exact ⟨0,0,3,_,by decide,rfl,rfl,(defines_is _).trans rfl,rfl⟩
    · exact ⟨1,1,0,_,by decide,rfl,rfl,(defines_is _).trans rfl,rfl⟩
    · exact ⟨1,1,1,_,by decide,rfl,rfl,(defines_is _).trans rfl,rfl⟩
  · rintro ⟨i,o,k,y,_,ob,at_,yes,rfl⟩
    rw [defines_is] at yes
    have yes := Result.ok_injective yes
    simp only [selected] at ob
    split at ob
    · cases ob
      rename_i lt
      match i, lt with
      | 0, _ =>
        match k with
        | 0 | 4 | 5 | 6 | 7 => cases at_; exact absurd yes (by decide)
        | 1 | 2 | 3 => simp [definitions]
        | k+8 => cases at_
      | 1, _ =>
        match k with
        | 0 | 1 => simp [definitions]
        | k+2 => cases at_
    · cases ob

theorem apart (id : String → Nat) : Rows (definitions id) := by
  constructor
  · simp [definitions,entry]
  · simp only [definitions,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    simp [entry]

/-- The strong and weak definitions in all files. -/
theorem defines_are {i j : Nat} {s : Symbol} (h : Defines files i j s) : (i = 0 ∧ (j = 0 ∧ s = symbol "_main" (.inside 0) ∨ j = 1 ∧ s = symbol "_t" (.inside 0) 8 0x80 ∨ j = 2 ∧ s = symbol "_al2" (.inside 0) 12 0x80)) ∨
    (i = 1 ∧ (j = 0 ∧ s = symbol "_t" (.inside 0) 4 ∨ j = 1 ∧ s = symbol "_n" .absolute 5)) ∨ i = 2 ∧ j = 0 ∧ s = symbol stub (.inside 0) 32 := by
  obtain ⟨p,hp,hs,_,pl⟩ := h
  match i with
  | 0 =>
    cases hp; left; refine ⟨rfl,?_⟩
    match j with
    | 0 => cases hs; exact .inl ⟨rfl,rfl⟩
    | 1 => cases hs; exact .inr (.inl ⟨rfl,rfl⟩)
    | 2 => cases hs; exact .inr (.inr ⟨rfl,rfl⟩)
    | 3 | 4 | 5 | 6 => cases hs; cases pl
    | j+7 => cases hs
  | 1 =>
    cases hp; right; left; refine ⟨rfl,?_⟩
    match j with
    | 0 => cases hs; exact .inl ⟨rfl,rfl⟩
    | 1 => cases hs; exact .inr ⟨rfl,rfl⟩
    | j+2 => cases hs
  | 2 =>
    cases hp; right; right; refine ⟨rfl,?_⟩
    match j with
    | 0 => cases hs; exact ⟨rfl,rfl⟩
    | j+1 => cases hs
  | 3 =>
    cases hp
    match j with
    | 0 | 1 => cases hs; cases pl
    | j+2 => cases hs
  | i+4 => cases hp

/-- What Bald has for a symbol of the Lean linker, by `listed_is`. -/
def noted (id : String → Nat) (now : String → Option Sense) (i j : Nat) : Def := note id (((selected now).object i).getD 0) (rowOf (held (((selected now).object i).getD 0)) j)

theorem usual (now : String → Option Sense) : Usual letter (fun _ _ => ()) (selected now) files _root_.id held := by
  refine ⟨fun _ _ => ⟨_,rfl⟩,fun i j s h => ?_,fun i j s o k v _ _ _ h => ?_⟩
  · rcases defines_are h with ⟨_,⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ | ⟨_,_,rfl⟩ <;> decide
  · rw [← Result.ok_injective h]; exact .inl (by decide)

theorem listed (id : String → Nat) (now : String → Option Sense) : Listed (selected now) files _root_.id id (definitions id) (noted id now) :=
  listed_is (fn := letter) (letter := fun _ _ => ()) (objects now) (apart id) (counted id now) (usual now)

theorem from_ : resolved.From false files _root_.id := by
  refine ⟨fun i f h => ?_,fun p f h => ?_,fun _ _ _ _ h => h,by_name ?_ fun n h => ?_⟩
  · simpa [resolved,files] using h
  · exact ⟨p,by simpa [resolved,files] using h,rfl⟩
  · have all := chosen_are
    simp only [MachoSmallNames.names,List.map_cons,List.map_nil,List.cons.injEq,and_true] at all
    simp only [MachoSmallNames.names,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,all]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> exact ⟨_,rfl,rfl⟩
  · refine ⟨none,?_,by rw [chosen_none h]; rfl⟩
    have : CoreLink.offersOf (files.map (·.defines)) n = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      rintro ⟨i,o⟩ ho
      obtain ⟨f,s,c,hf,hs,hc,rfl,_⟩ := offered_is.mp ho
      have all : ∀ f ∈ files, ∀ s ∈ f.symbols.toList, s.name ∈ MachoSmallNames.names := by decide
      exact h (all f (List.mem_of_getElem? hf) s (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hs)))
    rw [this]; rfl

/-- The table of the definitions chosen, and the names that have only weak ones. -/
def chosen (n : String) : Option Sense := if n = "_main" then some (.place 0 0) else if n = "_t" then some (.place 1 4) else if n = "_al2" then some (.place 0 12) else if n = "_n" then some (.number 5) else none
def weak (n : String) : Bool := n == "_al2"
def storage (n : String) : Option Sense := if n = "_buf" then some (.common "_buf") else none
def elsewhere (n : String) : Option Sense := if n = "_malloc" then some (.import_ (.library 0)) else if n = stub then some (.selector stub) else none

def table_ : globals.Globals (String → Option Sense) String where
  contains g n := ok (g n).isSome
  is_number g n := ok (MachoGlobals.isNumber (g n))
  put_header g n := ok (Function.update g n (some .header))
  remove g n := ok (Function.update g n none)

def weaks : globals.Weak (String → Bool) String where
  contains w n := ok (w n)
  remove w n := ok (w n,Function.update w n false)

def copy : core.marker.Copy String := ⟨⟨fun x => ok x,fun x _ => ok x⟩⟩

def each : core.iter.traits.iterator.Iterator (List String) String where
  next xs := ok (xs.head?,xs.tail)

theorem reads : ∀ l, IteratorStream.Reads each.next l l
  | [] => .nil rfl
  | _ :: l => .cons rfl (reads l)

/-- Whether something that is kept refers to a name. -/
def used : core.ops.function.Fn Unit String Bool where
  FnMutInst := { FnOnceInst := { call_once := fun _ n => ok (n != "_n") }, call_mut := fun _ n => ok (n != "_n",()) }
  call _ n := ok (n != "_n")

/-- **The table of definitions before the aliases:** the command's aliases replace the weak `_al2`, the header comes in, and the number goes. -/
theorem cleared : ∃ g1 w1 g2 g3, globals.displace copy table_ weaks each chosen weak ["_al","_al2"] = ok (g1,w1) ∧ globals.define_headers copy table_ weaks each g1 w1 [header] = ok (none,g2) ∧
    globals.drop_numbers copy table_ used each g2 ["_n"] () = ok g3 ∧ (∀ n, n ∉ ["_al","_al2"] → g3 n = if n ∈ [header] then some .header else if MachoGlobals.isNumber (chosen n) ∧ (n != "_n") = false then none else chosen n) ∧ g3 "_al" = none ∧ g3 "_al2" = none := by
  have numbers : ∀ n, MachoGlobals.isNumber (_root_.id chosen n) = true → n ∈ ["_n"] := fun n h => by
    simp only [_root_.id,chosen] at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h
    · simpa
    · cases h
  obtain ⟨g1,w1,g2,g3,a,b,c,is,gone⟩ := MachoGlobals.table_is (inst := table_) (winst := weaks) (iter := each) (look := _root_.id) (weak := _root_.id) (fn := used) (u := ()) (used := fun n => n != "_n") (aliases := ["_al","_al2"]) (headers := [header]) (numbers := ["_n"]) copy ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => ⟨_,rfl,rfl⟩,fun _ _ => ⟨_,rfl,rfl⟩⟩ ⟨fun _ _ => rfl,fun _ _ => ⟨_,rfl,rfl⟩⟩ (fun _ => rfl)
    (reads _) (reads _) (reads _) (by simp) chosen weak numbers fun n h => by rw [List.mem_singleton.mp h]; left; decide
  exact ⟨g1,w1,g2,g3,a,b,c,is,gone "_al" (by decide) (by decide) (.inl rfl),gone "_al2" (by decide) (by decide) (.inr rfl)⟩

/-- Which definitions are strong. -/
theorem strong_are (id : String → Nat) : (note id 1 0).strong = true ∧ (note id 0 2).strong = false := by
  have h := (listed id fun _ => none).into
  have a := (h 1 0 _ ⟨bFile,rfl,rfl,rfl,rfl⟩ rfl).2.2.1
  have b := (h 0 1 _ ⟨mainFile,rfl,rfl,rfl,rfl⟩ rfl).2.2.1
  exact ⟨a.mpr rfl,Bool.eq_false_iff.mpr fun c => absurd (b.mp c) (by decide)⟩

/-- What the best definition of a name says. -/
theorem senses (id : String → Nat) (now : String → Option Sense) {i j : Nat} {s : Symbol} (d : Defines files i j s) (ob : ((selected now).object i).isSome = true) :
    ∀ x ∈ [(0,1,Sense.place 0 0),(0,2,.place 0 8),(0,3,.place 0 12),(1,0,.place 1 4),(1,1,.number 5)], noted id now i j = note id x.1 x.2.1 → sense (note id x.1 x.2.1) s = x.2.2 := by
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  have no {a b a' b' : Nat} (h : note id a b = note id a' b') : a = a' ∧ b = b' := ⟨congrArg Def.object h,congrArg Def.symbol h⟩
  rcases defines_are d with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,_,_⟩
  · change (note id 0 1 = _ → _) ∧ (note id 0 1 = _ → _) ∧ (note id 0 1 = _ → _) ∧ (note id 0 1 = _ → _) ∧ (note id 0 1 = _ → _)
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> first | rfl | exact absurd (no h) (by decide)
  · change (note id 0 2 = _ → _) ∧ (note id 0 2 = _ → _) ∧ (note id 0 2 = _ → _) ∧ (note id 0 2 = _ → _) ∧ (note id 0 2 = _ → _)
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> first | rfl | exact absurd (no h) (by decide)
  · change (note id 0 3 = _ → _) ∧ (note id 0 3 = _ → _) ∧ (note id 0 3 = _ → _) ∧ (note id 0 3 = _ → _) ∧ (note id 0 3 = _ → _)
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> first | rfl | exact absurd (no h) (by decide)
  · change (note id 1 0 = _ → _) ∧ (note id 1 0 = _ → _) ∧ (note id 1 0 = _ → _) ∧ (note id 1 0 = _ → _) ∧ (note id 1 0 = _ → _)
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> first | rfl | exact absurd (no h) (by decide)
  · change (note id 1 1 = _ → _) ∧ (note id 1 1 = _ → _) ∧ (note id 1 1 = _ → _) ∧ (note id 1 1 = _ → _) ∧ (note id 1 1 = _ → _)
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> first | rfl | exact absurd (no h) (by decide)
  · cases ob

theorem begins {id : String → Nat} (inj : Function.Injective id) (now : String → Option Sense) :
    MachoNameTables.Begins _root_.id (selected now) link files _root_.id id (definitions id) (noted id now) chosen storage elsewhere := by
  have homes := homes_are
  rw [show (MachoSmallNames.names.filter fun n => n != "_al" && n != "_al2") = ["_main","_t","_buf","_malloc",header,stub,"_n"] by decide] at homes
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at homes
  have all := chosen_are
  simp only [MachoSmallNames.names,List.map_cons,List.map_nil,List.cons.injEq,and_true] at all
  constructor
  · rintro n ⟨d,hd,dn⟩
    have only_ {m : String} {b : Def} (hb : b ∈ definitions id) (bn : b.named = id m) (least : ∀ e ∈ definitions id, e.named = id m → b.key ≤ e.key) {x : Nat × Nat × Sense} (is : b = note id x.1 x.2.1)
        (mem : x ∈ [(0,1,Sense.place 0 0),(0,2,.place 0 8),(0,3,.place 0 12),(1,0,.place 1 4),(1,1,.number 5)]) (val : chosen m = some x.2.2) (none_ : storage m = none) :
        storage m = none ∧ ∃ b ∈ definitions id, b.named = id m ∧ (∀ e ∈ definitions id, e.named = id m → b.key ≤ e.key) ∧
          ∀ i j s, Defines files i j s → ((selected now).object i).isSome = true → noted id now i j = b → chosen m = some (sense b s) :=
      ⟨none_,b,hb,bn,least,fun i j s d ob e => by subst is; rw [senses id now d ob x mem e]; exact val⟩
    have alone {m : String} {b : Def} (h : ∀ e ∈ definitions id, e.named = id m → e = b) : ∀ e ∈ definitions id, e.named = id m → b.key ≤ e.key := fun e he en => by rw [h e he en]
    have unlike {a b : String} (ne : a ≠ b) : id a ≠ id b := fun h => ne (inj h)
    have both := only_ (m := "_t") (b := note id 1 0) (by simp [definitions]) rfl (by
      have ⟨s1,s2⟩ := strong_are id
      have k1 : (note id 1 0).key = 2^32 := by unfold Def.key MachoNameChoice.key; rw [s1]; change 1*2^32+0 = _; norm_num
      have k2 : (note id 0 2).key = 2 + 2^63 := by unfold Def.key MachoNameChoice.key; rw [s2]; change 0*2^32+2+2^63 = _; norm_num
      simp only [definitions,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨fun h => absurd h (unlike (by decide)),fun _ => by rw [k1,k2]; decide,fun h => absurd h (unlike (by decide)),fun _ => Nat.le_refl _,fun h => absurd h (unlike (by decide))⟩) (x := (1,0,.place 1 4)) rfl (by simp) rfl rfl
    simp only [definitions,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · obtain rfl : "_main" = n := inj dn
      refine only_ (b := note id 0 1) (by simp [definitions]) rfl (alone ?_) (x := (0,1,.place 0 0)) rfl (by simp) rfl rfl
      simp only [definitions,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨trivial,fun h => absurd h (unlike (by decide)),fun h => absurd h (unlike (by decide)),fun h => absurd h (unlike (by decide)),fun h => absurd h (unlike (by decide))⟩
    · obtain rfl : "_t" = n := inj dn; exact both
    · obtain rfl : "_al2" = n := inj dn
      refine only_ (b := note id 0 3) (by simp [definitions]) rfl (alone ?_) (x := (0,3,.place 0 12)) rfl (by simp) rfl rfl
      simp only [definitions,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨fun h => absurd h (unlike (by decide)),fun h => absurd h (unlike (by decide)),trivial,fun h => absurd h (unlike (by decide)),fun h => absurd h (unlike (by decide))⟩
    · obtain rfl : "_t" = n := inj dn; exact both
    · obtain rfl : "_n" = n := inj dn
      refine only_ (b := note id 1 1) (by simp [definitions]) rfl (alone ?_) (x := (1,1,.number 5)) rfl (by simp) rfl rfl
      simp only [definitions,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨fun h => absurd h (unlike (by decide)),fun h => absurd h (unlike (by decide)),fun h => absurd h (unlike (by decide)),fun h => absurd h (unlike (by decide))⟩
  · rintro n - at_
    right
    have : n = "_buf" := by
      revert at_; revert n
      change ∀ n, resolved.home (.global n) = .common n → n = "_buf"
      refine by_name ?_ fun n h at_ => ?_
      · simp only [MachoSmallNames.names,List.forall_mem_cons,List.not_mem_nil,false_implies,homes]
        refine ⟨nofun,nofun,fun _ => trivial,nofun,fun h => ?_,nofun,nofun,nofun,fun h => ?_,by simp⟩
        · rw [MachoNamesFit.alias_missing (t := "_al") (by rw [aliased_is]; rfl)] at h; cases h
        · rw [MachoNamesFit.alias_missing (t := "_t") (by rw [aliased_is]; rfl)] at h; cases h
      · rw [home_none h] at at_; split at at_ <;> cases at_
    subst this; rfl
  · change ∀ n, resolved.chosen n = none → _
    refine by_name ?_ fun n h _ => ?_
    · simp only [MachoSmallNames.names,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,all]
      exact ⟨nofun,nofun,nofun,fun _ => ⟨rfl,rfl⟩,nofun,fun _ => ⟨rfl,rfl⟩,nofun,nofun,nofun⟩
    · simp only [MachoSmallNames.names,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
      simp [storage,chosen,h]
  · change ∀ n p, resolved.chosen n = none → resolved.home (.global n) = .outside p → _
    intro n p
    revert n
    refine by_name ?_ fun n h _ at_ => ?_
    · simp only [MachoSmallNames.names,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,all,homes]
      exact ⟨nofun,nofun,nofun,fun _ h => (by cases h; rfl),nofun,fun _ h => (by cases h),nofun,nofun,nofun⟩
    · rw [home_none h] at at_; split at at_ <;> cases at_
  · change ∀ n c, resolved.chosen n = some c → _ → resolved.home (.global n) ≠ .missing → _ ∧ _ ∧ ∃ h, elsewhere n = some h ∧ h.Is _ link (resolved.home (.global n))
    intro n c
    revert n
    refine by_name ?_ fun n h ch => ?_
    · simp only [MachoSmallNames.names,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,all,homes]
      refine ⟨fun h ob => ?_,fun h ob => ?_,fun h ob => ?_,nofun,fun _ _ there => ?_,nofun,fun _ _ _ => ?_,fun h ob => ?_,fun _ _ there => ?_⟩
      · cases h; cases ob
      · cases h; cases ob
      · cases h; cases ob
      · exact absurd (MachoNamesFit.alias_missing (t := "_al") (by rw [aliased_is]; rfl)) there
      · exact ⟨rfl,rfl,_,rfl,2,0,32,rfl,rfl,symbol stub (.inside 0) 32,by change _ ∈ [_]; simp,rfl,rfl,rfl⟩
      · cases h; cases ob
      · exact absurd (MachoNamesFit.alias_missing (t := "_t") (by rw [aliased_is]; rfl)) there
    · rw [chosen_none h] at ch; cases ch

/-! What the proofs about these tables ask of names. -/

theorem unlisted (n : String) (plain : resolved.aliased n = none) : n ∉ ["_al","_al2"] := fun h => by
  rw [aliased_is] at plain
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> cases plain

theorem headers_known (now : String → Option Sense) (n : String) (h : n ∈ headerNames) : (selected now).dropped n ∨ n ∈ [header] := by
  by_cases e : n = header
  · exact .inr (by simp [e])
  · exact .inl (.inr ⟨h,e⟩)

theorem headers_free {id : String → Nat} (inj : Function.Injective id) (n : String) (h : n ∈ headerNames) : resolved.chosen n = none ∧ ¬∃ d ∈ definitions id, d.named = id n := by
  have there : n ∉ ["_main","_t","_al2","_n"] ∧ resolved.chosen n = none := by
    refine ⟨?_,?_⟩
    · revert h; revert n; decide
    · by_cases e : n = header
      · have all := chosen_are
        simp only [MachoSmallNames.names,List.map_cons,List.map_nil,List.cons.injEq,and_true] at all
        rw [e]; exact all.2.2.2.2.2.1
      · exact chosen_none (by revert e; revert h; revert n; decide)
  refine ⟨there.2,?_⟩
  rintro ⟨d,hd,dn⟩
  have mem : d.named ∈ ["_main","_t","_al2","_t","_n"].map id := List.mem_map_of_mem (f := Def.named) hd
  rw [dn] at mem
  obtain ⟨m,hm,e⟩ := List.mem_map.mp mem
  have := inj e
  subst this
  exact there.1 (by revert hm; simp only [List.mem_cons,List.not_mem_nil,or_false]; tauto)

/-- No object defines the name of the linker's stub. -/
theorem alone (now : String → Option Sense) (i j : Nat) (s : Symbol) (i' j' : Nat) (s' : Symbol) (d : Defines files i j s) (d' : Defines files i' j' s') (same : s.name = s'.name)
    (ob : ((selected now).object i).isSome = true) : ((selected now).object i').isSome = true := by
  rcases defines_are d' with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_,rfl⟩
  · rfl
  · rfl
  · rcases defines_are d with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,_,_⟩
    · exact absurd same (by decide)
    · exact absurd same (by decide)
    · exact absurd same (by decide)
    · exact absurd same (by decide)
    · exact absurd same (by decide)
    · cases ob

theorem numbered : ∃ id : String → Nat, Function.Injective id := by
  have : Countable Char := Function.Injective.countable (f := Char.toNat) fun a b h => Char.toNat_inj.mp h
  have : Countable String := Function.Injective.countable (f := String.toList) fun a b h => String.toList_inj.mp h
  exact exists_injective_nat String

/-- **Bald's tables are right before the aliases,** for some numbers of the names. -/
theorem right (now : String → Option Sense) : ∃ last, MachoNamesFit.Right _root_.id (selected now) link (MachoNameTables.start storage last elsewhere) := by
  obtain ⟨id,inj⟩ := numbered
  obtain ⟨_,_,_,last,_,_,_,is,_⟩ := cleared
  have tables := MachoNameTables.tables_hold Function.injective_id (begins inj now) (last := last) (headers := [header]) (used := fun n => n != "_n") (fun n plain => is n (unlisted n plain))
    (fun n h => .inl (by simpa using h)) (fun k h => ⟨header,by decide,(List.mem_singleton.mp h).symm⟩) (fun n h _ => headers_known now n h) (headers_free inj)
  exact ⟨last,right_is from_ inj (apart id) (listed id now) tables (fun i j p s t file at_ _ loc => (symbols_are file at_).2 t loc) (alone now)⟩

open MachoTentative in
/-- **Tentative storage of a name in three files:** 16 bytes, 32 bytes with a lower alignment, and 32 bytes that need 16. -/
theorem stored : ∃ d y, [(⟨32#u64,2#u32,false,1#usize⟩ : Definition),⟨32#u64,4#u32,false,2#usize⟩].foldlM tentative.add ⟨16#u64,3#u32,false,0#usize⟩ = ok d ∧
    [((1 : Nat),(⟨"_buf",0,{ common := some (32,4) }⟩ : CoreLink.Offer Claim)),(2,⟨"_buf",0,{ common := some (32,16) }⟩)].foldlM (CoreLink.contest Claim.join "_buf") (some ⟨0,0,{ common := some (16,8) }⟩) = .ok (some y) ∧
      Stands y.claim d ∧ y.claim.common = some (32,16) := by
  obtain ⟨d,y,run,is,stands⟩ := all_is (lax := false) (text := "_buf") (es := [((1 : Nat),(⟨"_buf",0,{ common := some (32,4) }⟩ : CoreLink.Offer Claim)),(2,⟨"_buf",0,{ common := some (32,16) }⟩)])
    (ds := [⟨32#u64,2#u32,false,1#usize⟩,⟨32#u64,4#u32,false,2#usize⟩]) (.cons ⟨rfl,fun _ => rfl⟩ (.cons ⟨rfl,fun _ => rfl⟩ .nil)) (x := ⟨0,0,{ common := some (16,8) }⟩) (a := ⟨16#u64,3#u32,false,0#usize⟩) ⟨rfl,fun _ => rfl⟩ rfl
  cases is
  exact ⟨d,_,run,rfl,stands,rfl⟩

#print axioms listed
#print axioms cleared
#print axioms right
#print axioms stored
end MachoSymbolsExample
