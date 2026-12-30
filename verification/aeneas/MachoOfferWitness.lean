import MachoOfferChains

/-! The assumptions of `collected` can hold together: a library with a weak definition in a section, a number, and tentative storage. -/
open Aeneas Aeneas.Std Result bald_macho_exports
open MachoLink.Bald (Offering Selected Sense)
open MachoOfferSymbol MachoOfferList
namespace MachoOfferWitness
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- Names have one byte, and that is their number too. -/
def called (b : Std.U8) : Slice Std.U8 := .from [b] (by scalar_tac)

instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit

instance : Calls Unit where
  function0 _ _ h := ok h
  function1 _ _ _ h := ok h
  function2 _ _ _ h := ok h
  function3 _ _ := ok (some ⟨0#u32,0x20#u64⟩)
  function4 _ y := ok (called y.n_sect)
  function5 _ i := ok (if i.symbol.val = 0 then 1#u32 else 2#u32)
  function6 _ _ := ok none
  function7 _ _ := ok (called 3#u8)
  function8 _ := ok ()
  function9 _ _ := ok true
  function10 _ := ok 0#u64
  function11 h _ := ok h
  function12 _ c n := ok (if n = called 5#u8 then some ⟨n,0x24#u64,false,.Regular,none⟩ else none,c)

def none_ {α : Type} : alloc.vec.Vec α := .from [] (by simp)

/-- The first is weak and 4 bytes into the section. -/
def rows : List bald_macho_types.Nlist64 := [⟨0#u32,0x0f#u8,1#u8,0x80#u16,0x104#u64⟩,⟨0#u32,0x03#u8,2#u8,0#u16,0x9000#u64⟩]

def object : bald_macho_input.MachoObject :=
  { copy_hashes := none, «name» := .ofList [], data := called 0#u8, cputype := 0x100000c#i32, cpusubtype := 0#i32
    flags := 0#u32, layout_order := 0#u32, platform := 1#u8, minimum_os := 0#u32, has_weak_definitions := true, lto_generated := false
    lto_mtime := 0#u32, lto_weak_losers := none
    sections := .from [⟨toStr "__TEXT",toStr "__text",0x100#u64,0x40#u64,0#u32,0#u32,0#u64,0#u32,0#u32,none_,none⟩] (by scalar_tac)
    symbols := .from rows (by simp [rows]; scalar_tac)
    has_indirect_symbols := false, sym_name_lens := .from [] (by simp), sym_name_starts := .from [] (by simp), sym_name_hashes := .from [] (by simp)
    linker_options := none_, optimization_hints := none_
    data_in_code := (0#u32,0#u32), sym_sect := .from [0#u32,0#u32] (by simp; scalar_tac), strtab_off := 0#usize, strtab_len := 0#usize
    references := () }

def input : ExportInputs :=
  { objects := .from [object] (by scalar_tac), placements := ⟨⟨.from [] (by simp),none_⟩⟩
    sections := .from [⟨.ofList [],.ofList [],0#u32,0#u32,⟨0x100#u64,0#u64⟩,0x4000#u64,0#u32,false,0#u32,0#u32,none_⟩] (by scalar_tac)
    globals := ⟨.from [0#u32,1#u32,2#u32] (by simp; scalar_tac),.from [(1#u32,.Section 0#u32 0#u32 0x104#u64),(2#u32,.Absolute 0x9000#u64)] (by simp; scalar_tac)⟩
    hidden_weak := ⟨none_,0#usize⟩, object_names := ⟨none_,none_⟩
    common_symbols := .from [⟨0#usize,3#u32,0x5000#u64,1#u8,false⟩] (by scalar_tac)
    names := (), aliases := .from [] (by simp), exported := none, unexported := none
    dylib_weak_exports := ⟨[called 4#u8]⟩
    mode := .Dylib, export_dynamic := false, base := 0#u64 }

/-- The same, as the claim has it. -/
def offering : Offering where
  rows o k := if o = 0 then (rows[k]?).map fun y => rowOf (called y.n_sect) y else none
  own _ k := if k = 0 then some 0x4024 else none
  thread _ _ := false
  common n := if n = nameOf (called 3#u8) then some 0x5000 else none
  storage n := if n = nameOf (called 3#u8) then some 0x5000 else none
  hidden _ := false
  aliases := []
  concealed _ := false

def selected : Selected where
  object f := if f = 0 then some 0 else none
  row _ k := if k < 2 then some k else none
  names n := if n = nameOf (called 1#u8) then some (.place 0 0x104) else if n = nameOf (called 2#u8) then some (.number 0x9000) else
    if n = nameOf (called 3#u8) then some (.common n) else none
  dropped _ := False

private theorem own : input.objects.val = [object] := Slice.from_val _ _
private theorem symbols : object.symbols.val = rows := alloc.vec.Vec.from_val _ _
private theorem sections : object.sym_sect.val = [0#u32,0#u32] := alloc.vec.Vec.from_val _ _
private theorem parts : object.sections.val = [⟨toStr "__TEXT",toStr "__text",0x100#u64,0x40#u64,0#u32,0#u32,0#u64,0#u32,0#u32,none_,none⟩] := alloc.vec.Vec.from_val _ _
private theorem outs : input.sections.val = [⟨.ofList [],.ofList [],0#u32,0#u32,⟨0x100#u64,0#u64⟩,0x4000#u64,0#u32,false,0#u32,0#u32,none_⟩] := Slice.from_val _ _
private theorem shared : input.common_symbols.val = [⟨0#usize,3#u32,0x5000#u64,1#u8,false⟩] := Slice.from_val _ _

private theorem fits32 (n : Std.Usize) (lt : n.val < 2) : (do
    let i ← lift (UScalar.cast .Usize core.num.U32.MAX)
    massert (n <= i)
    let i1 ← lift (UScalar.cast .U32 n)
    ok i1) = ok (UScalar.cast .U32 n) := by
  have : n ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize) := by
    show n.val ≤ _
    rw [wide]
    have : (core.num.U32.MAX : Std.U32).val = 4294967295 := rfl
    omega
  simp only [lift,massert,this,bind_ok,ite_true]

/-- A build without debug assertions doesn't compare the number. -/
private theorem file_is (n : Std.Usize) (lt : n.val < 2) : bald_macho_ids.ObjectId.from_usize_unchecked n = ok (UScalar.cast .U32 n) := by
  unfold bald_macho_ids.ObjectId.from_usize_unchecked
  first | exact fits32 n lt | simp only [lift,bind_ok]
private theorem symbol_is (n : Std.Usize) (lt : n.val < 2) : bald_macho_ids.SymbolId.from_usize_unchecked n = ok (UScalar.cast .U32 n) := by
  unfold bald_macho_ids.SymbolId.from_usize_unchecked
  first | exact fits32 n lt | simp only [lift,bind_ok]
private theorem section_is (n : Std.Usize) (lt : n.val < 2) : bald_macho_ids.InputSectionId.from_usize_unchecked n = ok (UScalar.cast .U32 n) := by
  unfold bald_macho_ids.InputSectionId.from_usize_unchecked
  first | exact fits32 n lt | simp only [lift,bind_ok]

/-- What a table of names says. -/
theorem looked {V : Type} {m : bald_macho_name_map.NameMap V} {n j : Std.U32} {k : Std.U32} {v : V} (slot : m.slots.val[n.val]? = some j) (pos : j.val ≠ 0)
    (entry : m.entries.val[j.val-1]? = some (k,v)) : bald_macho_name_map.NameMap.get m n = ok (some v) ∧ bald_macho_name_map.NameMap.contains_key m n = ok true := by
  have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) (alloc.vec.Vec.deref m.slots) (UScalar.cast .Usize n) = ok (some j) := by
    change ok ((alloc.vec.Vec.deref m.slots).val[(UScalar.cast .Usize n : Std.Usize).val]?) = _
    rw [wide,show (alloc.vec.Vec.deref m.slots).val = m.slots.val by simp [alloc.vec.Vec.deref],slot]
  have nonzero : j ≠ 0#u32 := fun e => pos (by rw [e]; rfl)
  constructor
  · obtain ⟨i,sub,wraps,at_⟩ := Straight.minusSize (UScalar.cast .Usize j) 1#usize (by rw [wide]; show 1 ≤ _; omega)
    unfold bald_macho_name_map.NameMap.get bald_macho_name_map.NameMap.find
    simp only [bald_macho_names.NameId.index,bind_ok,read]
    split
    · exact absurd rfl nonzero
    · simp only [lift,bind_ok,sub,wraps,core.option.Try.branch]
      rw [at_vec (x := (k,v)) (by rw [at_,wide]; exact entry)]
      simp only [bind_ok,uncurry_apply_pair]
  · unfold bald_macho_name_map.NameMap.contains_key
    simp only [bald_macho_names.NameId.index,bind_ok,read]
    change ok (j != 0#u32) = _
    simp [nonzero]

private theorem one_is : bald_macho_name_map.NameMap.get input.globals 1#u32 = ok (some (.Section 0#u32 0#u32 0x104#u64)) ∧
    bald_macho_name_map.NameMap.contains_key input.globals 1#u32 = ok true :=
  looked (j := 1#u32) (k := 1#u32) (by simp [input]) (by decide) (by simp [input])
private theorem two_is : bald_macho_name_map.NameMap.get input.globals 2#u32 = ok (some (.Absolute 0x9000#u64)) ∧
    bald_macho_name_map.NameMap.contains_key input.globals 2#u32 = ok true :=
  looked (j := 2#u32) (k := 2#u32) (by simp [input]) (by decide) (by simp [input])

private theorem unhidden (n : Std.U32) : bald_macho_name_map.NameSet.contains input.hidden_weak n = ok false := by
  unfold bald_macho_name_map.NameSet.contains
  obtain ⟨q,div,_⟩ := UScalar.div_spec (UScalar.cast .Usize n : Std.Usize) (y := 64#usize) (by decide)
  simp only [bald_macho_names.NameId.index,bind_ok,div]
  have : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64) (alloc.vec.Vec.deref input.hidden_weak.words) q = ok none := by
    change ok ((alloc.vec.Vec.deref input.hidden_weak.words).val[q.val]?) = _
    rw [show (alloc.vec.Vec.deref input.hidden_weak.words).val = [] by simp [alloc.vec.Vec.deref,input,none_]]
    rfl
  rw [this,bind_ok]; rfl

theorem known (k : Std.Usize) (y : bald_macho_types.Nlist64) (at_ : rows[k.val]? = some y) :
    Known input offering selected 0#usize k object y (called y.n_sect) := by
  have two : k.val = 0 ∧ y = ⟨0#u32,0x0f#u8,1#u8,0x80#u16,0x104#u64⟩ ∨ k.val = 1 ∧ y = ⟨0#u32,0x03#u8,2#u8,0#u16,0x9000#u64⟩ := by
    match h : k.val with
    | 0 => rw [h] at at_; exact .inl ⟨rfl,(Option.some.inj at_).symm⟩
    | 1 => rw [h] at at_; exact .inr ⟨rfl,(Option.some.inj at_).symm⟩
    | n+2 => rw [h] at at_; simp [rows] at at_
  have small : k.val < 2 := by omega
  have id : bald_macho_ids.InputSymbolId.from_indices_unchecked 0#usize k = ok ⟨UScalar.cast .U32 0#usize,UScalar.cast .U32 k⟩ := by
    unfold bald_macho_ids.InputSymbolId.from_indices_unchecked
    rw [file_is _ (by decide),symbol_is _ small]
    simp only [bind_ok,bald_macho_ids.InputSymbolId.new]
  have value : (UScalar.cast .U32 k : Std.U32).val = k.val := by
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
    exact Nat.lt_trans small (by decide)
  refine ⟨by rw [own]; rfl,by rw [symbols]; exact at_,rfl,by unfold bald_macho_types.CPU_TYPE_ARM; decide,fun _ _ => ?_,fun kind => ?_⟩
  · rcases two with ⟨k0,rfl⟩ | ⟨k1,rfl⟩
    · refine ⟨_,1#u32,some (.Section 0#u32 0#u32 0x104#u64),id,?_,one_is.1,one_is.2,unhidden _,rfl,fun kind => absurd kind (by decide),fun a q v e _ _ => ?_⟩
      · show ok (if (UScalar.cast .U32 k : Std.U32).val = 0 then _ else _) = _
        rw [value,ite_eq_left k0]
      · cases e
        rw [sections,k0]; rfl
    · refine ⟨_,2#u32,some (.Absolute 0x9000#u64),id,?_,two_is.1,two_is.2,unhidden _,?_,?_,fun a q v e => nomatch e⟩
      · show ok (if (UScalar.cast .U32 k : Std.U32).val = 0 then _ else _) = _
        rw [value,ite_eq_right (by omega)]
      · decide
      · exact fun _ => by decide
  · rcases two with ⟨k0,rfl⟩ | ⟨k1,rfl⟩
    · refine ⟨0#u32,_,⟨UScalar.cast .U32 0#usize,UScalar.cast .U32 0#usize⟩,some ⟨0#u32,0x20#u64⟩,by rw [sections,k0]; rfl,by rw [parts]; rfl,?_,rfl,
        ⟨_,by rw [outs]; rfl,?_,?_⟩⟩
      · unfold bald_macho_ids.AtomId.from_indices_unchecked
        rw [file_is _ (by decide),section_is _ (by rw [wide]; decide)]
        simp only [bind_ok,bald_macho_ids.AtomId.new]
        rw [show (UScalar.cast .Usize 0#u32 : Std.Usize) = 0#usize from UScalar.eq_of_val_eq (wide _)]
      · rw [k0]; decide
      · rw [k0]; decide
    · exact absurd kind (by decide)

theorem tabled : Tabled input offering selected := by
  constructor
  · intro o k obj y object_ symbol_
    rw [own] at object_
    obtain ⟨rfl,rfl⟩ : o = 0#usize ∧ object = obj := by
      match h : o.val with
      | 0 => rw [h] at object_; exact ⟨UScalar.eq_of_val_eq h,Option.some.inj object_⟩
      | n+1 => rw [h] at object_; simp at object_
    rw [symbols] at symbol_
    exact ⟨_,known k y symbol_,by simp [offering,symbol_]⟩
  · intro c _ _
    exact Nat.zero_le _
  · intro o k r h
    unfold offering at h
    dsimp only at h
    split at h
    · obtain ⟨y,at_,rfl⟩ := Option.map_eq_some_iff.mp h
      subst o
      exact ⟨object,y,by rw [own]; rfl,by rw [symbols]; exact at_⟩
    · cases h
  · intro c mem _
    rw [shared,List.mem_singleton] at mem
    subst mem
    exact ⟨_,rfl,by simp [offering]⟩
  · intro n a h
    unfold offering at h
    dsimp only at h
    split at h
    · cases h; subst n
      exact ⟨_,by rw [shared]; exact List.mem_singleton_self _,rfl,rfl,_,rfl,rfl⟩
    · cases h
  · intro s mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨none,rfl,by decide⟩

theorem added : Added input offering selected := by
  refine ⟨fun _ e lists => ?_,fun h => absurd (by simp [input]) h⟩
  cases lists with
  | symbol row shows meant => exact .inl ⟨_,_,_,_,row,shows,meant,rfl⟩
  | common at_ => exact .inr ⟨_,_,at_,rfl⟩
  | «alias» mem => simp [offering] at mem

theorem chooses : Chooses input (fun _ => true) (fun _ => false) :=
  ⟨fun _ _ => rfl,fun _ _ _ _ h => by simp [input] at h,fun _ _ => rfl,fun _ _ _ _ h => by simp [input] at h⟩

/-- All assumptions but the one that it returns. -/
theorem fits : Tabled input offering selected ∧ Added input offering selected ∧ Chooses input (fun _ => true) (fun _ => false) ∧
    input.mode ≠ .StaticExecutable := ⟨tabled,added,chooses,nofun⟩
#print axioms fits
/-! The same library with a chain of two aliases, and one of a hidden definition. -/

/-- A name with one byte, as the command has it. -/
def written (n : Nat) : String := String.ofList [Char.ofNat n]

def renamed : ExportInputs := { input with aliases := .from [(written 1,written 6),(written 6,written 7),(written 5,written 8)] (by simp; scalar_tac) }

def pairs : List (MachoOfferTable.Name × MachoOfferTable.Name) := [(called 1#u8,called 6#u8),(called 6#u8,called 7#u8),(called 5#u8,called 8#u8)]

def withAliases : Offering := { offering with
  storage := fun n => if n = nameOf (called 3#u8) then some 0x5000 else if n = nameOf (called 5#u8) then some 0x24 else none
  aliases := [(nameOf (called 1#u8),nameOf (called 6#u8)),(nameOf (called 1#u8),nameOf (called 7#u8)),(nameOf (called 5#u8),nameOf (called 8#u8))] }

def lookup (n : MachoOfferTable.Name) : Option bald_macho_dyld.Export := if n = called 5#u8 then some ⟨n,0x24#u64,false,.Regular,none⟩ else none

private theorem bytes_of {n : Nat} {b : Std.U8} (h : (written n).toByteArray.data.toList.map (fun b => (⟨b.toBitVec⟩ : Std.U8)) = [b]) :
    alloc.string.String.as_bytes (written n) = ok (called b) := by
  unfold alloc.string.String.as_bytes alloc.string.String.Insts.CoreBorrowBorrowStr.borrow
  simp only [h]
  split
  · rfl
  · rename_i no_; exact absurd (show [b].length ≤ Std.Usize.max by scalar_tac) no_

theorem spelled : MachoOfferChains.Spelled renamed.aliases.val pairs := by
  unfold MachoOfferChains.Spelled
  rw [show renamed.aliases.val = _ from Slice.from_val _ _]
  have h1 : alloc.string.String.as_bytes (written 1) = ok (called 1#u8) := bytes_of (by decide)
  have h5 : alloc.string.String.as_bytes (written 5) = ok (called 5#u8) := bytes_of (by decide)
  have h6 : alloc.string.String.as_bytes (written 6) = ok (called 6#u8) := bytes_of (by decide)
  have h7 : alloc.string.String.as_bytes (written 7) = ok (called 7#u8) := bytes_of (by decide)
  have h8 : alloc.string.String.as_bytes (written 8) = ok (called 8#u8) := bytes_of (by decide)
  simp only [List.map,pairs,h1,h5,h6,h7,h8,bind_ok,bind_tc_ok]

private theorem name_inj {a b : Std.U8} (h : nameOf (called a) = nameOf (called b)) : a = b := by
  have := MachoOfferStage.name_inj h
  rw [Slice.eq_iff,show (called a).val = [a] from Slice.from_val _ _,show (called b).val = [b] from Slice.from_val _ _] at this
  simpa using this

private theorem row_is {o k r} (h : withAliases.rows o k = some r) : o = 0 ∧ (k = 0 ∧ r = rowOf (called 1#u8) ⟨0#u32,0x0f#u8,1#u8,0x80#u16,0x104#u64⟩ ∨
    k = 1 ∧ r = rowOf (called 2#u8) ⟨0#u32,0x03#u8,2#u8,0#u16,0x9000#u64⟩) := by
  unfold withAliases offering at h
  dsimp only at h
  split at h
  · refine ⟨by assumption,?_⟩
    match k with
    | 0 => exact .inl ⟨rfl,(Option.some.inj h).symm⟩
    | 1 => exact .inr ⟨rfl,(Option.some.inj h).symm⟩
    | n+2 => simp [rows] at h
  · cases h

/-- What the names of the library stand for. -/
def stands (b : Std.U8) (y : MachoLink.ExportTarget × Bool) : Prop :=
  b = 1#u8 ∧ y = (.regular 0x4024,true) ∨ b = 2#u8 ∧ y = (.absolute 0x9000,false) ∨ b = 3#u8 ∧ y = (.regular 0x5000,false) ∨ b = 5#u8 ∧ y = (.regular 0x24,false)

theorem stands_is {n y} : withAliases.Is selected n y ↔ ∃ b, n = nameOf (called b) ∧ stands b y := by
  constructor
  · rintro (⟨o,k,r,row,_,_,rfl,_,meant⟩ | ⟨a,at_,rfl⟩)
    · obtain ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := row_is row
      · exact ⟨1#u8,rfl,.inl ⟨rfl,(Option.some.inj meant).symm⟩⟩
      · exact ⟨2#u8,rfl,.inr (.inl ⟨rfl,(Option.some.inj meant).symm⟩)⟩
    · unfold withAliases at at_
      dsimp only at at_
      split at at_
      · cases at_; exact ⟨3#u8,by assumption,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
      · split at at_
        · cases at_; exact ⟨5#u8,by assumption,.inr (.inr (.inr ⟨rfl,rfl⟩))⟩
        · cases at_
  · rintro ⟨b,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact .inl ⟨0,0,_,rfl,by decide,by decide,rfl,fun _ => by decide,rfl⟩
    · exact .inl ⟨0,1,_,rfl,by decide,by decide,rfl,fun h => absurd h (by decide),rfl⟩
    · exact .inr ⟨0x5000,by decide,rfl⟩
    · exact .inr ⟨0x24,by decide,rfl⟩

theorem own_stands {e} (h : Own withAliases selected e) : ∃ b, (b = 1#u8 ∨ b = 2#u8 ∨ b = 3#u8) ∧ e.name = nameOf (called b) ∧ stands b (e.target,e.weak) := by
  rcases h with ⟨o,k,r,y,row,_,meant,rfl⟩ | ⟨n,a,at_,rfl⟩
  · obtain ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := row_is row
    · obtain rfl := Option.some.inj meant; exact ⟨1#u8,by simp,rfl,.inl ⟨rfl,rfl⟩⟩
    · obtain rfl := Option.some.inj meant; exact ⟨2#u8,by simp,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
  · unfold withAliases offering at at_
    dsimp only at at_
    split at at_
    · cases at_; exact ⟨3#u8,by simp,by assumption,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
    · cases at_

private theorem steps {s r : MachoOfferTable.Name} : MachoAliasChains.Leads pairs some s r ↔ (∀ p ∈ pairs, p.2 ≠ s) ∧ s = r ∨
    ∃ real, (real,s) ∈ pairs ∧ MachoAliasChains.Leads pairs some real r := by
  constructor
  · intro h
    cases h with
    | here own is => exact .inl ⟨own,Option.some.inj is⟩
    | through mem rest => exact .inr ⟨_,mem,rest⟩
  · rintro (⟨own,rfl⟩ | ⟨_,mem,rest⟩)
    · exact .here own rfl
    · exact .through mem rest

private theorem from_ {r a : MachoOfferTable.Name} : (r,a) ∈ pairs ↔ r = called 1#u8 ∧ a = called 6#u8 ∨ r = called 6#u8 ∧ a = called 7#u8 ∨ r = called 5#u8 ∧ a = called 8#u8 := by
  simp [pairs]

private theorem tables (n a : String) : (n,a) ∈ withAliases.aliases ↔
    ∃ r s, (∃ p ∈ pairs, p.2 = s) ∧ MachoAliasChains.Leads pairs some s r ∧ nameOf r = n ∧ nameOf s = a := by
  have none1 : ∀ p ∈ pairs, p.2 ≠ called 1#u8 := by decide
  have none5 : ∀ p ∈ pairs, p.2 ≠ called 5#u8 := by decide
  have at1 {r} : MachoAliasChains.Leads pairs some (called 1#u8) r ↔ called 1#u8 = r := by
    rw [steps]; exact ⟨fun h => h.elim (·.2) fun ⟨_,m,_⟩ => absurd rfl (none1 _ m),fun h => .inl ⟨none1,h⟩⟩
  have at5 {r} : MachoAliasChains.Leads pairs some (called 5#u8) r ↔ called 5#u8 = r := by
    rw [steps]; exact ⟨fun h => h.elim (·.2) fun ⟨_,m,_⟩ => absurd rfl (none5 _ m),fun h => .inl ⟨none5,h⟩⟩
  have over {s real r : MachoOfferTable.Name} (mem : (real,s) ∈ pairs) (one : ∀ q, (q,s) ∈ pairs → q = real) :
      MachoAliasChains.Leads pairs some s r ↔ MachoAliasChains.Leads pairs some real r := by
    rw [steps]
    exact ⟨fun h => h.elim (fun h => absurd rfl (h.1 _ mem)) fun ⟨q,m,rest⟩ => one q m ▸ rest,fun h => .inr ⟨_,mem,h⟩⟩
  have at6 {r} : MachoAliasChains.Leads pairs some (called 6#u8) r ↔ called 1#u8 = r := by
    rw [over (real := called 1#u8) (by simp [pairs]) (fun q m => by
      rcases from_.mp m with ⟨h,_⟩ | ⟨_,h⟩ | ⟨_,h⟩
      · exact h
      · exact absurd h (by decide)
      · exact absurd h (by decide)),at1]
  have at7 {r} : MachoAliasChains.Leads pairs some (called 7#u8) r ↔ called 1#u8 = r := by
    rw [over (real := called 6#u8) (by simp [pairs]) (fun q m => by
      rcases from_.mp m with ⟨_,h⟩ | ⟨h,_⟩ | ⟨_,h⟩
      · exact absurd h (by decide)
      · exact h
      · exact absurd h (by decide)),at6]
  have at8 {r} : MachoAliasChains.Leads pairs some (called 8#u8) r ↔ called 5#u8 = r := by
    rw [over (real := called 5#u8) (by simp [pairs]) (fun q m => by
      rcases from_.mp m with ⟨_,h⟩ | ⟨_,h⟩ | ⟨h,_⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h),at5]
  constructor
  · intro mem
    simp only [withAliases,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,called 6#u8,⟨(called 1#u8,called 6#u8),by simp [pairs],rfl⟩,at6.mpr rfl,rfl,rfl⟩
    · exact ⟨_,called 7#u8,⟨(called 6#u8,called 7#u8),by simp [pairs],rfl⟩,at7.mpr rfl,rfl,rfl⟩
    · exact ⟨_,called 8#u8,⟨(called 5#u8,called 8#u8),by simp [pairs],rfl⟩,at8.mpr rfl,rfl,rfl⟩
  · rintro ⟨r,s,⟨p,mem,rfl⟩,chain,rfl,rfl⟩
    simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · rw [← at6.mp chain]; simp [withAliases]
    · rw [← at7.mp chain]; simp [withAliases]
    · rw [← at8.mp chain]; simp [withAliases]

/-- **All that the search asks can hold.** -/
theorem renames : MachoOfferChains.Aliased renamed withAliases selected pairs (fun _ => True) lookup where
  spelled := spelled
  few := by simp [pairs]; scalar_tac
  apart := by decide
  new p mem e own is := by
    obtain ⟨b,few,name_,_⟩ := own_stands own
    rw [name_] at is
    simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> obtain rfl := name_inj is <;> revert few <;> decide
  tabled r s mem chain := (tables _ _).mpr ⟨r,s,mem,chain,rfl,rfl⟩
  chains n a mem _ := (tables _ _).mp mem
  own e own := by
    obtain ⟨b,_,name_,is⟩ := own_stands own
    exact stands_is.mpr ⟨b,name_,is⟩
  single n y z hy hz := by
    obtain ⟨b,rfl,sy⟩ := stands_is.mp hy
    obtain ⟨c,same_,sz⟩ := stands_is.mp hz
    obtain rfl := name_inj same_
    clear hy hz same_
    rcases sy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases sz with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ <;>
      first | rfl | exact absurd h (by decide)
  empty := trivial
  hidden p mem end_ unexported := by
    refine ⟨fun c _ => ⟨c,rfl,trivial⟩,?_⟩
    simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact absurd rfl (unexported ⟨nameOf (called 1#u8),.regular 0x4024,true⟩ (.inl ⟨0,0,_,_,rfl,by decide,rfl,rfl⟩))
    · exact absurd rfl (end_ (called 1#u8,called 6#u8) (by simp [pairs]))
    · refine ⟨fun e found => ?_,fun _ _ => by decide⟩
      obtain rfl := Option.some.inj (show some (⟨called 5#u8,0x24#u64,false,.Regular,none⟩ : bald_macho_dyld.Export) = some e from found)
      exact ⟨rfl,stands_is.mpr ⟨5#u8,rfl,.inr (.inr (.inr ⟨rfl,rfl⟩))⟩⟩

/-- So the search returns what the tables ask for. -/
theorem fits_aliases : Added renamed withAliases selected := MachoOfferChains.added renames
#print axioms fits_aliases
end MachoOfferWitness
