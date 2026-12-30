import MachoOfferList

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
  function12 := ok ()
  function13 _ := ok ()
  function14 _ v := ok v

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
end MachoOfferWitness
