import FirstLibrary
import DsoModel

/-! An example for `first_library`, so that its assumptions can hold together: two libraries, of which only the second defines `x`. Bald finds it there. -/
open Aeneas Aeneas.Std Result
open bald_dynamic.bald_dso_definitions
namespace bald_dso_first_definition
namespace Example
set_option maxRecDepth 8192

abbrev Lib := _root_.bald_dynamic.SharedObject (σ := _root_.bald_dynamic.World)

/-- The name `x`. -/
def x : Slice Std.U8 := .from [120#u8] (by simp; scalar_tac)

/-- A visible function in the first section. -/
def symbol : _root_.bald_dynamic.bald_elf_abi.Sym := { st_name := 1#u32, st_info := 18#u8, st_other := 0#u8, st_shndx := 1#u16, st_value := 0#u64, st_size := 0#u64 }

/-- A symbol table with these symbols, whose only string is `x`. -/
def table (syms : List _root_.bald_dynamic.bald_elf_abi.Sym) (few : syms.length ≤ 1) : _root_.bald_dynamic.bald_dso_gnu_hash.Lookup where
  syms := .from syms (by scalar_tac)
  strtab := .from [0#u8,120#u8,0#u8] (by simp; scalar_tac)
  versym := none
  versions := .from [] (by simp)
  first_global := 0#usize
  sparc := false
  hash := none

/-- The names of that table: its one symbol is `x`. -/
def source (defined : Bool) : _root_.bald_dynamic.bald_dso_definitions.Source (σ := _root_.bald_dynamic.World) where
  lookup := if defined then table [symbol] (by simp) else table [] (by simp)
  records := ()
  sections := .from [] (by simp)
  relro := .from [] (by simp)
  any := defined
  exact := ⟨none⟩
  filled := ⟨none⟩
  list := if defined then ⟨.from [x] (by simp; scalar_tac),.from [0#u32] (by simp; scalar_tac),1#usize⟩ else ⟨.from [] (by simp),.from [] (by simp),0#usize⟩

/-- A library with that table. The parser has not built the map of its names yet. -/
def library (defined : Bool) : Lib where
  dynsym_base := 0#usize
  rank := 0#u32
  grouped := false
  has_variant_cc := false
  has_tls_definitions := false
  has_ifunc_definitions := false
  has_version_definitions := false
  «name» := ""
  soname := alloc.vec.Vec.new _
  defs := ⟨none,some (source defined),false,⟨none⟩⟩
  strong_undefs := alloc.vec.Vec.new _
  extraction_resolved := ⟨[]⟩
  needed := alloc.vec.Vec.new _
  audit := alloc.vec.Vec.new _
  runpath := alloc.vec.Vec.new _
  refs := alloc.vec.Vec.new _
  as_needed := false
  common_checked := false
  indirect := false
  archive_mode := none
  copy_needed := false
  copied_dependency := false
  is_pie := false
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  sections := ⟨0#u8,false,.from [] (by simp),.from [] (by simp),.from [] (by simp)⟩
  e_flags := 0#u32
  aarch64_features := 0#u32

/-- One of the two, as the list of names and symbols that it has. -/
private theorem rows_are (defined : Bool) : (source defined).list.keys.val = (if defined then [x] else []) ∧
    (source defined).list.symbols.val = (if defined then [0#u32] else []) ∧ (source defined).list.plain.val = (if defined then 1 else 0) ∧
    (source defined).lookup.syms.val = if defined then [symbol] else [] := by
  cases defined <;> simp [source,table]

open HashedNames in
private theorem defines (text : List Std.U8) : HashedNames.default (table [symbol] (by simp)) text 0 = decide (text = [120#u8]) := by
  have own : version (table [symbol] (by simp)) 0 = 0#u16 := rfl
  have seen : Eligible (table [symbol] (by simp)) 0 symbol := by
    refine ⟨Nat.zero_le _,by simp [table],?_,?_,?_,?_⟩ <;> simp [symbol]
  have at_ : (table [symbol] (by simp)).syms.val[0]? = some symbol := by simp [table]
  have name_ : text ≠ [] ∧ ((table [symbol] (by simp)).strtab.val.drop symbol.st_name.val).take (text.length+1) = text ++ [0#u8] ↔ text = [120#u8] := by
    have : (table [symbol] (by simp)).strtab.val.drop symbol.st_name.val = [120#u8,0#u8] := by
      rw [show (table [symbol] (by simp)).strtab.val = [0#u8,120#u8,0#u8] from Slice.from_val _ _]
      rfl
    rw [this]
    rcases text with _ | ⟨a,_ | ⟨b,t⟩⟩
    · simp
    · refine ⟨fun h => ?_,fun h => ?_⟩
      · have := h.2
        simp only [List.length_cons,List.length_nil,List.take_succ_cons,List.take_nil,List.cons_append,List.nil_append,List.cons.injEq] at this
        rw [this.1]
      · cases h; exact ⟨by simp,rfl⟩
    · simp
  unfold HashedNames.default entry
  rw [at_]
  by_cases h : text = [120#u8]
  · dsimp only
    rw [ite_eq_left (by rw [← and_assoc]; exact ⟨name_.mpr h,seen⟩),own,h]
    rfl
  · dsimp only
    rw [ite_eq_right (by rw [← and_assoc]; exact fun k => h (name_.mp k.1)),decide_eq_false h]
    rfl

private theorem never_asked (syms few text i) : _root_.bald_dynamic.asked (table syms few) text i = false := by
  have own : _root_.bald_dynamic.versionOf (table syms few) i = 0 := rfl
  have : _root_.bald_dynamic.versionedAt (table syms few) i = [] := by
    unfold _root_.bald_dynamic.versionedAt _root_.bald_dynamic.versionedOf
    cases (table syms few).syms.val[i]? <;> simp [own]
  simp [_root_.bald_dynamic.asked,this]

/-- The parser could have read each of the two. -/
theorem parsed (defined : Bool) : Parsed _root_.bald_dynamic.held_ (library defined).defs (source defined) where
  source := rfl
  made := ⟨none,rfl⟩
  listed := by
    obtain ⟨keys,symbols,plain_,syms⟩ := rows_are defined
    refine ⟨?_,?_,?_,fun text _ => ?_,fun text _ => ?_⟩
    · rw [keys,symbols]; cases defined <;> rfl
    · rw [keys,plain_]; cases defined <;> simp
    · rw [symbols,syms]; cases defined <;> simp
    · unfold KeyList.rows owners
      rw [keys,symbols,plain_,syms]
      cases defined with
      | true =>
        show _ = [0].filter _
        rw [List.filter_cons,show (source true).lookup = table [symbol] (by simp) from rfl,defines]
        by_cases h : text = [120#u8]
        · rw [decide_eq_true h,h]; simp [x]
        · rw [decide_eq_false h]
          have : ¬ [120#u8] = text := fun e => h e.symm
          simp [x,this]
      | false => simp
    · have none_ : ∀ i, _root_.bald_dynamic.asked (source defined).lookup text i = false := by
        cases defined
        · exact never_asked [] (by simp) _
        · exact never_asked [symbol] (by simp) _
      unfold KeyList.rows owners
      rw [keys,symbols,plain_,(List.filter_eq_nil_iff.mpr fun i _ => by rw [none_ i]; simp : (List.range _).filter (_root_.bald_dynamic.asked (source defined).lookup text) = [])]
      cases defined <;> simp
  small := by
    rw [(rows_are defined).2.2.2]; cases defined
    · simp
    · simp; scalar_tac
  cell := by intro m h; cases h
  ended := by cases defined <;> simp [source,table]
  table := by intro g h; cases defined <;> simp [source,table] at h

private theorem answers (defined : Bool) : _root_.bald_dynamic.answer (source defined).lookup x.val = if defined then some 0 else none := by
  have text : x.val = [120#u8] := Slice.from_val _ _
  have single : _root_.bald_dynamic.doubled [120#u8] = none := by decide
  unfold _root_.bald_dynamic.answer _root_.bald_dynamic.named HashedNames.choice
  rw [text,single,(rows_are defined).2.2.2]
  cases defined with
  | false => rfl
  | true =>
    have found : ([0].filter (HashedNames.default (source true).lookup [120#u8])) = [0] := by
      rw [List.filter_cons,show (source true).lookup = table [symbol] (by simp) from rfl,defines]
      simp
    show (((([0].filter (HashedNames.default (source true).lookup [120#u8])).find? _).or _).or _).or _ = _
    rw [found]
    have : HashedNames.strong (source true).lookup 0 = true := by
      simp only [HashedNames.strong,(rows_are true).2.2.2]
      decide
    simp [this]

end Example
open Example

/-- **The assumptions of `first_library` hold together**: of these two libraries, Bald takes the second for `x`. -/
theorem Example.first_library_holds : ∃ d, FirstDefinitions.get (σ := Real _root_.bald_dynamic.World)
    ⟨.from [library false,library true] (by simp; scalar_tac),none⟩ x = ok (some (1#usize,d)) := by
  let f : FirstDefinitions (σ := Real _root_.bald_dynamic.World) := ⟨.from [library false,library true] (by simp; scalar_tac),none⟩
  have dsos : f.dsos.val = [library false,library true] := by simp [f]
  have made (u) (mem : u ∈ f.dsos.val) : ∃ defined, u = library defined := by
    rw [dsos] at mem
    rcases List.mem_pair.mp mem with rfl | rfl
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  obtain ⟨record,out,_,got,finds⟩ := first_library (σ := _root_.bald_dynamic.World) _root_.bald_dynamic.cells f rfl x (by simp [x]) (hash := _) rfl
    (fun u => (u.defs.source).getD (source false)) (fun u mem => by obtain ⟨d,rfl⟩ := made u mem; exact parsed d)
  rw [dsos] at finds
  rcases out with _ | ⟨at_,d⟩
  · have := (answers true).symm.trans (finds (library true) (by simp))
    simp at this
  · obtain ⟨u,i,here_,has,_,_⟩ := finds
    refine ⟨d,got.trans ?_⟩
    have : at_ = 1#usize := by
      refine UScalar.eq_of_val_eq ?_
      show at_.val = 1
      rcases n : at_.val with _ | _ | n'
      · rw [n] at here_
        cases (Option.some.inj here_ : library false = u)
        have := (answers false).symm.trans has
        simp at this
      · rfl
      · rw [n] at here_; simp at here_
    rw [this]

#print axioms Example.first_library_holds
end bald_dso_first_definition
