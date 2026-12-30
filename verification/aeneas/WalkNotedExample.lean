import WalkNoted
import SystemObjectsExample
import SystemHiddenLink

/-! An example for `noted_exact`: a link with --allow-multiple-definition of two real objects that define `f`, which is hidden in the second one. As in GNU ld, the name isn't hidden. -/
open Aeneas Aeneas.Std Result bald_resolve_walk SymbolStepCases
open bald_resolve_walk.SystemObjectsExample (none_ heads both2)
open SystemExample.Hidden (info)
open SystemObjectsLink (info2)
namespace WalkNotedExample
set_option maxRecDepth 100000

def hidden_ : bald_elf_abi.Sym := ⟨1#u32,16#u8,2#u8,1#u16,0#u64,0#u64⟩
/-- The second object as the walk gets it, and as Bald parsed it. -/
def second : bald_input_types.ObjectFile (σ := Unit) := { file 2#u32 none_ with sections := heads, symbols := list [none_,hidden_], shndx_ext := list [] }
theorem small : SystemExample.Hidden.bytes.size ≤ 1000 := by decide +kernel
def parsed : BaldStage.Parsed Unit := SharedObjects.object SystemExample.Hidden.bytes small SharedObjects.headers_two SharedObjects.names_two [SharedObjects.null,⟨1#u32,16#u8,2#u8,1#u16,0#u64,0#u64⟩]

def inputs : Inputs (σ := Unit) := ⟨list [SystemObjectsExample.two,second],list [none,none],{allow_multiple_def := true, lld_duplicates := false}⟩
def infos (a : Nat) : Relr.Elf.Objects.FileInfo := if a = 0 then info2 else info
/-- The shard has the second symbol of each file. -/
def on : Contents := ⟨fun f => if f < 2 then (0,1) else (0,0),fun _ _ => ⟨1#usize,(0#u32 : Std.U32),false⟩,fun _ => false⟩

private theorem files_ : inputs.files.val = [SystemObjectsExample.two,second] := Slice.from_val _ _
private theorem count : inputs.files.val.length = 2 := by rw [files_]; rfl
private theorem masks (a : Nat) : maskOf inputs a = none := by
  unfold maskOf
  have : inputs.discarded.val = [none,none] := Slice.from_val _ _
  rw [this]
  match a with
  | 0 => rfl
  | 1 => rfl
  | n+2 => rfl
private theorem at_file {a : Nat} {v} (h : inputs.files.val[a]? = some v) : a = 0 ∧ v = SystemObjectsExample.two ∨ a = 1 ∧ v = second := by
  rw [files_] at h
  match a with
  | 0 => exact .inl ⟨rfl,(Option.some.inj h).symm⟩
  | 1 => exact .inr ⟨rfl,(Option.some.inj h).symm⟩
  | n+2 => cases h

private theorem row_ {i : Nat} {s} (h : info.symbols[i]? = some s) (glob : s.binding ≠ 0) : s.sect = 1 := by
  have lt := (Array.getElem?_eq_some_iff.mp h).1
  change i < 2 at lt
  interval_cases i <;> cases Option.some.inj h
  · exact absurd rfl glob
  · rfl

theorem reads : BaldStage.ReadsTables parsed SystemExample.Hidden.bytes info := by
  have agree : ReadsCheck.agree parsed SystemExample.Hidden.bytes info = true := by decide +kernel
  exact (ReadsCheck.reads SystemExample.Hidden.old (SharedObjects.bytes_same ..) (fun _ => rfl) agree).toReadsTables

theorem read_ {l : Std.HashSet Nat} (lost : ∀ n, l.contains n = false) : ReadBoth second parsed SystemExample.Hidden.bytes info SystemHiddenLink.hidden none false l where
  carried := ⟨by simp [parsed,SharedObjects.object,second,list,sym,none_,hidden_,SharedObjects.null],rfl⟩
  flags := by simp [parsed,SharedObjects.object,SharedObjects.headers_two,second,heads,list,SystemObjectsExample.head]
  reads := reads
  read := ⟨_,SystemExample.Hidden.read⟩
  x86 := rfl
  few := by decide
  ordered := by decide
  unversioned i lt _ := by
    change i < 2 at lt
    interval_cases i
    · change "".splitOn "@" = [""]; cbv
    · change "f".splitOn "@" = ["f"]; cbv
  long i x k at_ wide ext := by simp [second,list] at ext
  excluded _ i s at_ glob c there := by
    rw [row_ at_ glob] at there; cases Option.some.inj there; rfl
  masked _ _ := lost _

/-- Both linkers have the same symbols of the second object. -/
theorem hidden_same : SameObject second none false SystemHiddenLink.hidden {} := (read_ fun _ => by simp).same

theorem all {x y : SystemLink.ObjectFile} {l m : Std.HashSet Nat} (left : ∀ n, l.contains n = false) (right : ∀ n, m.contains n = false) :
    ReadAll Unit inputs on infos [.object SystemObjectsLink.two x l,.object SystemHiddenLink.hidden y m] id where
  few := by rw [count]; decide
  object a v file := by
    rcases at_file file with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,_,_,_,_,rfl,by rw [masks]; exact both2 left⟩
    · exact ⟨_,_,_,_,_,rfl,by rw [masks]; exact read_ right⟩
  once _ _ _ _ e := e
  every p f _ _ at_ := by
    rw [count]
    exact ⟨p,(List.getElem?_eq_some_iff.mp at_).1,rfl⟩

theorem occurs : Occurs inputs on infos (fun _ => 0) 0 where
  sizes a v file := by
    rcases at_file file with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change SystemObjectsExample.two.symbols.val.length = 2; simp [SystemObjectsExample.two,list]
    · change second.symbols.val.length = 2; simp [second,list]
  bytes a i s lt at_ := by
    rw [count] at lt
    interval_cases a <;>
    · have li := (Array.getElem?_eq_some_iff.mp at_).1
      change i < 2 at li
      interval_cases i <;> cases Option.some.inj at_ <;> decide
  listed a lt := by
    rw [count] at lt
    interval_cases a <;> decide
  numbers := by
    rw [count]
    decide

theorem name_ : CoreLink.ofLetters (spelling infos on (0,0)) = "f" := by cbv

theorem here : ((0,0) : Place) ∈ places on inputs.files.val.length := by rw [count]; decide

theorem shown : ∀ f ∈ SystemHiddenLink.chosen.files, f.withheld = false := fun f mf => by
  have := List.mem_map_of_mem (f := (·.withheld)) (Array.mem_toList_iff.mpr mf)
  rw [SystemHiddenLink.shown] at this
  simpa using this

theorem loads (once : SystemHiddenLink.chosen.Once false) : Loads inputs SystemHiddenLink.chosen id where
  multiple := SystemHiddenLink.settings
  once := once
  rising _ _ _ _ lt _ := lt

/-- **The name `f` has the default visibility in both linkers.** The Lean linker's side is `noted_exact`, and also what it computes (`SystemHiddenLink.seen`). -/
theorem both : visible inputs.policy (mentions inputs on (places on inputs.files.val.length) (nameAt on (0,0))) = 0 ∧
    SystemLink.noted (SystemLink.Resolved.notes SystemHiddenLink.chosen []) "f" = 0 := by
  obtain ⟨x,y,l,m,history,once,left,right⟩ := SystemHiddenLink.history
  have loads := loads once
  have eq := noted_exact (all left right) occurs history (SystemHiddenLink.sorted x l y m) loads (fun _ _ => rfl) [] (p := (0,0)) here
    (fun _ _ o mo => by cases Array.mem_toList_iff.mpr mo) (.inl shown)
  rw [name_,SystemHiddenLink.seen] at eq
  exact ⟨eq,SystemHiddenLink.seen⟩

/-- Without the option the second symbol would hide the name. -/
theorem otherwise_ : visible {inputs.policy with allow_multiple_def := false} (mentions inputs on (places on inputs.files.val.length) (nameAt on (0,0))) = 2 := by
  rw [count]; decide +kernel

#print axioms hidden_same
#print axioms both
#print axioms otherwise_
end WalkNotedExample
