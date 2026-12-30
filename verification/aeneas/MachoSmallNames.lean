import MachoLinkBald
import MachoAliasNames

/-! The names of a small program. `main.o` has `_main`, `_t` and `_al2`, the last two only weakly, and tentative storage for `_buf`, and refers to `_malloc`, the image's header and a selector. `b.o` has a strong `_t` and the
number `_n`. The command has the aliases `_al` for `_t` and `_al2` for `_al`. The linker adds a stub for the selector. Nothing that is kept refers to `_n`. -/
open CoreLink MachoLink MachoLink.Meaning MachoLink.Bald
namespace MachoSmallNames
open private followFrom from MachoLinkResolve

def symbol (name_ : String) (location : Location) (value : Nat := 0) (desc : Nat := 0) : Symbol := { «name» := name_, location, value, external := true, hidden := false, desc }

def text (size : Nat) : Section := { (default : Section) with segment := "__TEXT", «name» := "__text", size, data := ⟨(List.replicate size 0).toArray⟩ }

def stub : String := "_objc_msgSend$x"

def mainFile : ObjectFile := { (default : ObjectFile) with path := "main.o", arch := .arm64, sections := #[text 16], symbols := #[symbol "_main" (.inside 0),symbol "_t" (.inside 0) 8 0x80,
  symbol "_al2" (.inside 0) 12 0x80,symbol "_buf" (.common 16 8) 16 0x300,symbol "_malloc" .undefined,symbol "__mh_execute_header" .undefined,symbol stub .undefined] }
def bFile : ObjectFile := { (default : ObjectFile) with path := "b.o", arch := .arm64, sections := #[text 16], symbols := #[symbol "_t" (.inside 0) 4,symbol "_n" .absolute 5] }
def stubs : ObjectFile := { (default : ObjectFile) with path := "-stubs", arch := .arm64, sections := #[text 64], symbols := #[symbol stub (.inside 0) 32] }
def aliases : ObjectFile := { (default : ObjectFile) with path := "-alias", arch := .arm64, symbols := #[symbol "_al" (.alias "_t"),symbol "_al2" (.alias "_al")] }

def header : String := "__mh_execute_header"

/-- What the Lean linker chooses. The number is that of the name in the table. -/
def table : CoreLink.Table Claim where
  files := #["main.o","b.o","-stubs","-alias"]
  globals := #[{ «name» := "_main", chosen := some ⟨0,0,{}⟩ },{ «name» := "_t", chosen := some ⟨1,0,{}⟩ },{ «name» := "_buf", chosen := some ⟨0,3,{ common := some (16,8) }⟩ },{ «name» := "_malloc" },
    { «name» := "_al2", chosen := some ⟨3,1,{}⟩ },{ «name» := header },{ «name» := stub, chosen := some ⟨2,0,{}⟩ },{ «name» := "_n", chosen := some ⟨1,1,{}⟩ },{ «name» := "_al", chosen := some ⟨3,0,{}⟩ }]
  index := (((((((((∅ : Std.HashMap String Nat).insert "_main" 0).insert "_t" 1).insert "_buf" 2).insert "_malloc" 3).insert "_al2" 4).insert header 5).insert stub 6).insert "_n" 7).insert "_al" 8

theorem exact : table.Exact := by
  intro n i
  simp only [table,Std.HashMap.getElem?_insert,Std.HashMap.getElem?_empty,beq_iff_eq]
  constructor
  · intro h
    repeat' split at h
    all_goals cases h
    all_goals exact ⟨_,rfl,by assumption⟩
  · rintro ⟨g,hg,rfl⟩
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp only [List.getElem?_toArray,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at hg; subst hg; decide
    | i+9 => simp at hg

/-- The library is the first of the command. -/
def resolved : Resolved := { table, files := #[mainFile,bFile,stubs,aliases], offered := (∅ : Std.HashMap String Offered).insert "_malloc" ⟨⟨.library 0,false,false⟩,2⟩, made := some 2 }

def names : List String := ["_main","_t","_buf","_malloc","_al2",header,stub,"_n","_al"]

theorem by_name {P : String → Prop} (known : ∀ n ∈ names, P n) (other : ∀ n, n ∉ names → P n) (n : String) : P n := by
  by_cases h : n ∈ names
  · exact known n h
  · exact other n h

theorem chosen_are : names.map resolved.chosen = [some ⟨0,0,{}⟩,some ⟨1,0,{}⟩,some ⟨0,3,{ common := some (16,8) }⟩,none,some ⟨3,1,{}⟩,none,some ⟨2,0,{}⟩,some ⟨1,1,{}⟩,some ⟨3,0,{}⟩] := by
  simp [names,Resolved.chosen,resolved,Table.find?,table,Std.HashMap.getElem_insert,header,stub]

theorem chosen_none {n : String} (h : n ∉ names) : resolved.chosen n = none := by
  simp only [names,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  simp [Resolved.chosen,resolved,Table.find?,table,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h5,Ne.symm h6,Ne.symm h7,Ne.symm h8,Ne.symm h9]

theorem aliased_is (n : String) : resolved.aliased n = if n = "_al" then some "_t" else if n = "_al2" then some "_al" else none := by
  revert n
  have all := chosen_are
  simp only [names,List.map_cons,List.map_nil,List.cons.injEq,and_true] at all
  refine by_name ?_ fun n h => ?_
  · simp only [names,List.forall_mem_cons,Resolved.aliased,all]
    simp [resolved,mainFile,bFile,stubs,aliases,symbol,header,stub]
  · simp only [Resolved.aliased,chosen_none h]
    have : n ≠ "_al" ∧ n ≠ "_al2" := ⟨fun e => h (by simp [e,names]),fun e => h (by simp [e,names])⟩
    simp [this]

theorem homes_are : (names.filter fun n => n != "_al" && n != "_al2").map (fun n => resolved.home (.global n)) = [.inside 0 0 0,.inside 1 0 4,.common "_buf",.outside ⟨.library 0,false,false⟩,.header,.inside 2 0 32,.absolute 5] := by
  have all := chosen_are
  simp only [names,List.map_cons,List.map_nil,List.cons.injEq,and_true] at all
  simp only [names,show (["_main","_t","_buf","_malloc","_al2",header,stub,"_n","_al"].filter fun n => n != "_al" && n != "_al2") = ["_main","_t","_buf","_malloc",header,stub,"_n"] by decide,List.map_cons,List.map_nil,
    Resolved.home,all]
  simp [resolved,mainFile,bFile,stubs,aliases,symbol,Resolved.symbolHome,headerNames,header]

theorem home_none {n : String} (h : n ∉ names) : resolved.home (.global n) = if headerNames.contains n then .header else .missing := by
  have : n ≠ "_malloc" := fun e => h (by simp [e,names])
  simp only [Resolved.home,chosen_none h]
  simp [resolved,Ne.symm this]

theorem follow_is (n : String) : resolved.follow n = if n = "_al" ∨ n = "_al2" then "_t" else n := by
  by_cases h : n = "_al" ∨ n = "_al2"
  · rw [ite_eq_left h]
    rcases h with rfl | rfl <;> simp [Resolved.follow,show resolved.table.globals.size = 9 from rfl,followFrom,aliased_is]
  · rw [ite_eq_right h]
    rw [not_or] at h
    exact MachoAliasNames.follow_own (by rw [aliased_is]; simp [h])

theorem follows (n : String) (t : String) (a : resolved.aliased n = some t) : resolved.follow n = resolved.follow t := by
  rw [aliased_is] at a
  split at a
  · cases a; rename_i h; simp [follow_is,h]
  · split at a
    · cases a; rename_i h; simp [follow_is,h]
    · cases a

def link : Link := { (default : Link) with job := { (default : Job) with arch := .arm64, resolved } }

/-- All symbols are external, and each file's own aliases count for their names. -/
theorem symbols_are {i j : Nat} {p : ObjectFile} {s : Symbol} (file : resolved.files[i]? = some p) (at_ : p.symbols[j]? = some s) :
    s.external = true ∧ ∀ t, s.location = .alias t → resolved.aliased s.name = some t := by
  suffices h : ∀ p ∈ [mainFile,bFile,stubs,aliases], ∀ s ∈ p.symbols.toList, s.external = true ∧ ∀ t, s.location = .alias t → resolved.aliased s.name = some t from
    h p (List.mem_toArray.mp (Array.mem_of_getElem? file)) s (Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_))
  simp [mainFile,bFile,stubs,aliases,symbol,aliased_is]

/-- Names that nothing kept refers to: the number, and the headers of other kinds of images. -/
def Dropped (n : String) : Prop := n = "_n" ∨ n ∈ headerNames ∧ n ≠ header

/-- What Bald reads and selects. `now` are its tables at the end. -/
def selected (now : String → Option Sense) : Selected where
  object f := if f < 2 then some f else none
  row
    -- The first row of `main.o` is for debuggers.
    | 0, k+1 => if k < 7 then some k else none
    | 1, k => if k < 2 then some k else none
    | _, _ => none
  names := now
  dropped := Dropped

/-- The tables before the aliases. -/
def start (n : String) : Option Sense := if n = "_main" then some (.place 0 0) else if n = "_t" then some (.place 1 4) else if n = "_buf" then some (.common "_buf") else
  if n = "_malloc" then some (.import_ (.library 0)) else if n = header then some .header else if n = stub then some (.selector stub) else none

end MachoSmallNames
