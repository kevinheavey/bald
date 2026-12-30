import WasmWins

/-! The files of a small link, and what the Lean linker selects of them. `main` calls `f`, which only an archive member defines, and another object has a function in a
COMDAT group. The archive comes first in the command, so its member is loaded in the middle of the file that calls it. -/
open WasmLink WasmLink.Meaning CoreLink
open WasmReplay (isDefinition groupsOf)
namespace WasmSmallLink

/-! ## The files as the Lean linker has them -/

def module (imports : Array WasmLink.Import) : WasmLink.Module := {types := #[⟨[],[]⟩], imports := imports, functions := #[⟨0,⟨#[]⟩⟩]}
def file (imports : Array WasmLink.Import) (symbols : Array WasmLink.Symbol) (comdats : List WasmLink.Comdat) : WasmLink.ObjectFile :=
  {(default : WasmLink.ObjectFile) with module := module imports, symbols := symbols, code := #[#[]], comdats := comdats}

def caller' : WasmLink.ObjectFile := file #[⟨"env","f",.func 0⟩] #[⟨"main",.func,.index 1,none,0⟩,⟨"f",.func,.undefined,some 0,0x10⟩] []
def inline' : WasmLink.ObjectFile := file #[] #[⟨"g",.func,.index 0,none,1⟩] [⟨"g",[.func 0]⟩]
def callee' : WasmLink.ObjectFile := file #[] #[⟨"f",.func,.index 0,none,0⟩] []

/-- What the Lean linker selects. -/
def small : WasmLink.Meaning.Link where
  options := default
  files := #[caller',callee',inline']
  listed := [1,0,2]
  direct := [0,2]
  groups := ({} : Std.HashMap String Nat).insertIfNew "g" 2
  chosen := ((({} : Std.HashMap String WasmLink.Meaning.Row).insert "g" (2,0)).insert "f" (1,0)).insert "main" (0,0)

/-- The files by the numbers of Bald's objects. -/
def files (f : Nat) : WasmLink.ObjectFile := match f with
  | 0 => caller'
  | 1 => inline'
  | _ => callee'

theorem once (f : Nat) : ((WasmReplay.seenOf (files f)).filter isDefinition).Pairwise (·.name ≠ ·.name) := by
  match f with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | _+2 => show ((WasmReplay.seenOf callee').filter isDefinition).Pairwise _; decide +kernel

/-- Only one file has a group. -/
theorem agree (e f : Nat) (le : e < 3) (lf : f < 3) (ne : e ≠ f) : WasmReplay.Agree (files e) (files f) := by
  have none_ : ∀ s ∈ WasmReplay.seenOf (files e), e ≠ 1 → groupsOf (files e) s = [] := by
    intro s _ h
    match e with
    | 0 => simp [groupsOf,files,caller',file]; split <;> simp
    | 1 => exact absurd rfl h
    | _+2 => simp [groupsOf,files,callee',file]; split <;> simp
  have lone : f ≠ 1 → (files f).comdats = [] := by
    intro h
    match f with
    | 0 => rfl
    | 1 => exact absurd rfl h
    | _+2 => rfl
  constructor
  · intro s ms g mg ⟨c,mc,_⟩
    by_cases h : e = 1
    · rw [lone (fun x => ne (h.trans x.symm))] at mc; cases mc
    · rw [none_ s ms h] at mg; cases mg
  · intro s ms t mt _ ⟨g,mg⟩ ⟨g',mg'⟩
    by_cases h : e = 1
    · have : groupsOf (files f) t = [] := by
        unfold groupsOf
        rw [lone (fun x => ne (h.trans x.symm))]
        split <;> simp
      rw [this] at mg'; cases mg'
    · rw [none_ s ms h] at mg; cases mg

theorem chosen_ (z : String) : small.chosen[z]? = if z = "main" then some (0,0) else if z = "f" then some (1,0) else if z = "g" then some (2,0) else none := by
  unfold small
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq,Std.HashMap.getElem?_empty,eq_comm (a := z)]

theorem groups_ (z : String) : small.groups[z]? = if z = "g" then some 2 else none := by
  unfold small
  rw [Std.HashMap.getElem?_insertIfNew]
  simp [eq_comm (a := z)]

end WasmSmallLink

open WasmSmallLink (caller' callee' inline' files small)
namespace WasmSmallOrder

/-! ## The Lean linker -/

def inputs : List Input := [.archive "library.a" #[callee'] false,.object caller',.object inline']

theorem does {s t : Loading} {pool : Pool Task} {e : Task} {asked : List Nat} {work : List Task} {r} (one : Loading.step s e = .ok (t,asked))
    (more : Loading.walk.run t (pool.take asked).1 ((pool.take asked).2 ++ work) = .ok r) : Loading.walk.run s pool (e::work) = .ok r := by
  unfold Walk.run at more ⊢
  rw [Walk.go]
  simp only [Loading.walk] at more ⊢
  rw [one]
  exact more

def pool : Pool Task := #[some (Meaning.read callee' false)]
def work : List Task := .offer "f" 0 :: (Meaning.read caller' true ++ Meaning.read inline' true)

theorem shelved : WasmReplay.shelveAll (#[],[]) inputs = .ok (pool,[Meaning.read inline' true,Meaning.read caller' true,[.offer "f" 0]]) := by
  simp only [WasmReplay.shelveAll,inputs,List.foldlM_cons,List.foldlM_nil,shelve]
  rw [show (#[] ++ Array.map (fun o => some (Meaning.read o false)) #[callee'] : Pool Task) = pool by simp [pool]]
  show Except.ok (pool,[Meaning.read inline' true,Meaning.read caller' true,WasmReplay.offersOf callee' 0 ++ []]) = _
  rw [WasmReplay.offersOf_eq,show ((WasmReplay.seenOf callee').filter WasmReplay.isDefinition).map (·.name) = ["f"] by decide +kernel]
  rfl

theorem taken : ∃ s : Loading, Loading.walk.run {} pool work = .ok (s,#[none]) ∧ s.files = #[caller',callee',inline'] ∧ small.groups = s.groups ∧
    ∀ z : String, (s.names.getD z {}).row = small.chosen[z]? := by
  let s1 : Loading := {names := ({} : Std.HashMap String Known).insert "f" {member := some 0}}
  let s2 := s1.start caller' true
  let s3 : Loading := {s2 with names := s2.names.insert "main" {row := some (0,0)}}
  let s4 : Loading := {s3 with wanted := s3.wanted.insertIfNew "f" (0,1), names := s3.names.insert "f" {needed := true, member := some 0}}
  let s5 := s4.start callee' false
  let s6 : Loading := {s5 with names := s5.names.insert "f" {needed := true, member := some 0, row := some (1,0)}}
  let s7 : Loading := {s6 with listed := s6.listed.push 1, reading := [0]}
  let s8 : Loading := {s7 with listed := s7.listed.push 0, reading := []}
  let s9 := s8.start inline' true
  let s10 : Loading := {s9 with names := s9.names.insert "g" {row := some (2,0)}}
  let s11 : Loading := {s10 with listed := s10.listed.push 2, reading := []}
  have known : ∀ (z : String) (w : String) (k : Known) (m : Std.HashMap String Known), (m.insert w k).getD z {} = if w = z then k else m.getD z {} := by
    intro z w k m; rw [Std.HashMap.getD_insert]; simp only [beq_iff_eq]
  refine ⟨s11,?_,rfl,?_,?_⟩
  · refine does (t := s1) (asked := []) (by simp [s1,Loading.step,Loading.offer,Known.found]) ?_
    refine does (t := s2) (asked := []) rfl ?_
    refine does (t := s3) (asked := []) ?_ ?_
    · show Loading.symbol s2 0 = _
      simp [Loading.symbol,s2,s1,Loading.start,Link.symbol?,caller',WasmSmallLink.file,Link.defines,Definition.part?,s3,Link.keeps,known,Symbol.isLocal,pure,Except.pure,bind,Except.bind]
    refine does (t := s4) (asked := [0]) ?_ ?_
    · show Loading.symbol s3 1 = _
      simp [Loading.symbol,s2,s1,Loading.start,Link.symbol?,caller',WasmSmallLink.file,Link.defines,s3,s4,Symbol.isLocal,Symbol.weak,Loading.need,Known.found,known,pure,Except.pure]
    refine does (t := s5) (asked := []) rfl ?_
    refine does (t := s6) (asked := []) ?_ ?_
    · show Loading.symbol s5 0 = _
      simp [Loading.symbol,s2,s1,Loading.start,Link.symbol?,caller',callee',WasmSmallLink.file,Link.defines,Definition.part?,s3,s4,s5,s6,Link.keeps,known,Symbol.isLocal,pure,Except.pure,bind,Except.bind]
    refine does (t := s7) (asked := []) rfl ?_
    refine does (t := s8) (asked := []) rfl ?_
    refine does (t := s9) (asked := []) rfl ?_
    refine does (t := s10) (asked := []) ?_ ?_
    · show Loading.symbol s9 0 = _
      simp [Loading.symbol,s2,s1,Loading.start,Link.symbol?,caller',callee',inline',WasmSmallLink.file,Link.defines,Definition.part?,s3,s4,s5,s6,s7,s8,s9,s10,Link.keeps,Std.HashMap.getElem_insertIfNew,known,Symbol.isLocal,pure,Except.pure,bind,Except.bind]
    refine does (t := s11) (asked := []) rfl ?_
    unfold Walk.run; rw [Walk.go.eq_def]; rfl
  · rfl
  · intro z
    simp only [WasmSmallLink.chosen_,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,Loading.start,known,eq_comm (b := z)]
    repeat' split
    all_goals simp_all

theorem selected : ∃ (s : Loading) (pool' : Pool Task), Loading.walk.run {} pool work = .ok (s,pool') ∧ s.files = #[caller',callee',inline'] ∧ small.groups = s.groups ∧
    ∀ z : String, (s.names.getD z {}).row = small.chosen[z]? := by obtain ⟨s,h⟩ := taken; exact ⟨s,_,h⟩

/-- What a symbol of the link offers. -/
theorem offers_ {z : String} {r : Row} (h : small.offers z r = true) : z = "main" ∧ r = (0,0) ∨ z = "f" ∧ r = (1,0) ∨ z = "g" ∧ r = (2,0) := by
  obtain ⟨f,i⟩ := r
  simp only [Link.offers,Link.defines,Bool.and_eq_true] at h
  match f, i with
  | 0, 0 => simp [small,Link.symbol?,caller',WasmSmallLink.file] at h; exact .inl ⟨h.2.1.symm,rfl⟩
  | 0, 1 => simp [small,Link.symbol?,caller',WasmSmallLink.file] at h
  | 0, i+2 => simp [small,Link.symbol?,caller',WasmSmallLink.file] at h
  | 1, 0 => simp [small,Link.symbol?,callee',WasmSmallLink.file] at h; exact .inr (.inl ⟨h.2.1.symm,rfl⟩)
  | 1, i+1 => simp [small,Link.symbol?,callee',WasmSmallLink.file] at h
  | 2, 0 => simp [small,Link.symbol?,inline',WasmSmallLink.file] at h; exact .inr (.inr ⟨h.2.1.symm,rfl⟩)
  | 2, i+1 => simp [small,Link.symbol?,inline',WasmSmallLink.file] at h
  | f+3, i => simp [small,Link.symbol?] at h

theorem right : Chosen small where
  offered := by
    intro z r h
    rw [WasmSmallLink.chosen_] at h
    split at h
    · rename_i e; cases h; subst e
      simp [Link.offers,Link.defines,Link.keeps,small,Link.symbol?,caller',WasmSmallLink.file,Symbol.isLocal,Definition.part?]
    split at h
    · rename_i e; cases h; subst e
      simp [Link.offers,Link.defines,Link.keeps,small,Link.symbol?,callee',WasmSmallLink.file,Symbol.isLocal,Definition.part?]
    split at h
    · rename_i e; cases h; subst e
      simp [Link.offers,Link.defines,Link.keeps,small,Link.symbol?,inline',WasmSmallLink.file,Symbol.isLocal,Definition.part?,Std.HashMap.getElem_insertIfNew]
    · cases h
  best := by
    intro z r s h hs
    refine .inl ⟨r,s,?_,hs,rfl,fun _ => rfl⟩
    rw [WasmSmallLink.chosen_]
    rcases offers_ h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

end WasmSmallOrder
