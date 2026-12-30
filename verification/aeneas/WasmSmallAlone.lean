import WasmSmallOrder
import WasmAlone

/-! The files of the small link again, but now the archive is taken whole. No member can be loaded later, so Bald needs no replay. -/
open WasmLink WasmLink.Meaning CoreLink
open WasmSmallLink (caller' callee' inline' caller callee inline slice)
open WasmSmallOrder (does)
namespace WasmSmallAlone

def files : List ObjectFile := [caller',inline',callee']
def inputs : List Input := [.object caller',.archive "library.a" #[inline',callee'] true]

/-- What the Lean linker selects. -/
def link : Link where
  options := default
  files := #[caller',inline',callee']
  listed := [0,1,2]
  direct := [0,1,2]
  groups := ({} : Std.HashMap String Nat).insertIfNew "g" 1
  chosen := ((({} : Std.HashMap String Row).insert "f" (2,0)).insert "g" (1,0)).insert "main" (0,0)

theorem chosen_ (z : String) : link.chosen[z]? = if z = "main" then some (0,0) else if z = "g" then some (1,0) else if z = "f" then some (2,0) else none := by
  unfold link
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq,Std.HashMap.getElem?_empty,eq_comm (a := z)]

def work : List Task := Meaning.read caller' true ++ (Meaning.read inline' true ++ Meaning.read callee' true)

theorem selected : ∃ (s : Loading) (pool' : Pool Task), Loading.walk.run {} #[] work = .ok (s,pool') ∧ link.files = s.files ∧ link.groups = s.groups ∧
    ∀ z : String, link.chosen[z]? = (s.names.getD z {}).row := by
  let s1 := ({} : Loading).start caller' true
  let s2 : Loading := {s1 with names := s1.names.insert "main" {row := some (0,0)}}
  let s3 : Loading := {s2 with wanted := s2.wanted.insertIfNew "f" (0,1), names := s2.names.insert "f" {needed := true}}
  let s4 : Loading := {s3 with listed := s3.listed.push 0, reading := []}
  let s5 := s4.start inline' true
  let s6 : Loading := {s5 with names := s5.names.insert "g" {row := some (1,0)}}
  let s7 : Loading := {s6 with listed := s6.listed.push 1, reading := []}
  let s8 := s7.start callee' true
  let s9 : Loading := {s8 with names := s8.names.insert "f" {needed := true, row := some (2,0)}}
  let s10 : Loading := {s9 with listed := s9.listed.push 2, reading := []}
  have known : ∀ (z : String) (w : String) (k : Known) (m : Std.HashMap String Known), (m.insert w k).getD z {} = if w = z then k else m.getD z {} := by
    intro z w k m; rw [Std.HashMap.getD_insert]; simp only [beq_iff_eq]
  refine ⟨s10,#[],?_,rfl,?_,?_⟩
  · refine does (t := s1) (asked := []) rfl ?_
    refine does (t := s2) (asked := []) ?_ ?_
    · show Loading.symbol s1 0 = _
      simp [Loading.symbol,s2,s1,Loading.start,Link.symbol?,caller',WasmSmallLink.file,Link.defines,Definition.part?,Link.keeps,Symbol.isLocal,pure,Except.pure,bind,Except.bind]
    refine does (t := s3) (asked := []) ?_ ?_
    · show Loading.symbol s2 1 = _
      simp [Loading.symbol,s2,s1,Loading.start,Link.symbol?,caller',WasmSmallLink.file,Link.defines,s3,Symbol.isLocal,Symbol.weak,Loading.need,Known.found,known,pure,Except.pure]
    refine does (t := s4) (asked := []) rfl ?_
    refine does (t := s5) (asked := []) rfl ?_
    refine does (t := s6) (asked := []) ?_ ?_
    · show Loading.symbol s5 0 = _
      simp [Loading.symbol,s2,s1,Loading.start,Link.symbol?,caller',inline',WasmSmallLink.file,Link.defines,Definition.part?,s3,s4,s5,s6,Link.keeps,Std.HashMap.getElem_insertIfNew,known,Symbol.isLocal,pure,Except.pure,bind,Except.bind]
    refine does (t := s7) (asked := []) rfl ?_
    refine does (t := s8) (asked := []) rfl ?_
    refine does (t := s9) (asked := []) ?_ ?_
    · show Loading.symbol s8 0 = _
      simp [Loading.symbol,s2,s1,Loading.start,Link.symbol?,caller',inline',callee',WasmSmallLink.file,Link.defines,Definition.part?,s3,s4,s5,s6,s7,s8,s9,Link.keeps,known,Symbol.isLocal,pure,Except.pure,bind,Except.bind]
    refine does (t := s10) (asked := []) rfl ?_
    unfold Walk.run; rw [Walk.go.eq_def]; rfl
  · rfl
  · intro z
    simp only [chosen_,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,Loading.start,known,eq_comm (b := z)]
    repeat' split
    all_goals simp_all

/-- What a symbol of the link offers. -/
theorem offers_ {z : String} {r : Row} (h : link.offers z r = true) : z = "main" ∧ r = (0,0) ∨ z = "g" ∧ r = (1,0) ∨ z = "f" ∧ r = (2,0) := by
  obtain ⟨f,i⟩ := r
  simp only [Link.offers,Link.defines,Bool.and_eq_true] at h
  match f, i with
  | 0, 0 => simp [link,Link.symbol?,caller',WasmSmallLink.file] at h; exact .inl ⟨h.2.1.symm,rfl⟩
  | 0, 1 => simp [link,Link.symbol?,caller',WasmSmallLink.file] at h
  | 0, i+2 => simp [link,Link.symbol?,caller',WasmSmallLink.file] at h
  | 1, 0 => simp [link,Link.symbol?,inline',WasmSmallLink.file] at h; exact .inr (.inl ⟨h.2.1.symm,rfl⟩)
  | 1, i+1 => simp [link,Link.symbol?,inline',WasmSmallLink.file] at h
  | 2, 0 => simp [link,Link.symbol?,callee',WasmSmallLink.file] at h; exact .inr (.inr ⟨h.2.1.symm,rfl⟩)
  | 2, i+1 => simp [link,Link.symbol?,callee',WasmSmallLink.file] at h
  | f+3, i => simp [link,Link.symbol?] at h

theorem right : Chosen link where
  offered := by
    intro z r h
    rw [chosen_] at h
    split at h
    · rename_i e; cases h; subst e
      simp [Link.offers,Link.defines,Link.keeps,link,Link.symbol?,caller',WasmSmallLink.file,Symbol.isLocal,Definition.part?]
    split at h
    · rename_i e; cases h; subst e
      simp [Link.offers,Link.defines,Link.keeps,link,Link.symbol?,inline',WasmSmallLink.file,Symbol.isLocal,Definition.part?,Std.HashMap.getElem_insertIfNew]
    split at h
    · rename_i e; cases h; subst e
      simp [Link.offers,Link.defines,Link.keeps,link,Link.symbol?,callee',WasmSmallLink.file,Symbol.isLocal,Definition.part?]
    · cases h
  best := by
    intro z r s h hs
    refine .inl ⟨r,s,?_,hs,rfl,fun _ => rfl⟩
    rw [chosen_]
    rcases offers_ h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem links : WasmReplay.CommandLine.Links inputs [] link := by
  obtain ⟨s,pool',run,files_,groups,chosen⟩ := selected
  exact ⟨false,#[],pool',[Meaning.read inline' true ++ Meaning.read callee' true,Meaning.read caller' true],s,by
    simp only [WasmReplay.shelveAll,inputs,List.foldlM_cons,List.foldlM_nil,shelve]; rfl,
    by simpa [work] using run,files_,groups,chosen,right⟩

/-- The claim is about this link. -/
theorem agreed : link.beyond = none := by
  have a : link.split link.signature = none := WasmSmallOrder.split_none rfl (by decide +kernel)
  have b : link.split link.imports = none := WasmSmallOrder.split_none rfl (by decide +kernel)
  have c : link.hides = none := by decide +kernel
  have d : link.numbered = none := by decide +kernel
  have e : link.split link.perThread = none := WasmSmallOrder.split_none rfl (by decide +kernel)
  have f : link.mismarked = none := by decide +kernel
  have g : link.stretched = none := by decide +kernel
  simp [Link.beyond,a,b,c,d,f,g,Link.disputed,e]
/-! ## Bald -/

section
open Aeneas Aeneas.Std Aeneas.Std.Result ParseRun
open bald_wasm_archive_rounds bald_wasm_archive_rounds.bald_wasm_resolution

/-- The COMDAT groups are given out, and then the definitions. -/
def whole : Aeneas.Std.Result (Slice WasmWinner.Object × bald_wasm_definitions.definitions.Definitions) := do
  let none_ ← hashbrown_1.set.HashSetTRandomStateGlobal.new Str
  let (os,_) ← comdat.select_comdats (slice [caller,inline,callee]) (slice [true,true,true]) none_
  let (o,d) ← winner.ordinary_definitions os (slice [true,true,true]) WasmSmallLink.rules (.Serial [])
  match o with
  | some _ => ok (os,d)
  | none => fail .panic

theorem at_ {f : Nat} (h : f < 3) : files.getD f default = WasmSmallLink.files f := by
  match f with
  | 0 | 1 | 2 => rfl

/-- **Bald's names mean what they mean in the Lean linker's link.** So `main` calls the function of the member. -/
theorem linked_alone {os d} (run : whole = ok (os,d)) :
    let x := WasmSelected.selected os.val (WasmModel.look d) [0,1,2] [0,1,2]
    WasmSelected.Files link x ∧ x.to 0 1 = (2,0) ∧ x.symbol (x.to 0 1) = some (.item .func 0) := by
  intro x
  unfold whole at run
  obtain ⟨none_,new_,run⟩ := bind_ok.mp run
  obtain ⟨⟨os',_⟩,select,run⟩ := bind_ok.mp run
  obtain ⟨⟨o,d'⟩,define,run⟩ := bind_ok.mp run
  cases o with
  | none => cases failed run
  | some u =>
  cases same run
  have three : ∀ {f : Nat} {o}, (slice [caller,inline,callee]).val[f]? = some o → f < 3 := fun h => by simpa using (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨all_,_⟩ : WasmSelected.Files link x ∧ _ := WasmAlone.link_right (files := files) (needs := []) (inputs := inputs)
    (.object (.whole (members := #[inline',callee']) .nil)) links
    (fun f m => by
      obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp m
      have lt : i < 3 := (List.getElem?_eq_some_iff.mp h).1
      rw [show f = WasmSmallLink.files i by rw [← at_ lt,List.getD_eq_getElem?_getD,h]; rfl]
      exact WasmSmallLink.once i)
    (fun e f le lf ne => by rw [at_ le,at_ lf]; exact WasmSmallLink.agree e f le lf ne)
    WasmModel.sets (fun z => WasmModel.fresh _ z new_) select define WasmSmallLink.native_rules WasmModel.meets (fun _ => rfl) (by simp [files]) (by simp [files]) (by simp)
    (fun f o h => by
      rw [at_ (three h)]
      rw [WasmSmallLink.slice_val] at h
      match f with
      | 0 => cases h; exact ⟨WasmSmallLink.stands_caller,WasmSmallLink.read_caller⟩
      | 1 => cases h; exact ⟨WasmSmallLink.stands_inline,WasmSmallLink.read_inline⟩
      | 2 => cases h; exact ⟨WasmSmallLink.stands_callee,WasmSmallLink.read_callee⟩
      | _+3 => cases h)
    (fun f i o s sy h hs hy _ => by
      rw [at_ (three h)] at hy ⊢
      rw [WasmSmallLink.slice_val] at h
      exact WasmSmallLink.held h hs hy)
  have to_ := all_.2.2.2.2.1 0 1 _ (2,0) rfl (by decide +kernel) (by decide +kernel) (by rw [chosen_]; decide +kernel)
  exact ⟨all_,to_,(congrArg _ to_).trans ((all_.2.1 2 0 _ _ rfl rfl (by decide +kernel)).trans (by decide +kernel))⟩

-- There is such a run.
#guard (match whole.match with | .ok (os,.Serial l) => os.val.length == 3 && l.map (·.2.1.val) == [2,1,0] | _ => false)
#print axioms linked_alone
end
end WasmSmallAlone
