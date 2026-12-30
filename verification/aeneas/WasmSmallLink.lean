import WasmModel

/-! A small link, on which the theorems about selection are shown to say something: `main` calls `f`, which only an archive member defines, and
another object has a function in a COMDAT group. So one member is loaded, and the linker has names that the command's files don't define. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds ParseRun WasmModel
open WasmChosen (Spelled Stands Read SameFlags Owned placeOf)
open WasmGroups (Tidy)
open WasmWinner (Object)
open WasmReplay (isGlobal isDefinition groupsOf)
namespace WasmSmallLink
-- The overflow modes differ in one step.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def vec {α : Type} (l : List α) (h : l.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α := .from l h
def slice {α : Type} (l : List α) (h : l.length ≤ Usize.max := by scalar_tac) : Slice α := .from l h

@[simp] theorem vec_val {α : Type} (l : List α) (h) : (vec l h).val = l := alloc.vec.Vec.from_val ..
@[simp] theorem slice_val {α : Type} (l : List α) (h) : (slice l h).val = l := Slice.from_val ..

/-! ## The files as Bald has them -/

def function (name_ : Str) (flags index : Std.U32) : WasmWinner.Symbol where
  kind := 0#u8
  flags := flags
  index := index
  offset := 0#u64
  size := 0#u64
  alignment := 0#u32
  «name» := name_

def body : bald_wasm_object.object.Chunk where
  bytes := slice []
  start := 0#u32
  alignment_and_flags := 0#u8
  retain := false
  relocs := ⟨0#usize,0#usize⟩
  grouped := false
  discarded := false
  tls := false

/-- An object with one function. -/
def object (symbols : alloc.vec.Vec WasmWinner.Symbol) (imports : alloc.vec.Vec bald_wasm_object.object.Import)
    (comdats : alloc.vec.Vec bald_wasm_object.object.Comdat) : Object where
  file := slice []
  lazy := false
  shared_weak := vec []
  suspensions := vec []
  import_constraints := vec []
  lazy_offers := vec []
  weak_offers := vec []
  redirected_imports := vec []
  relocations := .Compact (vec [])
  direct_calls := ()
  initializer_symbols := ()
  «name» := ""
  origins := []
  memory64 := false
  type_info := ()
  imports := imports
  globals := vec []
  tables := vec []
  table_types := vec []
  defined_globals := vec []
  global_types := vec []
  global_refs := vec []
  tag_imports := vec []
  tags := vec []
  discarded_tags := vec []
  functions := vec [0#u32]
  code := vec [body]
  code_ref_funcs := false
  custom_type_relocs := false
  data := vec []
  data_passive := vec []
  runtime_data_segments := vec []
  code_data_refs := vec []
  elements := vec []
  runtime_element_segments := false
  code_element_refs := vec []
  data_names := vec []
  data_strings := vec []
  symbols := symbols
  symbol_ranks := vec []
  symbol_end_rank := none
  constructors := vec []
  comdats := comdats
  rejected_comdats := []
  features := vec []
  exports := vec []
  export_names := ()
  custom := vec []
  producers := vec []
  debug_names := ()

def main_ : Str := toStr "main"
def f_ : Str := toStr "f"
def g_ : Str := toStr "g"

/-- Its function `main` calls the import `f`. -/
def caller : Object := object (vec [function main_ 0#u32 1#u32,function f_ 0x10#u32 0#u32]) (vec [⟨toStr "env",f_,0#u32⟩]) (vec [])
/-- `g` is in a COMDAT group, as inline functions are. -/
def inline : Object := object (vec [function g_ 1#u32 0#u32]) (vec []) (vec [⟨g_,vec [(.Function,0#u32)],false⟩])
/-- The member of the archive. -/
def callee : Object := object (vec [function f_ 0#u32 0#u32]) (vec []) (vec [])

/-! ## The files as the Lean linker has them -/

def module (imports : Array WasmLink.Import) : WasmLink.Module := {types := #[⟨[],[]⟩], imports := imports, functions := #[⟨0,⟨#[]⟩⟩]}
def file (imports : Array WasmLink.Import) (symbols : Array WasmLink.Symbol) (comdats : List WasmLink.Comdat) : WasmLink.ObjectFile :=
  {(default : WasmLink.ObjectFile) with module := module imports, symbols := symbols, code := #[#[]], comdats := comdats}

def caller' : WasmLink.ObjectFile := file #[⟨"env","f",.func 0⟩] #[⟨"main",.func,.index 1,none,0⟩,⟨"f",.func,.undefined,some 0,0x10⟩] []
def inline' : WasmLink.ObjectFile := file #[] #[⟨"g",.func,.index 0,none,1⟩] [⟨"g",[.func 0]⟩]
def callee' : WasmLink.ObjectFile := file #[] #[⟨"f",.func,.index 0,none,0⟩] []

theorem spelled_main : Spelled main_ "main" := by unfold Spelled; decide +kernel
theorem spelled_f : Spelled f_ "f" := by unfold Spelled; decide +kernel
theorem spelled_g : Spelled g_ "g" := by unfold Spelled; decide +kernel

theorem same_flags (n : Nat) : SameFlags n n := fun _ _ => rfl

theorem stands_caller : Stands caller' caller where
  tidy := ⟨by simp [caller,object],by simp [caller,object],by simp [caller,object],unrejected⟩
  symbol := by
    intro i sy h
    match i with
    | 0 => cases h; exact ⟨_,by simp [caller,object]; rfl,fun _ => spelled_main,same_flags _,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    | 1 => cases h; exact ⟨_,by simp [caller,object]; rfl,fun _ => spelled_f,same_flags _,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    | i+2 => cases h
  groups := by simp [caller,object,caller',file]
  member := by
    intro i sy s _ _ _ _ z
    simp [caller,object,caller',file,groupsOf]
    split <;> simp

theorem stands_inline : Stands inline' inline where
  tidy := ⟨by simp [inline,object],by simp [inline,object],by simp [inline,object,WasmGroups.After],unrejected⟩
  symbol := by
    intro i sy h
    match i with
    | 0 => cases h; exact ⟨_,by simp [inline,object]; rfl,fun _ => spelled_g,same_flags _,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    | i+1 => cases h
  groups := by simp [inline,object,inline',file]; exact spelled_g
  member := by
    intro i sy s h k _ _ z
    match i with
    | 0 =>
      cases h
      have : s = function g_ 1#u32 0#u32 := by simpa [inline,object,eq_comm] using k
      subst this
      have : placeOf inline (function g_ 1#u32 0#u32) = some (.Function,0) := by decide +kernel
      simp only [this]
      simp [inline,object,WasmGroups.members,WasmGroups.place]
      constructor
      · intro m
        change z ∈ groupsOf inline' ⟨"g",.func,.index 0,none,1⟩ at m
        rw [show groupsOf inline' ⟨"g",.func,.index 0,none,1⟩ = ["g"] by decide +kernel,List.mem_singleton] at m
        subst m; exact spelled_g
      · intro h; rw [h.name spelled_g]; decide +kernel
    | i+1 => cases h

theorem stands_callee : Stands callee' callee where
  tidy := ⟨by simp [callee,object],by simp [callee,object],by simp [callee,object],unrejected⟩
  symbol := by
    intro i sy h
    match i with
    | 0 => cases h; exact ⟨_,by simp [callee,object]; rfl,fun _ => spelled_f,same_flags _,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    | i+1 => cases h
  groups := by simp [callee,object,callee',file]
  member := by
    intro i sy s _ _ _ _ z
    simp [callee,object,callee',file,groupsOf]
    split <;> simp

theorem ungrouped {o : Object} (code_ : o.code.val = [body]) (data_ : o.data.val = []) (globals_ : o.defined_globals.val = []) (p : WasmGroups.Place) :
    WasmGroups.groupedOf o p ≠ some true := by
  obtain ⟨k,i⟩ := p
  unfold WasmGroups.groupedOf
  rw [code_,data_,globals_]
  cases k <;> cases i <;> simp [WasmGroups.inGroup,WasmGroups.look,body]

theorem read_caller : Read caller' caller where
  size := by simp [caller,object,caller',file]
  kinds := by
    intro i sy s h k
    match i with
    | 0 => cases h; have := by simpa [caller,object] using k
           subst this; decide +kernel
    | 1 => cases h; have := by simpa [caller,object] using k
           subst this; decide +kernel
    | i+2 => cases h
  tags := by
    intro i sy s h k t
    simp [caller',file,groupsOf]
    split <;> simp
  fresh p _ := ungrouped (by simp [caller,object]) (by simp [caller,object]) (by simp [caller,object]) p

theorem read_inline : Read inline' inline where
  size := by simp [inline,object,inline',file]
  kinds := by
    intro i sy s h k
    match i with
    | 0 => cases h; have := by simpa [inline,object] using k
           subst this; decide +kernel
    | i+1 => cases h
  tags := by
    intro i sy s h k t
    match i with
    | 0 => have := by simpa [inline,object] using k
           subst this; cases t
    | i+1 => cases h
  fresh p _ := ungrouped (by simp [inline,object]) (by simp [inline,object]) (by simp [inline,object]) p

theorem read_callee : Read callee' callee where
  size := by simp [callee,object,callee',file]
  kinds := by
    intro i sy s h k
    match i with
    | 0 => cases h; have := by simpa [callee,object] using k
           subst this; decide +kernel
    | i+1 => cases h
  tags := by
    intro i sy s h k t
    simp [callee',file,groupsOf]
    split <;> simp
  fresh p _ := ungrouped (by simp [callee,object]) (by simp [callee,object]) (by simp [callee,object]) p

/-! ## The link -/

def rules : bald_wasm_resolution.winner.Rules := ⟨false,[],slice []⟩

theorem native_rules : WasmWinner.Native rules := by
  intro z b run
  exact (same run).symm

/-- The archive has one member, with its symbol table. -/
def library : bald_wasm_archive.archive.Lazy := ⟨toStr "f.o",slice [],.Native (vec [f_])⟩

def unnamed : bald_wasm_names.names.Names := ⟨.Single [],.new _⟩

/-- No definition is recorded at first. -/
def known (n : bald_wasm_names.names.Names) : meet.Known where
  names := n
  native := ()
  needed := []
  waiting_stubs := ()
  slots := some (.new _)
  learned := ⟨.new _,false,[],.new _,false,false,false⟩
  provided := 0#usize

def context (rows : Slice (Slice Std.Usize)) : state.Context where
  record_lazy_data := false
  lazy_names := 1#usize
  eager := 2#usize
  extraction := ()
  lazy_positions := slice [0#usize]
  offers := rows
  same_names := true
  rules := rules

/-- The archive comes before the objects in the command, so wasm-ld reads the member while it reads `main`, and puts it before. -/
def order : arrange.Arrangement := ⟨slice [0#usize,2#usize,1#usize],slice [2#usize,0#usize,1#usize],slice []⟩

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

/-- The first member that defines a name. -/
def provider (rows : List (Slice Std.Usize)) (id : Nat) : Option Nat :=
  (List.range rows.length).find? fun m => (((rows[m]?).map fun s => s.val.map (·.val)).getD []).contains id

open Classical in
/-- The name with a number, letter by letter. -/
noncomputable def word (n : bald_wasm_names.names.Names) (i : Nat) : String :=
  if h : ∃ z, WasmNamed.Spells n i z then CoreLink.ofLetters (h.choose.val.map (·.val)) else ""

theorem word_right {n : bald_wasm_names.names.Names} {i z} (h : WasmNamed.Spells n i z) : Spelled z (word n i) := by
  have there : ∃ z, WasmNamed.Spells n i z := ⟨z,h⟩
  unfold word Spelled
  rw [dite_eq_left_of_eq_true (eq_true there),there.choose_spec.one h]

/-- What Bald's numbers and members stand for. -/
noncomputable def setting (st : state.State) (rows : List (Slice Std.Usize)) : WasmReplay.Setting where
  w := {
    objects := 3
    rows := fun f => (WasmReorder.symsOf st.symbols f).map WasmChosen.replayed
    member := fun m => (st.members.val[m]?).join.map (·.val)
    definitions := fun m => ((rows[m]?).map fun s => s.val.map (·.val)).getD []
    provider := provider rows
    eager := 2
    positions := rows.map fun _ => 0
    libraries := []
    roots := [] }
  names := st.known.names.values.val.length
  spell := word st.known.names
  file := files
  member := fun _ => callee'
  place := id

theorem scanned (m : Nat) (l) (h : [library][m]? = some l) : List.Forall₂ Spelled (WasmOffers.namesOf l)
    (((WasmReplay.seenOf callee').filter isDefinition).map (·.name)) := by
  match m with
  | 0 =>
    cases h
    rw [show ((WasmReplay.seenOf callee').filter isDefinition).map (·.name) = ["f"] by decide +kernel]
    simpa [WasmOffers.namesOf,library] using spelled_f
  | m+1 => cases h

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

theorem two (f : Nat) (o : Object) (h : (vec [caller,inline]).val[f]? = some o) : Stands (files f) o ∧ Read (files f) o := by
  rw [vec_val] at h
  match f with
  | 0 => cases h; exact ⟨stands_caller,read_caller⟩
  | 1 => cases h; exact ⟨stands_inline,read_inline⟩
  | _+2 => cases h

section
variable {n : bald_wasm_names.names.Names} {lengths ids : alloc.vec.Vec Std.Usize} {rows : alloc.vec.Vec (Slice Std.Usize)} {st0 st1 st2 st3 st4 st5 : state.State}

/-- **Bald loads the member and records all symbols.** -/
theorem loaded (all : offers.number_all unnamed (slice [library]) (.new _) = ok (lengths,n,ids)) (cut : offers.rows (alloc.vec.Vec.deref ids) (alloc.vec.Vec.deref lengths) = ok rows)
    (new_ : state.State.new (vec [caller,inline]) 1#usize (known n) [] = ok st0) (select1 : state.State.select st0 = ok st1)
    (record1 : state.State.record st1 (context (alloc.vec.Vec.deref rows)) = ok (.Ok (),st2)) (load_ : state.State.load st2 0#usize callee = ok st3)
    (select2 : state.State.select st3 = ok st4) (record2 : state.State.record st4 (context (alloc.vec.Vec.deref rows)) = ok (.Ok (),st5)) :
    ∃ file, WasmSteps.Kept has files (fun _ => callee') 2 [library] rows.val st5 [caller,inline,callee] file 3 3 := by
  obtain ⟨made,_,offers_⟩ := WasmOffers.offers_exact WasmNamed.fresh (fun l m => ⟨vec [f_],by simp at m; rw [m]; rfl⟩) all cut
  rw [slice_val] at offers_
  have kept0 := WasmSteps.started (eager := 2) (first := files) (member := fun _ => callee') (lazy := [library]) (rows := rows.val) (has := has) new_ fresh (by simp) two made
    (fun t e => by simp [known] at e; rw [← e]; simp) offers_
  rw [vec_val] at kept0
  obtain ⟨kept1,same1⟩ := kept0.select sets select1
  rw [← same1] at kept1
  have rows_ : (context (alloc.vec.Vec.deref rows)).offers.val = rows.val := by simp [context,alloc.vec.Vec.deref,alloc.vec.Vec.val]
  obtain ⟨kept2,all2⟩ := kept1.record rows_ native_rules (fun m l h => scanned m l h) (by rw [same1]; exact kept0.within) record1
  obtain ⟨file,kept3,same3⟩ := kept2.load stands_callee read_callee load_
  rw [← all2,← same3] at kept3
  have kept3 : WasmSteps.Kept has files (fun _ => callee') 2 [library] rows.val st3 _ file st3.processed.val st3.processed.val := kept3
  obtain ⟨kept4,same4⟩ := kept3.select sets select2
  rw [← same4] at kept4
  obtain ⟨kept5,_⟩ := kept4.record rows_ native_rules (fun m l h => scanned m l h) (by rw [same4]; exact kept3.within) record2
  exact ⟨file,kept5⟩

/-- **So what the replay is given is what the proof of the order asks for.** -/
theorem handed {file} (kept : WasmSteps.Kept has files (fun _ => callee') 2 [library] rows.val st5 [caller,inline,callee] file 3 3) :
    WasmRounds.Handed (setting st5 rows.val) st5.known.names st5.symbols st5.objects.val st5.members.val rows.val where
  objects_ := kept.length_.symm
  names_ := rfl
  rows_ _ := rfl
  member_ _ := rfl
  definitions_ _ := rfl
  positions_ := by simp [setting]
  provider_ _ := rfl
  spell_ _ _ h := word_right h
  file_ := by
    intro m f h
    have h : (st5.members.val[m]?).join.map (·.val) = some f := h
    have holds : WasmActive.Holds st5.members.val f m := by
      cases e : st5.members.val[m]? with
      | none => simp [e] at h
      | some x =>
        cases x with
        | none => simp [e] at h
        | some y => exact ⟨y,e,by simpa [e] using h⟩
    have late := (kept.admitted.member m f holds).1
    show files f = callee'
    clear h holds
    match f, late with
    | 0, late => exact absurd late (by decide)
    | 1, late => exact absurd late (by decide)
    | _+2, _ => rfl

theorem good {file} (kept : WasmSteps.Kept has files (fun _ => callee') 2 [library] rows.val st5 [caller,inline,callee] file 3 3) : (setting st5 rows.val).Good := by
  exact WasmSteps.Kept.replays (g := setting st5 rows.val) kept (handed kept) (fun _ _ => rfl) (fun m l h => scanned m l h) (fun f _ => once f) agree (fun _ _ h => h)

/-- What a file of the link defines, and that it keeps its copy. -/
theorem defined {id e i b : Nat} {sy : WasmLink.Symbol} (h : (setting st5 rows.val).Offered [0,2,1] small.groups id e i sy b) :
    (b,e,i) = (0,0,0) ∧ sy.name = "main" ∨ (b,e,i) = (1,2,0) ∧ sy.name = "f" ∨ (b,e,i) = (2,1,0) ∧ sy.name = "g" := by
  obtain ⟨hb,hs,_,hd,_,_⟩ := h
  have hs : (files e).symbols[i]? = some sy := hs
  match b with
  | 0 =>
    cases hb
    match i with
    | 0 => cases hs; exact .inl ⟨rfl,rfl⟩
    | 1 => cases hs; cases hd
    | _+2 => cases hs
  | 1 =>
    cases hb
    match i with
    | 0 => cases hs; exact .inr (.inl ⟨rfl,rfl⟩)
    | _+1 => cases hs
  | 2 =>
    cases hb
    match i with
    | 0 => cases hs; exact .inr (.inr ⟨rfl,rfl⟩)
    | _+1 => cases hs
  | _+3 => cases hb

theorem chosen_ (z : String) : small.chosen[z]? = if z = "main" then some (0,0) else if z = "f" then some (1,0) else if z = "g" then some (2,0) else none := by
  unfold small
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq,Std.HashMap.getElem?_empty,eq_comm (a := z)]

theorem groups_ (z : String) : small.groups[z]? = if z = "g" then some 2 else none := by
  unfold small
  rw [Std.HashMap.getElem?_insertIfNew]
  simp [eq_comm (a := z)]

/-- **The link is what the replay should find.** -/
theorem found : (setting st5 rows.val).Found small [0,2,1] [2,0,1] [] where
  files := rfl
  once := by decide
  within := by show ∀ f ∈ [0,2,1], f < 3; decide
  eager := by show ∀ f < 2, f ∈ _; decide
  same := by decide
  groups z := by
    rw [groups_]
    show _ = [0,2,1].findIdx? fun f => (files f).comdats.any (·.name == z)
    by_cases c : z = "g"
    · subst c; decide +kernel
    · simp [List.findIdx?_cons,files,caller',callee',inline',file,c,Ne.symm c]
  notes := by simp
  wins := by
    intro id a k _ ch
    have alone : ∀ {f i : Nat} {sy b}, (setting st5 rows.val).Offered [0,2,1] small.groups id f i sy b →
        (setting st5 rows.val).Wins [0,2,1] [2,0,1] [] small.groups id f i := by
      intro f i sy b o
      refine ⟨⟨sy,b,o⟩,fun e i' sy' b' o' ne => (ne ?_).elim,fun _ m => by cases m⟩
      have same_ : sy'.name = sy.name := o'.called.trans o.called.symm
      rcases defined o with ⟨h,x⟩ | ⟨h,x⟩ | ⟨h,x⟩ <;> rcases defined o' with ⟨h',x'⟩ | ⟨h',x'⟩ | ⟨h',x'⟩ <;>
        rw [x,x'] at same_ <;> first | (cases h; cases h'; rfl) | exact absurd same_ (by decide)
    have offer : ∀ {e i b sy}, [0,2,1][b]? = some e → (files e).symbols[i]? = some sy → isGlobal sy = true → isDefinition sy = true →
        sy.name = (setting st5 rows.val).spell id → (∀ z ∈ groupsOf (files e) sy, small.groups[z]? = some b) →
        (setting st5 rows.val).Offered [0,2,1] small.groups id e i sy b := fun a b c d e f => ⟨a,b,c,d,e,f⟩
    rw [chosen_] at ch
    split at ch
    · rename_i z; cases ch
      exact ⟨0,rfl,alone (offer (e := 0) (i := 0) (b := 0) rfl rfl (by decide +kernel) (by decide +kernel) z.symm (by simp only [groups_]; decide +kernel))⟩
    split at ch
    · rename_i z; cases ch
      exact ⟨2,rfl,alone (offer (e := 2) (i := 0) (b := 1) rfl rfl (by decide +kernel) (by decide +kernel) z.symm (by simp only [groups_]; decide +kernel))⟩
    split at ch
    · rename_i z; cases ch
      exact ⟨1,rfl,alone (offer (e := 1) (i := 0) (b := 2) rfl rfl (by decide +kernel) (by decide +kernel) z.symm (by simp only [groups_]; decide +kernel))⟩
    · cases ch
  lacks := by
    intro id e i sy b none_ o
    have called := o.called
    rw [← called,chosen_] at none_
    rcases defined o with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> · rw [h] at none_; simp at none_

/-! ## Arranged -/

/-- What an object of the output is, wherever it is and whatever groups it lost. -/
structure Like (o0 o : Object) : Prop where
  symbols : o.symbols = o0.symbols
  imports : o.imports = o0.imports
  globals : o.globals = o0.globals
  tags : o.tag_imports = o0.tag_imports
  tables : o.tables = o0.tables
  functions : o.functions = o0.functions

theorem like {o0 o1 o : Object} (d : WasmArrange.Decided o0 o1) (a : WasmArrange.Apart o1 o) : Like o0 o := by
  have s := d.1
  unfold WasmGroups.Same at s
  unfold WasmArrange.Apart at a
  constructor <;> rw [a,s]

theorem Like.held {o0 o : Object} (h : Like o0 o) (s : WasmWinner.Symbol) : WasmSelected.heldOf o s = WasmSelected.heldOf o0 s := by
  unfold WasmSelected.heldOf
  rw [h.imports,h.globals,h.tags,h.tables]

theorem held {f i : Nat} {o0 : Object} {s : WasmWinner.Symbol} {sy : WasmLink.Symbol} (ho : [caller,inline,callee][f]? = some o0) (hs : o0.symbols.val[i]? = some s)
    (hy : (files f).symbols[i]? = some sy) : WasmSelected.heldOf o0 s = (files f).held sy := by
  match f with
  | 0 =>
    cases ho
    match i with
    | 0 => cases hy; have := by simpa [caller,object] using hs
           subst this; decide +kernel
    | 1 => cases hy; have := by simpa [caller,object] using hs
           subst this; decide +kernel
    | _+2 => cases hy
  | 1 =>
    cases ho
    match i with
    | 0 => cases hy; have := by simpa [inline,object] using hs
           subst this; decide +kernel
    | _+1 => cases hy
  | 2 =>
    cases ho
    match i with
    | 0 => cases hy; have := by simpa [callee,object] using hs
           subst this; decide +kernel
    | _+1 => cases hy
  | _+3 => cases ho

theorem functions {f : Nat} {o0 : Object} (ho : [caller,inline,callee][f]? = some o0) {s : WasmWinner.Symbol} (m : s ∈ o0.symbols.val) : s.kind = 0#u8 := by
  match f with
  | 0 => cases ho; simp only [caller,object,vec_val,List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl | rfl <;> rfl
  | 1 => cases ho; simp only [inline,object,vec_val,List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl; rfl
  | 2 => cases ho; simp only [callee,object,vec_val,List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl; rfl
  | _+3 => cases ho

theorem typed {os : Slice Object} {r : Std.Usize × Std.Usize} {f : Nat} {o o0 : Object} (ho : [caller,inline,callee][f]? = some o0) (at_ : os.val[r.1.val]? = some o)
    (like_ : Like o0 o) (there : r.2.val < o0.symbols.val.length) : ∃ t, bald_wasm_resolution.link.function_type_index os r = ok (.Ok t) := by
  have os_ := WasmNamed.index_slice.mpr at_
  -- A symbol is an import, or the one function.
  have either_ : ∀ {s : WasmWinner.Symbol}, o0.symbols.val[r.2.val]? = some s → s.kind = 0#u8 → o0.functions.val = [0#u32] →
      s.index.val = o0.imports.val.length ∨ (∃ i, o0.imports.val[s.index.val]? = some i) → ∃ t, bald_wasm_resolution.link.function_type_index os r = ok (.Ok t) := by
    intro s hs k fs which
    have wide : (UScalar.cast .Usize s.index : Std.Usize).val = s.index.val := ParseRun.widened _
    have hs := WasmChosen.index_ok (v := o.symbols) (i := r.2) (x := s) (by rw [like_.symbols]; exact hs)
    have code_ : ∀ {i : Std.Usize}, i.val = s.index.val-o0.imports.val.length → s.index.val = o0.imports.val.length →
        core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) (alloc.vec.Vec.deref o.functions) i = ok (some 0#u32) := by
      intro i e at_
      have : i.val = 0 := by omega
      simp only [core.slice.Slice.get,core.slice.index.Usize.get]
      refine congrArg ok ?_
      show (alloc.vec.Vec.deref o.functions).val[i.val]? = _
      rw [WasmSteps.deref_val,like_.functions,fs,this]; rfl
    by_cases lt : s.index.val < o0.imports.val.length
    · obtain ⟨i,hi⟩ : ∃ i, o0.imports.val[s.index.val]? = some i := ⟨_,List.getElem?_eq_getElem lt⟩
      have hi := WasmChosen.index_ok (v := o.imports) (i := UScalar.cast .Usize s.index) (x := i) (by rw [like_.imports,wide]; exact hi)
      refine ⟨i.ty,?_⟩
      unfold bald_wasm_resolution.link.function_type_index
      refine bind_ok.mpr ⟨o,os_,bind_ok.mpr ⟨s,hs,bind_ok.mpr ⟨false,by simp [k,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not],?_⟩⟩⟩
      refine bind_ok.mpr ⟨_,rfl,?_⟩
      simp only
      rw [ite_eq_left (show UScalar.cast .Usize s.index < alloc.vec.Vec.len o.imports by simpa [like_.imports,wide] using lt)]
      exact bind_ok.mpr ⟨i,hi,rfl⟩
    · have here : s.index.val = o0.imports.val.length := by
        rcases which with h | ⟨_,h⟩
        · exact h
        · exact absurd (List.getElem?_eq_some_iff.mp h).1 lt
      obtain ⟨w,a,b,c⟩ := Straight.minusSize (UScalar.cast .Usize s.index) (alloc.vec.Vec.len o.imports) (by simp [like_.imports,wide]; omega)
      have c : w.val = s.index.val-o0.imports.val.length := by rw [c,wide]; simp [like_.imports]
      refine ⟨0#u32,?_⟩
      unfold bald_wasm_resolution.link.function_type_index
      refine bind_ok.mpr ⟨o,os_,bind_ok.mpr ⟨s,hs,bind_ok.mpr ⟨false,by simp [k,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not],?_⟩⟩⟩
      refine bind_ok.mpr ⟨_,rfl,?_⟩
      simp only
      rw [ite_eq_right (show ¬UScalar.cast .Usize s.index < alloc.vec.Vec.len o.imports by simpa [like_.imports,wide] using lt)]
      exact bind_ok.mpr ⟨w,by first | exact a | exact congrArg ok b,bind_ok.mpr ⟨_,code_ c here,bind_ok.mpr ⟨some 0#u32,by simp [core.option.Option.copied],rfl⟩⟩⟩
  obtain ⟨s,hs⟩ : ∃ s, o0.symbols.val[r.2.val]? = some s := ⟨_,List.getElem?_eq_getElem there⟩
  have k := functions ho (List.mem_of_getElem? hs)
  refine either_ hs k ?_ ?_
  · match f with
    | 0 | 1 | 2 => cases ho; exact vec_val ..
    | _+3 => cases ho
  · generalize r.2.val = i at hs
    match f with
    | 0 =>
      cases ho
      match i with
      | 0 => have := by simpa [caller,object] using hs
             subst this; exact .inl (by simp [caller,object,function])
      | 1 => have := by simpa [caller,object] using hs
             subst this; exact .inr ⟨_,by simp [caller,object,function]; rfl⟩
      | _+2 => simp [caller,object] at hs
    | 1 =>
      cases ho
      match i with
      | 0 => have := by simpa [inline,object] using hs
             subst this; exact .inl (by simp [inline,object,function])
      | _+1 => simp [inline,object] at hs
    | 2 =>
      cases ho
      match i with
      | 0 => have := by simpa [callee,object] using hs
             subst this; exact .inl (by simp [callee,object,function])
      | _+1 => simp [callee,object] at hs
    | _+3 => cases ho

open Classical in
/-- The table of definitions by names. -/
noncomputable def lookup_ (g : WasmReplay.Setting) (tab : Nat → Option WasmWinner.Row) (z : Str) : Option WasmWinner.Row :=
  if h : ∃ id, id < g.names ∧ Spelled z (g.spell id) then tab h.choose else none

theorem lookup_right {g : WasmReplay.Setting} (good : g.Good) {tab id z} (lt : id < g.names) (sp : Spelled z (g.spell id)) : lookup_ g tab z = tab id := by
  have there : ∃ id, id < g.names ∧ Spelled z (g.spell id) := ⟨id,lt,sp⟩
  unfold lookup_
  rw [dite_eq_left_of_eq_true (eq_true there),good.distinct _ _ there.choose_spec.1 lt (there.choose_spec.2.name sp)]

variable {st6 : state.State} {b : Bool} {os : Slice Object} {ins ins' : Slice bald_wasm_symbol_ranks.Insertion}

theorem linked_by (all : offers.number_all unnamed (slice [library]) (.new _) = ok (lengths,n,ids)) (cut : offers.rows (alloc.vec.Vec.deref ids) (alloc.vec.Vec.deref lengths) = ok rows)
    (new_ : state.State.new (vec [caller,inline]) 1#usize (known n) [] = ok st0) (select1 : state.State.select st0 = ok st1)
    (record1 : state.State.record st1 (context (alloc.vec.Vec.deref rows)) = ok (.Ok (),st2)) (load_ : state.State.load st2 0#usize callee = ok st3)
    (select2 : state.State.select st3 = ok st4) (record2 : state.State.record st4 (context (alloc.vec.Vec.deref rows)) = ok (.Ok (),st5))
    (arranged : arrange.arrange st5 order rules = ok (b,st6)) (inserted : arrange.insert (alloc.vec.Vec.deref st6.objects) order.layout ins = ok (os,ins')) :
    ∀ t, st6.known.slots = some t → ∃ look, WasmSelected.Table (setting st5 rows.val) small [0,2,1] [2,0,1] look ∧
      let x := WasmSelected.selected os.val look [2,0,1] [0,2,1]
      x.to 0 1 = (0,0) ∧ x.symbol (x.to 0 1) = some (.item .func 0) := by
  obtain ⟨file,kept⟩ := loaded all cut new_ select1 record1 load_ select2 record2
  have good := good kept
  have handed := handed kept
  have kept' : WasmSteps.Kept has files (setting st5 rows.val).member (setting st5 rows.val).w.eager [library] rows.val st5 [caller,inline,callee]
      (setting st5 rows.val).file 3 3 := WasmSteps.Kept.named (g := setting st5 rows.val) kept handed (fun _ _ => rfl)
  have rows_ := WasmArrange.rows_kept found kept' rfl handed
  have member_ : ∀ {m f}, (setting st5 rows.val).w.member m = some f → 2 ≤ f ∧ f < 3 := fun h => (good.member _ _ h).2
  obtain ⟨_,size_,from_,table_⟩ := WasmArrange.arrange_right (others := []) found sets fresh kept' rfl native_rules (by simp [order]) (by simp [order]) (by show [] = (List.range 3).filter _; decide)
    (fun _ => rfl) (fun m => by
      simp only [order,slice_val,List.map_nil,List.not_mem_nil,false_iff]
      rintro ⟨f,h,no⟩
      have := member_ h
      exact no (by rw [show f = 2 by omega]; decide)) rows_ arranged
  intro t e
  obtain ⟨calls,arr⟩ := table_ t e
  have layout_ : order.layout.val.map (·.val) = [2,0,1] := by simp [order]
  rw [layout_] at arr
  have apart := WasmArrange.insert_exact inserted (by simpa [order,alloc.vec.Vec.deref,alloc.vec.Vec.val] using size_.symm)
  have arr := WasmArrange.Arranged.apart arr apart
  have like_ : ∀ {p : Nat} {o}, os.val[p]? = some o → ∃ f o0, [2,0,1][p]? = some f ∧ [caller,inline,callee][f]? = some o0 ∧ Like o0 o := by
    intro p o ho
    have lt : p < 3 := by
      have := (List.getElem?_eq_some_iff.mp ho).1
      rw [← apart.length_eq,WasmSteps.deref_val,size_] at this
      exact this
    obtain ⟨s,hs⟩ : ∃ s, order.layout.val[p]? = some s := ⟨_,List.getElem?_eq_getElem (by simpa [order] using lt)⟩
    obtain ⟨o0,o1,h0,h1,d⟩ := from_ p s hs
    rcases WasmArrange.Apart.at apart p with ⟨none_,_⟩ | ⟨o1',o',h2,h3,a⟩
    · rw [none_] at ho; cases ho
    · rw [ho] at h3; cases h3
      rw [WasmSteps.deref_val,h1] at h2; cases h2
      refine ⟨s.val,o0,?_,h0,like d a⟩
      rw [← layout_,List.getElem?_map,hs]; rfl
  have spots : ∀ {r : Std.Usize × Std.Usize} {s}, WasmWinner.symbol? os.val (WasmWinner.row r) = some s →
      s.kind = 0#u8 ∧ ∃ t, bald_wasm_resolution.link.function_type_index os r = ok (.Ok t) := by
    intro r s h
    obtain ⟨o,ho,hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,o0,_,h0,l⟩ := like_ ho
    rw [l.symbols] at hs
    exact ⟨functions h0 (List.mem_of_getElem? hs),typed h0 ho l (List.getElem?_eq_some_iff.mp hs).1⟩
  have table := WasmSelected.table_right good found arr (by simp; scalar_tac) (look := lookup_ (setting st5 rows.val) (WasmWinner.winnerOf t)) (notes := []) .nil (by simp) (fun c d s a hc hd _ _ _ => by
    obtain ⟨k,x,hx⟩ := spots hc
    obtain ⟨k',y,hy⟩ := spots hd
    refine ⟨k'.trans k.symm,fun _ => ?_⟩
    obtain ⟨oc,oc_,_⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨od,od_,_⟩ := Option.bind_eq_some_iff.mp hd
    unfold bald_wasm_resolution.link.same_function_type
    refine bind_ok.mpr ⟨oc,WasmNamed.index_slice.mpr oc_,bind_ok.mpr ⟨_,hx,bind_ok.mpr ⟨_,rfl,?_⟩⟩⟩
    refine bind_ok.mpr ⟨od,WasmNamed.index_slice.mpr od_,bind_ok.mpr ⟨_,hy,bind_ok.mpr ⟨_,rfl,?_⟩⟩⟩
    exact bind_ok.mpr ⟨true,rfl,rfl⟩) (fun _ _ lt sp => lookup_right good lt sp)
  have all_ := WasmSelected.selected_right good found arr table (fun p f i o s sy hp _ ho hs hy _ => by
    obtain ⟨f',o0,hp',h0,l⟩ := like_ ho
    rw [hp] at hp'; cases hp'
    rw [l.held]
    exact held h0 (by rw [← l.symbols]; exact hs) hy)
  refine ⟨_,table,?_⟩
  have to_ := all_.2.2.2.2.1 0 1 _ (1,0) rfl (by decide +kernel) (by decide +kernel) (by rw [chosen_]; decide +kernel)
  exact ⟨to_,(congrArg _ to_).trans ((all_.2.1 1 0 _ _ rfl rfl (by decide +kernel)).trans (by decide +kernel))⟩

end

/-- What is left of a run. -/
structure Run where
  rows : alloc.vec.Vec (Slice Std.Usize)
  /-- After the last round, and in the order of the output. -/
  met : state.State
  placed : state.State
  objects : Slice Object

/-- No file refers to its symbols by rank. -/
def nothing : bald_wasm_symbol_ranks.Insertion := ⟨vec [],vec [],vec [],vec [],vec [],none⟩

/-- An error stops here. -/
def done {α : Type} (x : core.result.Result Unit anyhow.Error × α) : Result α := match x.1 with | .Ok _ => ok x.2 | .Err _ => fail .panic

theorem done_ok {α : Type} {x : core.result.Result Unit anyhow.Error × α} {y : α} (h : done x = ok y) : x = (.Ok (),y) := by
  obtain ⟨r,z⟩ := x
  cases r with
  | Ok => cases same h; rfl
  | Err => cases failed h

/-- The steps for this link, one after the other. -/
def whole : Result Run := do
  let (lengths,n,ids) ← offers.number_all unnamed (slice [library]) (.new _)
  let rows ← offers.rows (alloc.vec.Vec.deref ids) (alloc.vec.Vec.deref lengths)
  let st ← state.State.new (vec [caller,inline]) 1#usize (known n) []
  let st ← state.State.select st
  let x ← state.State.record st (context (alloc.vec.Vec.deref rows))
  let st ← done x
  let st ← state.State.load st 0#usize callee
  let st ← state.State.select st
  let x ← state.State.record st (context (alloc.vec.Vec.deref rows))
  let met ← done x
  let (_,placed) ← arrange.arrange met order rules
  let (os,_) ← arrange.insert (alloc.vec.Vec.deref placed.objects) order.layout (slice [nothing,nothing,nothing])
  ok ⟨rows,met,placed,os⟩

/-- Such a run in parts. -/
theorem parts {r : Run} (run : whole = ok r) : ∃ lengths n ids st0 st1 st2 st3 st4 b ins,
    offers.number_all unnamed (slice [library]) (.new _) = ok (lengths,n,ids) ∧ offers.rows (alloc.vec.Vec.deref ids) (alloc.vec.Vec.deref lengths) = ok r.rows ∧
    state.State.new (vec [caller,inline]) 1#usize (known n) [] = ok st0 ∧ state.State.select st0 = ok st1 ∧
    state.State.record st1 (context (alloc.vec.Vec.deref r.rows)) = ok (.Ok (),st2) ∧ state.State.load st2 0#usize callee = ok st3 ∧
    state.State.select st3 = ok st4 ∧ state.State.record st4 (context (alloc.vec.Vec.deref r.rows)) = ok (.Ok (),r.met) ∧
    arrange.arrange r.met order rules = ok (b,r.placed) ∧
    arrange.insert (alloc.vec.Vec.deref r.placed.objects) order.layout (slice [nothing,nothing,nothing]) = ok (r.objects,ins) := by
  unfold whole at run
  obtain ⟨⟨lengths,n,ids⟩,all,run⟩ := bind_ok.mp run
  obtain ⟨rows,cut,run⟩ := bind_ok.mp run
  obtain ⟨st0,new_,run⟩ := bind_ok.mp run
  obtain ⟨st1,select1,run⟩ := bind_ok.mp run
  obtain ⟨x,record1,run⟩ := bind_ok.mp run
  obtain ⟨st2,ok1,run⟩ := bind_ok.mp run
  obtain ⟨st3,load_,run⟩ := bind_ok.mp run
  obtain ⟨st4,select2,run⟩ := bind_ok.mp run
  obtain ⟨y,record2,run⟩ := bind_ok.mp run
  obtain ⟨st5,ok2,run⟩ := bind_ok.mp run
  obtain ⟨⟨b,st6⟩,arranged,run⟩ := bind_ok.mp run
  obtain ⟨⟨os,ins⟩,inserted,run⟩ := bind_ok.mp run
  rw [done_ok ok1] at record1
  rw [done_ok ok2] at record2
  rw [← same run]
  exact ⟨_,_,_,_,_,_,_,_,_,_,all,cut,new_,select1,record1,load_,select2,record2,arranged,inserted⟩

/-- **The call in `main` goes to the member's function,** which is in the first object now. -/
theorem linked {r : Run} (run : whole = ok r) : ∀ t, r.placed.known.slots = some t →
    ∃ look, WasmSelected.Table (setting r.met r.rows.val) small [0,2,1] [2,0,1] look ∧
      let x := WasmSelected.selected r.objects.val look [2,0,1] [0,2,1]
      x.to 0 1 = (0,0) ∧ x.symbol (x.to 0 1) = some (.item .func 0) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,all,cut,new_,select1,record1,load_,select2,record2,arranged,inserted⟩ := parts run
  exact linked_by all cut new_ select1 record1 load_ select2 record2 arranged inserted

/-- Where the table has the name with each number. -/
def places (st : state.State) : Option (List (Option (Nat × Nat))) := st.known.slots.map fun t => t.val.map fun e => e.map fun d => (d.2.1.val,d.2.2.val)

-- There is such a run: `f` has the first number, since its member offers it, and the member's object comes first.
#guard (match whole.match with | .ok r => places r.placed == some [some (0,0),some (1,0),some (2,0)] | _ => false)
#print axioms linked

/-! ## The same link by the rounds -/

/-- The first round loads the member, and the second finds that nothing is left to load. -/
def steps (rows : Slice (Slice Std.Usize)) : Steps Bool arrange.Arrangement Unit where
  reject late os _ := ok (os,late)
  direct late _ := ok (.Ok none,late)
  context _ := ok (context rows)
  choose late k stubs := ok (.Ok (if late then none else some 0#usize),k,true,stubs)
  load late _ _ _ k := ok (.Ok (some callee),k,late)
  widen late _ _ k := ok (false,k,late)
  generate late st := ok (.Ok .Nothing,st,late)
  order late _ := ok (.Ok (some order),late)
  finish late st order := do
    let (_,st) ← arrange.arrange st order rules
    ok (.Ok (),st,late)

theorem native (rows : alloc.vec.Vec (Slice Std.Usize)) : WasmSteps.Native (fun _ => callee') rows.val (steps (alloc.vec.Vec.deref rows)) fun _ => True where
  reject _ h := by cases same h; exact ⟨rfl,trivial⟩
  direct _ _ := trivial
  context _ h := by cases same h; exact ⟨WasmSteps.deref_val _,native_rules⟩
  choose _ h := by cases same h; exact ⟨⟨rfl,rfl,fun m => ⟨m,fun _ _ a => a⟩⟩,trivial⟩
  load _ h := by cases same h; exact ⟨⟨rfl,rfl,fun m => ⟨m,fun _ _ a => a⟩⟩,trivial,fun o e => by cases e; exact ⟨stands_callee,read_callee⟩⟩
  widen _ h := by cases same h; exact ⟨⟨rfl,rfl,fun m => ⟨m,fun _ _ a => a⟩⟩,trivial⟩
  generate _ h := by cases same h; exact ⟨rfl,trivial,fun _ h => by cases h⟩
  order _ h := by cases same h

theorem driven_by {n lengths ids rows} {st0 st : state.State} {late : Bool} (all : offers.number_all unnamed (slice [library]) (.new _) = ok (lengths,n,ids))
    (cut : offers.rows (alloc.vec.Vec.deref ids) (alloc.vec.Vec.deref lengths) = ok rows) (new_ : state.State.new (vec [caller,inline]) 1#usize (known n) [] = ok st0)
    (run : rounds (steps (alloc.vec.Vec.deref rows)) false st0 = ok (.Ok (),st,late)) :
    ∃ (st1 : state.State) (os0 : List Object) (file : Nat → WasmLink.ObjectFile), st1.processed.val = os0.length ∧
      WasmSteps.Kept has files (fun _ => callee') 2 [library] rows.val st1 os0 file os0.length os0.length ∧ ∃ b, arrange.arrange st1 order rules = ok (b,st) := by
  obtain ⟨made,_,offers_⟩ := WasmOffers.offers_exact WasmNamed.fresh (fun l m => ⟨vec [f_],by simp at m; rw [m]; rfl⟩) all cut
  rw [slice_val] at offers_
  have kept0 := WasmSteps.started (eager := 2) (first := files) (member := fun _ => callee') (lazy := [library]) (rows := rows.val) (has := has) new_ fresh (by simp) two made
    (fun t e => by simp [known] at e; rw [← e]; simp) offers_
  obtain ⟨st1,os0,file,_,_,kept,h⟩ := WasmSteps.rounds_right sets (native rows) (fun m l h => scanned m l h) kept0 trivial run
  rcases h with ⟨h,_⟩ | ⟨all_,order_,h,finish_⟩
  · cases same h
  · cases same h
    obtain ⟨⟨b,st2⟩,arranged,finish_⟩ := bind_ok.mp finish_
    cases same finish_
    exact ⟨st1,os0,file,all_,by rw [all_] at kept; exact kept,b,arranged⟩

def in_rounds : Result (alloc.vec.Vec (Slice Std.Usize) × core.result.Result Unit anyhow.Error × state.State) := do
  let (lengths,n,ids) ← offers.number_all unnamed (slice [library]) (.new _)
  let rows ← offers.rows (alloc.vec.Vec.deref ids) (alloc.vec.Vec.deref lengths)
  let st ← state.State.new (vec [caller,inline]) 1#usize (known n) []
  let (r,st,_) ← rounds (steps (alloc.vec.Vec.deref rows)) false st
  ok (rows,r,st)

/-- **The rounds end as `rounds_right` says,** here with an order and nothing left to record. -/
theorem driven {rows} {st : state.State} (run : in_rounds = ok (rows,.Ok (),st)) :
    ∃ (st1 : state.State) (os0 : List Object) (file : Nat → WasmLink.ObjectFile), st1.processed.val = os0.length ∧
      WasmSteps.Kept has files (fun _ => callee') 2 [library] rows.val st1 os0 file os0.length os0.length ∧ ∃ b, arrange.arrange st1 order rules = ok (b,st) := by
  unfold in_rounds at run
  obtain ⟨⟨lengths,n,ids⟩,all,run⟩ := bind_ok.mp run
  obtain ⟨rows,cut,run⟩ := bind_ok.mp run
  obtain ⟨st0,new_,run⟩ := bind_ok.mp run
  obtain ⟨⟨r,st1,late⟩,run_,run⟩ := bind_ok.mp run
  cases same run
  exact driven_by all cut new_ run_

#guard (match in_rounds.match with | .ok (_,.Ok (),st) => places st == some [some (0,0),some (1,0),some (2,0)] | _ => false)
#print axioms driven

/-! ## Theorems that no run above goes through -/

theorem tidy_two : ∀ o ∈ (slice [caller,inline]).val, Tidy o := by
  intro o m
  rw [slice_val] at m
  rcases List.mem_cons.mp m with rfl | m
  · exact stands_caller.tidy
  · cases List.mem_singleton.mp m; exact stands_inline.tidy

/-- The first objects, on their own. -/
theorem first_groups {os s} (run : bald_wasm_resolution.comdat.select_comdats (slice [caller,inline]) (slice [true,true]) (show List Str from []) = ok (os,s)) :
    WasmGroups.Settled [true,true] [caller,inline] os.val [0,1] := by
  have := WasmGroups.groups_right sets run (by simp) tidy_two (fun _ => List.not_mem_nil)
  rwa [slice_val,slice_val] at this

/-- An object that is new is ready to be recorded then. -/
theorem ready {os s o} (run : bald_wasm_resolution.comdat.select_comdats (slice [caller,inline]) (slice [true,true]) (show List Str from []) = ok (os,s))
    (at_ : os.val[1]? = some o) : WasmRounds.Holds inline' o := by
  obtain ⟨_,_,_,h⟩ := WasmRounds.decided (file := files) (objects := [caller,inline]) (p := 0) (f := 1) sets run (by simp) (by simp)
    (by intro i lt; match i with | 0 | 1 => simp | _+2 => simp at lt) (fun f o _ h => two f o (by rw [vec_val]; exact h)) (Nat.zero_le _) (by simpa using at_) (Nat.zero_le _)
    (first_groups run).length
  exact h

/-- The definitions of the link in Bald's order. -/
def definitions : bald_wasm_definitions.definitions.Definitions := .Serial [(f_,(0#usize,0#usize)),(main_,(1#usize,0#usize)),(g_,(2#usize,0#usize))]

/-- The call goes to the definition in the table. -/
theorem followed {r} (run : bald_wasm_resolution.link.resolve (slice [callee,caller,inline]) definitions (1#usize,1#usize) = ok r) : WasmWinner.row r = (0,0) := by
  obtain ⟨s,at_,h⟩ := WasmChosen.resolve_exact lookup run
  rw [slice_val] at at_
  have : s = function f_ 0x10#u32 0#u32 := by simpa [WasmWinner.symbol?,WasmWinner.row,caller,object,eq_comm] using at_
  subst this
  rw [h]
  decide +kernel

/-- A definition that came first takes its name only from a weaker one. -/
theorem noted {d} (run : bald_wasm_resolution.winner.keep_first_definitions (slice [callee,caller,inline]) rules definitions (slice [(0#usize,0#usize)]) = ok d) :
    WasmWinner.Each (WasmWinner.KeepsFirst (slice [callee,caller,inline])) (look definitions) [(0#usize,0#usize)] (look d) := by
  have := WasmWinner.keep_exact run native_rules lookup
  rwa [slice_val] at this

/-- Which symbols the notes of the replay are. -/
theorem noted_first {syms found} (run : bald_wasm_resolution.reorder.first_definitions syms (slice [(0#usize,2#usize)]) = ok found) (r : Std.Usize × Std.Usize) :
    r ∈ found.val ↔ ∃ id, (id,r.1) ∈ [(0#usize,2#usize)] ∧ (WasmFirsts.firstOf (WasmReorder.symsOf syms r.1.val) id.val).map (·.index.val) = some r.2.val := by
  have := WasmFirsts.firsts_right (fun e m => by rw [slice_val] at m; cases List.mem_singleton.mp m; decide) run r
  rwa [slice_val] at this

/-- Where each object goes. -/
theorem moved {v} (run : bald_wasm_resolution.reorder.positions order.layout = ok v) : v.val.map (·.val) = [1,2,0] := by
  obtain ⟨size,all⟩ := WasmPermute.positions_exact (n := 3) run ⟨by simp [order],by simp [order],by simp [order]⟩
  have at_ : ∀ (p s : Nat), [2,0,1][p]? = some s → (v.val.map (·.val))[s]? = some p := by
    intro p s h
    obtain ⟨x,hx,rfl⟩ : ∃ x : Std.Usize, order.layout.val[p]? = some x ∧ x.val = s := by
      match p with
      | 0 | 1 | 2 => cases h; exact ⟨_,by simp [order]; rfl,rfl⟩
      | _+3 => cases h
    obtain ⟨q,a,b⟩ := all p x hx
    simp [a,b]
  refine List.ext_getElem? fun i => ?_
  match i with
  | 0 => exact at_ 1 0 rfl
  | 1 => exact at_ 2 1 rfl
  | 2 => exact at_ 0 2 rfl
  | i+3 => rw [List.getElem?_eq_none (by simp [size])]; rfl

-- They return, too.
#guard (match (bald_wasm_resolution.comdat.select_comdats (slice [caller,inline]) (slice [true,true]) (show List Str from [])).match with | .ok (os,_) => os.val.length == 2 | _ => false)
#guard (match (bald_wasm_resolution.link.resolve (slice [callee,caller,inline]) definitions (1#usize,1#usize)).match with | .ok r => WasmWinner.row r == (0,0) | _ => false)
#guard (match (bald_wasm_resolution.winner.keep_first_definitions (slice [callee,caller,inline]) rules definitions (slice [(0#usize,0#usize)])).match with | .ok d => look d f_ == some (0,0) | _ => false)
#guard (match (bald_wasm_resolution.reorder.positions order.layout).match with | .ok v => v.val.map (·.val) == [1,2,0] | _ => false)
#print axioms first_groups
#print axioms ready
#print axioms followed
#print axioms noted
#print axioms noted_first
#print axioms moved

end WasmSmallLink
