import WasmMadeNames
import WasmAlone

/-! What Bald selects, with the names that it defines itself, is what later stages ask for (`WasmLink.Meaning.Selected.Fits`). -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_gc_roots ParseRun
open WasmChosen (Spelled)
open WasmReplay (Setting isGlobal)
open WasmWinner (Object Row symbol?)
open WasmLink.Meaning (Link Selected Symbol.isLocal)
open WasmSelected (Files Looked selected resolved heldOf)
open WasmMadeNames (In Names Definitions Holds)
namespace WasmFits
set_option linter.unusedSectionVars false
variable {σ : Type} [bald_wasm_gc_roots.Foreign σ] [bald_wasm_gc_roots.Calls σ]

/-- What Bald selected, once it added object `own` for its own names. -/
def whole (os : List Object) (look : Str → Option Row) (order parsed : List Nat) (own : Nat) : Selected :=
  {selected os look order parsed with made := fun r => if r.1 = own then (symbol? os r).map fun s => CoreLink.ofLetters (s.«name».val.map (·.val)) else none}

variable {l : Link} {os : List Object} {look look' : Str → Option Row} {order parsed : List Nat} {os' : List Object} {ys : List WasmWinner.Symbol}

/-- **`Selected.Fits` holds** if the object that Bald added, with the symbols `ys`, has names that nothing defines, and only such as the linker may define (`allowed`).
Left out are links with `--wrap` or shared libraries, and those where files disagree about what a name is. -/
theorem fits (files : Files l (selected os look order parsed)) (looked : Looked l os look (selected os look order parsed))
    (wraps : l.options.wraps = []) (alone : ∀ z : String, l.supplied[z]? = none) (agreed : l.beyond = none)
    -- A name that a file defines has a definition, whatever COMDAT groups drop.
    (every : ∀ f i s, l.symbol? (f,i) = some s → s.kind ≠ .section_ → Symbol.isLocal s = false → s.definition ≠ .undefined → l.chosen[s.name]? ≠ none)
    (old : ∀ k < os.length, os'[k]? = os[k]?) (own : ∀ (k : Nat) y, ys[k]? = some y → symbol? os' (os.length,k) = some y)
    (defined : ∀ z, (∃ (k : Nat) (y : WasmWinner.Symbol), ys[k]? = some y ∧ y.«name» = z ∧ look z = none ∧ look' z = some (os.length,k)) ∨ look' z = look z)
    (allowed : ∀ y ∈ ys, ∀ n, Spelled y.«name» n → l.makes .data n = true)
    -- Bald refuses other references to these names later.
    (data : ∀ f i s, l.symbol? (f,i) = some s → s.kind ≠ .section_ → Symbol.isLocal s = false → l.chosen[s.name]? = none → ∀ y ∈ ys,
      Spelled y.«name» s.name → s.kind = .data) :
    (whole os' look' order parsed os.length).Fits l := by
  obtain ⟨f1,f2,f3,f4,f5,f6⟩ := files
  have means : ∀ z, l.options.means z = z := by intro z; simp [WasmLink.Meaning.Options.means,wraps]
  -- The objects of files are the same as before.
  have at_ : ∀ {f i : Nat}, f < l.files.size → symbol? os' ((selected os look order parsed).object f,i) = symbol? os ((selected os look order parsed).object f,i) ∧
      os'[(selected os look order parsed).object f]? = os[(selected os look order parsed).object f]? := by
    intro f i lt
    have := old _ (looked.1 f lt)
    exact ⟨by unfold symbol?; rw [this],this⟩
  have within : ∀ {f i : Nat} {s}, l.symbol? (f,i) = some s → f < l.files.size := by
    intro f i s h
    obtain ⟨o,ho,_⟩ := Option.bind_eq_some_iff.mp h
    exact (Array.getElem?_eq_some_iff.mp ho).1
  have symbol_ : ∀ {f i : Nat}, f < l.files.size → (whole os' look' order parsed os.length).symbol ((selected os look order parsed).object f,i) =
      (selected os look order parsed).symbol ((selected os look order parsed).object f,i) := by
    intro f i lt
    show (do heldOf (← os'[_]?) (← symbol? os' _)) = (do heldOf (← os[_]?) (← symbol? os _))
    rw [(at_ (i := i) lt).1,(at_ (i := i) lt).2]
  have none_ : ∀ {f i : Nat}, f < l.files.size → (whole os' look' order parsed os.length).made ((selected os look order parsed).object f,i) = none :=
    fun lt => ite_eq_right (Nat.ne_of_lt (looked.1 _ lt))
  -- Where a reference to a name that others see leads.
  have to_ : ∀ {f i : Nat} {s y}, l.symbol? (f,i) = some s → symbol? os ((selected os look order parsed).object f,i) = some y → y.flags.val &&& 3 ≠ 2 →
      (whole os' look' order parsed os.length).to f i = (look' y.«name»).getD ((selected os look order parsed).object f,i) := by
    intro f i s y hs hy loc
    show resolved os' look' ((selected os look order parsed).object f,i) = _
    unfold resolved
    rw [(at_ (within hs)).1,hy]
    exact ite_eq_right loc
  refine ⟨f1,fun f i o' s ho hs kind _ => ?_,fun f i s hs un => ?_,fun f i s hs _ loc => ?_,fun f i s c hs kind loc ch => ?_,fun f i s hs kind loc ch => ?_,agreed,fun f i lt => ?_⟩
  · have lt := (Array.getElem?_eq_some_iff.mp ho).1
    exact (symbol_ lt).trans (f2 f i o' s ho hs kind)
  · exact (symbol_ (within hs)).trans (f3 f i s hs un)
  · have lt := within hs
    obtain ⟨y,hy,flags_⟩ := looked.2.1 f i s hs loc
    show resolved os' look' ((selected os look order parsed).object f,i) = _
    unfold resolved
    rw [(at_ lt).1,hy]
    exact ite_eq_left flags_
  · rw [means] at ch
    obtain ⟨y,hy,sp,flags_,goes,_⟩ := looked.2.2 f i s hs kind loc
    have goes := goes c ch
    have led : (whole os' look' order parsed os.length).to f i = ((selected os look order parsed).object c.1,c.2) := by
      rw [to_ hs hy flags_]
      rcases defined y.«name» with ⟨_,_,_,_,none',_⟩ | e
      · rw [goes] at none'; cases none'
      · rw [e,goes]; rfl
    exact ⟨congrArg Prod.fst led,congrArg _ led,fun _ => led⟩
  · rw [means] at ch ⊢
    obtain ⟨y,hy,sp,flags_,_,nowhere⟩ := looked.2.2 f i s hs kind loc
    rcases defined y.«name» with ⟨k,w,hw,e,_,at_own⟩ | e
    · right
      have led : (whole os' look' order parsed os.length).to f i = (os.length,k) := by rw [to_ hs hy flags_,at_own]; rfl
      have mw := List.mem_of_getElem? hw
      have spw : Spelled w.«name» s.name := by rw [e]; exact sp
      rw [led]
      refine ⟨?_,?_⟩
      · show (if os.length = os.length then _ else none) = _
        rw [ite_eq_left rfl]
        rw [own k w hw]
        exact congrArg some spw.symm
      · rw [data f i s hs kind loc ch w mw spw]
        exact allowed w mw _ spw
    · left
      have led : (whole os' look' order parsed os.length).to f i = ((selected os look order parsed).object f,i) := by
        rw [to_ hs hy flags_,e,nowhere ch (alone _)]; rfl
      rw [led]
      exact ⟨(symbol_ (within hs)).trans (f3 f i s hs (Classical.byContradiction fun d => every f i s hs kind loc d ch)),none_ (within hs)⟩
  · show (Selected.made _ ((selected os look order parsed).object f,i)).isSome = false
    rw [none_ lt]; rfl

/-- A name of Bald's own is one that the linker may define. -/
theorem allowed {active : Aeneas.Std.Slice Bool} {os : Aeneas.Std.Slice Object} {pic shared : Bool} {z : Str} {n : String} (spelled : Spelled z n)
    (pic_ : pic = l.options.movable) (shared_ : shared = (l.options.output matches .library))
    (reads : ∀ (p i : Nat) (o : Object) (c : bald_wasm_object.object.Chunk) z, os.val[p]? = some o → active.val[p]? = some true →
      o.data_names.val[i]? = some z → o.data.val[i]? = some c → c.tls = false → ∃ x, Spelled z x ∧ l.section_ x ≠ [])
    (named : WasmMadeNames.Fixed pic shared z ∨ ∃ s, WasmMadeNames.BoundOf z s ∧ ∃ (p : Nat) (o : Object), os.val[p]? = some o ∧ active.val[p]? = some true ∧ WasmMade.Bounds o s) :
    l.makes .data n = true := by
  rcases named with ⟨s,def_,name_⟩ | ⟨s,bound,p,o,ho,on,i,c,hn,hc,tls,_⟩
  · subst pic_ shared_
    have listed := WasmMade.defines_exact l.options s def_
    have called_ : n = WasmMade.called s := by
      unfold Spelled at spelled
      rw [spelled]
      cases s <;> · cases same name_; decide +kernel
    rw [called_]
    exact WasmMade.fixed_made listed.symm (by cases s <;> decide +kernel)
  · obtain ⟨x,sp,there⟩ := reads p i o c s ho on hn hc tls
    have both := WasmMade.bounds_made there
    have joined : ∀ {a : Str} {t : String}, Spelled a t → z.val = a.val ++ s.val → n = t ++ x := by
      intro a t ha e
      unfold Spelled at spelled ha sp
      rw [spelled,e,ha,sp]
      simp [CoreLink.ofLetters]
    rcases bound with e | e
    · rw [joined (t := "__start_") (by unfold Spelled; decide +kernel) e]; exact both.1
    · rw [joined (t := "__stop_") (by unfold Spelled; decide +kernel) e]; exact both.2

/-- **Selection with Bald's own names.** `files` and `looked` are what `WasmSelected.selected_right` says of the objects and the table before. `reads` is for the
reader of objects, and `every` for files as compilers make them (`WasmSelected.every_right`). `data` stays open. -/
theorem selection_fits {mem left} {table : Definitions → Str → Option Row} (holds : Holds mem left table) {v v' : alloc.vec.Vec Object} {act act' : alloc.vec.Vec Bool} {d d' m retain}
    (files : Files l (selected v.val (table d) order parsed)) (looked : Looked l v.val (table d) (selected v.val (table d) order parsed))
    (wraps : l.options.wraps = []) (alone : ∀ z : String, l.supplied[z]? = none) (agreed : l.beyond = none)
    (every : ∀ f i s, l.symbol? (f,i) = some s → s.kind ≠ .section_ → Symbol.isLocal s = false → s.definition ≠ .undefined → l.chosen[s.name]? ≠ none)
    (reads : ∀ (p i : Nat) (o : Object) (c : bald_wasm_object.object.Chunk) z, v.val[p]? = some o → act.val[p]? = some true →
      o.data_names.val[i]? = some z → o.data.val[i]? = some c → c.tls = false → ∃ x, Spelled z x ∧ l.section_ x ≠ [])
    (names : made.names (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref act) (l.options.movable,l.options.output matches .library) d = ok m)
    (add : made.add m.names (v,act,d) retain = ok (v',d',act')) (keeps : WasmMadeNames.Retains retain)
    -- A reference to one of Bald's names is to data. Bald refuses others later.
    (data : ∀ f i s z, l.symbol? (f,i) = some s → s.kind ≠ .section_ → Symbol.isLocal s = false → l.chosen[s.name]? = none → In mem m.names z → Spelled z s.name → s.kind = .data) :
    (whole v'.val (table d') order parsed v.val.length).Fits l := by
  have at_ : ∀ {α : Type} (w : alloc.vec.Vec α), (alloc.vec.Vec.deref w).val = w.val := fun w => by simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]
  obtain ⟨ys,old,own,named,_,led⟩ := WasmMadeNames.added_exact holds add keeps
  have exactly := WasmMadeNames.made_exact holds names
  refine fits (ys := ys) files looked wraps alone agreed every old own (fun z => ?_) (fun y my n sp => ?_) (fun f i s hs kind loc ch y my sp => data f i s _ hs kind loc ch ((named _).mp ⟨y,my,rfl⟩) sp)
  · rcases led z with ⟨k,y,hy,e,goes⟩ | ⟨_,e⟩
    · exact .inl ⟨k,y,hy,e,((exactly z).mp ((named z).mp ⟨y,List.mem_of_getElem? hy,e⟩)).1,goes⟩
    · exact .inr e
  · exact allowed sp rfl rfl (fun p i o c z ho on => reads p i o c z (by rw [← at_]; exact ho) (by rw [← at_]; exact on)) ((exactly _).mp ((named _).mp ⟨y,my,rfl⟩)).2

section
open WasmReplay.CommandLine (setting Direct Links)
open WasmReplay (seenOf isDefinition)
open bald_wasm_archive_rounds.bald_wasm_resolution

/-- **`Selected.Fits` for links of objects,** and of archives that are taken whole: Bald decides on the COMDAT groups, picks the definitions and adds its own names.
Then its names mean what the claim says.

About the files: they are as compilers make them (`once`, `agree`), and Bald's objects are what the reader of objects makes of them (`stands`, `held`, `reads`).
Not here: links with other archives, with bitcode (`native`), `--wrap`, shared or stub libraries, those where files disagree about a name (`agreed`, and `run`, which
stops at such a function), and those with so many symbols that Bald shares the work between threads. -/
theorem objects_fit {files : List WasmLink.ObjectFile} {needs : List String} {inputs : List WasmLink.Input} (direct : Direct inputs files) (links : Links inputs needs l)
    (once : ∀ f ∈ files, ((seenOf f).filter isDefinition).Pairwise (·.name ≠ ·.name))
    (agree : ∀ e f, e < files.length → f < files.length → e ≠ f → WasmReplay.Agree (files.getD e default) (files.getD f default))
    (wraps : l.options.wraps = []) (alone : ∀ z : String, l.supplied[z]? = none) (agreed : l.beyond = none)
    {mem left has selected selected' retain} {table : Definitions → Str → Option Row} (holds : Holds mem left table) (meets : WasmDirect.Meets table) (sets : WasmGroups.Sets has)
    (keeps : WasmMadeNames.Retains retain) {os0 : Aeneas.Std.Slice Object} {v v' : alloc.vec.Vec Object} {act act' : alloc.vec.Vec Bool} {rules d d1 d' m}
    (fresh : ∀ z, ¬has selected z) (native : WasmWinner.Native rules) (empty : ∀ z, table d z = none)
    (size : os0.val.length = files.length) (size' : act.val.length = files.length) (active : ∀ b ∈ act.val, b = true)
    (select : comdat.select_comdats os0 (alloc.vec.Vec.deref act) selected = ok (alloc.vec.Vec.deref v,selected'))
    (run : winner.ordinary_definitions (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref act) rules d = ok (some (),d1))
    (names : made.names (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref act) (l.options.movable,l.options.output matches .library) d1 = ok m)
    (add : made.add m.names (v,act,d1) retain = ok (v',d',act'))
    (stands : ∀ (f : Nat) o, os0.val[f]? = some o → WasmChosen.Stands (files.getD f default) o ∧ WasmChosen.Read (files.getD f default) o)
    (held : ∀ (f i : Nat) o s sy, os0.val[f]? = some o → o.symbols.val[i]? = some s → (files.getD f default).symbols[i]? = some sy →
      sy.kind ≠ .section_ ∨ sy.definition = .undefined → WasmSelected.heldOf o s = (files.getD f default).held sy)
    (reads : ∀ (p i : Nat) (o : Object) (c : bald_wasm_object.object.Chunk) z, v.val[p]? = some o → act.val[p]? = some true →
      o.data_names.val[i]? = some z → o.data.val[i]? = some c → c.tls = false → ∃ x, Spelled z x ∧ l.section_ x ≠ [])
    (data : ∀ f i s z, l.symbol? (f,i) = some s → s.kind ≠ .section_ → Symbol.isLocal s = false → l.chosen[s.name]? = none → In mem m.names z → Spelled z s.name → s.kind = .data) :
    (whole v'.val (table d') (List.range files.length) (List.range files.length) files.length).Fits l := by
  have at_ : ∀ {α : Type} (w : alloc.vec.Vec α), (alloc.vec.Vec.deref w).val = w.val := fun w => by simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]
  obtain ⟨files_,looked⟩ := WasmAlone.link_right direct links once agree sets fresh select run native meets empty size (by rw [at_]; exact size') (by rw [at_]; exact active) stands held
  rw [at_] at files_ looked
  have good := WasmReplay.CommandLine.good (needs := needs) once agree
  have found := WasmReplay.CommandLine.found once agree direct links
  have long : v.val.length = files.length := by
    have := (WasmGroups.groups_right sets select ((by rw [at_]; exact size' : (alloc.vec.Vec.deref act).val.length = _).trans size.symm) (fun o m => by
      obtain ⟨f,h⟩ := List.mem_iff_getElem?.mp m
      exact (stands f o h).1.tidy) fresh).length
    rw [at_] at this
    exact this.trans size
  have := selection_fits holds files_ looked wraps alone agreed (fun f i s hs kind loc def_ => WasmSelected.every_right good found alone (fun f lt i s hi seen def_ y hy z hz => by
    have lt : f < files.length := lt
    exact WasmSelected.one_group (stands f _ (List.getElem?_eq_getElem (by rw [size]; exact lt))).1 hi seen def_ hy hz) hs kind loc def_) reads names add keeps data
  rwa [long] at this
end

#print axioms fits
#print axioms allowed
#print axioms selection_fits
#print axioms objects_fit
end WasmFits
