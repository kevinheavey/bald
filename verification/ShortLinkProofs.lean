import ShortFixedProofs

/-! **A whole link.** The file that a linker writes for some inputs is a correct program in the sense of the short description, if the detailed description
holds for it and the checker finds nothing unusual. -/
namespace Short
open Std
open SystemLink (View Key Place Resolved Choosing Linkage Global Options)
open SystemLink.Meaning
open Relr

variable [Tag]
variable {x : Inputs} {ch : Choosing} {es : List SystemLink.Entered}

omit [Tag] in
/-- Without LLD's rules for libraries, no library goes away, and without libraries no storage does. -/
theorem trim_plain {inputs : List SystemLink.Input} {fate last : SystemLink.Fate} {index : HashMap String Nat} {atoms : List SystemLink.Atom} (order : fate.options.lazy = false)
    (alone : fate.link.source.libraries = #[]) (ok : SystemLink.trim inputs fate index = .ok (last,atoms)) : last = fate := by
  unfold SystemLink.trim at ok
  obtain ⟨first,_,ok⟩ := CoreLink.bind_ok.mp ok
  have none_ : fate.release inputs first = none := by
    unfold SystemLink.Fate.release
    rw [order,Bool.and_false]
    rfl
  have kept : fate.lend first = none := by simp [SystemLink.Fate.lend,SystemLink.Fate.lent,alone]
  rw [none_,kept] at ok
  cases ok
  rfl

omit [Tag] in
/-- The options, names and sections of a plan are those of the two stages that decide what the program is. -/
theorem prepare_plain {o : Options} {inputs : List SystemLink.Input} {y : SystemLink.Image} (ok : SystemLink.prepare o inputs = .ok y) :
    ∃ fate index last atoms, SystemLink.settleNames o inputs = .ok (fate,index) ∧ SystemLink.trim inputs fate index = .ok (last,atoms) ∧
      y.plan.options = last.options ∧ y.plan.link = last.link ∧ y.plan.atoms = atoms.toArray := by
  unfold SystemLink.prepare at ok
  obtain ⟨⟨fate,index⟩,one,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨⟨last,atoms⟩,two,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨p,three,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨z,four,ok⟩ := CoreLink.bind_ok.mp ok
  have same : z = y := by
    dsimp only at ok
    split at ok
    · split at ok
      · cases ok
      · cases ok; rfl
    · cases ok; rfl
  subst same
  obtain ⟨a,b,d⟩ := SystemLink.Plan.scan_same three
  rw [SystemLink.Image.build_plan four]
  exact ⟨_,_,_,_,one,two,a,b,d⟩

omit [Tag] in
/-- Each section knows its number in its file, also one with COMMON storage. -/
theorem sections_index {r : Resolved} (files : r.files.size = x.size) (same : ∀ i < x.size, SameObject x[i]! r.files[i]!) (f n : Nat)
    (alloc : ((Linkage.allocate r).files[f]!.sections[n]!).alloc = true) : ((Linkage.allocate r).files[f]!.sections[n]!).index = n := by
  by_cases hf : f < x.size
  · have e : (Linkage.allocate r).files[f]! = r.files[f]! := by
      rw [getElem!_def,getElem!_def,(Linkage.allocate_stored r).files f (by omega)]
    rw [e] at alloc ⊢
    obtain ⟨size,each⟩ := (same f hf).sections
    by_cases hn : n < x[f]!.sections.size
    · exact (each n _ (Array.getElem?_eq_getElem hn)).index
    · rw [getElem!_neg r.files[f]!.sections n (by omega)] at alloc
      cases alloc
  · rcases allocate_added r with e | ⟨last,ks,added⟩
    · rw [e,getElem!_neg r.files f (by omega)] at alloc
      rw [default_alloc] at alloc
      cases alloc
    · by_cases at_ : f = r.files.size
      · have e : (Linkage.allocate r).files[f]! = last := by rw [added.files,at_]; exact push_new
        rw [e] at alloc ⊢
        by_cases hn : n < last.sections.size
        · cases n with
          | zero =>
            rw [getElem!_def,added.filled.first.1] at alloc
            cases alloc
          | succ i =>
            have lt : i < ks.length := by have := added.filled.sizes.1; omega
            obtain ⟨_,_,_,_,_,_,_,here⟩ := (added.filled.each i _ (List.getElem?_eq_getElem lt)).2.row
            rw [getElem!_def,here]
        · rw [getElem!_neg last.sections n hn] at alloc
          cases alloc
      · rw [getElem!_neg (Linkage.allocate r).files f (by rw [added.files]; simp; omega),default_alloc] at alloc
        cases alloc

/-- The files that the link leaves out of COMDAT groups. -/
theorem lost_same (like : Like x es) {base : CoreLink.Summary SystemLink.Claim} {needs : List CoreLink.Demand} (h : ch.History base needs es) :
    ch.dropped.size = x.size ∧ ∀ f < x.size, ∀ n, ch.dropped[f]!.contains n = dropped x f n := by
  have shape : (es.filterMap SystemLink.Entered.object?).map (·.2.2) = es.map fun e => match e with | .object _ _ d => d | _ => {} := by
    have all : ∀ e ∈ es, ∃ f d, e = .object f f d := by
      intro e me
      obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem me
      obtain ⟨f,lost,at_,_⟩ := like.each i (by have := like.size; omega)
      rw [List.getElem?_eq_getElem lt] at at_
      exact ⟨f,lost,Option.some.inj at_⟩
    clear h like
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨f,d,rfl⟩ := all e List.mem_cons_self
      simp only [List.filterMap_cons,SystemLink.Entered.object?,List.map_cons]
      rw [ih fun e me => all e (List.mem_cons_of_mem _ me)]
  have eq := h.dropped.trans shape
  constructor
  · rw [← Array.length_toList,eq,List.length_map,like.size]
  · intro f hf n
    obtain ⟨g,lost,at_,_,gone⟩ := like.each f hf
    rw [← gone n]
    congr 1
    rw [← Array.getElem!_toList,eq,getElem!_def,List.getElem?_map,at_]
    rfl

omit [Tag] in
/-- COMMON storage is for variables of some alignment. -/
theorem common_data {c : Case} (titled : c.titled = true) (small : x.size ≤ c.link.source.files.size) (same : ∀ f < x.size, SameObject x[f]! c.link.source.files[f]!) :
    ∀ p < x.size, ∀ j < x[p]!.symbols.size, x[p]!.symbols[j]!.bind ≠ 0 → x[p]!.symbols[j]!.common = true → x[p]!.symbols[j]!.kind = 1 ∧ x[p]!.symbols[j]!.value ≠ 0 := by
  intro p hp j hj global is
  have row : x[p]!.symbols[j]? = some x[p]!.symbols[j]! := by rw [getElem!_pos x[p]!.symbols j hj]; exact Array.getElem?_eq_getElem hj
  have jne : j ≠ 0 := by
    rintro rfl
    exact global ((same p hp).first _ row).1
  obtain ⟨_,_,k,_,place⟩ := (same p hp).symbols j _ row jne
  have value := ((same p hp).values j _ row jne).1
  have hp' := Nat.lt_of_lt_of_le hp small
  have hj' : j < c.link.source.files[p]!.symbols.size := by rw [(same p hp).count]; exact hj
  have mine := Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp titled c.link.source.files[p]! (by rw [getElem!_pos _ p hp']; exact Array.getElem_mem hp'))
    c.link.source.files[p]!.symbols[j]! (by rw [getElem!_pos c.link.source.files[p]!.symbols j hj']; exact Array.getElem_mem hj')
  have loc : c.link.source.files[p]!.symbols[j]!.location = .common := by
    rcases place with ⟨_,_,no,_⟩ | ⟨l,_⟩ | ⟨_,_,no,_⟩ | ⟨_,_,no,_⟩
    · rw [is] at no; cases no
    · exact l
    · rw [is] at no; cases no
    · rw [is] at no; cases no
  simp only [Bool.and_eq_true] at mine
  have := mine.1
  rw [loc] at this
  simp only [bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at this
  rw [← k,← value]
  exact this

omit [Tag] in
theorem allocate_index (r : Resolved) : (Linkage.allocate r).index = r.index := by
  unfold Linkage.allocate
  simp only [Id.run_bind]
  split <;> rfl

/-- What the short description's request says is what the options say. The program asks for no executable stack. -/
structure Agreed (o : Options) (r : Request) : Prop where
  moves : r.moves = (o.kind != .exec)
  index : r.index = true → o.frameHeader = true
  entry : r.entry = ascii (o.entry.getD "_start")
  stack : o.execStack = false
  /-- A second strong definition of a name is an error. -/
  once : o.multiple = false

/-- The places that the checker found, at which the file meets the detailed description, and nothing unusual there. -/
structure Passed (p : Selection) (b : ByteArray) (extra : List SystemLink.Meaning.Section) (w : Places) (f : File) : Prop where
  allowed : p.allows extra = true
  opened : File.open b w.startup = .ok f
  right : ∀ t ∈ Case.conditions ⟨p.grown extra,w,f⟩, t.2 = true
  usual : Case.unusual ⟨p.grown extra,w,f⟩ = []
  /-- The program needs no loader. -/
  alone : Case.loaded ⟨p.grown extra,w,f⟩ = false

/-- **The detailed description of a linked program implies the short one**: for any inputs, from the choice of the files on. The short one refuses
two definitions of a name, even as the same number (`v=5`). -/
theorem links {o : Options} (simple : Simple o) {asked : List Name} (names : ∀ n : String, SystemLink.letters n ∈ asked ↔ n ∈ (SystemLink.request o).wanted) {gs : List Group}
    {inputs : List SystemLink.Input} (same : Choosing.Pairs SameInput gs inputs) (once : SystemLink.single o inputs = true) {fate last : SystemLink.Fate} {number : HashMap String Nat} {atoms_ : List SystemLink.Atom}
    (settled_ : SystemLink.settleNames o inputs = .ok (fate,number)) (trimmed : SystemLink.trim inputs fate number = .ok (last,atoms_))
    {p : Selection} (plan : p.options = last.options ∧ p.link = last.link ∧ p.atoms = atoms_.toArray)
    (named : ∀ f < (select #[] asked gs).size, f < p.link.source.files.size → Tag.tag (select #[] asked gs)[f]! p.link.source.files[f]! →
      (select #[] asked gs)[f]!.member = false → p.named.contains f = true)
    {b : ByteArray} {extra : List SystemLink.Meaning.Section} {w : Places} {f : File} (found : Passed p b extra w f)
    {r : Request} (ask : Agreed o r) : Links (select #[] asked gs) b r := by
  obtain ⟨ch,es,sections,res,h,numbered,like,tagged,size,made,table,files,dropped_,names_,globals,titles,⟨loader,opts⟩,indexes,many,libs⟩ := settled simple names same once settled_
  cases trim_plain (by rw [opts]; exact simple.order) (by rw [made]; exact (Linkage.allocate_stored res).libraries.trans libs) trimmed
  generalize select #[] asked gs = x at *
  have objects := fun i hi => (tagged i hi).toSameObject
  let c : Case := ⟨p.grown extra,w,f⟩
  have link_ : c.link = Linkage.make res := plan.2.1.trans made
  have options_ : c.options = {o with interp := loader} := plan.1.trans opts
  have source : c.link.source = Linkage.allocate res := by rw [link_]; rfl
  have script : (SystemLink.request o).base.offers = #[] := by
    simp [SystemLink.Request.base,SystemLink.Request.assigned_none (q := SystemLink.request o) simple.script]
  have stored := Linkage.allocate_stored res
  have small : x.size ≤ c.link.source.files.size := by
    rw [source]
    rcases allocate_added res with e | ⟨last,ks,added⟩
    · rw [e,files,size]; exact Nat.le_refl _
    · rw [added.files,Array.size_push,files,size]; exact Nat.le_succ _
  have file_ : ∀ f < x.size, c.link.source.files[f]! = ch.files[f]! := by
    intro f lt
    rw [source,getElem!_def,getElem!_def,stored.files f (by rw [files]; omega),files]
  have objects_ : ∀ f < x.size, SameObject x[f]! c.link.source.files[f]! := fun f lt => by rw [file_ f lt]; exact objects f lt
  have single : Single x := single_of like h script (many.trans ask.once) fun p hp => ⟨_,objects p hp⟩
  -- What the checker found.
  have cond : ∀ {n : String} {v : Bool}, (n,v) ∈ c.conditions → v = true := fun mem => found.right _ mem
  have loaded := found.alone
  have which : c.view.kind = o.fileType ((c.view.segments.filter (·.kind == 1)).map (·.vaddr)) := by
    have := cond (n := "dynamic section") (v := c.directory) (by simp [Case.conditions])
    unfold Case.directory at this
    rw [options_] at this
    simp only [Bool.and_eq_true] at this
    exact beq_iff_eq.mp this.1.1.1
  have kind : c.view.kind = 2 ∨ c.view.kind = 3 := by rw [which]; unfold Options.fileType; split <;> simp
  obtain ⟨usual,alone_⟩ := usual_all found.usual
  have usual : ∀ t ∈ c.ordinary, t.2 = true := usual
  have alone_ := alone_ loaded (by rw [options_]; exact simple.strict)
  have rest : ∀ {n : String} {v : Bool}, (n,v) ∈ c.alone → v = true := fun mem => alone_ _ mem
  have titled : c.titled = true := rest (n := "names") (by simp [Case.alone])
  have typed : c.typed = true := rest (n := "types") (by simp [Case.alone])
  have data := common_data titled small objects_
  -- The names.
  have sup := supplied_names like h script numbered (o := o) titled size objects small file_ titles
  have joined_ : Joined x c ch (storageOf c.link x.size) := joined h script numbered like simple files size objects names_ globals sup link_ (by rw [show c.plan.options = c.options from rfl,options_])
  have sizes := sized_storage like h script fun p hp j hj a b => (data p hp j hj a b).2
  obtain ⟨log,noted,_⟩ := collected like h numbered (SystemLink.request o) (SystemLink.Request.assigned_none (q := SystemLink.request o) simple.script)
  have row : ∀ (k : Nat) (g : Global), res.globals[k]? = some g → ∃ g0, ((SystemLink.request o).collect ch).globals[k]? = some g0 ∧ g = after o sections g0 := by
    intro k g at_
    rw [globals,Array.getElem?_map] at at_
    obtain ⟨g0,a,b⟩ := Option.map_eq_some_iff.mp at_
    exact ⟨g0,a,b.symm⟩
  have unique : ∀ (k k' : Nat) (g g' : Global), res.globals[k]? = some g → res.globals[k']? = some g' → g.name = g'.name → k = k' := by
    intro k k' g g' _ _ e
    obtain ⟨g0,a,rfl⟩ := row k g ‹_›
    obtain ⟨g0',a',rfl⟩ := row k' g' ‹_›
    rw [after_name,after_name] at e
    have one := (noted.index g0.name k).mpr ⟨g0,a,rfl⟩
    have two := (noted.index g0.name k').mpr ⟨g0',a',e.symm⟩
    exact Option.some.inj (one.symm.trans two)
  have rows : ∀ (k : Nat) (g : Global) (n a : Nat), res.globals[k]? = some g → g.owner = .common n a →
      n = (commonSize x (SystemLink.letters g.name)).1 ∧ a = max 1 (commonSize x (SystemLink.letters g.name)).2 := by
    intro k g n a _ own
    obtain ⟨g0,at_,rfl⟩ := row k g ‹_›
    rcases after_kinds o sections g0 with e | e
    · rw [e] at own; cases own
    · rw [e] at own
      rw [after_name]
      exact sizes g0.name n a g0.weak (by rw [← (noted.marks at_).1,own])
  -- A name keeps its number.
  have kept : ∀ (k : Nat) (g : Global), c.link.source.globals[k]? = some g → ∃ g0, ((SystemLink.request o).collect ch).globals[k]? = some g0 ∧ g.name = g0.name ∧
      (g.owner = (after o sections g0).owner ∨ ∃ n a, (after o sections g0).owner = .common n a) := by
    intro k g at_
    have lt : k < res.globals.size := by
      rw [← stored.size,← source]
      exact (Array.getElem?_eq_some_iff.mp at_).1
    have here := Array.getElem?_eq_getElem lt
    generalize res.globals[k] = g1 at here
    obtain ⟨g0,a,rfl⟩ := row k g1 here
    rw [source] at at_
    by_cases com : ∃ n a, (after o sections g0).owner = .common n a
    · obtain ⟨n,a',com'⟩ := com
      obtain ⟨i,b',_⟩ := stored.own k _ n a' here com'
      rw [b'] at at_
      cases at_
      exact ⟨g0,a,after_name .., .inr ⟨n,a',com'⟩⟩
    · rw [stored.same k _ here fun n a e => com ⟨n,a,e⟩] at at_
      cases at_
      exact ⟨g0,a,after_name .., .inl rfl⟩
  -- The sections.
  have index : ∀ f n, SystemLink.Live.candidate c.link.source f n = true → (SystemLink.Live.at' c.link.source f n).index = n := by
    intro f n cand
    unfold SystemLink.Live.candidate at cand
    simp only [Bool.and_eq_true] at cand
    rw [source] at cand ⊢
    exact sections_index (by rw [files,size]) (fun i hi => by rw [files]; exact objects i hi) f n cand.1.1
  have atoms := plan_atoms (source := c.link.source) trimmed (by rw [opts]; exact simple.machine) table (by rw [show c.link = fate.link from plan.2.1]) index
  replace atoms : ∀ a ∈ p.atoms, _ := fun a ma => atoms a (by rw [plan.2.2] at ma; simpa using ma)
  have taken := taken_grown found.allowed index atoms
  obtain ⟨lost,gone⟩ := lost_same like h
  obtain ⟨src,behind⟩ := sources (c := c) link_ (by rw [files,size]) (fun i hi => by rw [files]; exact objects i hi) (fun f hf n => by rw [dropped_]; exact gone f hf n)
    (by rw [dropped_,files,lost,size]) rows unique (fun i hi => taken _ (by rw [getElem!_pos c.program.atoms i hi]; exact Array.getElem_mem hi)) typed
  have def_ := defined like h script numbered joined_ sizes src (fun p hp j hj a b => (data p hp j hj a b).1) behind
  -- The file.
  have counted : c.started = true := rest (n := "startup") (by simp [Case.alone])
  have movable : c.movable = true := rest (n := "moves") (by simp [Case.alone])
  have low : c.low = true := rest (n := "addresses") (by simp [Case.alone])
  have fillable : c.fillable = true := by
    have := cond (n := "written words") (v := c.fillable && c.bindable && c.counted && c.answerable) (by simp [Case.conditions])
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1
  have headers_ : c.headers = true := (Bool.and_eq_true_iff.mp (cond (n := "program headers") (v := c.headers && c.stepped) (by simp [Case.conditions]))).1
  have requests : c.requests = true := (Bool.and_eq_true_iff.mp (cond (n := "dynamic symbols") (v := c.requests && c.versioned) (by simp [Case.conditions]))).1
  obtain ⟨alone,bytes⟩ := alone_of (c := c) found.opened loaded kind (cond (n := "pages") (by simp [Case.conditions])) headers_
    (cond (n := "startup relocations") (by simp [Case.conditions])) fillable requests
    low counted movable def_.alone (by rw [options_]; exact simple.script)
  have still := alone 0 fit_zero
  obtain ⟨calm,once_,tidy⟩ := usual_file still found.usual
  have checked : Checked c := {
    alone, movable, bounds := bounded low, calm, once := once_, tidy, titled
    sections := cond (n := "sections") (by simp [Case.conditions])
    listed := cond (n := "addresses") (by simp [Case.conditions])
    apart := cond (n := "overlaps") (by simp [Case.conditions])
    required := cond (n := "kept sections") (by simp [Case.conditions])
    enters := cond (n := "entry point") (by simp [Case.conditions])
    constructors := cond (n := "constructors") (by simp [Case.conditions])
    routines := cond (n := "startup routines") (by simp [Case.conditions])
    ranges := cond (n := "section ranges") (by simp [Case.conditions])
    edges := cond (n := "names of the linker") (by simp [Case.conditions])
    slots := cond (n := "GOT words") (by simp [Case.conditions])
    unwinds := cond (n := "unwinding") (by simp [Case.conditions])
    guarded := cond (n := "protection") (by simp [Case.conditions])
    headers := headers_
    pages := cond (n := "pages") (by simp [Case.conditions])
    entered := rest (n := "entry") (by simp [Case.alone])
    stems := usual ("joined",c.stems) (by simp [Case.ordinary])
    referring := rest (n := "references") (by simp [Case.alone])
    recording := rest (n := "records") (by simp [Case.alone])
    replacing := rest (n := "replaced code") (by simp [Case.alone])
    requested := rest (n := "resolvers") (by simp [Case.alone])
    entries := rest (n := "indirect functions") (by simp [Case.alone])
    flat := rest (n := "constants") (by simp [Case.alone])
    complete := rest (n := "complete") (by simp [Case.alone])
    lined := rest (n := "tables") (by simp [Case.alone])
    paired := rest (n := "ends of tables") (by simp [Case.alone])
    untouched := rest (n := "untouched") (by simp [Case.alone])
    marked := rest (n := "marked") (by simp [Case.alone]) }
  have requested : Requested x c (storageOf c.link x.size) r := {
    members := fun i hi own => named _ (src.own i hi own).1 (Nat.lt_of_lt_of_le (src.own i hi own).1 small)
      (by rw [show p.link.source.files[_]! = _ from file_ _ (src.own i hi own).1]; exact (tagged _ (src.own i hi own).1).tag)
    index := fun e => by rw [options_]; exact ask.index e
    entry := by rw [options_]; exact ask.entry
    asks := fun e => by rw [options_] at e; exact absurd e (by rw [ask.stack]; exact Bool.false_ne_true)
    silent := by
      intro silent
      unfold Case.silent at silent
      rw [Array.any_eq_true] at silent
      obtain ⟨f,hf,is⟩ := silent
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at is
      rw [← getElem!_pos c.link.source.files f hf] at is
      have lt : f < x.size := by
        apply Classical.byContradiction
        intro no
        rw [src.others f hf (by omega)] at is
        exact absurd is.1 (by rw [show "<common>".startsWith "<" = true from String.startsWith_string_iff.mpr ⟨"common>".toList,rfl⟩]; decide)
      refine ⟨f,lt,fun s hs e => ?_⟩
      have here := (src.at_ (q := (f,s)) lt hs).name
      rw [e] at here
      have count := (objects_ f lt).sections.1
      have none_ := is.2
      rw [Array.any_eq_false] at none_
      have := none_ s (by omega)
      rw [← getElem!_pos c.link.source.files[f]!.sections s (by omega)] at this
      exact this (by simpa using SystemLink.letters_injective here)
    begins := by
      intro n k g m off at_ place
      rw [source,allocate_index,indexes] at at_
      obtain ⟨g0,here,called⟩ := (noted.index n k).mp at_
      -- Some file defines the name.
      obtain ⟨q,i,wins,name⟩ : ∃ q i, Wins x q i ∧ x[q]!.symbols[i]!.name = SystemLink.letters n := by
        have lt : k < c.link.source.globals.size := by
          rw [source,stored.size,globals,Array.size_map]
          exact (Array.getElem?_eq_some_iff.mp here).1
        obtain ⟨g0',here',_,own⟩ := kept k _ (Array.getElem?_eq_getElem lt)
        cases here.symm.trans here'
        have place : c.link.place k = .inside g m off := place
        unfold Linkage.place at place
        rw [show c.link.isGlobal k = true by simpa [Linkage.isGlobal] using lt,ite_eq_left rfl,getElem!_pos c.link.source.globals k lt] at place
        have owns := owner_same like h script numbered n
        rw [← called,← (noted.marks here).1] at owns
        rcases after_kinds o sections g0 with e | e
        · rw [e] at own
          rcases own with own | ⟨_,_,own⟩
          · rw [own] at place; cases place
          · cases own
        · rw [e] at own
          cases e' : g0.owner with
          | undefined =>
            rw [e'] at own
            rcases own with own | ⟨_,_,own⟩
            · have nothing : c.link.definition k = none := by
                unfold Linkage.definition
                rw [show c.link.isGlobal k = true by simpa [Linkage.isGlobal] using lt,ite_eq_left rfl,getElem!_pos c.link.source.globals k lt,own]
              rw [own,nothing] at place
              cases place
            · cases own
          | regular p j => rw [e'] at owns; exact ⟨p,j,owns.1,by rw [← called]; exact owns.2.1⟩
          | common a b => rw [e'] at owns; obtain ⟨p,j,wins,name,_⟩ := owns; exact ⟨p,j,wins,by rw [← called]; exact name⟩
          | shared => rw [e'] at owns; exact owns.elim
          | layout => rw [e'] at owns; exact owns.elim
      -- Its symbol has the number of the name.
      have strong := wins.2.2.1
      have global : x[q]!.symbols[i]!.bind ≠ 0 := by
        intro z
        have there : x[q]!.symbols[i]? = some x[q]!.symbols[i]! := by rw [getElem!_pos x[q]!.symbols i wins.2.1]; exact Array.getElem?_eq_getElem wins.2.1
        have quiet : x[q]!.symbols[i]!.same = none := by
          by_cases zero : i = 0
          · subst zero; exact ((src.objects q wins.1).first _ there).2.1
          · exact ((src.objects q wins.1).symbols i _ there zero).2.2.2.1
        apply strong
        unfold strength
        rw [quiet]
        simp [z]
      have ne : i ≠ 0 := by
        rintro rfl
        exact global ((src.objects q wins.1).first _ (by rw [getElem!_pos x[q]!.symbols 0 wins.2.1]; exact Array.getElem?_eq_getElem wins.2.1)).1
      obtain ⟨is,name',_⟩ := joined_.global q wins.1 i wins.2.1 ne global
      have number : c.link.key q i = k := by
        have lt : c.link.key q i < c.link.source.globals.size := by simpa [Linkage.isGlobal] using is
        rw [getElem!_pos c.link.source.globals _ lt] at name'
        obtain ⟨g1,there,e,_⟩ := kept _ _ (Array.getElem?_eq_getElem lt)
        have same := SystemLink.letters_injective (name'.trans name)
        have one := (noted.index n _).mpr ⟨g1,there,e.symm.trans same⟩
        exact Option.some.inj (one.symm.trans at_)
      have use : Usable x q i := ⟨⟨wins.1,wins.2.1,ne⟩,fun z => absurd z global,fun _ none_ => absurd (none_ q wins.1 i wins.2.1 rfl) strong,
        fun p hp j hj a b => (data p hp j hj a b).1⟩
      obtain ⟨t,kind,refers,meets,_⟩ := def_.refer q i use
      rw [number] at meets
      exact ⟨q,i,t,kind,wins,name,refers,meets⟩ }
  obtain ⟨l,choices,program_⟩ := program src def_ checked requested
  -- A program that can move was not fixed at an address by a script.
  have free : o.kind.pic = true → c.view.kind ≠ 2 := by
    intro pic
    have := low
    unfold Case.low at this
    rw [show c.plan.options = c.options from rfl,options_,pic] at this
    simp only [Bool.and_eq_true,Bool.not_true,Bool.false_or] at this
    exact ne_of_beq_false (by simpa using this.2.1)
  have moves : r.moves = (c.view.kind != 2) := by
    rw [ask.moves]
    cases e : o.kind with
    | exec => rw [which]; unfold Options.fileType; rw [e]; rfl
    | pie => exact (bne_iff_ne.mpr (free (by rw [e]; rfl))).symm
    | shared => exact (bne_iff_ne.mpr (free (by rw [e]; rfl))).symm
  refine ⟨?_,single,?_⟩
  · rw [moves,← bytes]; exact still.loads
  · rw [moves,← bytes]
    by_cases two : c.view.kind = 2
    · rw [ite_eq_right (by simp [two])]
      have right := program_ 0 fit_zero
      rw [show running c 0 = image c 0 from lift_zero,shift_zero,show image c 0 = .fixed c.bytes (choicesOf c.view) from ite_eq_left two] at right
      refine ⟨l,?_⟩
      rw [choices,listOf,ite_eq_left two]
      exact right
    · rw [ite_eq_left (by simp [two])]
      refine ⟨entries_of still two,l,fun β round small => ?_⟩
      have right := program_ β ⟨fun e => absurd e two,small,Nat.dvd_of_mod_eq_zero round⟩
      rwa [show running c β = .moved c.bytes β from (congrArg (Image.lift · β) (ite_eq_right two)).trans near_lift] at right

end Short
