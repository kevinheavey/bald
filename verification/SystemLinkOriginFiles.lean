import SystemLinkOrigin
import SystemLinkOriginInput
import SystemLinkPrepareProofs

/-! The relocations of a plan are those of the input files. The other modules about inputs say which files and sections
a link has. This one follows each section back to its file, and each relocation to the one that it was there. -/
namespace SystemLink
open Std

/-- `f` is `g` with some symbols added. Scripts may discard the property note. -/
structure Like (g f : ObjectFile) (keep : Prop := True) : Prop where
  path : f.path = g.path
  bytes : f.bytes = g.bytes
  sections : f.sections = g.sections
  features : keep → f.features = g.features
  markers : keep → f.markers = g.markers
  stack : f.execStack = g.execStack
  flags : f.flags = g.flags
  symbols : ∀ (i : Nat) s, g.symbols[i]? = some s → f.symbols[i]? = some s

/-- A file that the linker makes without relocations, or one of `gs` for this machine. -/
def Comes (m : Machine) (gs : List ObjectFile) (f : ObjectFile) (keep : Prop := True) : Prop :=
  (f.bytes.size = 0 ∧ ∀ c ∈ f.sections, c.relocs = #[]) ∨ ∃ g ∈ gs, g.machine = m ∧ ∃ h, Tidy.run g = .ok h ∧ Like h f keep

private theorem Comes.mono {gs hs : List ObjectFile} (sub : gs ⊆ hs) {m : Machine} {f : ObjectFile} (h : Comes m gs f) : Comes m hs f :=
  h.imp id fun ⟨g,mem,rest⟩ => ⟨g,sub mem,rest⟩

private theorem Comes.like {keep : Prop} {m : Machine} {gs : List ObjectFile} {f g : ObjectFile} (h : Comes m gs f) (l : Like f g keep) : Comes m gs g keep := by
  rcases h with h | ⟨k,mem,for_,t,ran,same⟩
  · exact .inl ⟨by rw [l.bytes,h.1],l.sections ▸ h.2⟩
  · exact .inr ⟨k,mem,for_,t,ran,l.path.trans same.path,l.bytes.trans same.bytes,l.sections.trans same.sections,
      fun k => (l.features k).trans (same.features trivial),fun k => (l.markers k).trans (same.markers trivial),l.stack.trans same.stack,l.flags.trans same.flags,
      fun i s hs => l.symbols i s (same.symbols i s hs)⟩

private theorem Like.refl (f : ObjectFile) : Like f f := ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl,rfl,fun _ _ h => h⟩

/-- The objects of an input, whether or not the link takes them. -/
def Input.objects : Input → List ObjectFile
  | .object f => [f]
  | .shared .. | .behind _ | .asks _ => []
  | .archive members _ => members.toList
  | .group items => go items
where go : List Input → List ObjectFile
  | [] => []
  | x::xs => x.objects ++ go xs

private theorem objects_go : ∀ xs : List Input, Input.objects.go xs = xs.flatMap Input.objects
  | [] => rfl
  | x::xs => by simp only [Input.objects.go,List.flatMap_cons]; rw [objects_go xs]

mutual
/-- The places of the libraries make no difference to the objects. -/
private theorem place_objects : ∀ (n : Nat) (x : Input) (before : List (String × List String)), (x.place n before).2.objects = x.objects
  | _, .object _, _ | _, .shared .., _ | _, .archive .., _ | _, .behind _, _ | _, .asks _, _ => by simp only [Input.place,Input.objects]
  | n, .group items, before => by
    simp only [Input.place,Input.objects,objects_go]
    exact Input.placeAll_objects n items before
theorem Input.placeAll_objects : ∀ (n : Nat) (xs : List Input) (before : List (String × List String) := []),
    (Input.placeAll n xs before).2.flatMap Input.objects = xs.flatMap Input.objects
  | _, [], _ => by simp only [Input.placeAll,List.flatMap_nil]
  | n, x::xs, before => by
    simp only [Input.placeAll,List.flatMap_cons]
    rw [place_objects n x before,Input.placeAll_objects _ xs _]
end

theorem Input.Has.listed {supplied : Outlook} {i : Input} {f : ObjectFile} {always : Bool} {s : CoreLink.Summary Claim}
    (h : i.Has supplied (.object f always s)) : f ∈ i.objects := by
  generalize eq : Candidate.object f always s = x at h
  induction h with
  | object => cases eq; exact List.mem_singleton.mpr rfl
  | shared => cases eq
  | member _ mem => cases eq; exact Array.mem_toList_iff.mpr mem
  | group mem _ ih =>
    simp only [Input.objects,objects_go]
    exact List.mem_flatMap.mpr ⟨_,mem,ih eq⟩

/-- Every file of the array is an object of these. -/
def AllCome (m : Machine) (gs : List ObjectFile) (fs : Array ObjectFile) (keep : Prop := True) : Prop := ∀ f ∈ fs, Comes m gs f keep

theorem AllCome.under {m : Machine} {gs : List ObjectFile} {fs : Array ObjectFile} {p q : Prop}
    (h : AllCome m gs fs p) (imp : q → p) : AllCome m gs fs q := by
  intro f hf
  rcases h f hf with empty | ⟨g,mem,mach,t,ran,l⟩
  · exact .inl empty
  · exact .inr ⟨g,mem,mach,t,ran,l.path,l.bytes,l.sections,fun k => l.features (imp k),
      fun k => l.markers (imp k),l.stack,l.flags,l.symbols⟩

/-- The files of a link are objects of its inputs, for its machine. -/
theorem Request.Chooses.come {q : Request} {inputs : List Input} {c : Choosing} {es : List Entered} (h : q.Chooses inputs c es) :
    AllCome q.machine (inputs.flatMap Input.objects) c.files := by
  intro f hf
  have hf := Array.mem_toList_iff.mpr hf
  rw [h.history.files] at hf
  obtain ⟨⟨a,b,d⟩,he,rfl⟩ := List.mem_map.mp hf
  obtain ⟨e,there,found⟩ := List.mem_filterMap.mp he
  cases e with
  | shared => simp [Entered.object?] at found
  | object a' b' d' =>
    simp only [Entered.object?,Option.some.injEq,Prod.mk.injEq] at found
    obtain ⟨rfl,rfl,rfl⟩ := found
    obtain ⟨before,after,eq⟩ := List.append_of_mem there
    obtain ⟨i,hi,x,has,enters,_⟩ := h.why before _ after eq
    cases x with
    | shared => exact False.elim enters
    | object g always s =>
      cases (show g = a' from enters)
      exact .inr ⟨_,List.mem_flatMap.mpr ⟨i,hi,has.listed⟩,(h.history.machine _ there).trans h.settings.2,_,
        (h.history.groups before _ _ _ after eq).1,.refl _⟩

theorem script_files (r : Resolved) (s : Scripted.Source) (defined : List String) (lld : Bool) : (r.script s defined lld).1.files = r.files := by
  unfold Resolved.script
  simp only [Id.run_bind,Id.run_pure]
  refine pure_loop (I := fun q : Resolved => q.files = r.files) (fun a _ q inv => ?_) rfl
  split <;> exact inv

theorem finish_files (q : Request) (r : Resolved) : (q.finish r).1.files = r.files := by
  unfold Request.finish
  simp only [Id.run_bind]
  split
  · simp only [Id.run_pure]
    split <;> exact script_files r _ _ _
  · rfl

private theorem flat_go : ∀ xs : List Input, Lazy.flatten.flattenAll xs = xs.flatMap Lazy.flatten
  | [] => rfl
  | x::xs => by simp only [Lazy.flatten.flattenAll,List.flatMap_cons]; rw [flat_go xs]

mutual
theorem Lazy.flatten_objects : ∀ x : Input, (Lazy.flatten x).flatMap Input.objects = x.objects
  | .object _ => by simp [Lazy.flatten]
  | .shared .. => by simp [Lazy.flatten]
  | .archive .. => by simp [Lazy.flatten]
  | .behind _ | .asks _ => by simp [Lazy.flatten]
  | .group items => by simp only [Lazy.flatten,Input.objects]; exact flatten_go items
private theorem flatten_go : ∀ xs : List Input, (Lazy.flatten.flattenAll xs).flatMap Input.objects = Input.objects.go xs
  | [] => rfl
  | x::xs => by simp only [Lazy.flatten.flattenAll,Input.objects.go,List.flatMap_append]; rw [Lazy.flatten_objects x,flatten_go xs]
end

theorem searched_objects {o : Options} {inputs files : List Input} (h : Searched o inputs files) :
    files.flatMap Input.objects ⊆ (supplied o inputs).flatMap Input.objects := by
  unfold Searched at h
  split at h
  · intro g hg
    obtain ⟨x,hx,hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp (h.subset hx)
    obtain ⟨z,hz,hy⟩ := List.mem_flatMap.mp hy
    refine List.mem_flatMap.mpr ⟨z,hz,?_⟩
    rw [← Lazy.flatten_objects z]
    refine List.mem_flatMap.mpr ⟨y,hy,?_⟩
    subst eq
    cases y <;> exact hg
  · rw [h]; exact fun _ h => h

theorem resolve_come {o : Options} {inputs : List Input} {r : Resolved} {s : Option Scripted.Source}
    (ok : resolve o (supplied o inputs) = .ok (r,s)) : AllCome o.machine ((supplied o inputs).flatMap Input.objects) r.files := by
  obtain ⟨_,files,c,es,searched,chosen,eq⟩ := resolve_chooses ok
  obtain ⟨log,noted,_⟩ := Request.collect_noted (request o) c
  have files := finish_files (request o) ((request o).collect c)
  rw [← eq,noted.same.1] at files
  rw [files]
  exact fun f hf => Comes.mono (m := o.machine) (searched_objects searched) (chosen.come f hf)

theorem list_mapM {α β : Type} {f : α → Result β} {xs : List α} {ys : List β} (ok : xs.mapM f = .ok ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  exact (mapM_exact ok).1

/-! ## Later stages -/

private theorem AllCome.push {m : Machine} {gs : List ObjectFile} {fs : Array ObjectFile} {f : ObjectFile} (h : AllCome m gs fs)
    (zero : f.bytes.size = 0) (empty : ∀ c ∈ f.sections, c.relocs = #[]) : AllCome m gs (fs.push f) := by
  intro g hg
  rcases Array.mem_push.mp hg with hg | rfl
  · exact h g hg
  · exact .inl ⟨zero,empty⟩

private theorem AllCome.named {m : Machine} {gs : List ObjectFile} {file : Nat} {row : InputSymbol} {fs : Array ObjectFile} (h : AllCome m gs fs) :
    AllCome m gs (fs.modify file fun f => {f with symbols := f.symbols.push row}) := by
  intro f hf
  obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp hf
  have lt := Array.size_modify ▸ lt
  rw [Array.getElem_modify]
  split
  · refine (h _ (Array.getElem_mem lt)).like ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl,rfl,fun i s hs => ?_⟩
    have := (Array.getElem?_eq_some_iff.mp hs).1
    simp only [Array.getElem?_push]
    rw [ite_eq_right (by omega)]
    exact hs
  · exact h _ (Array.getElem_mem lt)

theorem Resolved.assign_come {m : Machine} {gs : List ObjectFile} {r t : Resolved} {d : Definition} {lld : Bool} (h : AllCome m gs r.files)
    (ok : assign lld r d = .ok t) : AllCome m gs t.files := by
  unfold assign at ok
  dsimp only at ok
  obtain ⟨⟨file,row⟩,_,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  have base : AllCome m gs (r.numbered d.name).1.files := by
    unfold numbered
    split <;> exact h
  have house : AllCome m gs ((r.numbered d.name).1.housed file).files := by
    unfold housed
    split
    · exact base
    · exact base.push rfl (by intro c hc; cases Array.mem_singleton.mp hc; rfl)
  exact house.named

theorem fold_keeps {α β : Type} {f : β → α → Result β} {I : β → Prop} (step : ∀ b x c, I b → f b x = .ok c → I c)
    {xs : List α} {b c : β} (start : I b) (ok : xs.foldlM f b = .ok c) : I c := by
  induction xs generalizing b with
  | nil => cases ok; exact start
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨u,one,rest⟩ := CoreLink.bind_ok.mp ok
    exact ih (step _ _ _ start one) rest

theorem Resolved.adjust_come {m : Machine} {gs : List ObjectFile} {r t : Resolved} {o : Options} (h : AllCome m gs r.files)
    (ok : r.adjust o = .ok t) : AllCome m gs t.files := by
  unfold adjust at ok
  obtain ⟨q,assigned,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  exact fold_keeps (I := fun r => AllCome m gs r.files) (fun _ _ _ h ok => assign_come h ok) h assigned

theorem Linkage.make_come {m : Machine} {gs : List ObjectFile} {r : Resolved} (h : AllCome m gs r.files) : AllCome m gs (Linkage.make r).source.files := by
  have : (Linkage.make r).source = allocate r := by
    unfold make
    simp only [Id.run_bind]
    rfl
  rw [this]
  unfold allocate
  simp only [Id.run_bind]
  split
  · exact h
  · refine h.push rfl ?_
    refine range_loop (I := fun s : Array Contribution × Array InputSymbol × Array (Option Nat) × Array Global =>
      ∀ c ∈ s.1, c.relocs = #[]) (fun k s inv => ?_) ?_
    split
    · intro c hc
      rcases Array.mem_push.mp hc with hc | rfl
      · exact inv c hc
      · rfl
    · exact inv
    · intro c hc
      cases Array.mem_singleton.mp hc
      rfl

theorem Fate.make_come {m : Machine} {gs : List ObjectFile} {o : Options} {l : Linkage} (h : AllCome m gs l.source.files) :
    AllCome m gs (Fate.make o l).link.source.files ((Fate.make o l).options.script = none) ∧ (Fate.make o l).options.machine = o.machine ∧ (Fate.make o l).options.kind = o.kind ∧
      (Fate.make o l).options.interp = o.interp ∧ (Fate.make o l).options.gc = o.gc ∧ (Fate.make o l).options.lazy = o.lazy := by
  unfold Fate.make
  split
  · simp only [Id.run_bind]
    rename_i s script
    generalize hr : (forIn (m := Id) [:l.source.files.size] l.source _).run = r
    have files : r.files = l.source.files := by
      rw [← hr]
      refine range_loop (I := fun r : Resolved => r.files = l.source.files) (fun _ r inv => ?_) rfl
      simp only [Id.run_bind]
      exact inv
    split
    · refine ⟨fun f hf => ?_,rfl,rfl,rfl,rfl,rfl⟩
      obtain ⟨g,hg,rfl⟩ := Array.mem_map.mp hf
      have impossible : o.script = none → False := by simp [script]
      exact (h g (files ▸ hg)).like ⟨rfl,rfl,rfl,fun k => (impossible k).elim,fun k => (impossible k).elim,rfl,rfl,fun _ _ h => h⟩
    · exact ⟨files ▸ h.under (fun _ => trivial),rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨h.under (fun _ => trivial),rfl,rfl,rfl,rfl,rfl⟩

/-- How a section of a file reaches the plan: as it is, as storage without contents, or turned around if it is an old
table of constructors. -/
def Adapts (w : Nat) (c d : Contribution) : Prop :=
  d = c ∨ c.relocs = #[] ∧ d = {c with kind := 8, data := .empty} ∨ d = reversed c w

theorem Fate.adapt_adapts {x : Fate} {a b : Atom} (ok : x.adapt a = .ok b) :
    b.file = a.file ∧ Adapts x.options.machine.word a.data b.data := by
  unfold adapt at ok
  dsimp only at ok
  have finish : ∀ {p q : Bool} {what : String}, (if p = true then do
        require (a.data.relocs.isEmpty && a.data.data.data.all (· == 0)) what
        return {a with data := {a.data with kind := 8, data := .empty}}
      else if q = true then return {a with data := reversed a.data x.options.machine.word}
      else return a) = Except.ok b → b.file = a.file ∧ Adapts x.options.machine.word a.data b.data := by
    intro p q what ok
    split at ok
    · obtain ⟨clean,ok⟩ := need_ok ok
      cases ok
      simp only [Bool.and_eq_true,Array.isEmpty_iff] at clean
      exact ⟨rfl,.inr (.inl ⟨clean.1,rfl⟩)⟩
    · split at ok <;> cases ok
      · exact ⟨rfl,.inr (.inr rfl)⟩
      · exact ⟨rfl,.inl rfl⟩
  exact finish ok

private theorem thunk_same {o : Options} (machine : o.machine = .x86) (l : Linkage) : Thunk.add o l = l := by
  unfold Thunk.add
  simp [machine,Thunk.branches]

private theorem edit_same {o : Options} (machine : o.machine = .x86) (dynamic : o.alone = false) (l : Linkage) (keeps : l.sheds o = false) (a : Atom) :
    edit o l a = .ok a := by
  unfold edit Edit.run
  simp [machine,dynamic,keeps]
  rfl

theorem settleNames_come {o : Options} {inputs : List Input} {fate : Fate} {index : HashMap String Nat} (machine : o.machine = .x86)
    (ok : settleNames o inputs = .ok (fate,index)) :
    AllCome .x86 (inputs.flatMap Input.objects) fate.link.source.files (fate.options.script = none) := by
  unfold settleNames at ok
  obtain ⟨⟨r,script⟩,chosen,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨r1,one,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨r2,two,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  have h := resolve_come chosen
  rw [machine,show supplied o inputs = inputs by unfold supplied; simp [machine]] at h
  rw [thunk_same (o := {o with script, interp := o.loader r}) machine]
  exact (Fate.make_come (Linkage.make_come (by rw [(Resolved.localize_same two).1]; change AllCome .x86 _ r1.files; exact Resolved.adjust_come (r := r) h one))).1

/-- Choosing names does not change the machine or the kind of output. -/
theorem settled_options {o : Options} {inputs : List Input} {fate : Fate} {index : HashMap String Nat} (settled : settleNames o inputs = .ok (fate,index)) :
    fate.options.machine = o.machine ∧ fate.options.kind = o.kind := by
  unfold settleNames at settled
  obtain ⟨⟨r,script⟩,_,ok⟩ := CoreLink.bind_ok.mp settled
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  unfold Fate.make
  split
  · simp only [Id.run_bind]
    split <;> exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

/-- The machine and the kind of output are what the options say. -/
theorem prepare_options {o : Options} {inputs : List Input} {x : Image} (ok : prepare o inputs = .ok x) :
    x.plan.options.machine = o.machine ∧ x.plan.options.kind = o.kind := by
  obtain ⟨fate,index,last,_,_,settled,trimmed,_,eq,_⟩ := prepare_steps ok
  rw [eq,trimmed.options]
  exact settled_options settled

/-- Where a section of the plan comes from. -/
structure Rooted (gs : List ObjectFile) (x : Image) (a : Atom) where
  file : ObjectFile
  /-- The file is an object of the inputs, unless the linker made it. -/
  comes : Comes .x86 gs file (x.plan.options.script = none)
  numbered : x.plan.link.source.files[a.file]? = some file
  section_ : Contribution
  listed : section_ ∈ file.sections
  kept : Contribution
  /-- The section stays whole, or is what is left of some unwind records. `prepare_sections` says which stay. -/
  stays : kept = section_ ∨ Frames.named section_ = true ∧ ∃ rs keep, Frames.records section_ x.plan.link.source.machine = .ok rs ∧
    kept = Frames.rebuild section_ rs keep x.plan.link.source.machine
  adapts : Adapts 8 kept a.data

/-- Each section in the plan of a dynamic link for x86-64 is one of an input, if no code has to do without `__tls_get_addr`. -/
theorem prepare_rooted {o : Options} {inputs : List Input} {x : Image} (ok : prepare o inputs = .ok x)
    (machine : x.plan.options.machine = .x86) (dynamic : x.plan.options.alone = false)
    (keeps : x.plan.link.sheds x.plan.options = false) : ∀ a ∈ x.plan.atoms, Nonempty (Rooted (inputs.flatMap Input.objects) x a) := by
  obtain ⟨whole,index,fate,atoms,_,settled,trimmed,gathered,options,link,own⟩ := prepare_steps ok
  have come := settleNames_come ((prepare_options ok).1.symm.trans machine) settled
  rw [← trimmed.files,← trimmed.options,← options] at come
  unfold gather at gathered
  obtain ⟨chosen,selected,gathered⟩ := CoreLink.bind_ok.mp gathered
  obtain ⟨adapted,ha,he⟩ := CoreLink.bind_ok.mp gathered
  obtain ⟨out,list,sel⟩ := Live.select_exact selected
  intro a mem
  rw [own] at mem
  obtain ⟨b,hb,edited⟩ := list_mapM he a (by simpa using mem)
  cases Except.ok.inj ((edit_same (options ▸ machine) (options ▸ dynamic) _ (options ▸ link ▸ keeps) _).symm.trans edited)
  obtain ⟨c,hc,changed⟩ := list_mapM ha _ hb
  obtain ⟨file,adapts⟩ := Fate.adapt_adapts changed
  rw [list] at hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
  obtain ⟨at_,there⟩ := sel.files p hp
  obtain ⟨lt,inside⟩ := Live.candidate_place there
  have number : fate.link.source.files[p.1.1]? = some (fate.link.source.files[p.1.1]!) := by
    rw [getElem!_pos fate.link.source.files p.1.1 lt]; exact Array.getElem?_eq_getElem lt
  have listed : Live.at' fate.link.source p.1.1 p.1.2 ∈ (fate.link.source.files[p.1.1]!).sections := by
    unfold Live.at'
    rw [getElem!_pos (fate.link.source.files[p.1.1]!).sections _ inside]; exact Array.getElem_mem inside
  refine ⟨⟨_,come _ (Array.mem_of_getElem? number),?_,_,listed,p.2.data,?_,?_⟩⟩
  · rw [link,file,at_]; exact number
  · rw [link]
    cases n : Frames.named (Live.at' fate.link.source p.1.1 p.1.2) with
    | false => exact .inl (sel.copied p hp n)
    | true =>
      obtain ⟨rs,keep,read,_,_,only,_⟩ := sel.frames _ _ ⟨lt,inside⟩ there n
      exact .inr ⟨rfl,rs,keep,read,by rw [only p.2 hp]⟩
  · have m : fate.options.machine = .x86 := options ▸ machine
    rwa [m] at adapts

/-- Each GOT entry, PLT entry, copy and dynamic relocation of a plan has a relocation as its reason. -/
theorem prepare_traced {o : Options} {inputs : List Input} {x : Image} (ok : prepare o inputs = .ok x) : x.plan.Traced x.plan := by
  unfold prepare at ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨p,scanned,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨y,built,ok⟩ := CoreLink.bind_ok.mp ok
  have same : y = x := by
    dsimp only at ok
    split at ok
    · split at ok <;> cases ok; rfl
    · cases ok; rfl
  exact same ▸ (build_traced scanned built).1

/-! ## One relocation -/

/-- The same relocation of the section in the input file, before the link moved it. Only unwind records and old tables of
constructors have moved. -/
structure Rooted.From {gs : List ObjectFile} {x : Image} {a : Atom} (h : Rooted gs x a) (r : Reloc) where
  before : Reloc
  mem : before ∈ h.section_.relocs
  moved : before.Moved r
  still : Frames.named h.section_ = false → a.data ≠ reversed h.section_ → before = r

theorem Rooted.from_ {gs : List ObjectFile} {x : Image} {a : Atom} (h : Rooted gs x a) {r : Reloc}
    (mem : r ∈ a.data.relocs) : Nonempty (h.From r) := by
  have kept : ∀ t ∈ h.kept.relocs, ∃ b ∈ h.section_.relocs, b.Moved t ∧ (Frames.named h.section_ = false → b = t) := by
    intro t ht
    rcases h.stays with same | ⟨named,rs,keep,read,same⟩
    · exact ⟨t,same ▸ ht,rfl,fun _ => rfl⟩
    · rw [same] at ht
      obtain ⟨y,hy,b,hb,moved⟩ := Frames.rebuild_relocs t ht
      exact ⟨b,Frames.records_relocs read y hy b hb,moved,fun no => by rw [named] at no; cases no⟩
  rcases h.adapts with same | ⟨none_,same⟩ | same
  · obtain ⟨b,hb,moved,eq⟩ := kept r (same ▸ mem)
    exact ⟨⟨b,hb,moved,fun p _ => eq p⟩⟩
  · rw [same] at mem
    simp [none_] at mem
  · have whole := same
    rw [same] at mem
    obtain ⟨t,ht,rfl⟩ := Array.mem_map.mp mem
    obtain ⟨b,hb,moved,eq⟩ := kept t ht
    refine ⟨⟨b,hb,?_,fun p turned => ?_⟩⟩
    · unfold Reloc.Moved at moved ⊢
      rw [moved]
    · rcases h.stays with one | ⟨named,_⟩
      · exact absurd (by rw [whole,one]) turned
      · rw [named] at p; cases p

/-- An object for x86-64 reaches the plan with the sections that it had. -/
theorem Comes.same {keep : Prop} {gs : List ObjectFile} {f : ObjectFile} (h : Comes .x86 gs f keep) {c : Contribution} (listed : c ∈ f.sections) {r : Reloc}
    (mem : r ∈ c.relocs) : ∃ g ∈ gs, g.machine = .x86 ∧ f.sections = g.sections ∧ f.bytes = g.bytes := by
  rcases h with none_ | ⟨g,hg,for_,t,tidy,like⟩
  · rw [none_.2 c listed] at mem
    exact (Array.not_mem_empty _ mem).elim
  · have := label_ok tidy
    simp [for_] at this
    cases Except.ok.inj this
    exact ⟨g,hg,for_,like.sections,like.bytes⟩

end SystemLink
