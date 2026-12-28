import SelectionOrder
import LinkReferenceSystemOrigin

/-! The sections of every file of a link are numbered by their places. The reader numbers them so, and each step on the way to the
selection keeps it: the changes for one machine, thread-safe calls, symbols on the command line, COMMON symbols, scripts and thunks. -/
namespace SystemLink.Stages
open Std

/-- Each section has its place as its number. -/
def Placed (cs : Array Contribution) : Prop := ∀ (i : Nat) c, cs[i]? = some c → c.index = i

theorem Placed.of {xs ys : Array Contribution} (h : Placed xs)
    (same : ∀ (i : Nat) y, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ y.index = x.index) : Placed ys := fun i y hy => by
  obtain ⟨x,hx,eq⟩ := same i y hy
  exact eq.trans (h i x hx)

theorem Placed.map {xs : Array Contribution} (h : Placed xs) {f : Contribution → Contribution} (same : ∀ c, (f c).index = c.index) : Placed (xs.map f) :=
  h.of fun i y hy => by
    rw [Array.getElem?_map] at hy
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact ⟨x,hx,same x⟩

theorem Placed.push {xs : Array Contribution} (h : Placed xs) {c : Contribution} (n : c.index = xs.size) : Placed (xs.push c) := fun i y hy => by
  rw [Array.getElem?_push] at hy
  split at hy
  · cases hy; omega
  · exact h i y hy

theorem placed_one {c : Contribution} (n : c.index = 0) : Placed #[c] := fun i y hy => by
  have := (Array.getElem?_eq_some_iff.mp hy).1
  have : i = 0 := by simpa using this
  subst this
  cases hy
  exact n

/-! ## Reading -/

private theorem singled (st : Relr.Elf.Objects.Section) (g : Relr.Elf.Objects.Section → Except String Relr.Elf.Objects.FileInfo)
    (e : Array Relr.Elf.Objects.Section → Except String Relr.Elf.Objects.FileInfo) :
    Relr.Elf.Format.readInfo.match_6 (motive := fun _ => Except String Relr.Elf.Objects.FileInfo) ⟨[st]⟩ g e = g st := rfl

open CoreLink (bind_ok) in
/-- An ELF reader numbers the sections by their places. -/
theorem info_index {F : Relr.Elf.Format} {m : Nat} {b : ByteArray} {f : Relr.Elf.Objects.FileInfo} (ok : F.readInfo 1 m b = .ok f) :
    ∀ (i : Nat) s, f.sections[i]? = some s → s.index = i := by
  unfold Relr.Elf.Format.readInfo at ok
  dsimp only at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  rw [ite_eq_left (show ((1 : Nat) == 1) = true from rfl)] at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  generalize all : Array.map _ (Array.range _) = sections at ok
  have same : f.sections = sections := by
    clear all
    rw [ite_eq_left (show ((1 : Nat) == 1) = true from rfl)] at ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; rfl
    generalize sections.filter (·.kind == 2) = a at ok
    obtain ⟨l⟩ := a
    match l,ok with
    | [],ok => cases ok
    | _::_::_,ok => cases ok
    | [st],ok =>
      rw [singled] at ok
      split at ok
      · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
        obtain ⟨_,_,ok⟩ := bind_ok.mp ok
        obtain ⟨_,_,ok⟩ := bind_ok.mp ok
        obtain ⟨_,_,ok⟩ := bind_ok.mp ok
        cases ok; rfl
      · cases ok
  intro i s hs
  rw [same,← all,Array.getElem?_map] at hs
  obtain ⟨n,at_,rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp at_
  rw [Array.getElem_range] at eq
  exact eq.symm

theorem read_placed {path : String} {b : ByteArray} {o : ObjectFile} (ok : ObjectFile.read path b = .ok o) : Placed o.sections := by
  obtain ⟨f,h⟩ := ObjectFile.read_reads ok
  intro n c hc
  obtain ⟨s,hs,is⟩ := h.sections.2 n c hc
  rw [is.index]
  exact info_index h.info n s hs

/-! ## The changes for one machine -/

theorem close_placed {o : ObjectFile} (h : Placed o.sections) : Placed (Arm.close o).sections := by
  unfold Arm.close
  simp only [Id.run_bind,Id.run_pure]
  rw [← Array.forIn_toList]
  refine pure_loop (I := fun s : Array Contribution × Array InputSymbol × List (List Nat) × List Comdat => Placed s.1) (fun c _ s inv => ?_) h
  split
  · exact inv
  · exact inv.push rfl

theorem generals_index (o : ObjectFile) (c : Contribution) : (Tidy.generals o c).index = c.index := by
  unfold Tidy.generals
  dsimp only
  split <;> rfl

theorem chains_index {m : Machine} {ss : Array InputSymbol} {c d : Contribution} (ok : Tidy.chains m ss c = .ok d) : d.index = c.index := by
  unfold Tidy.chains at ok
  split at ok
  · cases ok; rfl
  · obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
    cases ok; rfl

theorem pairs_index {ss : Array InputSymbol} {c d : Contribution} (ok : Tidy.pairs ss c = .ok d) : d.index = c.index := by
  unfold Tidy.pairs at ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok; rfl

/-- A loop that adds one section for each of a list, and may stop early. -/
theorem pushed {γ : Type} {f : Contribution → Array Contribution × γ → Result (ForInStep (Array Contribution × γ))}
    (step : ∀ x s r, f x s = .ok r → r = .done s ∨ ∃ y t, r = .yield (s.1.push y,t) ∧ y.index = x.index) :
    ∀ {xs : List Contribution} {s t}, Placed s.1 → (∀ (j : Nat) c, xs[j]? = some c → c.index = s.1.size + j) → forIn xs s f = .ok t → Placed t.1 := by
  intro xs
  induction xs with
  | nil => intro s t inv _ ok; cases ok; exact inv
  | cons x xs ih =>
    intro s t inv numbers ok
    rw [List.forIn_cons] at ok
    obtain ⟨r,first,ok⟩ := CoreLink.bind_ok.mp ok
    have here := numbers 0 x rfl
    rcases step _ _ _ first with rfl | ⟨y,u,rfl,same⟩
    · cases ok; exact inv
    · refine ih (inv.push (by omega)) (fun j c h => ?_) ok
      have := numbers (j+1) c h
      simp only [Array.size_push]
      omega

-- Only the selected result matters. Avoid simplifying the rest of the machine-specific
-- passes each time we consider one of them.
private theorem branch_ok {α : Type} {p : Prop} [Decidable p] {x y z : α}
    (h : (if p then x else y) = z) : x = z ∨ y = z := by
  split at h
  · exact .inl h
  · exact .inr h

theorem tidy_placed {g h : ObjectFile} (ok : Tidy.run g = .ok h) (placed : Placed g.sections) : Placed h.sections := by
  have ok := label_ok ok
  dsimp only at ok
  rcases branch_ok ok with ok | ok
  · cases ok; exact placed.map fun _ => rfl
  rcases branch_ok ok with ok | ok
  · cases ok; exact close_placed placed
  rcases branch_ok ok with ok | ok
  · cases ok; exact placed.map fun _ => rfl
  rcases branch_ok ok with ok | ok
  · obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
    cases ok
    refine placed.of fun i y hy => ?_
    rw [Array.getElem?_mapIdx] at hy
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact ⟨x,hx,rfl⟩
  rcases branch_ok ok with ok | ok
  · cases ok; exact placed
  obtain ⟨work,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨sections,cut,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨final,joined,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  rw [← Array.forIn_toList] at cut
  have kept : Placed sections.1 := by
    refine pushed (f := _) (fun x s r ran => ?_) (fun i c h => by simp at h) (fun j c h => ?_) cut
    · split at ran
      · cases ran; exact .inl rfl
      · split at ran
        · cases ran; exact .inr ⟨_,_,rfl,rfl⟩
        · obtain ⟨_,_,ran⟩ := CoreLink.bind_ok.mp ran
          cases ran; exact .inr ⟨_,_,rfl,rfl⟩
    · rw [Array.getElem?_toList] at h
      simpa using placed j c h
  refine Placed.map (kept.of fun i y hy => ?_) (generals_index _)
  obtain ⟨x,hx,ran⟩ := (mapM_each joined).2 i y hy
  refine ⟨x,hx,?_⟩
  obtain ⟨c,one,ran⟩ := CoreLink.bind_ok.mp ran
  have one := chains_index one
  split at ran
  · exact (pairs_index ran).trans one
  · cases ran; exact one

/-! ## Choosing the files -/

/-- All files of a link. -/
def Lined (fs : Array ObjectFile) : Prop := ∀ f ∈ fs, Placed f.sections

theorem Lined.push {fs : Array ObjectFile} (h : Lined fs) {f : ObjectFile} (p : Placed f.sections) : Lined (fs.push f) := by
  intro g hg
  rcases Array.mem_push.mp hg with hg | rfl
  · exact h g hg
  · exact p

theorem chooses_lined {q : Request} {inputs : List Input} {c : Choosing} {es : List Entered} (h : q.Chooses inputs c es)
    (placed : ∀ o ∈ inputs.flatMap Input.objects, Placed o.sections) : Lined c.files := by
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
      exact tidy_placed (h.history.groups before _ _ _ after eq).1 (placed _ (List.mem_flatMap.mpr ⟨i,hi,has.listed⟩))

theorem resolve_lined {o : Options} {inputs : List Input} {r : Resolved} {s : Option Scripted.Source} (ok : resolve o (supplied o inputs) = .ok (r,s))
    (placed : ∀ g ∈ (supplied o inputs).flatMap Input.objects, Placed g.sections) : Lined r.files := by
  obtain ⟨files,c,es,searched,chosen,eq⟩ := resolve_chooses ok
  obtain ⟨log,noted,_⟩ := Request.collect_noted (request o) c
  have files := finish_files (request o) ((request o).collect c)
  rw [← eq,noted.same.1] at files
  rw [files]
  exact chooses_lined chosen fun g hg => placed g (searched_objects searched hg)

/-- The files that save registers on PowerPC64. -/
theorem supplied_placed {o : Options} {inputs : List Input} (placed : ∀ g ∈ inputs.flatMap Input.objects, Placed g.sections) :
    ∀ g ∈ (supplied o inputs).flatMap Input.objects, Placed g.sections := by
  unfold supplied
  split
  · intro g hg
    rw [List.flatMap_append,List.mem_append] at hg
    rcases hg with hg | hg
    · exact placed g hg
    · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,PowerSave.library,Input.objects,List.mem_map] at hg
      obtain ⟨f,_,rfl⟩ := hg
      exact (placed_one (c := default) rfl).push rfl
  · exact placed

/-! ## Later files -/

theorem Lined.each {fs gs : Array ObjectFile} (h : Lined fs) (same : ∀ g ∈ gs, ∃ f ∈ fs, g.sections = f.sections) : Lined gs := fun g hg => by
  obtain ⟨f,hf,eq⟩ := same g hg
  exact eq ▸ h f hf

theorem Lined.named {fs : Array ObjectFile} (h : Lined fs) {file : Nat} {row : InputSymbol} :
    Lined (fs.modify file fun f => {f with symbols := f.symbols.push row}) := h.each fun g hg => by
  obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp hg
  have lt := Array.size_modify ▸ lt
  refine ⟨_,Array.getElem_mem lt,?_⟩
  rw [Array.getElem_modify]
  split <;> rfl

theorem assign_lined {r t : Resolved} {lld : Bool} {d : Definition} (h : Lined r.files) (ok : Resolved.assign lld r d = .ok t) : Lined t.files := by
  unfold Resolved.assign at ok
  dsimp only at ok
  obtain ⟨⟨file,row⟩,_,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  have base : Lined (r.numbered d.name).1.files := by
    unfold Resolved.numbered
    split <;> exact h
  have house : Lined ((r.numbered d.name).1.housed file).files := by
    unfold Resolved.housed
    split
    · exact base
    · exact base.push (placed_one rfl)
  exact house.named

theorem adjust_lined {r t : Resolved} {o : Options} (h : Lined r.files) (ok : r.adjust o = .ok t) : Lined t.files := by
  unfold Resolved.adjust at ok
  obtain ⟨q,assigned,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  exact fold_keeps (I := fun r => Lined r.files) (fun _ _ _ h ok => assign_lined h ok) h assigned

theorem make_lined {r : Resolved} (h : Lined r.files) : Lined (Linkage.make r).source.files := by
  have : (Linkage.make r).source = Linkage.allocate r := by
    unfold Linkage.make
    simp only [Id.run_bind]
    rfl
  rw [this]
  unfold Linkage.allocate
  simp only [Id.run_bind]
  split
  · exact h
  · refine h.push ?_
    refine range_loop (I := fun s : Array Contribution × Array InputSymbol × Array (Option Nat) × Array Global => Placed s.1) (fun k s inv => ?_) (placed_one rfl)
    split
    · exact inv.push rfl
    · exact inv

theorem fate_lined {o : Options} {l : Linkage} (h : Lined l.source.files) : Lined (Fate.make o l).link.source.files := by
  unfold Fate.make
  split
  · simp only [Id.run_bind]
    rename_i s _
    generalize hr : (forIn (m := Id) [:l.source.files.size] l.source _).run = r
    have files : r.files = l.source.files := by
      rw [← hr]
      refine range_loop (I := fun r : Resolved => r.files = l.source.files) (fun _ r inv => ?_) rfl
      simp only [Id.run_bind]
      exact inv
    split
    · refine h.each fun f hf => ?_
      obtain ⟨g,hg,rfl⟩ := Array.mem_map.mp hf
      exact ⟨g,files ▸ hg,rfl⟩
    · exact files ▸ h
  · exact h

/-! ## Thunks -/

/-- The sections of a file, and the new ones that follow them. -/
def Extends (n : Nat) (s : Array Contribution × Array Contribution) : Prop :=
  s.1.size = n ∧ Placed s.1 ∧ ∀ (i : Nat) c, s.2[i]? = some c → c.index = n+i

theorem Extends.joined {n : Nat} {s : Array Contribution × Array Contribution} (h : Extends n s) : Placed (s.1 ++ s.2) := fun i c hc => by
  rw [Array.getElem?_append] at hc
  split at hc
  · exact h.2.1 i c hc
  · have := h.2.2 _ c hc
    have := h.1
    omega

theorem Extends.push {n : Nat} {a b : Array Contribution} (h : Extends n (a,b)) {c : Contribution} (at_ : c.index = n+b.size) :
    Extends n (a,b.push c) := ⟨h.1,h.2.1,fun i d hd => by
  rw [Array.getElem?_push] at hd
  split at hd
  · cases hd; omega
  · exact h.2.2 i d hd⟩

theorem Extends.change {n : Nat} {a b : Array Contribution} (h : Extends n (a,b)) {i : Nat} {c : Contribution} (at_ : i < n → c.index = i) :
    Extends n (a.set! i c,b) := ⟨by simpa using h.1,fun j d hd => by
  have size : a.size = n := h.1
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds] at hd
  split at hd
  · split at hd
    · cases hd; subst_vars; exact at_ (by assumption)
    · cases hd
  · exact h.2.1 j d hd,h.2.2⟩

theorem array_loop {α β : Type} {xs : Array α} {f : α → β → Id (ForInStep β)} {b : β} {I : β → Prop}
    (step : ∀ x b, I b → I ((f x b).run.value)) (start : I b) : I (forIn xs b f).run := by
  rw [← Array.forIn_toList]
  exact pure_loop (fun x _ => step x) start

theorem thunk_file_placed {p : Plan} {near : Bool} {f : Nat} (h : Placed p.link.source.files[f]!.sections) :
    Placed (Thunk.file p near f).1.sections := by
  unfold Thunk.file
  simp only [Id.run_bind]
  generalize hr : (forIn (m := Id) [:p.link.source.files[f]!.sections.size] _ _).run = r
  have := by
    refine range_loop (I := fun s : Array Contribution × Array Contribution × Array InputSymbol × HashMap (Nat × Int × Thunk.Kind × Nat) Nat =>
      Extends p.link.source.files[f]!.sections.size (s.1,s.2.1)) (fun i s inv => ?_) ?_ |> (hr ▸ ·)
    · split
      · exact inv
      simp only [Id.run_bind,Id.run_pure]
      refine Extends.change (array_loop (I := fun t : Array Contribution × Array InputSymbol × HashMap (Nat × Int × Thunk.Kind × Nat) Nat × Array Reloc =>
        Extends p.link.source.files[f]!.sections.size (s.1,t.1)) (fun q t inv => ?_) inv) fun lt => ?_
      · repeat' split
        all_goals first | exact inv.push rfl | exact inv
      · rw [getElem!_pos _ i lt]
        have same := h i _ (Array.getElem?_eq_getElem lt)
        exact same
    · exact ⟨rfl,h,fun i c hc => by simp at hc⟩
  exact this.joined

theorem default_placed : Placed (default : ObjectFile).sections := fun i c hc => by
  have : (default : ObjectFile).sections = #[] := rfl
  rw [this] at hc
  simp at hc

theorem Lined.at {fs : Array ObjectFile} (h : Lined fs) (f : Nat) : Placed fs[f]!.sections := by
  by_cases lt : f < fs.size
  · rw [getElem!_pos fs f lt]; exact h _ (Array.getElem_mem lt)
  · rw [getElem!_neg fs f lt]; exact default_placed

theorem Lined.set {fs : Array ObjectFile} (h : Lined fs) (f : Nat) {g : ObjectFile} (p : Placed g.sections) : Lined (fs.set! f g) := by
  intro d hd
  rw [Array.set!_eq_setIfInBounds] at hd
  rcases Array.mem_or_eq_of_mem_setIfInBounds hd with hd | rfl
  · exact h d hd
  · exact p

theorem thunk_lined {o : Options} {l : Linkage} (h : Lined l.source.files) : Lined (Thunk.add o l).source.files := by
  unfold Thunk.add
  simp only
  split
  · exact h
  split
  · exact h
  refine make_lined ?_
  refine range_loop (I := fun r : Resolved => Lined r.files) (fun f r inv => ?_) h
  split
  · exact inv.set f (thunk_file_placed (h.at f))
  · exact inv

/-! ## The selection -/

theorem settle_lined {o : Options} {inputs : List Input} {fate : Fate} {index : HashMap String Nat} (ok : settleNames o inputs = .ok (fate,index))
    (placed : ∀ g ∈ inputs.flatMap Input.objects, Placed g.sections) : Lined fate.link.source.files := by
  unfold settleNames at ok
  obtain ⟨⟨r,script⟩,chosen,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨r1,one,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨r2,two,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  refine fate_lined (thunk_lined (make_lined ?_))
  rw [(Resolved.localize_same two).1]
  change Lined r1.files
  exact adjust_lined (r := r) (resolve_lined chosen (supplied_placed placed)) one

/-- The sections of the files that a link selects from are numbered by their places. -/
theorem trim_numbered {o : Options} {inputs : List Input} {fate last : Fate} {index : HashMap String Nat} {atoms : List Atom}
    (settled : settleNames o inputs = .ok (fate,index)) (trimmed : trim inputs fate index = .ok (last,atoms))
    (placed : ∀ g ∈ inputs.flatMap Input.objects, Placed g.sections) : Numbered last.link.source := by
  obtain ⟨_,stays,t⟩ := trim_exact trimmed
  have all := settle_lined settled placed
  rw [← t.files] at all
  intro f n ⟨lt,inside⟩
  show (last.link.source.files[f]!.sections[n]!).index = n
  rw [getElem!_pos last.link.source.files f lt] at inside ⊢
  rw [getElem!_pos _ n inside]
  exact all _ (Array.getElem_mem lt) n _ (Array.getElem?_eq_getElem inside)

/-- The same for a whole choice. -/
theorem choose_numbered {o : Options} {inputs : List Input} {named : List Nat} {p : Meaning.Selection} (ok : Chosen.choose o inputs named = .ok p)
    (placed : ∀ g ∈ inputs.flatMap Input.objects, Placed g.sections) : Numbered p.link.source := by
  unfold Chosen.choose at ok
  obtain ⟨⟨fate,index⟩,settled,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨⟨last,atoms⟩,trimmed,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  exact trim_numbered settled trimmed placed

/-- The object that the linker adds for --package-metadata. -/
private theorem package_placed {m : Machine} {text : ByteArray} {f : ObjectFile} (mem : f ∈ (LinkReference.System.package m text).objects) :
    Placed f.sections := by
  unfold LinkReference.System.package at mem
  simp only [Input.objects,List.mem_singleton] at mem
  subst mem
  intro i c hc
  match i with
  | 0 | 1 => cases hc; rfl
  | i+2 => simp at hc

/-- What a command selects from has its sections numbered by their places, whatever is on the disk. -/
theorem program_numbered {j : LinkReference.Command.Job} {disk : CoreLink.Files} {p : Meaning.Selection}
    (ok : (LinkReference.System.program j : CoreLink.Snapshot _).run disk = .ok p) : Numbered p.link.source := by
  unfold LinkReference.System.program at ok
  obtain ⟨⟨src,o,inputs⟩,opened,ok⟩ := LinkReference.System.snap_ok.mp ok
  have ok := LinkReference.System.lift_ok.mp ok
  obtain ⟨own,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,opened⟩ := LinkReference.System.opened_inputs opened
  have placed : ∀ g ∈ inputs.flatMap Input.objects, Placed g.sections := fun g hg => by
    rcases opened g hg with ⟨name,hide,b,_,read⟩ | ⟨_,_,added⟩
    case inr => exact package_placed added
    obtain ⟨_,_,_,read,eq⟩ := LinkReference.System.Opened.reads read
    exact eq ▸ read_placed read
  obtain ⟨⟨fate,index⟩,settled,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨⟨last,atoms⟩,trimmed,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  exact trim_numbered settled trimmed placed

/-- A command chooses in this way. -/
theorem program_chosen {j : LinkReference.Command.Job} {disk : CoreLink.Files} {p : Meaning.Selection}
    (ok : (LinkReference.System.program j : CoreLink.Snapshot _).run disk = .ok p) : ∃ o inputs named, Chosen.choose o inputs named = .ok p := by
  unfold LinkReference.System.program at ok
  obtain ⟨⟨_,_,inputs⟩,_,ok⟩ := LinkReference.System.snap_ok.mp ok
  obtain ⟨own,_,ok⟩ := CoreLink.bind_ok.mp (LinkReference.System.lift_ok.mp ok)
  obtain ⟨⟨fate,index⟩,settled,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨⟨last,atoms⟩,trimmed,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  refine ⟨own,inputs,LinkReference.System.named inputs last.link,?_⟩
  unfold Chosen.choose
  exact CoreLink.bind_ok.mpr ⟨_,settled,CoreLink.bind_ok.mpr ⟨_,trimmed,rfl⟩⟩

/-- No command selects a section twice. -/
theorem program_distinct {j : LinkReference.Command.Job} {disk : CoreLink.Files} {p : Meaning.Selection}
    (ok : (LinkReference.System.program j : CoreLink.Snapshot _).run disk = .ok p) :
    ((List.range p.atoms.size).map fun i => (p.atoms[i]!.file,p.atoms[i]!.data.index)).Nodup :=
  have ⟨_,_,_,chosen⟩ := program_chosen ok
  choose_distinct chosen (program_numbered ok)

/-- The sections of one file come in the order of their numbers, for every command. -/
theorem program_orderly {j : LinkReference.Command.Job} {disk : CoreLink.Files} {p : Meaning.Selection}
    (ok : (LinkReference.System.program j : CoreLink.Snapshot _).run disk = .ok p) (i k : Nat) (hi : i < p.atoms.size) (hk : k < p.atoms.size)
    (file : p.atoms[i]!.file = p.atoms[k]!.file) : i < k ↔ p.atoms[i]!.data.index < p.atoms[k]!.data.index :=
  have ⟨_,_,_,chosen⟩ := program_chosen ok
  choose_orderly chosen (program_numbered ok) i k hi hk file

#print axioms choose_numbered
#print axioms program_numbered
#print axioms program_distinct
#print axioms program_orderly

end SystemLink.Stages
