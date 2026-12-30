import PeLinkLined
import PeLinkPrepare
import PeLinkResolveProofs

/-! Sections that only the claim has: one for each tentative definition that counts, and one for each pointer that the linker makes. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink (Table)

/-- What `lowerCommons` does to one file: `p` is `q` with storage for some of its symbols, no two of which share it. -/
structure Lowered (q p : ObjectFile) : Prop where
  more : q.sections.size ≤ p.sections.size
  apart : ∀ (k : Nat) (s : Symbol) (n : Nat), p.symbols[k]? = some s → s.location = .inside n → q.sections.size ≤ n →
    n < p.sections.size ∧ ∀ (j : Nat) (t : Symbol), p.symbols[j]? = some t → t.location = .inside n → j = k

theorem Lowered.start {q : ObjectFile} (own : ∀ (k : Nat) (s : Symbol) (n : Nat), q.symbols[k]? = some s → s.location = .inside n → n < q.sections.size) : Lowered q q :=
  ⟨Nat.le_refl _,fun k s n h e le => absurd (own k s n h e) (Nat.not_lt.mpr le)⟩

/-- One more. -/
theorem Lowered.more_ {q p : ObjectFile} (h : Lowered q p) (storage : Section) (k : Nat) : Lowered q { p with
    sections := p.sections.push storage
    symbols := p.symbols.modify k fun s => { s with location := .inside p.sections.size, value := 0 } } := by
  refine ⟨by simp only [Array.size_push]; have := h.more; omega,fun j s n hj e le => ?_⟩
  -- The symbol that changed is the only one in the new section.
  have cases_ : ∀ {j : Nat} {s : Symbol} {n : Nat}, (p.symbols.modify k fun s => { s with location := .inside p.sections.size, value := 0 })[j]? = some s → s.location = .inside n →
      j = k ∧ n = p.sections.size ∨ j ≠ k ∧ p.symbols[j]? = some s := by
    intro j s n hj e
    rw [Array.getElem?_modify] at hj
    split at hj
    · rename_i same
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hj
      cases e
      exact .inl ⟨same.symm,rfl⟩
    · rename_i other
      exact .inr ⟨fun e => other e.symm,hj⟩
  simp only [Array.size_push]
  rcases cases_ hj e with ⟨rfl,rfl⟩ | ⟨ne,old⟩
  · refine ⟨by omega,fun i t hi e' => ?_⟩
    rcases cases_ hi e' with ⟨rfl,_⟩ | ⟨_,old'⟩
    · rfl
    · exact absurd (h.apart i t _ old' e' h.more).1 (Nat.lt_irrefl _)
  · obtain ⟨lt,only⟩ := h.apart j s n old e le
    refine ⟨by omega,fun i t hi e' => ?_⟩
    rcases cases_ hi e' with ⟨_,rfl⟩ | ⟨_,old'⟩
    · exact absurd lt (Nat.lt_irrefl _)
    · exact only i t old' e'

/-- Each file is lowered, or stays an import. -/
def AllLowered (files out : Array Loaded) : Prop :=
  ∀ (f : Nat) (q : ObjectFile), files[f]? = some (.object q) → (∀ (k : Nat) (s : Symbol) (n : Nat), q.symbols[k]? = some s → s.location = .inside n → n < q.sections.size) →
    ∃ p, out[f]? = some (.object p) ∧ Lowered q p

theorem lowered (limit : Nat) (alignments : Array (String × Nat)) (t : Table Claim) (files : Array Loaded) : AllLowered files (PeLink.Link.lowerCommons limit alignments t files) := by
  unfold PeLink.Link.lowerCommons
  simp only [Id.run_bind,Id.run_pure]
  rw [← Array.forIn_toList]
  refine kept_true (AllLowered files) _ _ _ (fun f q h own => ⟨q,h,.start own⟩) fun g _ out hout => ?_
  split
  · rename_i f k n _
    intro f' q hq own
    obtain ⟨p,hp,low⟩ := hout f' q hq own
    unfold PeLink.Link.changeObject
    simp only [Id.run_pure,ForInStep.value]
    rw [Array.getElem?_modify]
    split
    · rw [hp]
      exact ⟨_,rfl,low.more_ _ k⟩
    · exact ⟨p,hp,low⟩
  · exact hout

/-- A pointer that the linker makes doesn't look like the slot of an import library. -/
theorem plain (l : Link) {f : Nat} {name : String} (h : l.object? f = some (localImport l.options.machine name)) : l.slotOf f 0 = none := by
  unfold Link.slotOf
  rw [Link.object_file h]
  simp [localImport]

/-! ## One pointer for each name -/

/-- Not a pointer that the linker makes. -/
def Loaded.Read (x : Loaded) : Prop := ∀ m name, x ≠ .object (localImport m name)

def _root_.PeLink.Input.Read (x : Input) : Prop := ∀ o, x = .object o → Loaded.Read (.object o)

/-- Work of the walk that makes no such pointer. -/
def _root_.PeLink.Task.Read : PeLink.Task → Prop
  | .load x => x.Read
  | .locals => False
  | _ => True

/-- `d` has the files of `c` and more, none of which is such a pointer. -/
def Adds (c d : Choosing) : Prop :=
  d.target = c.target ∧ ∃ more, d.resolved.files.toList = c.resolved.files.toList ++ more ∧ ∀ x ∈ more, Loaded.Read x

theorem Adds.none {c d : Choosing} (t : d.target = c.target) (h : d.resolved.files = c.resolved.files) : Adds c d := ⟨t,[],by simp [h],by simp⟩

theorem Adds.trans {a b c : Choosing} (h : Adds a b) (k : Adds b c) : Adds a c := by
  obtain ⟨t,xs,hx,rx⟩ := h
  obtain ⟨u,ys,hy,ry⟩ := k
  exact ⟨u.trans t,xs++ys,by rw [hy,hx,List.append_assoc],fun x m => (List.mem_append.mp m).elim (rx x) (ry x)⟩

open CoreLink (bind_ok)

private theorem ask_files {r t : Resolved} {names : List String} (ok : r.ask names = .ok t) : t.files = r.files := by
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok; rfl

/-- What one file adds. -/
private theorem load_files {c d : Choosing} {x : Input} {asked : List Nat} (ok : c.load x = .ok (d,asked)) :
    d.target = c.target ∧ ∃ f, d.resolved.files.toList = c.resolved.files.toList ++ [f] ∧ (∀ o, x = .object o → f = .object o) ∧ (∀ o, f = .object o → x = .object o) := by
  obtain ⟨r,hr,ok⟩ := bind_ok.mp ok
  cases x with
  | other | archive => cases hr
  | «import» f =>
    obtain ⟨_,_,hr⟩ := bind_ok.mp hr
    cases hr; cases ok
    exact ⟨rfl,.import f,by simp,by simp,by simp⟩
  | object o =>
    obtain ⟨_,_,hr⟩ := bind_ok.mp hr
    have := ask_files hr
    cases ok
    exact ⟨rfl,.object o,by simp [this],by simp,by simp⟩

private theorem load_adds {c d : Choosing} {x : Input} {asked : List Nat} (read : x.Read) (ok : c.load x = .ok (d,asked)) : Adds c d := by
  obtain ⟨t,f,files,_,is⟩ := load_files ok
  refine ⟨t,[f],files,fun y m => ?_⟩
  cases List.mem_singleton.mp m
  cases f with
  | object o => exact read o (is o rfl)
  | «import» => intro _ _ h; cases h

private theorem alternate_read (a : String × String) : (Input.object (alternate a)).Read := by
  rintro o h m name e
  cases h
  have := congrArg (fun x : Loaded => match x with | .object o => o.sections.size | _ => 0) e
  simp [alternate,localImport] at this

private theorem automatic_read (name : String) : (Input.object (PeLink.automatic name)).Read := by
  rintro o h m n e
  cases h
  have := congrArg (fun x : Loaded => match x with | .object o => o.sections.size | _ => 0) e
  simp [PeLink.automatic,alternate,localImport] at this

private theorem substitute_adds : ∀ {names : List (String × String)} {c d : Choosing} {asked : List Nat}, c.substitute names = .ok (d,asked) → Adds c d
  | [], _, _, _, ok => by cases ok; exact .none rfl rfl
  | a :: as, c, d, _, ok => by
    unfold Choosing.substitute at ok
    split at ok
    · obtain ⟨⟨e,_⟩,he,ok⟩ := bind_ok.mp ok
      obtain ⟨⟨f,_⟩,hf,ok⟩ := bind_ok.mp ok
      cases ok
      exact (load_adds (alternate_read a) he).trans (substitute_adds hf)
    · exact substitute_adds ok

private theorem ready_adds {there : Choosing → String → Bool} : ∀ {names : List (String × String)} {c d : Choosing} {asked : List Nat},
    c.substituteReady there names = .ok (d,asked) → Adds c d
  | [], _, _, _, ok => by cases ok; exact .none rfl rfl
  | a :: as, c, d, _, ok => by
    unfold Choosing.substituteReady at ok
    split at ok
    · obtain ⟨⟨e,_⟩,he,ok⟩ := bind_ok.mp ok
      obtain ⟨⟨f,_⟩,hf,ok⟩ := bind_ok.mp ok
      cases ok
      exact (load_adds (alternate_read a) he).trans (ready_adds hf)
    · exact ready_adds ok

private theorem supply_files {file : String → ObjectFile} : ∀ {names : List String} {c d : Choosing} {asked : List Nat}, c.supply file names = .ok (d,asked) →
    d.target = c.target ∧ d.resolved.files.toList = c.resolved.files.toList ++ names.map fun n => .object (file n)
  | [], _, _, _, ok => by cases ok; simp
  | n :: ns, c, d, _, ok => by
    obtain ⟨⟨e,_⟩,he,ok⟩ := bind_ok.mp ok
    obtain ⟨⟨f,_⟩,hf,ok⟩ := bind_ok.mp ok
    cases ok
    obtain ⟨t,x,files,is,_⟩ := load_files he
    obtain ⟨u,more⟩ := supply_files hf
    exact ⟨u.trans t,by rw [more,files,is _ rfl]; simp⟩

/-- One piece of work. -/
theorem step_adds {c d : Choosing} {t : PeLink.Task} {asked : List Nat} (read : t.Read) (ok : c.step t = .ok (d,asked)) : Adds c d := by
  cases t with
  | load x => exact load_adds read ok
  | offer => cases ok; exact .none rfl rfl
  | libraries => cases ok; exact .none rfl rfl
  | ask names =>
    obtain ⟨r,hr,ok⟩ := bind_ok.mp ok
    cases ok; exact .none rfl (ask_files hr)
  | offered names =>
    obtain ⟨r,hr,ok⟩ := bind_ok.mp ok
    cases ok; exact .none rfl (ask_files hr)
  | ready | chains =>
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    exact ready_adds ok
  | guesses => exact substitute_adds ok
  | automatic =>
    obtain ⟨t,files⟩ := supply_files ok
    refine ⟨t,_,files,fun x m => ?_⟩
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp m
    exact automatic_read n _ rfl
  | own =>
    simp only [Choosing.step] at ok
    split at ok
    · obtain ⟨r,hr,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,hr⟩ := bind_ok.mp hr
      cases ok; cases hr; exact .none rfl rfl
    · cases ok; exact .none rfl rfl
  | locals => exact read.elim

/-- The files of `d` are those of `c`, others that were read, and one pointer for each of some names, no name twice. -/
def Makes (c d : Choosing) : Prop :=
  d.target = c.target ∧ ∃ (front back : List Loaded) (names : List String), d.resolved.files.toList = c.resolved.files.toList ++ front ++ names.map (fun n => .object (localImport c.target n)) ++ back ∧
    (∀ x ∈ front, Loaded.Read x) ∧ (∀ x ∈ back, Loaded.Read x) ∧ names.Nodup

theorem Adds.makes {c d : Choosing} (h : Adds c d) : Makes c d := by
  obtain ⟨t,more,files,read⟩ := h
  exact ⟨t,more,[],[],by simp [files],read,by simp,.nil⟩

theorem Adds.before {a b c : Choosing} (h : Adds a b) (k : Makes b c) : Makes a c := by
  obtain ⟨t,xs,hx,rx⟩ := h
  obtain ⟨u,front,back,names,files,rf,rb,once⟩ := k
  exact ⟨u.trans t,xs++front,back,names,by rw [files,hx,t]; simp,fun x m => (List.mem_append.mp m).elim (rx x) (rf x),rb,once⟩

theorem Makes.after {a b c : Choosing} (h : Makes a b) (k : Adds b c) : Makes a c := by
  obtain ⟨u,front,back,names,files,rf,rb,once⟩ := h
  obtain ⟨t,xs,hx,rx⟩ := k
  exact ⟨t.trans u,front,back++xs,names,by rw [hx,files]; simp,rf,fun x m => (List.mem_append.mp m).elim (rb x) (rx x),once⟩

/-- Each name is in the table once. -/
private theorem undefined_once {t : Table Claim} (exact_ : t.Exact) : t.undefined.Nodup := by
  have all : (t.globals.toList.map (·.name)).Nodup := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj lt e => ?_
    simp only [List.length_map,Array.length_toList] at hi hj
    simp only [List.getElem_map,Array.getElem_toList] at e
    have one := (exact_ t.globals[i].name i).mpr ⟨_,Array.getElem?_eq_getElem hi,rfl⟩
    have two := (exact_ t.globals[i].name j).mpr ⟨_,Array.getElem?_eq_getElem hj,e.symm⟩
    exact absurd (Option.some.inj (one.symm.trans two)) (Nat.ne_of_lt lt)
  exact all.sublist (List.filter_sublist.map _)

private theorem slotless_once {c : Choosing} (exact_ : c.resolved.table.Exact) : c.slotless.Nodup := by
  have whole : ∀ {a : String}, a.startsWith "__imp_" = true → a.toList = "__imp_".toList ++ (a.drop 6).toString.toList := by
    intro a h
    obtain ⟨rest,e⟩ := String.startsWith_string_iff.mp h
    have : (a.drop 6).toString.toList = a.toList.drop 6 := String.toList_copy_drop
    rw [this,← e]
    rfl
  -- What the slot of a name is for says which slot it is.
  have back : ∀ {a x : String}, (if a.startsWith "__imp_" then (let name := (a.drop 6).toString; if ((c.resolved.table.find? name).bind (·.chosen)).isSome then some name else none) else none) = some x →
      a.toList = "__imp_".toList ++ x.toList := by
    intro a x h
    split at h
    · rename_i begins
      dsimp only at h
      split at h
      · cases h; exact whole begins
      · cases h
    · cases h
  unfold Choosing.slotless
  exact List.pairwise_filterMap.mpr ((undefined_once exact_).imp fun ne x hx y hy e => ne (String.toList_injective ((back hx).trans (e ▸ (back hy).symm))))

private theorem steps_adds {c d : Choosing} {es : List PeLink.Task} {is : List Nat} (h : Choosing.walk.Steps c es is d) (read : ∀ e ∈ es, e.Read) : Adds c d := by
  induction h with
  | none => exact .none rfl rfl
  | more step _ ih => exact (step_adds (read _ (by simp)) step).trans (ih fun e m => read e (by simp [m]))

private theorem steps_built {c d : Choosing} {es : List PeLink.Task} {is : List Nat} (h : Choosing.walk.Steps c es is d) (built : c.resolved.Built) : d.resolved.Built :=
  h.keep (P := fun c => c.resolved.Built) step_built built

private theorem steps_split {d : Choosing} {bs : List PeLink.Task} : ∀ {as : List PeLink.Task} {c : Choosing} {is : List Nat}, Choosing.walk.Steps c (as++bs) is d →
    ∃ u js ks, Choosing.walk.Steps c as js u ∧ Choosing.walk.Steps u bs ks d
  | [], c, is, h => ⟨c,[],is,.none c,h⟩
  | a :: as, c, _, h => by
    cases h with
    | more step rest =>
      obtain ⟨u,js,ks,front,back⟩ := steps_split rest
      exact ⟨u,_,ks,.more step front,back⟩

/-- Pointers are made in one step of the last work. -/
private theorem steps_make {c d : Choosing} {es xs : List PeLink.Task} {is : List Nat} (built : c.resolved.Built) (h : Choosing.walk.Steps c es is d)
    (all : es.Perm (.locals :: xs)) (read : ∀ x ∈ xs, x.Read) : Makes c d := by
  obtain ⟨as,bs,rfl⟩ := List.append_of_mem (all.mem_iff.mpr (List.mem_cons_self ..))
  have rest : (as++bs).Perm xs := (List.perm_middle.symm.trans all).cons_inv
  have read : ∀ x ∈ as++bs, x.Read := fun x m => read x (rest.mem_iff.mp m)
  obtain ⟨u,_,_,front,back⟩ := steps_split h
  cases back with
  | @more _ v _ _ _ _ _ step back =>
    have first := steps_adds front fun x m => read x (List.mem_append_left _ m)
    obtain ⟨t,files⟩ := supply_files (show u.supply (localImport u.target) u.slotless = _ from step)
    have made : Makes u v := ⟨t,[],[],_,by simpa using files,by simp,by simp,slotless_once (steps_built front built).finds⟩
    exact (first.before made).after (steps_adds back fun x m => read x (List.mem_append_right _ m))

/-- All that a library can give is read. -/
def Clean (pool : CoreLink.Pool PeLink.Task) : Prop := ∀ i work, pool.work? i = some work → ∀ e ∈ work, e.Read

private theorem loads_read {pool : CoreLink.Pool PeLink.Task} (clean : Clean pool) (loaded : List Nat) : ∀ e ∈ loaded.flatMap fun i => (pool.work? i).getD [], e.Read := by
  intro e m
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp m
  cases h : pool.work? i with
  | none => rw [h] at m; cases m
  | some work => rw [h] at m; exact clean i work h e m

private theorem run_adds {c d : Choosing} {pool rest : CoreLink.Pool PeLink.Task} {work : List PeLink.Task} (clean : Clean pool) (read : ∀ e ∈ work, e.Read)
    (ok : Choosing.walk.run c pool work = .ok (d,rest)) : Adds c d ∧ Clean rest := by
  obtain ⟨loaded,⟨es,_,steps,perm,_⟩,_,left⟩ := CoreLink.Walk.run_exact ok
  refine ⟨steps_adds steps fun e m => (List.mem_append.mp (perm.mem_iff.mp m)).elim (read e) (loads_read clean loaded e),fun i work h => ?_⟩
  rw [left i] at h
  split at h
  · cases h
  · exact clean i work h

private theorem take_clean {pool : CoreLink.Pool PeLink.Task} (clean : Clean pool) (is : List Nat) : Clean (pool.take is).1 ∧ ∀ e ∈ (pool.take is).2, e.Read := by
  obtain ⟨taken,_,_,work,left⟩ := CoreLink.Pool.take_exact (p := pool) (is := is)
  refine ⟨fun i work h => ?_,work ▸ loads_read clean taken⟩
  rw [left i] at h
  split at h
  · cases h
  · exact clean i work h

/-- **The rounds of the claim's walk make one pointer for a name at most.** Both ways to choose files end in them. -/
theorem settle_makes {offered : List String} : ∀ {fuel : Nat} {last : Bool} {c : Choosing} {pool : CoreLink.Pool PeLink.Task} {work : List PeLink.Task} {r : Resolved},
    c.resolved.Built → Clean pool → (∀ e ∈ work, e.Read) → c.settle offered fuel last pool work = .ok r → ∃ d, d.resolved = r ∧ Makes c d
  | 0, _, _, _, _, _, _, _, _, ok => by cases ok
  | fuel+1, last, c, pool, work, r, built, clean, read, ok => by
    unfold Choosing.settle at ok
    obtain ⟨⟨d,first⟩,round,ok⟩ := bind_ok.mp ok
    have built := step_built _ _ _ _ built round
    have one : Adds c d := by
      cases last with
      | true => exact step_adds (t := .chains) trivial round
      | false => exact step_adds (t := .ready) trivial round
    dsimp only at ok
    split at ok
    · obtain ⟨⟨e,rest⟩,ran,ok⟩ := bind_ok.mp ok
      cases ok
      obtain ⟨loaded,⟨es,_,steps,perm,_⟩,_,_⟩ := CoreLink.Walk.run_exact ran
      refine ⟨e,rfl,one.before (steps_make built steps (xs := .own :: loaded.flatMap fun i => (pool.work? i).getD []) (perm.trans (.swap ..)) fun x m => ?_)⟩
      rcases List.mem_cons.mp m with rfl | m
      · trivial
      · exact loads_read clean loaded x m
    · obtain ⟨⟨e,more⟩,asks,ok⟩ := bind_ok.mp ok
      have built := step_built _ _ _ _ built asks
      have two := one.trans (step_adds (t := .offered offered) trivial asks)
      dsimp only at ok
      obtain ⟨clean',new⟩ := take_clean clean (first ++ more)
      split at ok
      · obtain ⟨⟨f,rest⟩,ran,ok⟩ := bind_ok.mp ok
        obtain ⟨three,clean''⟩ := run_adds clean' (fun x m => (List.mem_append.mp m).elim (read x) (new x)) ran
        obtain ⟨g,is,made⟩ := settle_makes (walk_built built ran) clean'' (by simp) ok
        exact ⟨g,is,(two.trans three).before made⟩
      · obtain ⟨⟨f,rest⟩,ran,ok⟩ := bind_ok.mp ok
        obtain ⟨three,clean''⟩ := run_adds clean' (fun x m => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at m
          rcases m with rfl | rfl <;> trivial) ran
        obtain ⟨g,is,made⟩ := settle_makes (walk_built built ran) clean'' (by simp) ok
        exact ⟨g,is,(two.trans three).before made⟩

/-- Tentative storage makes no such pointer of a file. -/
theorem lowered_from (limit : Nat) (alignments : Array (String × Nat)) (t : Table Claim) (files : Array Loaded) :
    ∀ (f : Nat) (p : ObjectFile), (PeLink.Link.lowerCommons limit alignments t files)[f]? = some (.object p) → ∃ q, files[f]? = some (.object q) ∧ (p = q ∨ ∃ s, p.sections.back? = some s ∧ s.name = ".bss") := by
  let From (out : Array Loaded) : Prop := ∀ (f : Nat) (p : ObjectFile), out[f]? = some (.object p) → ∃ q, files[f]? = some (.object q) ∧ (p = q ∨ ∃ s, p.sections.back? = some s ∧ s.name = ".bss")
  change From _
  unfold PeLink.Link.lowerCommons
  simp only [Id.run_bind,Id.run_pure]
  rw [← Array.forIn_toList]
  refine kept_true From _ _ _ (fun f p h => ⟨p,h,.inl rfl⟩) fun g _ out hout => ?_
  split
  · rename_i f k n _
    intro f' p hp
    unfold PeLink.Link.changeObject at hp
    simp only [Id.run_pure,ForInStep.value] at hp
    rw [Array.getElem?_modify] at hp
    split at hp
    · obtain ⟨x,hx,e⟩ := Option.map_eq_some_iff.mp hp
      cases x with
      | «import» => cases e
      | object o =>
        cases e
        obtain ⟨q,hq,_⟩ := hout f' o hx
        exact ⟨q,hq,.inr ⟨_,Array.back?_push,rfl⟩⟩
    · exact hout f' p hp
  · exact hout

/-- Where the pointers are. -/
theorem Makes.once {c d : Choosing} (h : Makes c d) (read : ∀ x ∈ c.resolved.files.toList, Loaded.Read x) (some_ : c.resolved.files.size ≠ 0) :
    (∀ (f g : Nat) name, d.resolved.files[f]? = some (.object (localImport c.target name)) → d.resolved.files[g]? = some (.object (localImport c.target name)) → f = g) ∧
      ∀ name, d.resolved.files[0]? ≠ some (.object (localImport c.target name)) := by
  obtain ⟨_,front,back,names,files,rf,rb,once⟩ := h
  have name_ : ∀ {a b : String}, Loaded.object (localImport c.target a) = .object (localImport c.target b) → a = b := fun {a b} h => by
    have := congrArg (fun x : Loaded => match x with | .object o => (o.symbols[1]?).map fun s : Symbol => s.name | _ => none) h
    simpa [localImport] using this
  -- A pointer is one of the list in the middle.
  have middle : ∀ {f : Nat} {name : String}, d.resolved.files[f]? = some (.object (localImport c.target name)) → c.resolved.files.size+front.length ≤ f ∧
      names[f-(c.resolved.files.size+front.length)]? = some name := by
    intro f name hf
    rw [← Array.getElem?_toList,files] at hf
    by_cases before : f < c.resolved.files.size+front.length
    · rw [List.append_assoc,List.getElem?_append_left (by simpa using before)] at hf
      exact ((List.mem_append.mp (List.mem_of_getElem? hf)).elim (read _) (rf _) _ name rfl).elim
    rw [List.append_assoc,List.getElem?_append_right (by simp; omega)] at hf
    simp only [List.length_append,Array.length_toList] at hf
    by_cases inside : f-(c.resolved.files.size+front.length) < names.length
    · rw [List.getElem?_append_left (by simpa using inside),List.getElem?_map] at hf
      obtain ⟨n,hn,e⟩ := Option.map_eq_some_iff.mp hf
      exact ⟨by omega,by rw [hn,name_ e]⟩
    · rw [List.getElem?_append_right (by simp; omega)] at hf
      exact (rb _ (List.mem_of_getElem? hf) _ name rfl).elim
  refine ⟨fun f g name hf hg => ?_,fun name h => by have := (middle h).1; omega⟩
  obtain ⟨lf,nf⟩ := middle hf
  obtain ⟨lg,ng⟩ := middle hg
  obtain ⟨hi,ei⟩ := List.getElem?_eq_some_iff.mp nf
  obtain ⟨hj,ej⟩ := List.getElem?_eq_some_iff.mp ng
  have pairs := List.pairwise_iff_getElem.mp once
  rcases Nat.lt_trichotomy (f-(c.resolved.files.size+front.length)) (g-(c.resolved.files.size+front.length)) with lt | e | gt
  · exact absurd (ei.trans ej.symm) (pairs _ _ hi hj lt)
  · omega
  · exact absurd (ej.trans ei.symm) (pairs _ _ hj hi gt)

/-- **What the layout asks of the claim's files.** `chosen` is what the claim's walk ends with (`settle_makes`), before tentative storage gets sections, and `c` what it began with: at least
the linker's own file. No file that was read looks like a pointer that the linker makes, and `read` says that Bald read as many sections as the claim. -/
theorem kinds {x : Selected} {l : Link} (hx : x.Fits l) {limit : Nat} {alignments : Array (String × Nat)} {table : Table Claim} {c chosen : Choosing}
    (is : l.resolved.files = PeLink.Link.lowerCommons limit alignments table chosen.resolved.files) (makes : Makes c chosen) (target : c.target = l.options.machine)
    (known : ∀ y ∈ c.resolved.files.toList, Loaded.Read y) (some_ : c.resolved.files.size ≠ 0)
    (read : ∀ (f o : Nat) (b : ObjectFile), x.object f = some o → x.file o = some b → ∃ q, chosen.resolved.files[f]? = some (.object q) ∧ q.sections.size = b.sections.size ∧
      ∀ (k : Nat) (s : Symbol) (n : Nat), q.symbols[k]? = some s → s.location = .inside n → n < q.sections.size) : Kinds x l := by
  have before : ∀ {f name}, l.object? f = some (localImport l.options.machine name) → chosen.resolved.files[f]? = some (.object (localImport c.target name)) := by
    intro f name h
    have h := Link.object_file h
    rw [is] at h
    obtain ⟨q,hq,e⟩ := lowered_from _ _ _ _ _ _ h
    rcases e with e | ⟨s,hs,bss⟩
    · rw [target,e]; exact hq
    · have : s.name = ".rdata" := by
        simp [localImport] at hs
        rw [← hs]
      rw [this] at bss
      exact absurd bss (by decide)
  obtain ⟨cell,own⟩ := makes.once known some_
  exact {
    cells := fun f name h => (hx.cells f name h).1
    cell := fun f g name hf hg => cell f g name (before hf) (before hg)
    own := fun name h => own name (before h)
    plain := fun _ _ => plain l
    common := fun f p b o j k s t s' t' n hf hb hp hs ht hs' ht' loc loc' at_ at' => by
      obtain ⟨q,hq,size,inside⟩ := read f o b hf hb
      obtain ⟨p',hp',low⟩ := lowered limit alignments table chosen.resolved.files f q hq inside
      rw [← is,Link.object_file hp] at hp'
      cases hp'
      obtain ⟨b',p',hb',hp',same⟩ := hx.same f o hf
      cases hb.symm.trans hb'
      cases hp.symm.trans hp'
      obtain ⟨u,hu,_,_,kind⟩ := same.symbols k t ht
      cases ht'.symm.trans hu
      have after : b.sections.size ≤ n := by
        rcases kind with ⟨e,_⟩ | ⟨_,_,m,e,le⟩
        · rw [loc',at'] at e; cases e
        · rw [at'] at e; cases e; exact le
      exact (low.apart k t n ht at' (size ▸ after)).2 j s hs at_ }

#print axioms lowered
#print axioms settle_makes
#print axioms kinds
end PeLink.Meaning
