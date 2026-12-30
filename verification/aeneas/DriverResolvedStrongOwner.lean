import DriverStrongHome
import SystemLinkPrepareProofs

/-! The ordinary reference contest, independently of the translated walk.
A surviving strong row forces rank three in the absence of a script
assignment. Recover the file and symbol from the winning offer, even
when the entry sequence also contains shared libraries. -/
namespace DriverResolvedStrong
open SystemLink SystemLink.Meaning DriverStrongHome
open CoreLink (Offer)
set_option maxHeartbeats 1000000

/-- Defined global rows use ordinary ELF bindings and a single spelling. -/
def Plain (files : Array ObjectFile) : Prop :=
  ∀ f, f < files.size → ∀ j, j < files[f]!.symbols.size →
    files[f]!.symbols[j]!.binding ≠ 0 → files[f]!.symbols[j]!.location ≠ .undefined →
    0 < j ∧ definedNames files[f]!.symbols[j]!.name = [files[f]!.symbols[j]!.name] ∧
    (files[f]!.symbols[j]!.binding = 1 ∨ files[f]!.symbols[j]!.binding = 2)

variable {q : Request} {p : Selection} {k : Key} {f j : Nat} {c : Choosing}
  {xs : List Input} {es : List Entered} {n : String}

private theorem original (h : q.Chooses xs c es) (x86 : c.machine = .x86)
    {a b s} (mem : Entered.object a b s ∈ es) : a = b := by
  have arch : a.machine = .x86 := (show a.machine = c.machine from h.history.machine _ mem).trans x86
  obtain ⟨l,r,eq⟩ := List.append_of_mem mem
  have tidy := (h.history.groups _ _ _ _ _ eq).1
  simp only [Tidy.run,arch] at tidy
  exact Except.ok.inj tidy

private theorem contestant (h : q.Chooses xs c es) (x86 : c.machine = .x86)
    {a : ObjectFile} {s : Std.HashSet Nat} (file : c.files[f]? = some a)
    (drop : c.dropped[f]? = some s) (offer : (⟨n,j,.regular false⟩ : Offer Claim) ∈ (a.summary s).offers) :
    ∃ i, (i,⟨n,j,.regular false⟩) ∈ definitions q.base es n := by
  rw [← Array.getElem?_toList,h.history.files,List.getElem?_map] at file
  rw [← Array.getElem?_toList,h.history.dropped,List.getElem?_map] at drop
  obtain ⟨⟨_,_,_⟩,pos,rfl⟩ := Option.map_eq_some_iff.mp file
  rw [pos] at drop
  cases drop
  obtain ⟨e,mem,atFile⟩ := List.mem_filterMap.mp (List.mem_of_getElem? pos)
  obtain ⟨i,entry⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨i+1,CoreLink.mem_offersOf.mpr ⟨e.summary,?_,?_,rfl⟩⟩
  · rw [List.getElem?_cons_succ,List.getElem?_map,entry]; rfl
  · cases e with
    | shared => cases atFile
    | object a b s =>
      cases atFile
      rw [Entered.summary,original h x86 mem]
      exact offer

private theorem candidate {files : Array ObjectFile} (plain : Plain files)
    (win : Strong files n f j) {s : Std.HashSet Nat}
    (kept : files[f]!.loses s files[f]!.symbols[j]! = false) :
    (⟨n,j,.regular false⟩ : Offer Claim) ∈ (files[f]!.summary s).offers := by
  have nonlocal := show files[f]!.symbols[j]!.binding ≠ 0 by simp [win.binding]
  have defined : files[f]!.symbols[j]!.location ≠ .undefined := by
    rcases win.defined with ⟨_,h⟩ | h <;> simp [h]
  obtain ⟨pos,names,_⟩ := plain f win.file j win.row nonlocal defined
  have row := win.row
  apply ((ObjectFile.summary_exact _ _).1 _).mpr
  refine ⟨j,?_,nonlocal,?_,kept,?_,rfl,?_⟩
  · rw [List.mem_range']
    exact ⟨j-1,by omega,by omega⟩
  · rcases win.defined with ⟨_,loc⟩ | loc <;> simp [loc]
  · simp [names,win.spelling.symm]
  · rcases win.defined with ⟨_,loc⟩ | loc <;> simp [InputSymbol.claim,loc,win.binding]

private theorem identifies {files : Array ObjectFile} (plain : Plain files)
    {a : ObjectFile} {s : Std.HashSet Nat} {o : Offer Claim}
    (file : files[f]? = some a) (mem : o ∈ (a.summary s).offers)
    (rank : o.claim.rank = 3) : Strong files o.name f o.symbol := by
  have flt := (Array.getElem?_eq_some_iff.mp file).1
  have eq : files[f]! = a := by simp [getElem!_def,file]
  subst a
  obtain ⟨i,range,bind,defn,_,name,sym,claim⟩ := ((ObjectFile.summary_exact _ _).1 o).mp mem
  rw [List.mem_range'] at range
  have lt : i < files[f]!.symbols.size := by omega
  obtain ⟨_,names,one⟩ := plain f flt i lt bind defn
  rw [names,List.mem_singleton] at name
  rw [claim] at rank
  rw [sym]
  refine ⟨flt,lt,name.symm,?_,?_⟩
  · rcases one with one | two
    · exact one
    · unfold InputSymbol.claim at rank
      split at rank <;> simp [two,Claim.rank] at rank
  · cases loc : files[f]!.symbols[i]!.location with
    | common => simp [InputSymbol.claim,loc,Claim.rank] at rank
    | undefined => exact absurd loc defn
    | inside t => exact .inl ⟨t,rfl⟩
    | absolute => exact .inr rfl

/-- Rank three is forced by one surviving strong input. Any winning
position therefore gives a strong row in the corresponding stored file. -/
private theorem winningRow (h : q.Chooses xs c es) (x86 : c.machine = .x86)
    (plain : Plain c.files) (free : ∀ o ∈ q.base.offers, o.name ≠ n)
    {i : Nat} (offer : (i,⟨n,j,.regular false⟩) ∈ definitions q.base es n) :
    ∃ f' j', Strong c.files n f' j' ∧ c.owner n = (.regular f' j',false) := by
  rcases h.history.owner_wins h.sorted n with ⟨none_,_⟩ | ⟨w,wins,owns⟩
  · rw [none_] at offer
    cases offer
  have top : 3 ≤ w.claim.rank := wins.top _ offer (by change 2 < 3; decide)
  obtain ⟨before,e,after,eq,file,sym,rank,_⟩ := wins.first
  have mem : (e.1,e.2) ∈ CoreLink.offersOf (q.base :: es.map Entered.summary) n := by
    rw [show CoreLink.offersOf _ n = _ from eq]
    simp
  obtain ⟨summary,atS,offered,name⟩ := CoreLink.mem_offersOf.mp mem
  rw [← file] at atS
  unfold Choosing.Owns at owns
  cases claim : w.claim with
  | assigned =>
    rw [claim] at owns
    rw [owns.1,List.getElem?_cons_zero] at atS
    cases atS
    exact absurd name (free _ offered)
  | common | shared => simp [claim,Claim.rank] at top
  | regular weak =>
    cases weak
    · rw [claim] at owns rank
      obtain ⟨p,a,b,s,f,idx,entry,stored,_,result⟩ := owns
      rw [idx,List.getElem?_cons_succ,List.getElem?_map,entry] at atS
      cases atS
      rw [Entered.summary,original h x86 (List.mem_of_getElem? entry)] at offered
      have row := identifies plain stored offered rank.symm
      rw [name,← sym] at row
      exact ⟨_,_,row,result⟩
    · simp [claim,Claim.rank] at top

/-- The search result before any layout reservations, GNU overwrites
or allocation. This conclusion does not require an unmodified global
array in the later selection. -/
theorem choosingOwner (h : q.Chooses xs c es) (x86 : c.machine = .x86)
    (plain : Plain c.files) (free : ∀ o ∈ q.base.offers, o.name ≠ n)
    (strong : Strong c.files n f j) {s : Std.HashSet Nat} (drop : c.dropped[f]? = some s)
    (survives : c.files[f]!.loses s c.files[f]!.symbols[j]! = false)
    (only : ∀ a i, Strong c.files n a i → a = f ∧ i = j) :
    c.owner n = (.regular f j,false) ∧
      (⟨n,j,.regular false⟩ : Offer Claim) ∈ (c.files[f]!.summary s).offers := by
  have offer := candidate plain strong survives
  have file : c.files[f]? = some c.files[f]! := by simp [strong.file]
  obtain ⟨_,mem⟩ := contestant h x86 file drop offer
  obtain ⟨a,i,row,owner⟩ := winningRow h x86 plain free mem
  obtain ⟨rfl,rfl⟩ := only a i row
  exact ⟨owner,offer⟩

#print axioms choosingOwner

open SystemLink.Stages (Chosen)
open CoreLink (bind_ok)

structure Ordinary (o : SystemLink.Options) : Prop where
  x86 : o.machine = .x86
  gnu : o.lazy = false
  script : o.script = none
  defs : o.definitions = []
  versions : o.versions.active = false

variable {o : SystemLink.Options} {named : List Nat}

private def Image (n : String) (f j : Nat) : Owner :=
  if n ∈ Resolved.assignedNames then .layout true else .regular f j

/-- The origin of each global. The preserved prefix allows a later
allocation of storage for a different name, in a file of its own. -/
private structure Traced (c : Choosing) (r : Resolved) : Prop where
  files : ∀ f < c.files.size, r.files[f]? = c.files[f]?
  rows : ∀ (k : Nat) g, r.globals[k]? = some g →
    ∀ f j, f < c.files.size → c.owner g.name = (.regular f j,false) → g.owner = Image g.name f j ∧ g.weak = false
  storage : ∀ s, r.storage = some s → c.files.size ≤ s

private theorem allocated {r : Resolved} (h : Traced c r) : Traced c (Linkage.allocate r) := by
  have stored := Linkage.allocate_stored r
  refine ⟨fun a lt => ?_,fun i g row f j hf own => ?_,fun s at_ => ?_⟩
  · have some_ := h.files a lt
    rw [Array.getElem?_eq_getElem lt] at some_
    exact (stored.files a (Array.getElem?_eq_some_iff.mp some_).1).trans (h.files a lt)
  rotate_left
  · rcases Linkage.allocate_storage r with same | made
    · exact h.storage s (same ▸ at_)
    · cases made.symm.trans at_
      refine Nat.le_of_not_lt fun less => ?_
      have := h.files r.files.size less
      rw [Array.getElem?_eq_getElem less] at this
      simp at this
  have lt : i < r.globals.size := by rw [← stored.size]; exact (Array.getElem?_eq_some_iff.mp row).1
  have src := Array.getElem?_eq_getElem lt
  by_cases common : ∃ n a, r.globals[i].owner = .common n a
  · obtain ⟨n,a,eq⟩ := common
    obtain ⟨_,out,_⟩ := stored.own i _ n a src eq
    cases Option.some.inj (row.symm.trans out)
    have same := (h.rows i _ src f j hf own).1
    rw [eq,Image] at same
    split at same <;> cases same
  · cases Option.some.inj (row.symm.trans (stored.same i _ src fun n a e => common ⟨n,a,e⟩))
    exact h.rows i _ src f j hf own

private theorem adjusted {r : Resolved} (gnu : o.lazy = false) (script : o.script = none)
    (defs : o.definitions = []) (src : q.source = none)
    (ok : (q.finish (q.collect c)).1.adjust o = .ok r) : Traced c r := by
  obtain ⟨_,noted,_⟩ := q.collect_noted c
  unfold Resolved.adjust at ok
  obtain ⟨_,fold,ok⟩ := bind_ok.mp ok
  rw [defs] at fold
  cases fold
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  have mapped : ∃ sections, (q.finish (q.collect c)).1 =
      {q.collect c with globals := (q.collect c).globals.map (Resolved.reserve q.boundaries sections)} := by
    unfold Request.finish
    dsimp only
    rw [src]
    exact ⟨_,rfl⟩
  obtain ⟨sections,eq⟩ := mapped
  rw [eq]
  refine ⟨fun _ _ => by dsimp only; rw [noted.same.1],fun i g row f j _ own => ?_,fun s at_ => ?_⟩
  rotate_left
  · cases noted.same.2.2.2.2.2.symm.trans at_
  simp only [Array.getElem?_map,Option.map_eq_some_iff] at row
  obtain ⟨_,⟨b,atB,rfl⟩,rfl⟩ := row
  have nm (g : Global) : (Resolved.overwrite o g).name = g.name := by unfold Resolved.overwrite; split <;> rfl
  have res (names sections) : (Resolved.reserve names sections b).name = b.name := by
    unfold Resolved.reserve
    repeat' first | rfl | split
  have old : c.owner b.name = (.regular f j,false) := by
    split at own <;> simp only [nm,res] at own <;> exact own
  obtain ⟨owner,weak⟩ := Prod.mk.inj ((noted.marks atB).1.trans old)
  by_cases mem : b.name ∈ Resolved.assignedNames <;>
    simp [Resolved.reserve,owner,Resolved.overwrite,gnu,script,Global.own,Image,weak,mem]

private theorem traced (opts : Ordinary o) (search : (request o).choose xs = .ok c)
    (run : Chosen.choose o xs named = .ok p) : Traced c p.link.source := by
  unfold Chosen.choose at run
  obtain ⟨⟨first,index⟩,settled,run⟩ := bind_ok.mp run
  obtain ⟨⟨last,_⟩,trim,run⟩ := bind_ok.mp run
  cases run
  obtain ⟨_,_,kept⟩ := trim_exact trim
  have start : Traced c first.link.source := by
    unfold settleNames at settled
    obtain ⟨⟨r,s⟩,resolve_,settled⟩ := bind_ok.mp settled
    have eq : (request o).finish ((request o).collect c) = (r,s) := by
      have strict : attempt o (request o) (supplied o xs) = .ok ((request o).finish ((request o).collect c)) := by
        simp [attempt,opts.gnu,supplied,opts.x86,Resolved.run,search]; rfl
      exact Except.ok.inj ((resolve_strict strict).symm.trans resolve_)
    have src : (request o).source = none := opts.script
    have none : s = none := by
      have second := congrArg Prod.snd eq
      unfold Request.finish at second
      dsimp only at second
      rw [src] at second
      exact second.symm
    subst s
    dsimp only at settled
    obtain ⟨r1,adjust,settled⟩ := bind_ok.mp settled
    obtain ⟨_,_,settled⟩ := bind_ok.mp settled
    obtain ⟨_,localize,settled⟩ := bind_ok.mp settled
    cases settled
    let o' := {o with script := none, interp := o.loader r}
    have h := adjusted (o := o') (c := c) (r := r1) opts.gnu rfl opts.defs src (by rw [eq]; exact adjust)
    unfold Resolved.localize at localize
    dsimp only at localize
    rw [opts.versions] at localize
    cases localize
    have no : ∀ l, Thunk.add o' l = l := by simp [o',Thunk.add,opts.x86,Thunk.branches]
    rw [no]
    exact allocated (r := r1.beside o.lazy xs) (by rw [Resolved.beside_gnu r1 opts.gnu xs]; exact ⟨h.files,h.rows,h.storage⟩)
  change Traced c last.link.source
  refine ⟨fun f lt => by rw [kept.files]; exact start.files f lt,fun i g row f j hf own => ?_,fun s at_ => ?_⟩
  rotate_left
  · rcases kept.source with ⟨_,_,eq⟩ | ⟨kept,_⟩
    · exact start.storage s (by rw [eq] at at_; exact at_)
    · rcases kept with rfl | ⟨_,_,eq⟩
      · exact start.storage s at_
      · rw [eq,(Resolved.lend_exact _ _).2.2.2.2.2.2.2.1] at at_
        exact start.storage s at_
  obtain ⟨a,atA,same,change⟩ := kept.globals row
  have name : g.name = a.name := by rw [same]
  have weak : g.weak = a.weak := by rw [same]
  rw [name] at own ⊢
  obtain ⟨win,w⟩ := start.rows _ _ atA f j hf own
  refine ⟨?_,weak.trans w⟩
  rcases change with (eq | ⟨_,_,_,_,lends,_⟩) | ⟨_,eq,_,bounds⟩ | ⟨_,_,eq,_⟩
  · exact eq.trans win
  · obtain ⟨a',s',mine,made⟩ := lends.owner
    have here : first.link.source.globals[i]! = a := by simp [getElem!_def,atA]
    rw [here,win,Image] at mine
    split at mine <;> cases mine
    have := start.storage _ made
    omega
  · rw [win,Image] at eq
    split at eq
    · rename_i mem
      simp [Resolved.assignedNames] at mem
      rcases mem with e | e | e <;> rw [e] at bounds <;> exfalso <;> revert bounds <;> decide +kernel
    · cases eq
  · rw [win,Image] at eq
    split at eq <;> cases eq

/-- The selected owner of an ordinary strong definition. GNU's three
layout assignments override even a surviving object offer. The file
and the original offer are available in both cases. -/
theorem selectedOwner (opts : Ordinary o) (search : (request o).choose xs = .ok c)
    (run : Chosen.choose o xs named = .ok p) (global : p.link.isGlobal k = true)
    (plain : Plain c.files) (strong : Strong c.files (p.link.name k) f j)
    {s : Std.HashSet Nat} (drop : c.dropped[f]? = some s)
    (survives : c.files[f]!.loses s c.files[f]!.symbols[j]! = false)
    (only : ∀ a i, Strong c.files (p.link.name k) a i → a = f ∧ i = j) :
    p.link.source.globals[k]!.owner =
      (if p.link.name k ∈ Resolved.assignedNames then .layout true else .regular f j) ∧
    p.link.source.globals[k]!.weak = false ∧ p.link.source.files[f]? = some c.files[f]! ∧
    (⟨p.link.name k,j,.regular false⟩ : Offer Claim) ∈ (p.link.source.files[f]!.summary s).offers := by
  obtain ⟨_,h,_⟩ := Request.choose_chooses search
  have free : ∀ x ∈ (request o).base.offers, x.name ≠ p.link.name k := by
    simp [Request.base,Request.assigned_none (request o) opts.script]
  obtain ⟨own,offered⟩ := choosingOwner h (h.settings.2.trans opts.x86) plain free strong drop survives only
  have t := traced opts search run
  have file : p.link.source.files[f]? = some c.files[f]! := by rw [t.files f strong.file]; simp [strong.file]
  have lt : k < p.link.source.globals.size := of_decide_eq_true global
  have atG : p.link.source.globals[k]? = some p.link.source.globals[k]! := by simp [lt]
  simp only [Linkage.name,global,ite_true] at own offered ⊢
  obtain ⟨owner,weak⟩ := t.rows _ _ atG f j strong.file own
  exact ⟨owner,weak,file,by simpa only [getElem!_def,file,Option.getD_some] using offered⟩

#print axioms selectedOwner

/-- Synthetic storage may extend the array, preserving every path
occurrence of the selected objects. -/
theorem selectedPaths (opts : Ordinary o) (search : (request o).choose xs = .ok c)
    (run : Chosen.choose o xs named = .ok p) :
    ∃ suffix, (p.link.source.files.map (·.path)).toList =
      (c.files.map (·.path)).toList ++ suffix := by
  let paths := (p.link.source.files.map (·.path)).toList
  refine ⟨paths.drop c.files.size,?_⟩
  have front : paths.take c.files.size = (c.files.map (·.path)).toList := by
    apply List.ext_getElem?
    intro i
    by_cases lt : i < c.files.size
    · simp [paths,lt,(traced opts search run).files i lt]
    · simp [paths,List.getElem?_take,lt]
  rw [← front,List.take_append_drop]

#print axioms selectedPaths
end DriverResolvedStrong
