import PeLinkAlternate

/-! A link of one object with the function `f`, the weak name `w` for it, and a call to `v`, which the option `/alternatename:v=f` gives a meaning. The Lean linker
runs here from the command on. All of its names mean `f`, and the tables that the walk of Bald would have say so. -/
open CoreLink PeLink PeLink.Link PeLink.Meaning
namespace PeLinkAlternateExample
set_option linter.unusedSimpArgs false

def f : Symbol := ⟨"f",.inside 0,0,2,true,none⟩
def w : Symbol := ⟨"w",.undefined,0,105,false,some ⟨0,3⟩⟩
def v : Symbol := ⟨"v",.undefined,0,2,true,none⟩
def object : ObjectFile := ⟨"a.obj",some .x64,#[⟨".text",0x60000020,none,8,⟨.replicate 8 0⟩,#[⟨4,4,2,0⟩],none⟩],#[f,w,v],[],0,#[]⟩
/-- The linker's own file. It has no names here. -/
def own : ObjectFile := ⟨"<linker>",none,#[],#[],[],0,#[]⟩
def request : Request := {own := some own, inputs := [.object object], alternates := [("v","f")], weaks := .single}

theorem offers : object.summary {} =
    ⟨"a.obj",#[⟨"f",0,.regular⟩,⟨"w",1,.fallback (some "f") false 3⟩],#[⟨"v",2,true,true⟩]⟩ := by
  simp [ObjectFile.summary,ObjectFile.offer,ObjectFile.leads,object,f,w,v,Symbol.isGlobal,Symbol.needs,List.range_succ,Option.filter]
theorem offers' : (alternate ("v","f")).summary {} = ⟨(alternate ("v","f")).path,#[⟨"v",0,.fallback (some "f") false 3⟩],#[⟨"f",1,true,true⟩]⟩ := by
  simp [ObjectFile.summary,ObjectFile.offer,ObjectFile.leads,alternate,Symbol.isGlobal,Symbol.needs,List.range_succ,Option.filter]

theorem words : object.words = [] := by simp [ObjectFile.words,object]
theorem words' : (alternate ("v","f")).words = [] := by simp [ObjectFile.words,alternate]
theorem lost (join : Join Claim) (t : Table Claim) : object.losers join t = {} := by simp [ObjectFile.losers,object]
theorem lost' (join : Join Claim) (t : Table Claim) : (alternate ("v","f")).losers join t = {} := by simp [ObjectFile.losers,alternate]

def table1 : Table Claim := ⟨#["<linker>","a.obj"],#[⟨"f",some ⟨1,0,.regular⟩,false,false⟩,⟨"w",some ⟨1,1,.fallback (some "f") false 3⟩,false,false⟩,⟨"v",none,true,true⟩],
  ((({} : Std.HashMap String Nat).insert "f" 0).insert "w" 1).insert "v" 2⟩
def table2 : Table Claim := ⟨#["<linker>","a.obj",(alternate ("v","f")).path],#[⟨"f",some ⟨1,0,.regular⟩,true,true⟩,⟨"w",some ⟨1,1,.fallback (some "f") false 3⟩,false,false⟩,⟨"v",some ⟨2,0,.fallback (some "f") false 3⟩,true,true⟩],
  table1.index⟩
def zero : Resolved := {table := ⟨#["<linker>"],#[],{}⟩, files := #[.object own], weaks := .single, own := true}
def one : Resolved := {table := table1, files := #[.object own,.object object], weaks := .single, own := true}
def two : Resolved := {table := table2, files := #[.object own,.object object,.object (alternate ("v","f"))], weaks := .single, own := true}

theorem begin_ : Resolved.begin {weaks := .single} own = .ok zero := by
  simp [Resolved.begin,ObjectFile.summary,own,Table.add,Table.need,bind,Except.bind,pure,Except.pure,zero]
theorem load1 : zero.load (.object object) = .ok one := by
  simp [zero,Resolved.load,lost,offers,ObjectFile.values,words,Resolved.ask,Table.add,Table.need,Table.put,Table.define,Table.demand,bind,Except.bind,pure,Except.pure,one,table1]
theorem load2 : one.load (.object (alternate ("v","f"))) = .ok two := by
  simp [Resolved.load,lost',offers',ObjectFile.values,words',Resolved.ask,Table.add,Table.need,Table.put,Table.define,Table.demand,bind,Except.bind,pure,Except.pure,one,two,table1,table2,
    Std.HashMap.getElem_insert]

/-! ## The run -/

def c0 : Choosing := {resolved := zero, alternates := [("v","f")]}
def c1 : Choosing := {c0 with resolved := one}
def c2 : Choosing := {c0 with resolved := two, alternates := [("v","f")]}

theorem find (n : String) : table2.find? n = if n = "v" then table2.globals[2]? else if n = "w" then table2.globals[1]? else if n = "f" then table2.globals[0]? else none := by
  unfold Table.find?
  rw [show table2.index[n]? = if n = "v" then some 2 else if n = "w" then some 1 else if n = "f" then some 0 else none by
    simp only [table2,table1,Std.HashMap.getElem?_insert,beq_iff_eq,eq_comm (b := n)]
    simp]
  split
  · rfl
  split
  · rfl
  split <;> rfl
theorem find1 (n : String) : table1.find? n = if n = "v" then table1.globals[2]? else if n = "w" then table1.globals[1]? else if n = "f" then table1.globals[0]? else none := by
  unfold Table.find?
  rw [show table1.index[n]? = if n = "v" then some 2 else if n = "w" then some 1 else if n = "f" then some 0 else none by
    simp only [table1,Std.HashMap.getElem?_insert,beq_iff_eq,eq_comm (b := n)]
    simp]
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem libraries (o : ObjectFile) (h : o.words = []) (b) : o.libraries b = ([],b) := by simp [ObjectFile.libraries,h]

theorem step1 : c0.load (.object object) = .ok (c1,[]) := by
  have := load1
  simp only [Choosing.load,c0,this,bind,Except.bind,libraries _ words,ObjectFile.values,words]
  simp [c1,c0,one,object,Table.supplier,pure,Except.pure]
theorem step2 : c1.load (.object (alternate ("v","f"))) = .ok (c2,[]) := by
  simp only [Choosing.load,c1,load2,bind,Except.bind,libraries _ words',ObjectFile.values,words']
  simp [c2,c0,two,alternate,Table.supplier,pure,Except.pure]

theorem sorted_ {c : Choosing} (h : c.alternates = [("v","f")]) : c.sorted = .ok [("v","f")] := by
  simp only [Choosing.sorted,h]
  simp [pure,Except.pure,bind,Except.bind]
theorem undefined_ : two.table.undefined = [] := by simp [two,table2,Table.undefined]

theorem ready (last : Bool) : c1.step (if last then .chains else .ready) = .ok (c2,[]) := by
  have missing : c1.resolved.table.missing "v" = true := by
    show table1.missing "v" = true
    unfold Table.missing; rw [find1]; rfl
  have offers : c1.offers "f" = true := by
    show (_ || ((table1.find? "f").bind (·.chosen)).isSome) = true
    rw [find1]; simp [table1]
  have none_ : c1.suppliers.contains "v" = false := by simp [c1,c0]
  have done : ∀ there : Choosing → String → Bool, there c1 "f" = true → c1.substituteReady there [("v","f")] = .ok (c2,[]) := fun there h => by
    simp [Choosing.substituteReady,missing,none_,h,step2,bind,Except.bind,pure,Except.pure]
  cases last
  · simp only [Bool.false_eq_true,ite_false,Choosing.step,sorted_ (c := c1) rfl,bind,Except.bind]
    exact done _ offers
  · simp only [ite_true,Choosing.step,sorted_ (c := c1) rfl,bind,Except.bind]
    exact done _ (by simp [Choosing.leads,offers])
theorem again (last : Bool) : c2.step (if last then .chains else .ready) = .ok (c2,[]) := by
  have missing : c2.resolved.table.missing "v" = false := by
    show table2.missing "v" = false
    unfold Table.missing; rw [find]; rfl
  cases last <;> simp [Choosing.step,sorted_ (c := c2) rfl,Choosing.substituteReady,missing,bind,Except.bind]

theorem asks_none (c : Choosing) : c.ask [] = .ok (c,[]) := by simp [Choosing.ask,Resolved.ask,Table.need,bind,Except.bind,pure,Except.pure]

theorem run_nil {σ ε : Type} {x : Walk σ ε} {s : σ} {pool : Pool ε} : x.run s pool [] = .ok (s,pool) := by unfold Walk.run Walk.go; rfl
theorem run_cons {s t : Choosing} {pool : Pool Task} {e : Task} {es : List Task} (one : s.step e = .ok (t,[])) :
    Choosing.walk.run s pool (e::es) = Choosing.walk.run t pool es := by
  unfold Walk.run
  conv => lhs; unfold Walk.go
  simp [Choosing.walk,one,Pool.take]

theorem settled (fuel : Nat) : c1.settle [] (fuel+3) false #[] [] = .ok two := by
  have offered (c : Choosing) : c.step (.offered []) = .ok (c,[]) := asks_none c
  have size1 : c1.resolved.files.size = 2 := rfl
  have size2 : c2.resolved.files.size = 3 := rfl
  -- The first round loads the file for `v`, the second finds nothing more, and the last looks for chains.
  have last : ∀ fuel, c2.settle [] (fuel+1) true #[] [] = .ok two := fun fuel => by
    have own : c2.step .own = .ok (c2,[]) := by simp [Choosing.step,c2,c0,two,Resolved.finish,ObjectFile.summary,PeLinkAlternateExample.own,bind,Except.bind,pure,Except.pure]
    have locals : c2.step .locals = .ok (c2,[]) := by
      simp [Choosing.step,Choosing.slotless,show c2.resolved.table.undefined = [] from undefined_,Choosing.supply]
    unfold Choosing.settle
    rw [again true]
    simp only [bind,Except.bind,bne_self_eq_false,Bool.not_false,Bool.and_self,ite_true,run_cons own,run_cons locals,run_nil]
    rfl
  have second : ∀ fuel, c2.settle [] (fuel+2) false #[] [] = .ok two := fun fuel => by
    have guesses : c2.step .guesses = .ok (c2,[]) := by
      simp [Choosing.step,Choosing.guesses,show c2.resolved.table.undefined = [] from undefined_,Choosing.substitute]
    have automatic : c2.step .automatic = .ok (c2,[]) := by
      simp [Choosing.step,Choosing.importable,show c2.automatic = false from rfl,Choosing.supply]
      rfl
    unfold Choosing.settle
    rw [again false]
    simp only [bind,Except.bind,bne_self_eq_false,offered,Pool.take,run_cons guesses,run_cons automatic,run_nil]
    simpa [Pool.take] using last fuel
  unfold Choosing.settle
  rw [ready false]
  simp only [bind,Except.bind,offered,Pool.take,size1,size2,run_nil]
  simpa [Pool.take,run_nil] using second fuel

theorem ran : Resolved.choose request 1 = .ok two := by
  have run : Resolved.run {request with lax := false} = .ok two := by
    unfold Resolved.run
    generalize rounds : 1024 = n
    obtain ⟨n,rfl⟩ : ∃ m, n = m+3 := ⟨1021,rounds.symm⟩
    simp only [request,List.foldl_cons,List.foldl_nil,Input.shelve,bind,Except.bind,Option.elim_some,begin_]
    have empty : Std.HashMap.fold (fun (m : Std.HashMap String Nat) (name : String) (i : Nat) => (#[][i]? : Option Nat).elim m (m.insert name)) ∅ (∅ : Std.HashMap String Nat) = ∅ := by
      simp [Std.HashMap.fold_eq_foldl_toList]
    have asks : c0.step (.ask []) = .ok (c0,[]) := asks_none c0
    have load : c0.step (.load (.object object)) = .ok (c1,[]) := step1
    have libraries : c1.step (.libraries []) = .ok (c1,[]) := by simp [Choosing.step]
    have asks1 : c1.step (.ask []) = .ok (c1,[]) := asks_none c1
    rw [empty]
    rw [show (Task.ask [] :: [[Task.load (.object object)]].reverse.flatten) = [.ask [],.load (.object object)] from rfl]
    rw [show ({resolved := zero, alternates := [("v","f")]} : Choosing) = c0 from rfl]
    simp only [run_cons asks,run_cons load,run_cons libraries,run_nil,asks1,Pool.take]
    exact settled _
  unfold Resolved.choose
  rw [run]

/-! ## The tables -/

def link : Link := ⟨{ job := PeLink.Link.Style.microsoft.job },none,two⟩
def selected : Selected := ⟨fun f => if f = 1 then some 0 else none,fun o => if o = 0 then some object else none,
  fun n => if n = "f" ∨ n = "w" ∨ n = "v" then some (.symbol 0 0) else none⟩

/-- What the walk has: a section for `f`, a weak name and an alternate one. -/
def tables : Lookup where
  definition n := if n = "f" then some (some (0,0)) else none
  weak n := if n = "w" then some "f" else none
  imported _ := false
  alternate n := if n = "v" then some "f" else none

theorem weakly : Weakly two "w" "f" 1 1 object w f ⟨0,3⟩ where
  chosen := ⟨⟨1,1,.fallback (some "f") false 3⟩,by show (table2.find? "w").bind _ = _; rw [find]; rfl,rfl,rfl⟩
  file := rfl
  symbol := rfl
  shared := rfl
  name := rfl
  weak := rfl
  fallback := rfl
  shared' := rfl
  name' := rfl

/-- One step from a name in a file to its definition. -/
theorem means_v : two.named "v" = some (1,0) := by
  have f1 : table2.find? "f" = some ⟨"f",some ⟨1,0,.regular⟩,true,true⟩ := by rw [find]; rfl
  have v1 : table2.find? "v" = some ⟨"v",some ⟨2,0,.fallback (some "f") false 3⟩,true,true⟩ := by rw [find]; rfl
  unfold Resolved.named
  rw [show two.table = table2 from rfl,v1]
  show two.follow 8 (2,0) = _
  have first : two.files[1]? = some (.object object) := rfl
  have second : two.files[2]? = some (.object (alternate ("v","f"))) := rfl
  have one : two.follow 8 (2,0) = two.follow 7 (2,1) := by
    conv => lhs; unfold Resolved.follow
    simp only [second,show two.table = table2 from rfl,show (alternate ("v","f")).symbols[0]? = some ⟨"v",.undefined,0,105,false,some ⟨1,3⟩⟩ from rfl,v1,Option.bind_some,Option.bind_eq_bind]
    rfl
  have next : two.follow 7 (2,1) = two.follow 6 (1,0) := by
    conv => lhs; unfold Resolved.follow
    simp only [second,show two.table = table2 from rfl,show (alternate ("v","f")).symbols[1]? = some ⟨"f",.undefined,0,2,false,none⟩ from rfl,f1,Option.bind_some,Option.bind_eq_bind]
    rfl
  have last : two.follow 6 (1,0) = some (1,0) := by
    unfold Resolved.follow
    simp only [first,show two.table = table2 from rfl,show object.symbols[0]? = some f from rfl,show f.name = "f" from rfl,f1,Option.bind_some,Option.bind_eq_bind]
    rfl
  exact one.trans (next.trans last)

theorem names {n : String} {r} (lies : link.Lies selected n r) : n = "f" ∨ n = "w" ∨ n = "v" := by
  obtain ⟨_,_,c,hc,_⟩ := lies.at
  rw [show link.resolved.table.find? n = table2.find? n from rfl,find] at hc
  by_cases a : n = "v"
  · exact .inr (.inr a)
  by_cases b : n = "w"
  · exact .inr (.inl b)
  by_cases c : n = "f"
  · exact .inl c
  · simp [a,b,c] at hc

/-- The only section with symbols is that of `f`. -/
theorem within {h : Sense} {r} (is : selected.within h = some r) : r = (0,0) := by
  induction h with
  | symbol o k =>
    unfold Selected.within at is
    match o,k with
    | 0,0 => cases is; rfl
    | 0,1 | 0,2 => cases is
    | 0,_+3 => simp [selected,object] at is
    | _+1,_ => cases is
  | data _ ih => exact ih is
  | _ => cases is

/-- `v` means the function. -/
theorem lies_v : link.Lies selected "v" (0,0) := by
  have slot : link.slotOf 1 0 = none := by
    have no : ¬ ".idata$5".toList <+: ".text".toList := by decide
    simp [Link.slotOf,link,two,object,show ¬ ['.','i','d','a','t','a','$','5'] <+: ['.','t','e','x','t'] from by decide]
  refine ⟨.symbol 0 0,.place (.part 1 0) 0,?_,⟨1,object,f,rfl,rfl,rfl,?_⟩,rfl⟩
  · unfold Link.named
    rw [show link.resolved.named "v" = some (1,0) from means_v]
    have stays : link.resolved.discarded 1 object 0 = false := by rfl
    simp [Link.meaning,show link.resolved.files[1]? = some (.object object) from rfl,show object.symbols[0]? = some f from rfl,must,show f.location = .inside 0 from rfl,stays,slot,require,
      bind,Except.bind,pure,Except.pure]
    rfl
  · simp [show f.location = .inside 0 from rfl,slot,show f.value = 0 from rfl]

theorem open_v {n : String} {r} (lies : link.Lies selected n r) (open_ : tables.Open n) : n = "v" := by
  rcases names lies with rfl | rfl | rfl
  · cases open_.definition
  · cases open_.weak
  · rfl

theorem file {x : Loaded} (mem : x ∈ two.files) : x = .object own ∨ x = .object object ∨ x = .object (alternate ("v","f")) := by simpa [two] using mem

theorem hears : tables.Hears tables.alternate request selected link fun _ => False where
  definition n r d lies is := by
    obtain ⟨h,_,_,_,inside⟩ := lies
    simp only [tables] at is
    split at is <;> cases is
    exact .inl (congrArg some (within inside).symm)
  weak n m _ is _ := by
    simp only [tables] at is
    split at is
    · next e => subst e; cases is; exact ⟨_,_,_,_,_,_,weakly⟩
    · cases is
  imported _ _ _ _ _ h := by cases h
  objects n o lies open_ given _ k s hs _ name := by
    obtain ⟨_,lies⟩ := lies
    cases open_v lies open_
    rcases given with h | ⟨x,mem,holds⟩
    · cases h; simp [own] at hs
    have : x = .object object := by simpa [request] using mem
    subst this
    cases holds
    match k with
    | 0 | 1 => cases hs; exact absurd name (by decide)
    | 2 => cases hs; exact .inl ⟨rfl,rfl⟩
    | _+3 => simp [object] at hs
  records n i _ _ mem := by rcases file mem with h | h | h <;> cases h
  made m p s mem _ := by
    rcases file mem with h | h | h
    · have := congrArg (fun | Loaded.object o => o.symbols.size | _ => 0) h
      exact absurd this (by show ¬ (2 = _); decide)
    · have := congrArg (fun | Loaded.object o => o.symbols.size | _ => 0) h
      exact absurd this (by show ¬ (2 = _); decide)
    · have := congrArg (fun | Loaded.object o => o.sections.size | _ => 0) h
      exact absurd this (by show ¬ (1 = _); decide)
  automatic n s mem _ _ := by
    rcases file mem with h | h | h
    · have := congrArg (fun | Loaded.object o => o.symbols.size | _ => 0) h
      exact absurd this (by show ¬ (2 = _); decide)
    · have := congrArg (fun | Loaded.object o => o.symbols.size | _ => 0) h
      exact absurd this (by show ¬ (2 = _); decide)
    · have h := congrArg (fun | Loaded.object o => o.symbols.toList.map Symbol.name | _ => []) h
      have h : [n,"__imp_" ++ n] = ["v","f"] := h
      have := congrArg String.toList (List.cons.inj (List.cons.inj h).2).1
      rw [String.toList_append] at this
      exact absurd (congrArg List.length this) (by simp)
  has a _ mem _ _ := by
    rcases file mem with h | h | h
    · have := congrArg (fun | Loaded.object o => o.symbols.size | _ => 0) h
      exact absurd this (by show ¬ (2 = _); decide)
    · have := congrArg (fun | Loaded.object o => o.symbols.size | _ => 0) h
      exact absurd this (by show ¬ (2 = _); decide)
    · have h := congrArg (fun | Loaded.object o => o.symbols.toList.map Symbol.name | _ => []) h
      have h : [a.1,a.2] = ["v","f"] := h
      obtain ⟨a,b⟩ := a
      cases h
      rfl
  kept _ _ is _ := is
  cells n is := by
    simp only [selected] at is
    split at is <;> cases is

/-- **The walk's tables mean what the link does**, and `v` gives way to `f` in both. -/
theorem fits : Resolved.choose request 1 = .ok link.resolved ∧ link.Lies selected "v" (0,0) ∧ tables.alternate "v" = some "f" ∧
    tables.Fits selected link fun _ => False :=
  ⟨ran,lies_v,rfl,hears.fits (Resolved.choose_built ran) (Resolved.choose_origins ran).1 (Resolved.choose_origins ran).2⟩

#print axioms fits
end PeLinkAlternateExample
