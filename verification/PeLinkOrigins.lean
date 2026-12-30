import PeLinkResolveProofs

/-! Where the files of a link come from: the command, its libraries, and those that the Lean linker makes itself, such as one for each `/alternatename` that it
uses (`Resolved.choose_origins`). See clanker-docs/pe-link-claim.md. -/
namespace CoreLink

/-- All work of this pool, and what more is done with it, has a property. -/
def Pool.All {ε : Type} (P : ε → Prop) (p : Pool ε) : Prop := ∀ i l, p.work? i = some l → ∀ e ∈ l, P e

variable {σ ε : Type}

theorem Pool.All.take {P : ε → Prop} {p : Pool ε} (h : p.All P) (is : List Nat) : (p.take is).1.All P ∧ ∀ e ∈ (p.take is).2, P e := by
  obtain ⟨taken,_,_,work,rest⟩ := Pool.take_exact (p := p) (is := is)
  refine ⟨fun i l there => ?_,fun e mem => ?_⟩
  · rw [rest] at there
    split at there
    · cases there
    · exact h i l there
  · rw [work] at mem
    obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp mem
    cases there : p.work? i with
    | none => simp [there] at mem
    | some l => rw [there] at mem; exact h i l there e mem

theorem Walk.Steps.keep_with {x : Walk σ ε} {W : ε → Prop} {P : σ → Prop} (step : ∀ s e t is, W e → P s → x.step s e = .ok (t,is) → P t) {s t : σ} {es : List ε}
    {is : List Nat} (h : x.Steps s es is t) : (∀ e ∈ es, W e) → P s → P t := by
  induction h with
  | none => exact fun _ start => start
  | more one _ ih => exact fun all start => ih (fun e mem => all e (.tail _ mem)) (step _ _ _ _ (all _ (.head _)) start one)

/-- What survives each step with work of the kind that there is holds at the end. -/
theorem Walk.run_with {x : Walk σ ε} {W : ε → Prop} {P : σ → Prop} {s t : σ} {pool rest : Pool ε} {work : List ε} (ok : x.run s pool work = .ok (t,rest))
    (fair : pool.All W) (given : ∀ e ∈ work, W e) (step : ∀ s e t is, W e → P s → x.step s e = .ok (t,is) → P t) (start : P s) : P t ∧ rest.All W := by
  obtain ⟨loaded,⟨es,asked,steps,perm,_⟩,_,left⟩ := run_exact ok
  refine ⟨?_,fun i l there => ?_⟩
  · have all : ∀ e ∈ es, W e := fun e mem => by
      rcases List.mem_append.mp (perm.mem_iff.mp mem) with mem | mem
      · exact given e mem
      · obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp mem
        cases there : pool.work? i with
        | none => simp [there] at mem
        | some l => rw [there] at mem; exact fair i l there e mem
    exact steps.keep_with step all start
  · rw [left] at there
    split at there
    · cases there
    · exact fair i l there

end CoreLink

namespace PeLink
open CoreLink

/-- The pairs of `/alternatename` options in an object. -/
def ObjectFile.pairs (o : ObjectFile) : List (String × String) := (o.values "alternatename").filterMap equation

/-- The object is this input, or a member of this library. -/
def Input.Holds (o : ObjectFile) : Input → Prop
  | .archive _ members _ _ => .object o ∈ members
  | x => x = .object o

/-- The command has this object, by itself or in a library, or it is the linker's own. -/
def Request.Gives (q : Request) (o : ObjectFile) : Prop := q.own = some o ∨ ∃ x, (x ∈ q.inputs ∨ x ∈ q.libraries) ∧ x.Holds o

/-- **Where an object of the link comes from.** `noted` are the `/alternatename` pairs. -/
def Request.Origin (q : Request) (noted : String × String → Prop) (o : ObjectFile) : Prop :=
  q.Gives o ∨ (∃ a, (noted a ∨ q.guessed a.1 = true) ∧ o = alternate a) ∨ (q.automatic = true ∧ ∃ n, o = PeLink.automatic n) ∨ ∃ m n, o = localImport m n

/-- The pair is in the command, or in an object of the link. -/
def Request.Noted (q : Request) (files : Array Loaded) (a : String × String) : Prop := a ∈ q.alternates ∨ ∃ o, .object o ∈ files ∧ a ∈ o.pairs

namespace Choosing
variable {q : Request}

/-- What holds between the steps. -/
structure Fed (q : Request) (c : Choosing) : Prop where
  files : ∀ o, .object o ∈ c.resolved.files → q.Origin (· ∈ c.alternates) o
  noted : ∀ a ∈ c.alternates, q.Noted c.resolved.files a
  guessed : c.guessed = q.guessed
  automatic : c.automatic = q.automatic
  own : c.resolved.own = true → ∃ o, c.resolved.files[0]? = some (.object o) ∧ q.own = some o

/-- Work that only loads what the command gives. -/
def Fair (q : Request) (t : Task) : Prop := ∀ o, t = .load (.object o) → q.Gives o

theorem asked_files {r t : Resolved} {names : List String} (ok : r.ask names = .ok t) : t.files = r.files ∧ t.own = r.own := by
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok; exact ⟨rfl,rfl⟩

/-- The first file stays the first. -/
theorem first_push {files : Array Loaded} {f g : Loaded} (h : files[0]? = some f) : (files.push g)[0]? = some f := by
  rw [Array.getElem?_push_lt (Array.getElem?_eq_some_iff.mp h).1]
  exact congrArg some (Array.getElem?_eq_some_iff.mp h).2

theorem Origin.more {p p' : String × String → Prop} {o : ObjectFile} (h : q.Origin p o) (all : ∀ a, p a → p' a) : q.Origin p' o :=
  h.imp_right (Or.imp_left fun ⟨a,h,e⟩ => ⟨a,h.imp_left (all a),e⟩)

/-- A state that has the same files and pairs. -/
theorem Fed.same {c d : Choosing} (h : c.Fed q) (files : d.resolved.files = c.resolved.files) (own : d.resolved.own = c.resolved.own) (alternates : d.alternates = c.alternates) (guessed : d.guessed = c.guessed)
    (automatic : d.automatic = c.automatic) : d.Fed q :=
  ⟨by rw [files,alternates]; exact h.files,by rw [files,alternates]; exact h.noted,guessed.trans h.guessed,automatic.trans h.automatic,
    by rw [files,own]; exact h.own⟩

theorem Fed.load {c d : Choosing} {x : Input} {asked : List Nat} (h : c.Fed q) (from_ : ∀ o, x = .object o → q.Origin (· ∈ c.alternates) o)
    (ok : c.load x = .ok (d,asked)) : d.Fed q := by
  obtain ⟨r,hr,ok⟩ := bind_ok.mp ok
  cases x with
  | object o =>
    cases ok
    obtain ⟨table,_,hr⟩ := bind_ok.mp hr
    have files : r.files = c.resolved.files.push (.object o) := (asked_files hr).1
    refine ⟨fun p mem => ?_,fun a mem => ?_,h.guessed,h.automatic,fun own => ?_⟩
    · have mem : .object p ∈ r.files := mem
      rw [files,Array.mem_push] at mem
      refine Origin.more ?_ fun a mem => List.mem_append_left _ mem
      rcases mem with mem | mem
      · exact h.files p mem
      · cases mem; exact from_ _ rfl
    · show q.Noted r.files a
      rw [files]
      rcases List.mem_append.mp mem with mem | mem
      · exact (h.noted a mem).imp_right fun ⟨p,mem,h⟩ => ⟨p,Array.mem_push_of_mem _ mem,h⟩
      · exact .inr ⟨o,Array.mem_push_self,mem⟩
    · obtain ⟨p,first,is⟩ := h.own ((asked_files hr).2.symm.trans own)
      exact ⟨p,show r.files[0]? = _ by rw [files]; exact first_push first,is⟩
  | «import» i =>
    cases ok
    obtain ⟨table,_,hr⟩ := bind_ok.mp hr
    cases hr
    refine ⟨fun p mem => ?_,fun a mem => (h.noted a mem).imp_right fun ⟨p,mem,h⟩ => ⟨p,Array.mem_push_of_mem _ mem,h⟩,h.guessed,h.automatic,
      fun own => (h.own own).imp fun _ => .imp_left first_push⟩
    rcases Array.mem_push.mp mem with mem | mem
    · exact h.files p mem
    · cases mem
  | other | archive => cases hr

theorem load_alternates {c d : Choosing} {x : Input} {asked : List Nat} (ok : c.load x = .ok (d,asked)) : ∀ a ∈ c.alternates, a ∈ d.alternates := by
  obtain ⟨r,_,ok⟩ := bind_ok.mp ok
  cases x <;> cases ok
  · exact fun a mem => List.mem_append_left _ mem
  all_goals exact fun a mem => mem

theorem Fed.substitute {names : List (String × String)} {c d : Choosing} {asked : List Nat} (h : c.Fed q) (all : ∀ a ∈ names, q.guessed a.1 = true)
    (ok : c.substitute names = .ok (d,asked)) : d.Fed q := by
  induction names generalizing c asked with
  | nil => cases ok; exact h
  | cons a as ih =>
    unfold Choosing.substitute at ok
    have rest := fun a mem => all a (.tail _ mem)
    split at ok
    · obtain ⟨⟨e,_⟩,he,ok⟩ := bind_ok.mp ok
      obtain ⟨⟨f,_⟩,hf,ok⟩ := bind_ok.mp ok
      cases ok
      exact ih (h.load (fun o e => by cases e; exact .inr (.inl ⟨a,.inr (all a (.head _)),rfl⟩)) he) rest hf
    · exact ih h rest ok

theorem Fed.substituteReady {there : Choosing → String → Bool} {names : List (String × String)} {c d : Choosing} {asked : List Nat} (h : c.Fed q)
    (all : ∀ a ∈ names, a ∈ c.alternates) (ok : c.substituteReady there names = .ok (d,asked)) : d.Fed q := by
  induction names generalizing c asked with
  | nil => cases ok; exact h
  | cons a as ih =>
    unfold Choosing.substituteReady at ok
    have rest := fun a mem => all a (.tail _ mem)
    split at ok
    · obtain ⟨⟨e,_⟩,he,ok⟩ := bind_ok.mp ok
      obtain ⟨⟨f,_⟩,hf,ok⟩ := bind_ok.mp ok
      cases ok
      exact ih (h.load (fun o e => by cases e; exact .inr (.inl ⟨a,.inl (all a (.head _)),rfl⟩)) he) (fun a mem => load_alternates he a (rest a mem)) hf
    · exact ih h rest ok

theorem Fed.supply {file : String → ObjectFile} {names : List String} {c d : Choosing} {asked : List Nat} (h : c.Fed q)
    (from_ : ∀ n p, q.Origin p (file n)) (ok : c.supply file names = .ok (d,asked)) : d.Fed q := by
  induction names generalizing c asked with
  | nil => cases ok; exact h
  | cons n ns ih =>
    obtain ⟨⟨e,_⟩,he,ok⟩ := bind_ok.mp ok
    obtain ⟨⟨f,_⟩,hf,ok⟩ := bind_ok.mp ok
    cases ok
    exact ih (h.load (fun o e => by cases e; exact from_ _ _) he) hf

theorem sorted_all {c : Choosing} {l : List (String × String)} (ok : c.sorted = .ok l) : ∀ a ∈ l, a ∈ c.alternates := by
  unfold Choosing.sorted at ok
  dsimp only at ok
  split at ok
  · cases ok
  · cases ok; exact fun a mem => List.mem_mergeSort.mp mem

theorem Fed.step {c d : Choosing} {t : Task} {asked : List Nat} (fair : Fair q t) (h : c.Fed q) (ok : c.step t = .ok (d,asked)) : d.Fed q := by
  cases t with
  | load x => exact h.load (fun o e => .inl (fair o (e ▸ rfl))) ok
  | offer => cases ok; exact h.same rfl rfl rfl rfl rfl
  | libraries => cases ok; exact h.same rfl rfl rfl rfl rfl
  | ask | offered =>
    obtain ⟨r,hr,ok⟩ := bind_ok.mp ok
    cases ok
    exact h.same (asked_files hr).1 (asked_files hr).2 rfl rfl rfl
  | ready | chains =>
    obtain ⟨_,all,ok⟩ := bind_ok.mp ok
    exact h.substituteReady (sorted_all all) ok
  | guesses =>
    refine h.substitute (fun a mem => ?_) ok
    obtain ⟨n,there,is⟩ := List.mem_filterMap.mp mem
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp is
    rw [← h.guessed]
    exact (List.mem_filter.mp there).2
  | automatic =>
    simp only [Choosing.step] at ok
    by_cases on : c.automatic = true
    · refine Fed.supply ?_ (fun n p => .inr (.inr (.inl ⟨h.automatic ▸ on,n,rfl⟩))) ok
      exact h.same rfl rfl rfl rfl rfl
    · have none_ : c.importable = [] := by simp [importable,on]
      rw [none_] at ok
      cases ok
      exact h.same rfl rfl rfl rfl rfl
  | own =>
    simp only [Choosing.step] at ok
    split at ok
    · obtain ⟨r,hr,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,hr⟩ := bind_ok.mp hr
      cases hr; cases ok
      exact h.same rfl rfl rfl rfl rfl
    · cases ok; exact h
  | locals => exact h.supply (fun n p => .inr (.inr (.inr ⟨_,n,rfl⟩))) ok

theorem Fed.walk {c d : Choosing} {pool rest : Pool Task} {work : List Task} (h : c.Fed q) (fair : pool.All (Fair q)) (given : ∀ t ∈ work, Fair q t)
    (ok : Choosing.walk.run c pool work = .ok (d,rest)) : d.Fed q ∧ rest.All (Fair q) :=
  Walk.run_with ok fair given (fun _ _ _ _ fair h ok => h.step fair ok) h

theorem Fed.settle {offered : List String} {fuel : Nat} {last : Bool} {c : Choosing} {pool : Pool Task} {work : List Task} {r : Resolved} (h : c.Fed q)
    (fair : pool.All (Fair q)) (given : ∀ t ∈ work, Fair q t) (ok : c.settle offered fuel last pool work = .ok r) : ∃ d : Choosing, d.resolved = r ∧ d.Fed q := by
  induction fuel generalizing c pool work last with
  | zero => cases ok
  | succ fuel ih =>
    obtain ⟨⟨d,_⟩,round,ok⟩ := bind_ok.mp ok
    have fed : d.Fed q := h.step (fun o e => by cases last <;> cases e) round
    dsimp only at ok
    split at ok
    · obtain ⟨⟨_,_⟩,ran,ok⟩ := bind_ok.mp ok
      cases ok
      exact ⟨_,rfl,(fed.walk fair (fun t mem o e => by subst e; simp at mem) ran).1⟩
    · obtain ⟨⟨e,more⟩,asks,ok⟩ := bind_ok.mp ok
      have fed := fed.step (fun o e => by cases e) asks
      dsimp only at ok
      obtain ⟨fair,new⟩ := fair.take (_ ++ more)
      split at ok <;>
      · obtain ⟨⟨_,_⟩,ran,ok⟩ := bind_ok.mp ok
        obtain ⟨fed,fair⟩ := fed.walk fair (fun t mem => by
          first | exact (List.mem_append.mp mem).elim (given t) (new t) | exact fun o e => by subst e; simp at mem) ran
        exact ih fed fair (by simp) ok

end Choosing

open Choosing

theorem Input.shelve_fair {q : Request} {pool : Pool Task} {skips : List String} {x : Input} (fair : pool.All (Fair q)) (given : x ∈ q.inputs ∨ x ∈ q.libraries) :
    (x.shelve pool skips).1.All (Fair q) ∧ ∀ t ∈ (x.shelve pool skips).2, Fair q t := by
  have alone : ∀ t ∈ [Task.load x], (∀ p m w s, x ≠ .archive p m w s) → Fair q t := fun t mem no o e => by
    cases List.mem_singleton.mp mem
    cases e
    exact .inr ⟨_,given,rfl⟩
  cases x with
  | archive path members whole sorted =>
    have member : ∀ m ∈ members, Fair q (.load m) := fun m mem o e => by cases e; exact .inr ⟨_,given,mem⟩
    simp only [Input.shelve]
    by_cases w : whole = true
    · rw [ite_eq_left w]
      refine ⟨fair,fun t mem => ?_⟩
      obtain ⟨m,there,rfl⟩ := List.mem_map.mp mem
      exact member m (Array.mem_toList_iff.mp there)
    · rw [ite_eq_right w]
      refine ⟨fun i l there t mem => ?_,fun t mem o e => by subst e; simp at mem⟩
      unfold Pool.work? at there
      rw [Array.getElem?_append] at there
      split at there
      · exact fair i l there t mem
      · rw [Array.getElem?_map] at there
        cases m : members[i - pool.size]? with
        | none => simp [m] at there
        | some x =>
          simp only [m,Option.map_some,Option.join_some,Option.some.injEq] at there
          subst there
          cases List.mem_singleton.mp mem
          exact member x (Array.mem_of_getElem? m)
  | _ => exact ⟨fair,fun t mem => alone t mem fun _ _ _ _ e => by cases e⟩

private theorem shelve_inputs {q : Request} {skips : List String} : ∀ {l : List Input} {pool : Pool Task} {work : List (List Task)}, (∀ x ∈ l, x ∈ q.inputs) → pool.All (Fair q) →
    (∀ w ∈ work, ∀ t ∈ w, Fair q t) → (l.foldl (fun (a : Pool Task × List (List Task)) x => ((x.shelve a.1 skips).1,(x.shelve a.1 skips).2::a.2)) (pool,work)).1.All (Fair q) ∧
      ∀ w ∈ (l.foldl (fun (a : Pool Task × List (List Task)) x => ((x.shelve a.1 skips).1,(x.shelve a.1 skips).2::a.2)) (pool,work)).2, ∀ t ∈ w, Fair q t
  | [], _, _, _, fair, given => ⟨fair,given⟩
  | x::l, pool, work, all, fair, given => by
    obtain ⟨a,b⟩ := Input.shelve_fair (skips := skips) fair (.inl (all x (.head _)))
    rw [List.foldl_cons]
    exact shelve_inputs (l := l) (fun y mem => all y (.tail _ mem)) a fun w mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact b
      · exact given w mem

private theorem shelve_libraries {q : Request} {skips : List String} : ∀ {l : List Input} {pool : Pool Task} {places : Array Nat}, (∀ x ∈ l, x ∈ q.libraries) → pool.All (Fair q) →
    (l.foldl (fun (a : Pool Task × Array Nat) x => ((x.shelve a.1 skips).1.push (some (x.shelve a.1 skips).2),a.2.push (x.shelve a.1 skips).1.size)) (pool,places)).1.All (Fair q)
  | [], _, _, _, fair => fair
  | x::l, pool, places, all, fair => by
    obtain ⟨a,b⟩ := Input.shelve_fair (skips := skips) fair (.inr (all x (.head _)))
    rw [List.foldl_cons]
    refine shelve_libraries (l := l) (fun y mem => all y (.tail _ mem)) fun i l there => ?_
    unfold Pool.work? at there
    rw [Array.getElem?_push] at there
    split at there
    · cases there; exact b
    · exact a i l there

theorem Resolved.run_origins {q : Request} {r : Resolved} (ok : Resolved.run q = .ok r) : (∀ o, .object o ∈ r.files → q.Origin (q.Noted r.files) o) ∧
    (r.own = true → ∃ o, r.files[0]? = some (.object o) ∧ q.own = some o) := by
  unfold Resolved.run at ok
  have inputs := shelve_inputs (q := q) (skips := q.skips) (l := q.inputs) (pool := #[]) (work := []) (fun _ h => h) (fun i l h => by simp [Pool.work?] at h) (by simp)
  generalize h1 : q.inputs.foldl _ (#[],[]) = a at ok
  have e1 : a = q.inputs.foldl (fun (a : Pool Task × List (List Task)) x => ((x.shelve a.1 q.skips).1,(x.shelve a.1 q.skips).2::a.2)) (#[],[]) := h1.symm
  rw [← e1] at inputs
  dsimp only at ok
  have libraries := shelve_libraries (q := q) (skips := q.skips) (l := q.libraries) (places := #[]) (fun _ h => h) inputs.1
  generalize h2 : q.libraries.foldl _ (a.1,#[]) = b at ok
  have e2 : b = q.libraries.foldl (fun (a : Pool Task × Array Nat) x => ((x.shelve a.1 q.skips).1.push (some (x.shelve a.1 q.skips).2),a.2.push (x.shelve a.1 q.skips).1.size)) (a.1,#[]) := h2.symm
  rw [← e2] at libraries
  obtain ⟨first,own,ok⟩ := bind_ok.mp ok
  have start : (∀ o, .object o ∈ first.files → q.own = some o) ∧ (first.own = true → ∃ o, first.files[0]? = some (.object o) ∧ q.own = some o) := by
    cases o : q.own with
    | none => rw [o] at own; cases own; simp
    | some =>
      rw [o] at own
      obtain ⟨_,_,own⟩ := bind_ok.mp own
      cases own
      refine ⟨fun o mem => ?_,fun _ => ⟨_,rfl,rfl⟩⟩
      rcases Array.mem_push.mp mem with mem | mem
      · simp at mem
      · cases mem; rfl
  obtain ⟨⟨_,_⟩,one,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨_,_⟩,two,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨_,_⟩,three,ok⟩ := bind_ok.mp ok
  obtain ⟨fed,fair⟩ := Fed.walk (q := q) ⟨fun o mem => .inl (.inl (start.1 o mem)),fun a mem => .inl mem,rfl,rfl,start.2⟩ libraries (fun t mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact fun _ e => by cases e
    · obtain ⟨w,mem,there⟩ := List.mem_flatten.mp mem
      exact inputs.2 w (List.mem_reverse.mp mem) t there) one
  obtain ⟨fed,fair⟩ := fed.walk fair (fun t mem o e => by subst e; simp at mem) two
  have fed := fed.step (fun o e => by cases e) three
  obtain ⟨fair,new⟩ := fair.take _
  obtain ⟨d,rfl,fed⟩ := fed.settle fair new ok
  exact ⟨fun o mem => Origin.more (fed.files o mem) fed.noted,fed.own⟩

/-- **Each object of a link comes from the command and its libraries, or is one that the linker makes:** for an `/alternatename` in the command or in an object
of the link, for an i386 name with another calling convention, for an automatic import, and for the slot of a function that isn't imported. The linker's own file is the first. -/
theorem Resolved.choose_origins {fuel : Nat} {q : Request} {r : Resolved} (ok : Resolved.choose q fuel = .ok r) :
    (∀ o, .object o ∈ r.files → q.Origin (q.Noted r.files) o) ∧
    (r.own = true → ∃ o, r.files[0]? = some (.object o) ∧ q.own = some o) := by
  induction fuel generalizing q with
  | zero => cases ok
  | succ fuel ih =>
    unfold Resolved.choose at ok
    split at ok
    · rename_i done; cases ok; exact run_origins (q := {q with lax := false}) done
    · split at ok
      · cases ok
      rename_i done
      split at ok
      · split at ok <;> cases ok
        exact run_origins (q := {q with lax := true}) done
      · have := ih ok; exact this

#print axioms Resolved.choose_origins
end PeLink
