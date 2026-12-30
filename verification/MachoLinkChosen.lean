import MachoLinkChoice
import MachoLinkIdle

/-! Which definition a name has in the finished table of a link: the one that wins the contest between all definitions of that name, in the order in which the
files were read. The numbers of the files then change with their order in the output. -/
namespace MachoLink
open CoreLink

/-- What a file enters into the table. -/
def ObjectFile.defines (f : ObjectFile) : Summary Claim := { f.summary with demands := #[] }

def joining (lax : Bool) : Join Claim := if lax then Claim.first else Claim.join

/-- A candidate offers what its file defines. -/
def Candidate.Honest (c : Candidate) : Prop := ∀ f, c.file = .ok f → c.summary = f.summary

theorem Candidate.new_honest (path : String) (file : Result ObjectFile) (always : Bool) (position : Nat) : (Candidate.new path file always position).Honest := by
  intro f h
  have h : file = .ok f := h
  subst h; rfl

def Task.Honest : Task → Prop
  | .start c => c.Honest
  | _ => True

/-- While files are read, the table is the contest between all of them, and each file is being read or done. -/
structure Choosing.Kept (lax : Bool) (c : Choosing) : Prop where
  mode : c.lax = lax
  table : ∃ ds, c.resolved.table.Settled (joining lax) (c.resolved.files.toList.map (·.defines)) ds
  once : (c.done.toList ++ c.reading).Perm (List.range c.resolved.files.size)

theorem Choosing.Kept.step {lax : Bool} {c d : Choosing} {e : Task} {is : List Nat} (h : c.Kept lax) (honest : e.Honest) (ok : c.step e = .ok (d,is)) : d.Kept lax := by
  obtain ⟨ds,table⟩ := h.table
  cases e with
  | start x =>
    unfold Choosing.step at ok
    obtain ⟨f,file,ok⟩ := bind_ok.mp ok
    obtain ⟨t,add,ok⟩ := bind_ok.mp ok
    cases ok
    rw [h.mode] at add
    refine ⟨h.mode,⟨ds,?_⟩,?_⟩
    · have := Table.add_settled table add
      rw [honest f file] at this
      simpa [ObjectFile.defines,Array.toList_push] using this
    · simp only [Array.size_push,List.range_succ]
      exact (List.perm_append_comm_assoc _ [c.resolved.files.size] _).trans ((h.once.cons _).trans (List.perm_append_singleton _ _).symm)
  | need d' =>
    obtain ⟨t,need,ok⟩ := bind_ok.mp ok
    cases ok
    exact ⟨h.mode,⟨_,Table.need_settled table need⟩,h.once⟩
  | finish =>
    unfold Choosing.step at ok
    cases r : c.reading with
    | nil => simp [r] at ok
    | cons f outer =>
      simp only [r] at ok; cases ok
      refine ⟨h.mode,⟨ds,table⟩,?_⟩
      have := h.once; rw [r] at this
      simpa [Array.toList_push] using this
  | offer n m p =>
    unfold Choosing.step at ok
    simp only at ok
    split at ok
    · cases ok; exact h
    · cases ok; exact ⟨h.mode,⟨ds,table⟩,h.once⟩

/-! ## Each file that is begun is finished -/

def Task.begins : Task → Bool | .start _ => true | _ => false
def Task.ends : Task → Bool | .finish => true | _ => false

/-- As many files are begun as are finished. -/
def Even (es : List Task) : Prop := es.countP (·.begins) = es.countP (·.ends)

theorem even_append {a b : List Task} (h : Even a) (h' : Even b) : Even (a ++ b) := by unfold Even at *; rw [List.countP_append,List.countP_append,h,h']

theorem even_none {es : List Task} (h : ∀ e ∈ es, e.begins = false ∧ e.ends = false) : Even es := by
  unfold Even
  rw [List.countP_eq_zero.mpr fun e he => by simp [(h e he).1],List.countP_eq_zero.mpr fun e he => by simp [(h e he).2]]

theorem Candidate.even (c : Candidate) : Even c.tasks := by
  have needs : ∀ ds : List Demand, (ds.map Task.need).countP (·.begins) = 0 ∧ (ds.map Task.need).countP (·.ends) = 0 := fun ds => by
    constructor <;> rw [List.countP_eq_zero] <;> intro e he <;> obtain ⟨d,_,rfl⟩ := List.mem_map.mp he <;> simp [Task.begins,Task.ends]
  unfold Candidate.tasks Even
  rw [List.cons_append,List.countP_cons,List.countP_cons,List.countP_append,List.countP_append,(needs _).1,(needs _).2]
  rfl

theorem steps_reading {c d : Choosing} {es : List Task} {is : List Nat} (h : Choosing.walk.Steps c es is d) :
    d.reading.length + es.countP (·.ends) = c.reading.length + es.countP (·.begins) := by
  induction h with
  | none => simp
  | @more s t u e es is js step rest ih =>
    have one : t.reading.length + (if e.ends then 1 else 0) = s.reading.length + (if e.begins then 1 else 0) := by
      have step : s.step e = .ok (t,is) := step
      cases e with
      | start x =>
        obtain ⟨f,_,ok⟩ := bind_ok.mp step
        obtain ⟨_,_,ok⟩ := bind_ok.mp ok
        cases ok; simp [Task.begins,Task.ends]
      | need d' => obtain ⟨_,_,ok⟩ := bind_ok.mp step; cases ok; simp [Task.begins,Task.ends]
      | finish =>
        unfold Choosing.step at step
        cases r : s.reading with
        | nil => simp [r] at step
        | cons f outer => simp only [r] at step; cases step; simp [Task.begins,Task.ends]
      | offer n m p =>
        unfold Choosing.step at step
        simp only at step
        split at step <;> cases step <;> simp [Task.begins,Task.ends]
    rw [List.countP_cons,List.countP_cons]
    omega

/-- A pool whose members are whole files. -/
def Whole (pool : Pool Task) : Prop := ∀ (i : Nat) es, pool.work? i = some es → ∃ c : Candidate, c.Honest ∧ es = c.tasks

theorem steps_kept {lax : Bool} {c d : Choosing} {es : List Task} {is : List Nat} (h : Choosing.walk.Steps c es is d) (honest : ∀ e ∈ es, e.Honest) (kept : c.Kept lax) : d.Kept lax := by
  induction h with
  | none => exact kept
  | more step _ ih => exact ih (fun e he => honest e (List.mem_cons_of_mem _ he)) (kept.step (honest _ List.mem_cons_self) step)

theorem tasks_honest {c : Candidate} (h : c.Honest) : ∀ e ∈ c.tasks, e.Honest := by
  intro e he
  unfold Candidate.tasks at he
  simp only [List.cons_append,List.mem_cons,List.mem_append,List.mem_map,List.not_mem_nil,or_false] at he
  rcases he with rfl | ⟨_,_,rfl⟩ | rfl
  · exact h
  · trivial
  · trivial

theorem walk_kept {lax : Bool} {c d : Choosing} {pool rest : Pool Task} {work : List Task} (ok : Choosing.walk.run c pool work = .ok (d,rest)) (whole : Whole pool)
    (honest : ∀ e ∈ work, e.Honest) (even : Even work) (kept : c.Kept lax) (free : c.reading = []) : d.Kept lax ∧ d.reading = [] ∧ Whole rest := by
  obtain ⟨loaded,⟨es,asked,steps,perm,_⟩,_,left⟩ := Walk.run_exact ok
  have member : ∀ i, (∀ e ∈ (pool.work? i).getD [], e.Honest) ∧ Even ((pool.work? i).getD []) := fun i => by
    cases w : pool.work? i with
    | none => exact ⟨by simp,rfl⟩
    | some es => obtain ⟨x,hx,rfl⟩ := whole i es w; exact ⟨tasks_honest hx,x.even⟩
  have all : Even es := by
    have many : ∀ l : List Nat, Even (l.flatMap fun i => (pool.work? i).getD []) := fun l => by
      induction l with
      | nil => rfl
      | cons i l ih => rw [List.flatMap_cons]; exact even_append (member i).2 ih
    unfold Even
    rw [perm.countP_eq,perm.countP_eq]
    exact even_append even (many loaded)
  refine ⟨steps_kept steps (fun e he => ?_) kept,?_,fun i es w => ?_⟩
  · rcases List.mem_append.mp (perm.mem_iff.mp he) with h | h
    · exact honest e h
    · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h; exact (member i).1 e h
  · have := steps_reading steps
    rw [free] at this
    unfold Even at all
    exact List.eq_nil_of_length_eq_zero (by simp at this; omega)
  · rw [left] at w
    split at w
    · cases w
    · exact whole i es w

/-- Also after members were loaded for tentative names. -/
theorem improve_kept {lax : Bool} : ∀ (fuel : Nat) {c d : Choosing} {pool : Pool Task}, c.improve fuel pool = .ok d → Whole pool → c.Kept lax → c.reading = [] →
    d.Kept lax ∧ d.reading = [] := by
  intro fuel
  induction fuel with
  | zero => intro c d pool ok _ kept free; cases ok; exact ⟨kept,free⟩
  | succ fuel ih =>
    intro c d pool ok whole kept free
    unfold Choosing.improve at ok
    split at ok
    · cases ok; exact ⟨kept,free⟩
    · rename_i more _
      obtain ⟨⟨c1,pool1⟩,run,ok⟩ := bind_ok.mp ok
      obtain ⟨taken,once,which,work,left⟩ := Pool.take_exact (p := pool) (is := c.better pool)
      have whole1 : Whole (pool.take (c.better pool)).1 := fun i es w => by
        rw [left] at w; split at w
        · cases w
        · exact whole i es w
      have part : (∀ e ∈ (pool.take (c.better pool)).2, e.Honest) ∧ Even (pool.take (c.better pool)).2 := by
        rw [work]
        clear work left whole1 once which
        induction taken with
        | nil => exact ⟨by simp,rfl⟩
        | cons i l ih' =>
          have one : (∀ e ∈ (pool.work? i).getD [], e.Honest) ∧ Even ((pool.work? i).getD []) := by
            cases w : pool.work? i with
            | none => exact ⟨by simp,rfl⟩
            | some es => obtain ⟨x,hx,rfl⟩ := whole i es w; exact ⟨tasks_honest hx,x.even⟩
          rw [List.flatMap_cons]
          refine ⟨fun e he => ?_,even_append one.2 ih'.2⟩
          rcases List.mem_append.mp he with h | h
          · exact one.1 e h
          · exact ih'.1 e h
      obtain ⟨kept1,free1,whole2⟩ := walk_kept run whole1 part.1 part.2 kept free
      exact ih ok whole2 kept1 free1

/-! ## The whole run -/

/-- What `Resolved.run` does with one file of the command. -/
def gather (acc : Pool Task × List (List Task)) (c : Candidate) : Pool Task × List (List Task) :=
  if c.always then (acc.1,c.tasks :: acc.2)
  else (acc.1.push (some c.tasks),(c.summary.offers.toList.map fun o => .offer o.name acc.1.size c.position) :: acc.2)

theorem gather_whole : ∀ (cs : List Candidate) (acc : Pool Task × List (List Task)), (∀ c ∈ cs, c.Honest) → Whole acc.1 →
    ((∀ e ∈ acc.2.reverse.flatten, e.Honest) ∧ Even acc.2.reverse.flatten) →
    Whole (cs.foldl gather acc).1 ∧ (∀ e ∈ (cs.foldl gather acc).2.reverse.flatten, e.Honest) ∧ Even (cs.foldl gather acc).2.reverse.flatten := by
  intro cs
  induction cs with
  | nil => intro acc _ whole work; exact ⟨whole,work⟩
  | cons c cs ih =>
    intro acc honest whole work
    rw [List.foldl_cons]
    have hc := honest c List.mem_cons_self
    refine ih _ (fun x hx => honest x (List.mem_cons_of_mem _ hx)) ?_ ?_
    · unfold gather
      split
      · exact whole
      · intro i es w
        unfold Pool.work? at w
        rw [Array.getElem?_push] at w
        split at w
        · simp at w; exact ⟨c,hc,w.symm⟩
        · exact whole i es w
    · unfold gather
      split
      · simp only [List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
        exact ⟨fun e he => (List.mem_append.mp he).elim (work.1 e) (tasks_honest hc e),even_append work.2 c.even⟩
      · simp only [List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
        have offers : ∀ e ∈ (c.summary.offers.toList.map fun o => Task.offer o.name acc.1.size c.position), e.Honest ∧ e.begins = false ∧ e.ends = false := by
          intro e he; obtain ⟨o,_,rfl⟩ := List.mem_map.mp he; exact ⟨trivial,rfl,rfl⟩
        exact ⟨fun e he => (List.mem_append.mp he).elim (work.1 e) fun h => (offers e h).1,even_append work.2 (even_none fun e he => (offers e he).2)⟩

/-- The new number of each file, by its number in the order of reading. -/
def ranks (size : Nat) (order : Array Nat) : Array Nat := order.zipIdx.foldl (fun (a : Array Nat) (old,new) => a.setIfInBounds old new) (Array.replicate size 0)

theorem ranks_are {size : Nat} {order : Array Nat} (perm : order.toList.Perm (List.range size)) {new old : Nat} (at_ : order[new]? = some old) : (ranks size order)[old]? = some new := by
  have go : ∀ (l : List Nat) (k : Nat) (a : Array Nat), l.Nodup → (∀ x ∈ l, x < a.size) →
      ((l.zipIdx k).foldl (fun (a : Array Nat) (p : Nat × Nat) => a.setIfInBounds p.1 p.2) a).size = a.size ∧
      (∀ x, x ∉ l → ((l.zipIdx k).foldl (fun (a : Array Nat) (p : Nat × Nat) => a.setIfInBounds p.1 p.2) a)[x]? = a[x]?) ∧
      ∀ (i x : Nat), l[i]? = some x → ((l.zipIdx k).foldl (fun (a : Array Nat) (p : Nat × Nat) => a.setIfInBounds p.1 p.2) a)[x]? = some (k+i) := by
    intro l
    induction l with
    | nil => intro k a _ _; exact ⟨rfl,fun _ _ => rfl,by simp⟩
    | cons y l ih =>
      intro k a nodup few
      obtain ⟨out,nodup⟩ := List.nodup_cons.mp nodup
      obtain ⟨size,others,own⟩ := ih (k+1) (a.setIfInBounds y k) nodup (fun x hx => by simpa using few x (List.mem_cons_of_mem _ hx))
      rw [List.zipIdx_cons,List.foldl_cons]
      refine ⟨by rw [size]; simp,fun x hx => ?_,fun i x hx => ?_⟩
      · rw [List.mem_cons,not_or] at hx
        rw [others x hx.2,Array.getElem?_setIfInBounds_ne (Ne.symm hx.1)]
      · cases i with
        | zero =>
          simp at hx; subst hx
          rw [others y out,Array.getElem?_setIfInBounds_self_of_lt (few y List.mem_cons_self)]; rfl
        | succ i => rw [own i x (by simpa using hx)]; congr 1; omega
  have := (go order.toList 0 (Array.replicate size 0) (perm.nodup_iff.mpr List.nodup_range) (fun x hx => by simpa using perm.mem_iff.mp hx)).2.2 new old (by simpa using at_)
  unfold ranks
  rw [← Array.foldl_toList,Array.toList_zipIdx]
  simpa using this

/-- **How the finished table comes from the files.** `read` are the files in the order of reading, and `to` says which file of the link each one is. -/
structure Resolved.From (r : Resolved) (lax : Bool) (read : List ObjectFile) (to_ : Nat → Nat) : Prop where
  files : ∀ (i : Nat) f, read[i]? = some f → r.files[to_ i]? = some f
  all : ∀ (p : Nat) f, r.files[p]? = some f → ∃ i, read[i]? = some f ∧ to_ i = p
  apart : ∀ i j, i < read.length → j < read.length → to_ i = to_ j → i = j
  chosen : ∀ n, ∃ c, winner (joining lax) n (offersOf (read.map (·.defines)) n) = .ok c ∧ r.chosen n = c.map fun c => { c with file := to_ c.file }

theorem reorder_from {lax : Bool} {c : Choosing} {order : Array Nat} (kept : c.Kept lax) (perm : order.toList.Perm (List.range c.resolved.files.size)) :
    (c.resolved.reorder order).From lax c.resolved.files.toList fun i => (ranks c.resolved.files.size order).getD i i := by
  obtain ⟨ds,table⟩ := kept.table
  have long : order.size = c.resolved.files.size := by simpa using perm.length_eq
  -- Every file has a place.
  have place : ∀ i < c.resolved.files.size, ∃ p, order[p]? = some i ∧ (ranks c.resolved.files.size order).getD i i = p := fun i lt => by
    obtain ⟨p,hp⟩ := List.getElem?_of_mem (perm.mem_iff.mpr (List.mem_range.mpr lt))
    have hp : order[p]? = some i := by simpa using hp
    exact ⟨p,hp,by rw [Array.getD_eq_getD_getElem?,ranks_are perm hp]; rfl⟩
  have inside : ∀ (p i : Nat), order[p]? = some i → i < c.resolved.files.size := fun p i h =>
    List.mem_range.mp (perm.mem_iff.mp (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)))
  have files : ∀ p : Nat, (c.resolved.reorder order).files[p]? = (order[p]?).bind (c.resolved.files[·]?) := by
    have go : ∀ (l : List Nat), (∀ i ∈ l, i < c.resolved.files.size) → ∀ p : Nat, (l.filterMap (c.resolved.files[·]?))[p]? = (l[p]?).bind (c.resolved.files[·]?) := by
      intro l
      induction l with
      | nil => simp
      | cons i l ih =>
        intro few p
        rw [List.filterMap_cons_some (Array.getElem?_eq_getElem (few i List.mem_cons_self))]
        cases p with
        | zero => simp [few i List.mem_cons_self]
        | succ p => simpa using ih (fun j hj => few j (List.mem_cons_of_mem _ hj)) p
    intro p
    have := go order.toList (fun i hi => List.mem_range.mp (perm.mem_iff.mp hi)) p
    unfold Resolved.reorder
    simp only [← Array.getElem?_toList,Array.toList_filterMap] at this ⊢
    exact this
  refine ⟨fun i f h => ?_,fun p f h => ?_,fun i j hi hj e => ?_,fun n => ⟨_,table.chosen n,?_⟩⟩
  · have h : c.resolved.files[i]? = some f := by simpa using h
    obtain ⟨p,at_,rank⟩ := place i (Array.getElem?_eq_some_iff.mp h).1
    simp only [rank,files,at_,Option.bind_some,h]
  · rw [files] at h
    obtain ⟨i,at_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q,at',rank⟩ := place i (inside p i at_)
    refine ⟨i,by simpa using h,?_⟩
    have hp := ranks_are perm at_
    simp only [Array.getD_eq_getD_getElem?,hp,Option.getD_some]
  · obtain ⟨p,hp,rp⟩ := place i (by simpa using hi)
    obtain ⟨q,hq,rq⟩ := place j (by simpa using hj)
    simp only [rp,rq] at e
    subst e; rw [hp] at hq; exact Option.some.inj hq
  · unfold Resolved.chosen Resolved.reorder Table.find?
    simp only
    cases c.resolved.table.index[n]? with
    | none => rfl
    | some k =>
      simp only [Option.bind_some,Array.getElem?_map]
      cases c.resolved.table.globals[k]? <;> rfl

/-- **The table of every link of the Lean linker.** -/
theorem run_from {start r : Resolved} {pools : List (List Candidate)} {roots : List String} {rules : Rules} (honest : ∀ p ∈ pools, ∀ c ∈ p, c.Honest)
    (new : start.table = {}) (none_ : start.files = #[]) (ok : Resolved.run start pools roots rules = .ok r) : ∃ c pool d, start.walked pools roots rules.lax = .ok (c,pool) ∧
      c.finish rules pool = .ok d ∧ (d.order rules.byPlace).toList.Perm (List.range d.resolved.files.size) ∧ r = d.resolved.reorder (d.order rules.byPlace) ∧
      r.From rules.lax d.resolved.files.toList fun i => (ranks d.resolved.files.size (d.order rules.byPlace)).getD i i := by
  rw [Resolved.run_walked] at ok
  obtain ⟨⟨c,rest⟩,walked,ok⟩ := bind_ok.mp ok
  have run := walked
  unfold Resolved.walked at run
  simp only at run
  generalize is : pools.flatten.zipIdx.map (fun ((c,place) : Candidate × Nat) => { c with place }) = all at run
  have honest' : ∀ c ∈ all, c.Honest := by
    intro c hc
    rw [← is] at hc
    obtain ⟨⟨d,k⟩,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨p,hp,hd⟩ := List.mem_flatten.mp (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hd))
    exact honest p hp d hd
  obtain ⟨d,finish,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨whole,work,even⟩ := gather_whole all (#[],[]) honest' (fun i es w => by simp [Pool.work?] at w) ⟨by simp,rfl⟩
  have roots_ : ∀ e ∈ (roots.map fun name => Task.need ⟨name,0,true,true⟩), e.Honest ∧ e.begins = false ∧ e.ends = false := by
    intro e he; obtain ⟨_,_,rfl⟩ := List.mem_map.mp he; exact ⟨trivial,rfl,rfl⟩
  have begin_ : Choosing.Kept rules.lax { resolved := start, lax := rules.lax } :=
    ⟨rfl,⟨[],by rw [new,none_]; exact Table.empty_settled⟩,by rw [none_]; exact .refl _⟩
  obtain ⟨kept,free,whole'⟩ := walk_kept run whole (fun e he => (List.mem_append.mp he).elim (fun h => (roots_ e h).1) (work e))
    (even_append (even_none fun e he => (roots_ e he).2) even) begin_ rfl
  have last : d.Kept rules.lax ∧ d.reading = [] := by
    unfold Choosing.finish at finish
    split at finish
    · exact improve_kept _ finish whole' kept free
    · cases finish; exact ⟨kept,free⟩
  have perm : d.done.toList.Perm (List.range d.resolved.files.size) := by simpa [last.2] using last.1.once
  have perm : (d.order rules.byPlace).toList.Perm (List.range d.resolved.files.size) := by
    unfold Choosing.order
    split
    · exact (List.mergeSort_perm _ _).trans perm
    · exact perm
  exact ⟨c,rest,d,walked,finish,perm,rfl,reorder_from last.1 perm⟩

#print axioms run_from
end MachoLink
