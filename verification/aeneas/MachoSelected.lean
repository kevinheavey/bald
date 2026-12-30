import MachoLoadRounds
import MachoNamesListed
import MachoLinkReadOrder

/-! From the rounds in which Bald loads archives to what the later steps of a link take from selection (`Selected.Fits`): Bald's list of objects has the files of the link, in the order in which the Lean linker reads them. -/
open bald_macho_symbol_plan
open CoreLink MachoLink MachoLink.Meaning MachoLink.Bald
open MachoLoadRounds (Reads run_reads)
open MachoLoadMixed (members objects)
namespace MachoSelected

/-- **The files of a job in the order of reading.** `read` are those of the command and its archives, and `now` the same files in the link, where unwind records have relocations. After them comes only
files that the Lean linker makes itself. `to_` says which file of the link each one is. -/
structure Ordered (j : Job) (lax : Bool) (read : List Candidate) (now : List ObjectFile) (to_ : Nat → Nat) : Prop where
  from_ : j.resolved.From lax now to_
  files : ∀ (i : Nat) c, read[i]? = some c → ∃ f g, c.file = .ok f ∧ now[i]? = some g ∧ f.explicit = .ok g
  own : ∀ i, read.length ≤ i → i < now.length → j.resolved.made = some (to_ i) ∨ ∃ g, now[i]? = some g ∧ g.path = "-alias"

/-- The files of all pools, with their places on the command line. -/
def line (pools : List (List Candidate)) : List Candidate := pools.flatten.zipIdx.map fun (c,place) => { c with place }

/-- What makes a command one that this proof is about. -/
structure Plain (start : Resolved) (pools last : List (List Candidate)) (names : List String) (rules : Rules) : Prop where
  /-- No archive member replaces tentative storage. -/
  idle : start.Idle (pools ++ last) names rules
  /-- Bald and Apple's linker keep the order of the command if an object follows an archive. -/
  order : rules.byPlace = false → line pools = objects (line pools) ++ members (line pools)
  /-- No archive has the function that calls through selector stubs. -/
  dispatcher : last ≠ [] → Objc.dispatcher ∉ MachoLoadRun.names (members (line pools))

theorem places_sorted : ∀ (cs : List Candidate) (k : Nat), (cs.filter fun c => !c.always).Pairwise (fun a b => a.position ≤ b.position) →
    (members ((cs.zipIdx k).map fun (c,place) => { c with place })).Pairwise fun a b => a.position ≤ b.position := by
  intro cs k h
  have same : ∀ (cs : List Candidate) (k : Nat), (members ((cs.zipIdx k).map fun (c,place) => { c with place })).map (·.position) = (cs.filter fun c => !c.always).map (·.position) := by
    intro cs
    induction cs with
    | nil => intro k; rfl
    | cons c cs ih =>
      intro k
      have := ih (k+1)
      unfold members at this ⊢
      rw [List.zipIdx_cons,List.map_cons,List.filter_cons,List.filter_cons]
      cases a : c.always <;> simp [a,this]
  have := (List.pairwise_map (f := fun c : Candidate => c.position) (R := (· ≤ ·))).mpr h
  rw [← same cs k] at this
  exact List.pairwise_map.mp this

theorem offers_sorted {z : List Candidate} (h : z.Pairwise fun a b => a.position ≤ b.position) : (MachoLoadRun.offers z).Pairwise fun a b => a.2.2 ≤ b.2.2 := by
  unfold MachoLoadRun.offers
  generalize 0 = k
  induction z generalizing k with
  | nil => exact .nil
  | cons c z ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    rw [List.zipIdx_cons,List.flatMap_cons]
    refine List.pairwise_append.mpr ⟨?_,ih rest _,fun a ha b hb => ?_⟩
    · exact List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => Nat.le_refl _)
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨⟨d,m⟩,hd,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact first d (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp hd).2)

theorem reorder_size {r : Resolved} {order : Array Nat} (perm : order.toList.Perm (List.range r.files.size)) : (r.reorder order).files.size = r.files.size := by
  have : ∀ l : List Nat, (∀ i ∈ l, i < r.files.size) → (l.filterMap (r.files[·]?)).length = l.length := by
    intro l h
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.filterMap_cons_some (Array.getElem?_eq_getElem (h i List.mem_cons_self)),List.length_cons,List.length_cons,ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
  have := this order.toList fun i hi => List.mem_range.mp (perm.mem_iff.mp hi)
  rw [perm.length_eq,List.length_range] at this
  rw [← this]
  change (order.filterMap _).size = _
  rw [← Array.length_toList,Array.toList_filterMap]

/-- **Every link is one run of the walk that Bald follows**, if its command is `Plain`. `h` says how the Lean linker comes to a job, which it does for every command (`jobOf_ends`). -/
theorem chose_reads {rules : Rules} {j : Job} {names : List String} {r start chosen : Resolved} {pools last : List (List Candidate)} {needs : Objc.Needs} (h : Chose rules names r start chosen pools last needs)
    (explicit : r.files.mapM ObjectFile.explicit = .ok j.resolved.files) (same : j.resolved = { r with files := j.resolved.files }) (plain : Plain start pools last names rules) :
    ∃ x now to_, Reads rules.byPlace start names (line pools) x ∧ Ordered j rules.lax x.read now to_ := by
  let final := (last.flatten.zipIdx pools.flatten.length).map fun ((c,place) : Candidate × Nat) => { c with place }
  have split : (pools ++ last).flatten.zipIdx.map (fun ((c,place) : Candidate × Nat) => { c with place }) = line pools ++ final := by
    rw [List.flatten_append,List.zipIdx_append,List.map_append,Nat.zero_add]; rfl
  have one : final = [] ∧ needs = {} ∨ ∃ f, final = [f] ∧ needs ≠ {} ∧ f.always = true ∧ last ≠ [] ∧ ∀ d ∈ f.summary.demands.toList, d.name = Objc.dispatcher := by
    rcases h.last with ⟨n,rfl⟩ | ⟨c,n,rfl,a,_,d⟩
    · exact .inl ⟨rfl,n⟩
    · exact .inr ⟨_,rfl,n,a,by simp,d⟩
  have sorted : (MachoLoadRun.offers (members (line pools))).Pairwise fun a b => a.2.2 ≤ b.2.2 := offers_sorted (places_sorted _ 0 h.sorted)
  obtain ⟨x,reads,walked,_⟩ := run_reads plain.idle split (fun c hc => by
      rcases one with ⟨e,_⟩ | ⟨f,e,_,a,_⟩ <;> rw [e] at hc
      · cases hc
      · rw [List.mem_singleton.mp hc]; exact a)
    (fun c hc d hd _ => by
      rcases one with ⟨e,_⟩ | ⟨f,e,_,_,some_,ds⟩ <;> rw [e] at hc
      · cases hc
      · rw [List.mem_singleton.mp hc] at hd; rw [ds d hd]; exact plain.dispatcher some_)
    plain.order sorted h.table h.files h.run
  obtain ⟨c,pool,d,walk,finish,perm,is,from_⟩ := run_from (fun p hp c hc => by
      rcases List.mem_append.mp hp with hp | hp
      · exact h.honest c (List.mem_flatten.mpr ⟨p,hp,hc⟩)
      · rcases h.last with ⟨_,e⟩ | ⟨c',_,e,_,own,_⟩ <;> rw [e] at hp
        · cases hp
        · rw [List.mem_singleton.mp hp] at hc; rw [List.mem_singleton.mp hc]; exact own) h.table h.files h.run
  obtain ⟨files_,last_⟩ := walked c pool walk
  have cd : d = c := by
    rcases plain.idle with e | e
    · unfold Choosing.finish at finish; rw [ite_eq_right (by simp [e])] at finish; cases finish; rfl
    · unfold Choosing.finish at finish
      split at finish
      · unfold Choosing.improve at finish; rw [e c pool walk] at finish; cases finish; rfl
      · cases finish; rfl
  subst cd
  have files' : chosen.files.mapM ObjectFile.explicit = .ok j.resolved.files := by have := explicit; rw [h.owned] at this; exact this
  obtain ⟨now,long,each,now_⟩ := from_.explicit files'
  have size : d.resolved.files.size = x.read.length + final.length := by simpa using congrArg List.length files_
  refine ⟨x,now,fun i => (ranks d.resolved.files.size (d.order rules.byPlace)).getD i i,reads,⟨?_,fun i c' hc => ?_,fun i le lt => ?_⟩⟩
  · rw [same,h.owned]; exact ⟨now_.files,now_.all,now_.apart,now_.chosen⟩
  · have at_ := congrArg (·[i]?) files_
    rw [List.map_append] at at_
    rw [List.getElem?_map,List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hc).1),List.getElem?_map,hc] at at_
    obtain ⟨f,hf,e⟩ := Option.map_eq_some_iff.mp at_
    obtain ⟨g,hg,run⟩ := each i f hf
    refine ⟨f,g,?_,hg,run⟩
    have e : some f = c'.file.toOption := e
    cases x : c'.file with
    | error => rw [x] at e; cases e
    | ok f' => rw [x] at e; cases e; rfl
  · rw [long,Array.length_toList,size] at lt
    rcases one with ⟨e,_⟩ | ⟨f,e,some_,_⟩
    · rw [e] at lt; simp at lt; omega
    · rw [e] at lt size
      simp only [List.length_singleton] at lt size
      have : i = x.read.length := by omega
      subst this
      have at_ := last_ f e
      rw [List.getLast?_eq_getElem?,perm.length_eq,List.length_range,size,Nat.add_sub_cancel,Array.getElem?_toList] at at_
      left
      rw [same,h.owned]
      change (if needs == {} then none else some (chosen.files.size-1)) = _
      rw [ite_eq_right (by simpa using some_),is,reorder_size perm,size,Nat.add_sub_cancel,Array.getD_eq_getD_getElem?,← size,ranks_are perm at_]
      rfl

theorem job_reads {rules : Rules} {files : Files} {args : List String} {j : Job} (ok : jobOf rules files args = .ok j) : ∃ (names : List String) (start : Resolved) (pools last : List (List Candidate)),
    Plain start pools last names rules → ∃ x now to_, Reads rules.byPlace start names (line pools) x ∧ Ordered j rules.lax x.read now to_ := by
  obtain ⟨names,_,start,_,pools,last,_,h,explicit,same⟩ := jobOf_ends ok
  exact ⟨names,start,pools,last,chose_reads h explicit same⟩

/-! ## What the later steps take -/

/-- The object of Bald's that stands for a file of the link: Bald's list has the files in the order of reading. -/
def objectOf (to_ : Nat → Nat) (count f : Nat) : Option Nat := (List.range count).find? fun i => decide (to_ i = f)

theorem objectOf_some {to_ : Nat → Nat} {count f i : Nat} (h : objectOf to_ count f = some i) : i < count ∧ to_ i = f :=
  ⟨List.mem_range.mp (List.mem_of_find?_eq_some h),by simpa using List.find?_some h⟩

section
variable {j : Job} {lax : Bool} {read : List Candidate} {now : List ObjectFile} {to_ : Nat → Nat} (o : Ordered j lax read now to_)
include o

theorem Ordered.long : read.length ≤ now.length := by
  refine Nat.le_of_not_lt fun lt => ?_
  obtain ⟨_,_,_,h,_⟩ := o.files now.length _ (List.getElem?_eq_getElem lt)
  exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp h).1

theorem Ordered.object {i : Nat} (lt : i < read.length) : objectOf to_ read.length (to_ i) = some i := by
  cases h : objectOf to_ read.length (to_ i) with
  | none =>
    have := List.find?_eq_none.mp h i (List.mem_range.mpr lt)
    simp at this
  | some k =>
    obtain ⟨lt',e⟩ := objectOf_some h
    rw [o.from_.apart k i (Nat.lt_of_lt_of_le lt' o.long) (Nat.lt_of_lt_of_le lt o.long) e]

/-- **What Bald read is `Selected.Fits`.** `held` are its objects in the order of its list, and each stands for the file as it was read (`parse_ok`). What the names mean is the business of `names_fit`. -/
theorem Ordered.fits {l : Link} (job : l.job = j) {held : Nat → Held} (means : ∀ (i : Nat) c f, read[i]? = some c → c.file = .ok f → (held i).Means f) {x : Selected}
    (object : x.object = objectOf to_ read.length) (row : ∀ o k, x.row o k = (held o).number k)
    (names : ∀ (f o : Nat) (p : ObjectFile) (i : Nat) (s : Symbol), x.object f = some o → l.files[f]? = some p → p.symbols[i]? = some s → s.external = true →
      l.job.resolved.home (l.job.resolved.referent f i) ≠ .missing → x.dropped s.name ∨ ∃ h, x.names s.name = some h ∧ h.Is x l (l.job.resolved.home (l.job.resolved.referent f i))) :
    x.Fits l := by
  have files : l.files = j.resolved.files := by rw [← job]; rfl
  refine ⟨fun f g k hf hg => ?_,fun f p hp none_ => ?_,fun f k p hf hp => ?_,names⟩
  · rw [object] at hf hg
    exact (objectOf_some hf).2.symm.trans (objectOf_some hg).2
  · rw [files] at hp
    obtain ⟨i,hi,rfl⟩ := o.from_.all f p hp
    rw [job]
    refine (o.own i (Nat.le_of_not_lt fun lt => ?_) (List.getElem?_eq_some_iff.mp hi).1).imp_right fun ⟨g,hg,path⟩ => ?_
    · rw [object,o.object lt] at none_; cases none_
    · rw [hi] at hg; cases hg; exact path
  · rw [object] at hf
    obtain ⟨lt,rfl⟩ := objectOf_some hf
    obtain ⟨f,g,read_,hg,run⟩ := o.files k _ (List.getElem?_eq_getElem lt)
    have means := means k _ f (List.getElem?_eq_getElem lt) read_
    have same := o.from_.files k g hg
    rw [files,same] at hp; cases hp
    obtain ⟨added,is,own⟩ := (ObjectFile.explicit_grown run).added
    refine ⟨f.symbols.size,?_,fun i => ?_,fun i s le at_ => ?_⟩
    · have := congrArg List.length is
      simp only [List.length_append,Array.length_toList] at this
      omega
    · simp only [row]; exact means.numbered i
    · rw [← Array.getElem?_toList,is,List.getElem?_append_right (by simpa using le)] at at_
      exact (own s (List.mem_of_getElem? at_)).1

/-- So the proofs about names take these objects for those of the files. -/
theorem Ordered.stands {held : Nat → Held} (means : ∀ (i : Nat) c f, read[i]? = some c → c.file = .ok f → (held i).Means f) {x : Selected} (object : x.object = objectOf to_ read.length)
    {sym : Nat → Nat → Option bald_macho_types.Nlist64} (rows : ∀ o k y, sym o k = some y → ∃ r, (held o).rows[k]? = some r ∧ MachoNameKinds.Same y r)
    (long : ∀ (o k : Nat) r, (held o).rows[k]? = some r → (sym o k).isSome = true) : MachoNamesListed.Objects x now to_ held sym := by
  refine ⟨fun i p k hp ob => ?_,fun o k y => ⟨fun h => (rows o k y h).imp fun r hr => ⟨hr.1,hr.2,h⟩,fun ⟨_,_,_,h⟩ => h⟩,long,fun i i' k k' lt lt' ob ob' => ?_⟩
  · rw [object] at ob
    obtain ⟨lt,e⟩ := objectOf_some ob
    have inside := (List.getElem?_eq_some_iff.mp hp).1
    cases o.from_.apart k i (Nat.lt_of_lt_of_le lt o.long) inside e
    obtain ⟨f,g,read_,hg,run⟩ := o.files _ _ (List.getElem?_eq_getElem lt)
    rw [hp] at hg; cases hg
    exact ⟨f,means _ _ f (List.getElem?_eq_getElem lt) read_,ObjectFile.explicit_grown run⟩
  · rw [object] at ob ob'
    obtain ⟨lt1,e1⟩ := objectOf_some ob
    obtain ⟨lt2,e2⟩ := objectOf_some ob'
    cases o.from_.apart k i (Nat.lt_of_lt_of_le lt1 o.long) (Nat.lt_trans lt lt') e1
    cases o.from_.apart k' i' (Nat.lt_of_lt_of_le lt2 o.long) lt' e2
    exact lt
end

#print axioms Ordered.fits
#print axioms Ordered.stands
#print axioms chose_reads

end MachoSelected
