import LinkFinish
import LinkReferenceEntityImage
import LinkReferenceWinners
import LinkReferenceNames

/-! Reading the same files again, after the linker defined names of its own. -/
namespace LinkReference.Targets
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 8192

private theorem slot_of {idx b mode f md} (ok : catalogue idx b mode f = .ok md) : md.object.fileSlot = some idx := by
  unfold catalogue declarationTable at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  rfl

private theorem split {mode live pool os} (trace : Trace mode live pool os) :
    ∃ rest, os = live ++ rest ∧ ∀ o ∈ rest, o ∈ pool := by
  induction trace with
  | stop => exact ⟨[],by simp⟩
  | @step live pool o result pull _ ih =>
    obtain ⟨xs,eq,pool⟩ := ih
    refine ⟨o::xs,by simp [eq],?_⟩
    intro a h
    rcases List.mem_cons.mp h with rfl | tail
    · exact pull.member
    · exact List.mem_of_mem_erase ((remainder_perm ..).mem_iff.mp (pool a tail))

/-- The files of the command come first, then the selected members of archives. -/
theorem select_split (i : Input) : ∃ rest, select i = i.regular ++ rest ∧ ∀ o ∈ rest, o ∈ i.archive :=
  split ((select_exact i _).mp rfl)

/-- The two ways in which the reference reads the objects of a static link. -/
def Static (mode : ReadMode) : Prop := mode = .reference ∨ mode = .runtime

/-! ## More names of the linker itself

A linker defines names such as _end once it knows that a program needs them. The
files stay the same, so a name that leads to a section still does. -/

private def candidatesIn (ds : List Defn) (k : Nat) : List Defn := (normalizeDefs ds).filter fun d => d.key == k

private theorem same_added {cs ds es : List Defn} {k : Nat} (loose : ∀ c ∈ ds, c.common = none ∧ c.key ≠ k) :
    candidatesIn (cs ++ (ds ++ es)) k = candidatesIn (cs ++ es) k := by
  have some_ : (ds.filter fun d => d.common.isNone).filter (fun d => d.key == k) = [] := by
    simp only [List.filter_eq_nil_iff,List.mem_filter,beq_iff_eq]
    exact fun d h => (loose d h.1).2
  have names : (cs ++ (ds ++ es)).filterMap (fun d => d.common.map (d.key,·)) = (cs ++ es).filterMap fun d => d.common.map (d.key,·) := by
    have none_ : ds.filterMap (fun d => d.common.map (d.key,·)) = [] := List.filterMap_eq_nil_iff.mpr fun d h => by simp [(loose d h).1]
    rw [List.filterMap_append,List.filterMap_append,none_,List.nil_append,List.filterMap_append]
  have uses (n : Nat) : requests (cs ++ (ds ++ es)) n = requests (cs ++ es) n := by
    have none_ : ds.filter (fun d => d.common.isSome && d.key == n) = [] := List.filter_eq_nil_iff.mpr fun d h => by simp [(loose d h).1]
    unfold requests
    rw [List.filter_append,List.filter_append,none_,List.nil_append,List.filter_append]
  have strong_ : (ordinaryDefs (cs ++ (ds ++ es))).any (fun d => !d.weak && d.key == k) =
      (ordinaryDefs (cs ++ es)).any fun d => !d.weak && d.key == k := by
    have none_ : (ds.filter fun d => d.common.isNone).any (fun d => !d.weak && d.key == k) = false :=
      List.any_eq_false.mpr fun d h => by simp [(loose d (List.mem_filter.mp h).1).2]
    unfold ordinaryDefs
    rw [List.filter_append,List.filter_append,List.filter_append,List.any_append,List.any_append,none_,Bool.false_or,List.any_append]
  unfold candidatesIn normalizeDefs
  rw [List.filter_append,List.filter_append]
  congr 1
  · unfold ordinaryDefs
    rw [List.filter_append,List.filter_append,List.filter_append,List.filter_append,some_,List.nil_append,List.filter_append,List.filter_append]
  · unfold allocations
    dsimp only
    rw [names]
    simp only [List.filter_map,List.filter_filter,List.map_map]
    have make : (Common.defn ∘ fun (x : Nat × List Nat) => aggregate (cs ++ (ds ++ es)) x.1 x.2) =
        Common.defn ∘ fun (x : Nat × List Nat) => aggregate (cs ++ es) x.1 x.2 := by
      funext a
      simp only [Function.comp_apply,aggregate,uses]
    rw [make]
    congr 2
    funext a
    change (a.1 == k && _) = (a.1 == k && _)
    by_cases h : a.1 = k
    · rw [h,strong_]
    · rw [beq_eq_false_iff_ne.mpr h,Bool.false_and,Bool.false_and]

private theorem same_common {ds es : List Defn} {k : Nat} (loose : ∀ c ∈ ds, c.common = none ∧ c.key ≠ k) :
    candidatesIn (ds ++ es) k = candidatesIn es k := same_added (cs := []) loose

private theorem same_groups {o : Object} {os : List Object} (none : o.groups = [] ∧ o.linkonce.entries = []) :
    competing (o :: os) = competing os := by
  have same : LinkOnceEntry.claims (o :: os) = LinkOnceEntry.claims os := by
    funext x
    simp [LinkOnceEntry.claims,LinkOnceEntry.shared,none.1,none.2]
  unfold competing
  rw [List.flatMap_cons,none.1,none.2,same]
  rfl

/-- One of the files, as the first pass reads it. -/
def Filed (mode : ReadMode) (files : List ByteArray) (o : Object) : Prop :=
  ∃ (idx : Nat) (b : ByteArray) (f : FileInfo) (md : Metadata), files[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧
    catalogue idx b mode f = .ok md ∧ o = md.object ∧ o.fileSlot = some idx

theorem Filed.same {mode files o p} (a : Filed mode files o) (b : Filed mode files p) (slot : o.fileSlot = p.fileSlot) : o = p := by
  obtain ⟨i,x,f,md,at_,read,made,rfl,s⟩ := a
  obtain ⟨j,y,g,me,at',read',made',rfl,s'⟩ := b
  obtain rfl : i = j := by simpa [s,s'] using slot
  cases at_.symm.trans at'
  cases read.symm.trans read'
  cases made.symm.trans made'
  rfl

private theorem same_files {mode : ReadMode} {files : List ByteArray} : ∀ {os ps : List Object}, (∀ o ∈ os, Filed mode files o) →
    (∀ p ∈ ps, Filed mode files p) → os.map Object.fileSlot = ps.map Object.fileSlot → os = ps
  | [],[],_,_,_ => rfl
  | [],_::_,_,_,h => by cases h
  | _::_,[],_,_,h => by cases h
  | o::os,p::ps,a,b,h => by
    rw [List.map_cons,List.map_cons,List.cons.injEq] at h
    rw [(a o List.mem_cons_self).same (b p List.mem_cons_self) h.1,
      same_files (fun x m => a x (List.mem_cons_of_mem _ m)) (fun x m => b x (List.mem_cons_of_mem _ m)) h.2]

/-- The command comes first, then the selected files. -/
theorem listed {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) :
    ∃ rest, select i = opt.command :: rest ∧ ∀ o ∈ rest, Filed mode (reg ++ arc) o := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨input,_,_⟩ := assembled
  obtain ⟨rest,eq,pool⟩ := select_split i
  have extra : opt.extra mode = [opt.command] := by rcases static with rfl | rfl <;> rfl
  have front : i.regular = opt.command :: (units.map UnitFile.object).take reg.length := by
    rw [← input]; simp only [unitInput,extra]; rfl
  have back : i.archive = (units.map UnitFile.object).drop reg.length := by rw [← input]; rfl
  refine ⟨_,by rw [eq,front,List.cons_append],?_⟩
  intro o mem
  have here : o ∈ units.map UnitFile.object := by
    rcases List.mem_append.mp mem with h | h
    · exact List.mem_of_mem_take h
    · have := pool o h
      rw [back] at this
      exact List.mem_of_mem_drop this
  obtain ⟨u,unit,rfl⟩ := List.mem_map.mp here
  obtain ⟨⟨idx,b⟩,at_,parsed⟩ := (read_map mapped _).mp unit
  obtain ⟨f,md,file,info,obj,_⟩ := input_facts parsed
  exact ⟨idx,b,f,md,List.mk_mem_indexed_iff_getElem?.mp at_,file,info,obj,obj ▸ slot_of info⟩

section
variable {reg arc : List ByteArray} {mode : ReadMode} {opt opt' : LinkOptions} {i i' : Input} {ps ps' : List Part} {xs xs' : List Absolute}

theorem same_lists (old : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' mode = .ok (i',ps',xs'))
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot) (static : Static mode := by first | exact .inl rfl | assumption) :
    ∃ rest, select i = opt.command :: rest ∧ select i' = opt'.command :: rest := by
  obtain ⟨rest,left,filed⟩ := listed static old
  obtain ⟨rest',right,filed'⟩ := listed static new
  have same : rest' = rest := by
    rw [left,right,List.map_cons,List.map_cons,List.cons.injEq] at slots
    exact same_files filed' filed slots.2
  exact ⟨rest,left,same ▸ right⟩

theorem same_discarded (old : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' mode = .ok (i',ps',xs'))
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot) (static : Static mode := by first | exact .inl rfl | assumption) : discarded i' = discarded i := by
  obtain ⟨rest,left,right⟩ := same_lists old new slots
  unfold discarded
  rw [left,right,same_groups ⟨rfl,rfl⟩,same_groups ⟨rfl,rfl⟩]

private theorem unmasked_added (old : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' mode = .ok (i',ps',xs'))
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot) {added : List Assignment}
    (more : opt'.definitions = opt.definitions ++ added) (static : Static mode) :
    ∃ cs ds es, unmasked i = cs ++ es ∧ unmasked i' = cs ++ (ds ++ es) ∧ ∀ c ∈ ds, c.common = none ∧ ∃ a ∈ added, c = a.defn := by
  obtain ⟨rest,left,right⟩ := same_lists old new slots
  let keep := fun d : Defn => !((discarded i).contains d.sectionId)
  refine ⟨opt.command.defs.filter keep,(added.map Assignment.defn).filter keep,(rest.flatMap Object.defs).filter keep,?_,?_,?_⟩
  · unfold unmasked
    rw [left,List.flatMap_cons,List.filter_append]
  · unfold unmasked
    rw [right,same_discarded old new slots,List.flatMap_cons,List.filter_append,show opt'.command.defs = opt'.definitions.map Assignment.defn from rfl,more,
      List.map_append,List.filter_append,List.append_assoc]
    rfl
  · intro c h
    obtain ⟨a,here,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    exact ⟨rfl,a,here,rfl⟩

private theorem storage_added {cs ds es : List Defn} {c : Common} (loose : ∀ d ∈ ds, d.common = none ∧ d.key ≠ c.key) :
    c ∈ allocations (cs ++ (ds ++ es)) ↔ c ∈ allocations (cs ++ es) := by
  have names : (cs ++ (ds ++ es)).filterMap (fun d => d.common.map (d.key,·)) = (cs ++ es).filterMap fun d => d.common.map (d.key,·) := by
    have none_ : ds.filterMap (fun d => d.common.map (d.key,·)) = [] := List.filterMap_eq_nil_iff.mpr fun d h => by simp [(loose d h).1]
    rw [List.filterMap_append,List.filterMap_append,none_,List.nil_append,List.filterMap_append]
  have uses (n : Nat) : requests (cs ++ (ds ++ es)) n = requests (cs ++ es) n := by
    have none_ : ds.filter (fun d => d.common.isSome && d.key == n) = [] := List.filter_eq_nil_iff.mpr fun d h => by simp [(loose d h).1]
    unfold requests
    rw [List.filter_append,List.filter_append,none_,List.nil_append,List.filter_append]
  have strong_ : (ordinaryDefs (cs ++ (ds ++ es))).any (fun d => !d.weak && d.key == c.key) =
      (ordinaryDefs (cs ++ es)).any fun d => !d.weak && d.key == c.key := by
    have none_ : (ds.filter fun d => d.common.isNone).any (fun d => !d.weak && d.key == c.key) = false :=
      List.any_eq_false.mpr fun d h => by simp [(loose d (List.mem_filter.mp h).1).2]
    unfold ordinaryDefs
    rw [List.filter_append,List.filter_append,List.filter_append,List.any_append,List.any_append,none_,Bool.false_or,List.any_append]
  have make (k : Nat) (n : List Nat) : aggregate (cs ++ (ds ++ es)) k n = aggregate (cs ++ es) k n := by simp only [aggregate,uses]
  unfold allocations
  dsimp only
  rw [names]
  simp only [List.mem_map,List.mem_filter,make]
  constructor <;> rintro ⟨⟨k,n⟩,⟨mem,free⟩,rfl⟩ <;> refine ⟨(k,n),⟨mem,?_⟩,rfl⟩
  · exact strong_ ▸ free
  · exact strong_.symm ▸ free

/-- The storage for a name does not change with definitions of other names. -/
theorem same_storage (old : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' mode = .ok (i',ps',xs'))
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot) {added : List Assignment}
    (more : opt'.definitions = opt.definitions ++ added) {c : Common} (free : ∀ a ∈ added, a.defn.key ≠ c.key)
    (static : Static mode := by first | exact .inl rfl | assumption) :
    c ∈ allocations (unmasked i') ↔ c ∈ allocations (unmasked i) := by
  obtain ⟨cs,ds,es,first,second,loose⟩ := unmasked_added old new slots more static
  rw [first,second]
  exact storage_added fun d h => ⟨(loose d h).1,by obtain ⟨a,ma,rfl⟩ := (loose d h).2; exact free a ma⟩

/-- A name that the command gets no new definition for has the same winner. -/
theorem same_found (old : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' mode = .ok (i',ps',xs'))
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot) {added : List Assignment}
    (more : opt'.definitions = opt.definitions ++ added) {k : Nat} (free : ∀ a ∈ added, a.defn.key ≠ k) (static : Static mode := by first | exact .inl rfl | assumption) :
    oracle i' k = oracle i k := by
  obtain ⟨rest,left,right⟩ := same_lists old new slots
  let keep := fun d : Defn => !((discarded i).contains d.sectionId)
  have first : unmasked i = opt.command.defs.filter keep ++ (rest.flatMap Object.defs).filter keep := by
    unfold unmasked
    rw [left,List.flatMap_cons,List.filter_append]
  have second : unmasked i' = opt.command.defs.filter keep ++
      ((added.map Assignment.defn).filter keep ++ (rest.flatMap Object.defs).filter keep) := by
    unfold unmasked
    rw [right,same_discarded old new slots,List.flatMap_cons,List.filter_append,show opt'.command.defs = opt'.definitions.map Assignment.defn from rfl,more,
      List.map_append,List.filter_append,List.append_assoc]
    rfl
  have loose {o : List Assignment} : ∀ c ∈ (o.map Assignment.defn).filter keep, c.common = none := by
    intro c h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    rfl
  have equal : candidates i' k = candidates i k := by
    change candidatesIn (unmasked i') k = candidatesIn (unmasked i) k
    rw [first,second]
    exact same_added fun c h => ⟨loose c h,by
      obtain ⟨a,here,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
      exact free a here⟩
  unfold oracle
  rw [equal]

/-- A name that leads to a file does so without the added names. -/
theorem same_winner (old : decodeWith reg arc opt .reference = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' .reference = .ok (i',ps',xs')) (more : ∀ a ∈ opt.definitions, a ∈ opt'.definitions)
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot) {k d}
    (win : oracle i' k = some d) (file : d.sectionId ≠ 0) : oracle i k = some d := by
  obtain ⟨rest,left,filed⟩ := listed (.inl rfl) old
  obtain ⟨rest',right,filed'⟩ := listed (.inl rfl) new
  have same : rest' = rest := by
    rw [left,right,List.map_cons,List.map_cons,List.cons.injEq] at slots
    exact same_files filed' filed slots.2
  subst same
  have masks : discarded i' = discarded i := by
    unfold discarded
    rw [left,right,same_groups ⟨rfl,rfl⟩,same_groups ⟨rfl,rfl⟩]
  let keep := fun d : Defn => !((discarded i).contains d.sectionId)
  have first : unmasked i = opt.command.defs.filter keep ++ (rest'.flatMap Object.defs).filter keep := by
    unfold unmasked
    rw [left,List.flatMap_cons,List.filter_append]
  have second : unmasked i' = opt'.command.defs.filter keep ++ (rest'.flatMap Object.defs).filter keep := by
    unfold unmasked
    rw [right,masks,List.flatMap_cons,List.filter_append]
  have own {o : LinkOptions} {c} (h : c ∈ o.command.defs) : c.common = none ∧ c.weak = false ∧ c.sectionId = 0 := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,rfl,rfl⟩
  have free : ∀ c ∈ opt'.command.defs.filter keep, c.key ≠ k := by
    intro c mem key
    apply file
    have here := (List.mem_filter.mp mem).1
    let front := (strong ((ordinaryDefs (opt'.command.defs.filter keep)).filter fun d => d.key == k))
    have split : ∃ tail, strong (candidates i' k) = front ++ tail := by
      refine ⟨strong ((ordinaryDefs ((rest'.flatMap Object.defs).filter keep)).filter (fun d => d.key == k) ++
        ((allocations (unmasked i')).map Common.defn).filter fun d => d.key == k),?_⟩
      unfold candidates surviving normalizeDefs
      rw [List.filter_append]
      conv => lhs; arg 1; arg 1; rw [second]
      simp only [front,strong,ordinaryDefs,List.filter_append,List.append_assoc]
    obtain ⟨tail,split⟩ := split
    have some_ : c ∈ front := by
      simp only [front,strong,ordinaryDefs,List.mem_filter]
      have := own here
      exact ⟨⟨⟨List.mem_filter.mp mem,by simp [this.1]⟩,by simp [key]⟩,by simp [this.2.1]⟩
    cases h : front with
    | nil => rw [h] at some_; cases some_
    | cons x tail' =>
      have : x ∈ front := h ▸ List.mem_cons_self
      unfold oracle at win
      rw [split,h] at win
      cases win
      exact (own (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp this).1).1).1).1).2.2
  have equal : candidates i k = candidates i' k := by
    change candidatesIn (unmasked i) k = candidatesIn (unmasked i') k
    rw [first,second,same_common,same_common]
    · exact fun c h => ⟨(own (List.mem_filter.mp h).1).1,free c h⟩
    · intro c h
      obtain ⟨mem,kept⟩ := List.mem_filter.mp h
      refine ⟨(own mem).1,free c (List.mem_filter.mpr ⟨?_,kept⟩)⟩
      obtain ⟨a,here,rfl⟩ := List.mem_map.mp mem
      exact List.mem_map.mpr ⟨a,more a here,rfl⟩
  unfold oracle at win ⊢
  rw [equal]
  exact win

end

end LinkReference.Targets
