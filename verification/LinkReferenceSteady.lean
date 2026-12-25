import LinkReferenceEquivalence
import LinkReferenceReread

/-! Names that the linker defines itself change neither the archive members that a link takes nor their order, unless one
of these members defines such a name. -/
namespace LinkReference.Steady
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects

/-- Two lists of the same length whose rows match. -/
private inductive Rows {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Rows R [] []
  | cons {x y xs ys} : R x y → Rows R xs ys → Rows R (x::xs) (y::ys)

/-- A search in two lists whose rows match finds matching rows. -/
private theorem find_related {α β γ : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β}
    (rows : Rows R xs ys) (test : ∀ x ∈ xs, ∀ y, R x y → p x = q y) (same : ∀ x y, R x y → f x = g y) :
    (xs.find? p).map f = (ys.find? q).map g := by
  induction rows with
  | nil => rfl
  | @cons x y xs ys here _ ih =>
    have ih := ih fun a ma => test a (List.mem_cons_of_mem _ ma)
    rw [List.find?_cons,List.find?_cons,← test x List.mem_cons_self y here]
    cases p x with
    | true => simp [same x y here]
    | false => exact ih

private theorem related_same {α : Type} {R : α → α → Prop} (refl : ∀ x, R x x) : ∀ xs : List α, Rows R xs xs
  | [] => .nil
  | x::xs => .cons (refl x) (related_same refl xs)

private theorem related_map {α β γ δ : Type} {R : α → β → Prop} {P : γ → δ → Prop} {f : α → γ} {g : β → δ} {xs : List α} {ys : List β}
    (rows : Rows R xs ys) (step : ∀ x y, R x y → P (f x) (g y)) : Rows P (xs.map f) (ys.map g) := by
  induction rows with
  | nil => exact .nil
  | cons here _ ih => exact .cons (step _ _ here) ih

private theorem related_append {α β : Type} {R : α → β → Prop} {xs xs' : List α} {ys ys' : List β}
    (first : Rows R xs ys) (second : Rows R xs' ys') : Rows R (xs ++ xs') (ys ++ ys') := by
  induction first with
  | nil => exact second
  | cons here _ ih => exact .cons here ih

private theorem related_flat {α β γ δ : Type} {R : α → β → Prop} {P : γ → δ → Prop} {f : α → List γ} {g : β → List δ} {xs : List α} {ys : List β}
    (rows : Rows R xs ys) (step : ∀ x y, R x y → Rows P (f x) (g y)) : Rows P (xs.flatMap f) (ys.flatMap g) := by
  induction rows with
  | nil => exact .nil
  | cons here _ ih => exact related_append (step _ _ here) ih

/-- The command with more names of the linker. They are no tentative definitions. -/
structure More (c c' : Object) (added : List Defn) : Prop where
  refs : c'.refs = c.refs
  slot : c'.fileSlot = c.fileSlot
  defs : c'.defs = c.defs ++ added
  plain : ∀ d ∈ added, d.common = none

private def Alike (d e : LinkResolve.Demand) : Prop := d.ref = e.ref ∧ d.upgrade = e.upgrade ∧ d.owner.fileSlot = e.owner.fileSlot

private theorem demands_alike {c c' added} (m : More c c' added) (mode : ArchiveMode) (rest : List Object) :
    Rows Alike (LinkResolve.demands mode (c :: rest)) (LinkResolve.demands mode (c' :: rest)) := by
  have refl : ∀ d, Alike d d := fun _ => ⟨rfl,rfl,rfl⟩
  have uses : Rows Alike (c.refs.map fun r => LinkResolve.Demand.mk c r false) (c'.refs.map fun r => LinkResolve.Demand.mk c' r false) := by
    rw [m.refs]
    exact related_map (R := Eq) (related_same (fun _ => rfl) _) fun x y h => ⟨h,rfl,m.slot.symm⟩
  unfold LinkResolve.demands
  rw [List.flatMap_cons,List.flatMap_cons]
  refine related_append ?_ (related_same refl _)
  dsimp only
  split
  · exact uses
  · refine related_append uses ?_
    rw [m.defs,List.filterMap_append]
    have none_ : (added.filterMap fun d => if d.common.isSome then some (LinkResolve.Demand.mk c' ⟨d.key,false⟩ true) else none) = [] :=
      List.filterMap_eq_nil_iff.mpr fun d h => by simp [m.plain d h]
    rw [none_,List.append_nil]
    induction c.defs with
    | nil => exact .nil
    | cons d ds ih =>
      rw [List.filterMap_cons,List.filterMap_cons]
      cases d.common.isSome with
      | true => exact .cons ⟨rfl,rfl,m.slot.symm⟩ ih
      | false => exact ih

private theorem probes_alike {c c' added} (m : More c c' added) (mode : ArchiveMode) (rest pool : List Object) :
    Rows (fun a b : LinkResolve.Demand × Object => Alike a.1 b.1 ∧ a.2 = b.2) (probes mode (c :: rest) pool) (probes mode (c' :: rest) pool) := by
  unfold probes
  dsimp only
  split
  · exact related_flat (demands_alike m mode rest) fun d e h => related_map (R := Eq) (related_same (fun _ => rfl) _) fun x y s => ⟨h,s⟩
  · exact related_flat (R := Eq) (related_same (fun _ => rfl) _) fun x y s => related_map (demands_alike m mode rest) fun d e h => ⟨h,s⟩

/-- What a trace adds. -/
private theorem grown {mode live pool os} (trace : Trace mode live pool os) : ∃ more, os = live ++ more := by
  induction trace with
  | stop => exact ⟨[],by simp⟩
  | @step live pool o result _ _ ih => obtain ⟨xs,eq⟩ := ih; exact ⟨o::xs,by simp [eq]⟩

/-- A member that the trace could take is taken, or another one that answers the same demand. -/
private theorem caught {mode live pool more d o} (trace : Trace mode live pool (live ++ more)) (wants : d ∈ LinkResolve.demands mode live)
    (hard : d.ref.weak = false) (mem : o ∈ pool) (offer : Offers mode d o) (open_ : ¬Served live d) :
    ∃ a ∈ more, ∃ x ∈ a.defs, x.key = d.ref.key := by
  have wants' : d ∈ LinkResolve.demands mode (live ++ more) := by
    unfold LinkResolve.demands at wants ⊢
    rw [List.flatMap_append]
    exact List.mem_append_left _ wants
  obtain ⟨a,ma,x,mx,ans⟩ := trace.settled d wants' hard o (List.mem_append_right _ mem) offer
  rcases List.mem_append.mp ma with h | h
  · exact absurd ⟨a,h,x,mx,ans⟩ open_
  · exact ⟨a,h,x,mx,ans.1⟩

private theorem next_same {c c' added} (m : More c c' added) {mode rest pool more} (trace : Trace mode (c :: rest) pool (c :: rest ++ more))
    (quiet : ∀ a ∈ more, ∀ x ∈ a.defs, ∀ d ∈ added, x.key ≠ d.key) : next mode (c' :: rest) pool = next mode (c :: rest) pool := by
  unfold next
  rw [choose_eq,choose_eq]
  symm
  refine find_related (probes_alike m mode rest pool) ?_ fun _ _ h => h.2
  rintro ⟨d,o⟩ mem ⟨e,o'⟩ ⟨⟨ref,up,slot⟩,rfl⟩
  dsimp only at ref up slot
  obtain ⟨wants,here⟩ := probes_iff.mp mem
  have ans (x : Defn) : Answers e x ↔ Answers d x := by simp only [Answers,ref,up]
  have offer : Offers mode e o ↔ Offers mode d o := by simp only [Offers,ans,up,slot]
  rw [Bool.eq_iff_iff,eligible_iff,eligible_iff]
  simp only [Eligible,offer,← ref]
  refine ⟨fun ⟨hard,open_,off⟩ => ⟨hard,?_,off⟩,fun ⟨hard,open_,off⟩ => ⟨hard,?_,off⟩⟩
  · rintro ⟨a,ma,x,mx,answer⟩
    rw [ans] at answer
    rcases List.mem_cons.mp ma with rfl | ma
    · rw [m.defs] at mx
      rcases List.mem_append.mp mx with mx | mx
      · exact open_ ⟨c,List.mem_cons_self,x,mx,answer⟩
      · obtain ⟨b,mb,y,my,key⟩ := caught trace wants hard here off open_
        exact quiet b mb y my x mx (key.trans answer.1.symm)
    · exact open_ ⟨a,List.mem_cons_of_mem _ ma,x,mx,answer⟩
  · rintro ⟨a,ma,x,mx,answer⟩
    refine open_ ?_
    rcases List.mem_cons.mp ma with rfl | ma
    · exact ⟨c',List.mem_cons_self,x,by rw [m.defs]; exact List.mem_append_left _ mx,(ans x).mpr answer⟩
    · exact ⟨a,List.mem_cons_of_mem _ ma,x,mx,(ans x).mpr answer⟩

private theorem trace_same {c c' added} (m : More c c' added) {mode live pool os} (trace : Trace mode live pool os) :
    ∀ {rest more}, live = c :: rest → os = c :: rest ++ more → (∀ a ∈ more, ∀ x ∈ a.defs, ∀ d ∈ added, x.key ≠ d.key) →
      Trace mode (c' :: rest) pool (c' :: rest ++ more) := by
  induction trace with
  | @stop live pool done =>
    rintro rest more rfl eq quiet
    obtain rfl : more = [] := by simpa using eq
    rw [List.append_nil]
    refine .stop ((stop_iff _ _ _).mp ?_)
    rw [next_same (more := []) m (by rw [List.append_nil]; exact .stop done) quiet]
    exact (stop_iff _ _ _).mpr done
  | @step live pool o result pull tail ih =>
    rintro rest more rfl rfl quiet
    obtain ⟨xs,eq⟩ := grown tail
    obtain rfl : more = o :: xs := by simpa using eq
    refine .step (o := o) ((next_iff _ _ _ _).mp ?_) ?_
    · rw [next_same m (.step pull tail) quiet]
      exact (next_iff _ _ _ _).mpr pull
    · have := @ih (rest ++ [o]) xs rfl (by simp) fun a ma => quiet a (List.mem_cons_of_mem _ ma)
      simpa using this

private theorem units_same {live live' mode} {xs : List (Nat × ByteArray)} {us vs}
    (first : xs.mapM (inputUnit live mode) = .ok us) (second : xs.mapM (inputUnit live' mode) = .ok vs) :
    us.map UnitFile.object = vs.map UnitFile.object := by
  induction xs generalizing us vs with
  | nil => simp [pure,Except.pure] at first second; simp [first,second]
  | cons x xs ih =>
    obtain ⟨idx,b⟩ := x
    rw [List.mapM_cons] at first second
    obtain ⟨u,read,more⟩ := bind_read first
    obtain ⟨_,tail,eq⟩ := bind_read more
    cases eq
    obtain ⟨v,read',more'⟩ := bind_read second
    obtain ⟨_,tail',eq⟩ := bind_read more'
    cases eq
    obtain ⟨f,md,file,info,obj,_⟩ := input_facts read
    obtain ⟨g,me,file',info',obj',_⟩ := input_facts read'
    cases file.symm.trans file'
    cases info.symm.trans info'
    simp only [List.map_cons,obj,obj',ih tail tail']

/-- **Names that the linker defines itself change neither the archive members nor their order**, if no archive member that the link
takes defines one of them. A regular file can define one. -/
theorem slots {reg arc : List ByteArray} {opt opt' : LinkOptions} {mode : ReadMode} {i i' : Input} {ps ps' : List Part} {xs xs' : List Absolute}
    (static : Targets.Static mode) (old : decodeWith reg arc opt mode = .ok (i,ps,xs)) (new : decodeWith reg arc opt' mode = .ok (i',ps',xs'))
    {added : List Assignment} (more : opt'.definitions = opt.definitions ++ added) (start : opt'.start = opt.start) (forced : opt'.forced = opt.forced)
    (search : opt'.archiveMode = opt.archiveMode)
    (quiet : ∀ os, select i = i.regular ++ os → ∀ o ∈ os, ∀ d ∈ o.defs, ∀ a ∈ added, d.key ≠ a.defn.key) :
    (select i').map Object.fileSlot = (select i).map Object.fileSlot := by
  obtain ⟨units,loaded,rest⟩ := bind_read old
  obtain ⟨_,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨rfl,_,_⟩ := assembled
  obtain ⟨units',loaded',rest'⟩ := bind_read new
  obtain ⟨_,mapped',_⟩ := loaded_units loaded'
  obtain ⟨_,_,assembled'⟩ := bind_read rest'
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled'
  obtain ⟨rfl,_,_⟩ := assembled'
  have extra (o : LinkOptions) : o.extra mode = [o.command] := by rcases static with rfl | rfl <;> rfl
  have m : More opt.command opt'.command (added.map Assignment.defn) := by
    refine ⟨?_,rfl,?_,fun d h => ?_⟩
    · simp only [Object.refs,LinkOptions.command,start,forced]
    · simp only [LinkOptions.command,more,List.map_append]
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h; rfl
  have trace := (select_exact (unitInput reg.length opt mode units) _).mp rfl
  obtain ⟨os,eq⟩ := grown trace
  have quiet := quiet os eq
  rw [eq] at trace ⊢
  have regular : (unitInput reg.length opt mode units).regular = opt.command :: (units.map UnitFile.object).take reg.length := by
    simp only [unitInput,extra]; rfl
  have again := trace_same m trace regular (by rw [regular]) fun a ma x mx d md => by
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp md
    exact quiet a ma x mx b mb
  have found : select (unitInput reg.length opt' mode units') = opt'.command :: (units.map UnitFile.object).take reg.length ++ os := by
    refine (select_exact _ _).mpr ?_
    have same := units_same mapped mapped'
    simpa only [Input.extraction,unitInput,extra,← same,search,List.singleton_append] using again
  rw [found,regular]
  rfl

theorem _root_.LinkReference.Equivalence.Stays.placed {i : Input} {ps : List Part} {e : Defn} (h : Equivalence.Stays i ps e) : ¬Spared.Unplaced i ps e := by
  obtain ⟨kept,free,where_⟩ := h
  rintro (lost | ⟨low,some_,away⟩)
  · generalize eq : e.sectionId = id at lost
    cases lost with
    | group gone => exact kept (eq ▸ gone)
    | follower mp link _ => rw [free _ mp eq.symm] at link; cases link
    | orphan mp link _ => rw [free _ mp eq.symm] at link; cases link
  · rcases where_ with zero | high | ⟨p,mp,eq⟩
    · exact some_ zero
    · omega
    · exact away p mp eq

/-- The program can contain none of the definitions that the files have of this name. -/
def Vacant (i : Input) (ps : List Part) (n : List Nat) : Prop :=
  ∀ o ∈ select i, o.fileSlot ≠ none → ∀ e ∈ o.defs, e.key = key n → Spared.Unplaced i ps e

/-- **Names that Bald defines itself change neither the archive members nor their order.** It defines a name only if the program can
contain no definition of it (`free`), or it is one of those that the default script assigns. -/
theorem supplied {reg arc : List ByteArray} {opt opt' : LinkOptions} {mode : ReadMode} {i i' : Input} {ps ps' : List Part} {xs xs' : List Absolute}
    (static : Targets.Static mode) (old : decodeWith reg arc opt mode = .ok (i,ps,xs)) (new : decodeWith reg arc opt' mode = .ok (i',ps',xs'))
    {added : List Assignment} (more : opt'.definitions = opt.definitions ++ added) (start : opt'.start = opt.start) (forced : opt'.forced = opt.forced)
    (search : opt'.archiveMode = opt.archiveMode) (lasting : Equivalence.Lasting i ps) (unassigned : Equivalence.Unassigned i)
    (free : ∀ a ∈ added, Equivalence.Assigned a.name.bytes ∨ Vacant i ps a.name.bytes) :
    (select i').map Object.fileSlot = (select i).map Object.fileSlot := by
  refine slots static old new more start forced search fun os eq o mo d md a ma same => ?_
  obtain ⟨rest,eq',pool⟩ := Targets.select_split i
  obtain rfl : os = rest := List.append_cancel_left (eq.symm.trans eq')
  have mem : o ∈ select i := eq ▸ List.mem_append_right _ mo
  rcases free a ma with three | gone
  · exact unassigned o mem d md _ three same
  · obtain ⟨b,mb,file,e,me,key_,stays⟩ := lasting o mem (pool o mo) d md
    exact stays.placed (gone b mb file e me (key_.trans same))

#print axioms slots
#print axioms supplied
end LinkReference.Steady
