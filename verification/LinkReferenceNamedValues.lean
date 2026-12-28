import LinkReferenceNamedLive
import LinkResolveValues

/-! The reference chooses the names that it defines before the layout gives them values. Any other values lead to the
same choice, so it can use those of another linker. -/
namespace LinkReference.Named
open LinkObjects LinkPlan LinkResolve Relr.Elf

/-- `new` is `old` with the values that `v` gives to the names of the command, and other addresses for markers. -/
structure Regiven (v : Nat → Nat) (old new : LinkOptions) : Prop where
  command : new.command = old.command.give v
  mode : new.archiveMode = old.archiveMode
  flavor : new.flavor = old.flavor
  start : new.start = old.start
  forced : new.forced = old.forced
  script : old.script = none ∧ new.script = none
  hints : ∀ x, x ∈ new.hints.map Prod.fst ↔ x ∈ old.hints.map Prod.fst

def giveBlock (v : Nat → Nat) (b : Block) : Block := {b with object := b.object.give v}
def givePart (v : Nat → Nat) (p : Part) : Part := {p with block := giveBlock v p.block}

variable {v : Nat → Nat} {old new : LinkOptions} {reg arc : List ByteArray} {i : Input} {ps : List Part} {xs : List Absolute}

/-- The objects that a decoded input can name: the command and the files. -/
def Known (v : Nat → Nat) (opt : LinkOptions) (o : Object) : Prop := o = opt.command ∨ o.give v = o ∧ o.fileSlot.isSome = true

private theorem part_object {idx b f md s p extra} (ok : readPart idx b .reference f md s = .ok (some (p,extra))) : p.block.object = md.object := by
  unfold readPart partFrom at ok
  split at ok
  · cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨⟨sites,sizes⟩,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  rfl

private theorem unit_known {idx b live u} (ok : inputUnit live .reference (idx,b) = .ok u) :
    (u.object.give v = u.object ∧ u.object.fileSlot.isSome = true) ∧ (∀ p ∈ u.parts, p.block.object = u.object) ∧
      ∀ a ∈ u.absolute, a.defn.sectionId ≠ 0 := by
  have facts := input_facts ok
  obtain ⟨f,md,file,info,obj,abs,-,-⟩ := facts
  obtain ⟨proper,slot⟩ := Targets.catalogued (.inl rfl) file info
  refine ⟨⟨by rw [obj]; exact Object.Placed.give fun d m => (proper d m).placed,by rw [obj,slot]; rfl⟩,?_,?_⟩
  · intro p mem
    unfold inputUnit at ok
    dsimp only at ok
    split at ok
    · obtain ⟨_,_,_,_,same,parts,_⟩ := unit_parts ok
      obtain ⟨_,_,made⟩ := parts p mem
      rw [same]
      exact part_object made
    · obtain ⟨_,_,ok⟩ := bind_read ok
      obtain ⟨_,_,ok⟩ := bind_read ok
      cases ok
      cases mem
  · intro a mem zero
    rw [abs] at mem
    have := Targets.constant_id a mem
    rw [zero] at this
    exact absurd this (by decide)

private theorem units_known {units} (ok : loadUnits reg arc old .reference = .ok units) : ∀ u ∈ units,
    (u.object.give v = u.object ∧ u.object.fileSlot.isSome = true) ∧ (∀ p ∈ u.parts, p.block.object = u.object) ∧
      ∀ a ∈ u.absolute, a.defn.sectionId ≠ 0 := by
  obtain ⟨live,mapped,_⟩ := loaded_units ok
  intro u mem
  obtain ⟨⟨idx,b⟩,_,read⟩ := (read_map mapped _).mp mem
  exact unit_known read

private theorem input_given (g : Regiven v old new) {units : List UnitFile} (known : ∀ u ∈ units, u.object.give v = u.object) (n : Nat) :
    unitInput n new .reference units = (unitInput n old .reference units).give v ∧
      ∀ o ∈ (unitInput n old .reference units).archive, o.give v = o := by
  have fixed : ∀ o ∈ units.map UnitFile.object, o.give v = o := by
    intro o mem
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp mem
    exact known u m
  have same (os : List Object) (h : ∀ o ∈ os, o.give v = o) : os.map (Object.give v) = os := by
    conv => rhs; rw [← List.map_id os]
    exact List.map_congr_left h
  constructor
  · unfold unitInput Input.give LinkOptions.extra
    simp only [List.map_append,List.map_cons,List.map_nil,g.command,g.mode,same _ fun o m => fixed o (List.mem_of_mem_take m)]
  · exact fun o m => fixed o (List.mem_of_mem_drop m)

private theorem give_slots (os : List Object) : (os.map (Object.give v)).filterMap Object.fileSlot = os.filterMap Object.fileSlot := by
  rw [List.filterMap_map]
  rfl

private theorem load_given (g : Regiven v old new) {units} (ok : loadUnits reg arc old .reference = .ok units) :
    loadUnits reg arc new .reference = .ok units := by
  unfold loadUnits at ok ⊢
  dsimp only at ok ⊢
  split
  · rename_i h
    rwa [ite_eq_left h] at ok
  rename_i h
  rw [ite_eq_right h] at ok
  obtain ⟨rows,first,second⟩ := bind_read ok
  rw [first]
  change _ = _
  have known : ∀ u ∈ rows, u.object.give v = u.object := by
    intro u mem
    obtain ⟨⟨idx,b⟩,_,read⟩ := (read_map first _).mp mem
    exact (unit_known (live := fun _ => false) (by unfold inputUnit; exact read)).1.1
  obtain ⟨same,rest⟩ := input_given g known reg.length
  simp only [Bind.bind,Except.bind]
  rw [same]
  have := select_give rest
  unfold Input.give
  rw [this,give_slots]
  exact second

private theorem append_eq {α : Type} {xs ys xs' ys' : List α} (left : xs = xs') (right : ys = ys') :
    xs ++ ys = xs' ++ ys' := by rw [left,right]

/-- **Decoding does not depend on the values.** -/
theorem decode_given (g : Regiven v old new) (ok : decodeWith reg arc old .reference = .ok (i,ps,xs)) :
    decodeWith reg arc new .reference = .ok (i.give v,ps.map (givePart v),xs) ∧
      (∀ o ∈ i.archive, o.give v = o) ∧ (∀ o ∈ select i, Known v old o) ∧ ∀ p ∈ ps, Known v old p.block.object := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  have known := units_known (v := v) loaded
  obtain ⟨same,rest⟩ := input_given g (fun u m => (known u m).1.1) reg.length
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [LinkOptions.subRules,g.script.1,Option.bind_none,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨rfl,parts,absolute⟩ := assembled
  have plain (ps : List Part) : ps.map (Part.realign []) = ps := by
    conv => rhs; rw [← List.map_id ps]
    exact List.map_congr_left fun p _ => Part.realign_empty p
  rw [plain] at parts
  refine ⟨?_,rest,?_,?_⟩
  · unfold decodeWith
    rw [load_given g loaded]
    simp only [Bind.bind,Except.bind]
    unfold assemble
    simp only [same]
    simp only [LinkOptions.subRules,g.script.2,Option.bind_none,plain,allocations_give rest,lookup_give rest]
    have here : (ReadMode.reference != .certificate) = true := rfl
    simp only [need,here,Bool.true_or,ite_true,Bind.bind,Except.bind,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq,true_and]
    constructor
    · rw [← parts,List.map_append,List.map_map]
      refine append_eq ?_ ?_
      · conv => lhs; rw [← List.map_id (List.flatMap _ _)]
        refine List.map_congr_left fun p mem => ?_
        obtain ⟨u,m,here⟩ := List.mem_flatMap.mp mem
        have facts := known u m
        unfold givePart giveBlock
        rw [facts.2.1 p here,facts.1.1,← facts.2.1 p here]
        rfl
      · refine List.map_congr_left fun c _ => ?_
        simp only [Function.comp_def,commonPart,givePart,giveBlock,g.command]
    · rw [← absolute]
      refine List.filter_congr fun a mem => ?_
      obtain ⟨u,m,here⟩ := List.mem_flatMap.mp mem
      have placed := (known u m).2.2 a here
      refine decide_eq_decide.mpr ⟨fun h => ?_,fun h => by rw [h,Option.map_some,Defn.give_placed placed]⟩
      obtain ⟨d,found,eq⟩ := Option.map_eq_some_iff.mp h
      have : d.sectionId ≠ 0 := by rw [← Defn.give_section (v := v) d,eq]; exact placed
      rw [Defn.give_placed this] at eq
      rw [found,eq]
  · intro o mem
    obtain ⟨rest',eq,pool⟩ := Targets.select_split (unitInput reg.length old .reference units)
    have file : ∀ o ∈ units.map UnitFile.object, Known v old o := by
      intro o here
      obtain ⟨u,m,rfl⟩ := List.mem_map.mp here
      exact .inr (known u m).1
    rw [eq] at mem
    rcases List.mem_append.mp mem with h | h
    · rcases List.mem_append.mp h with h | h
      · exact .inl (List.mem_singleton.mp h)
      · exact file o (List.mem_of_mem_take h)
    · exact file o (List.mem_of_mem_drop (pool o h))
  · intro p mem
    rw [← parts] at mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨u,m,here⟩ := List.mem_flatMap.mp h
      rw [(known u m).2.1 p here]
      exact .inr (known u m).1
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
      exact .inl rfl

/-- What decoding says about an input whose values can change. -/
structure Fixed (v : Nat → Nat) (old : LinkOptions) (i : Input) : Prop where
  rows : ∀ o ∈ i.archive, o.give v = o
  objects : ∀ o ∈ select i, Known v old o

private theorem select_same (f : Fixed v old i) : select (i.give v) = (select i).map (Object.give v) := select_give f.rows

/-- A changed object is selected exactly if the object is. -/
private theorem chosen_given (f : Fixed v old i) {o : Object} (known : Known v old o) : o.give v ∈ select (i.give v) ↔ o ∈ select i := by
  rw [select_same f]
  refine ⟨fun h => ?_,fun h => List.mem_map_of_mem h⟩
  obtain ⟨x,mem,eq⟩ := List.mem_map.mp h
  have slot : x.fileSlot = o.fileSlot := show (x.give v).fileSlot = (o.give v).fileSlot by rw [eq]
  have command : old.command.fileSlot = none := rfl
  rcases f.objects x mem with rfl | ⟨same,some_⟩ <;> rcases known with rfl | ⟨same',some'⟩
  · exact mem
  · rw [← slot,command] at some'; cases some'
  · rw [slot,command] at some_; cases some_
  · rw [same,same'] at eq; exact eq ▸ mem

section
variable {s s' : Source}

/-- The same source with other values. Its roots are the same, perhaps in another order. -/
structure Alike (v : Nat → Nat) (old : LinkOptions) (s s' : Source) : Prop where
  input : s'.input = s.input.give v
  blocks : s'.blocks = s.blocks.map (giveBlock v)
  gc : s'.gc = s.gc
  excluded : s'.excluded = s.excluded
  roots : ∀ x, x ∈ s'.roots ↔ x ∈ s.roots
  known : ∀ b ∈ s.blocks, Known v old b.object
  fixed : Fixed v old s.input

private theorem belongs_given (a : Alike v old s s') {b : Block} (known : Known v old b.object) : belongs s' (giveBlock v b) = belongs s b := by
  unfold belongs
  rw [a.input,a.excluded,discarded_give a.fixed.rows]
  exact decide_eq_decide.mpr (and_congr (chosen_given a.fixed known) Iff.rfl)

private theorem selected_given (a : Alike v old s s') : selected s' = (selected s).map (giveBlock v) := by
  unfold selected
  rw [a.blocks,List.filter_map]
  exact congrArg _ (List.filter_congr fun b m => belongs_given a (a.known b m))

private theorem flatMap_given {α : Type} {bs bs' : List Block} {f g : Block → List α}
    (sel : bs' = bs.map (giveBlock v)) (same : ∀ b, f (giveBlock v b) = g b) :
    bs'.flatMap f = bs.flatMap g := by
  rw [sel,List.flatMap_map]
  exact congrArg (List.flatMap · bs) (funext same)

-- Keep resolution abstract while comparing each kind of edge. Otherwise the
-- kernel reduces the entire symbol lookup under the nested list operations.
private theorem edges_map (sel : selected s' = (selected s).map (giveBlock v))
    {r r' : Resolve} (look : ∀ k, r' k = (r k).map (Defn.give v)) :
    edges s' r' = edges s r := by
  refine append_eq ?_ (append_eq ?_ (append_eq ?_ ?_))
  · unfold referenceEdges
    refine flatMap_given sel (fun b => ?_)
    refine congrArg (List.filterMap · b.sites) (funext fun x => ?_)
    cases h : x.key with
    | none => rfl
    | some k =>
      simp only [Option.bind_some,look]
      cases r k with
      | none => rfl
      | some d => simp [Block.edge,giveBlock]
  · unfold markerEdges
    refine flatMap_given sel (fun b => ?_)
    refine congrArg (List.filterMap · b.markers) (funext fun m => ?_)
    rw [look,Option.map_map]
    simp only [Function.comp_def,Defn.give_section]
    rfl
  · unfold groupEdges
    exact flatMap_given sel (fun _ => rfl)
  · unfold orderedEdges
    rw [sel,List.filterMap_map]
    rfl

private theorem edges_given (a : Alike v old s s') : edges s' (lookup s'.input) = edges s (lookup s.input) := by
  have look (k : Nat) : lookup s'.input k = (lookup s.input k).map (Defn.give v) := by rw [a.input]; exact lookup_give a.fixed.rows k
  exact edges_map (selected_given a) look

private theorem reachable_given (a : Alike v old s s') (b : Block) :
    reachable s' (lookup s'.input) (giveBlock v b) = reachable s (lookup s.input) b := by
  unfold reachable
  rw [a.gc,edges_given a]
  refine congrArg _ ?_
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,List.contains_iff_mem]
  exact live_reuse _ _ _ _ a.roots (fun _ _ _ => Iff.rfl) _

private theorem kept_given (a : Alike v old s s') {ps : List Part} (known : ∀ p ∈ ps, Known v old p.block.object) :
    keptBy s' (lookup s'.input) Part.block (ps.map (givePart v)) = (keptBy s (lookup s.input) Part.block ps).map (givePart v) := by
  unfold keptBy
  rw [List.filter_map,List.filter_map]
  have one : ps.filter ((belongs s' ∘ Part.block) ∘ givePart v) = ps.filter (belongs s ∘ Part.block) :=
    List.filter_congr fun p m => belongs_given a (known p m)
  rw [one]
  exact congrArg _ (List.filter_congr fun p _ => reachable_given a p.block)

private theorem blocks_given (a : Alike v old s s') : (kept s' (lookup s'.input)).map Block.id = (kept s (lookup s.input)).map Block.id := by
  unfold kept
  rw [selected_given a,List.filter_map,List.map_map]
  have : (selected s).filter (reachable s' (lookup s'.input) ∘ giveBlock v) = (selected s).filter (reachable s (lookup s.input)) :=
    List.filter_congr fun b _ => reachable_given a b
  rw [this]
  rfl
end

/-- The job with other values: the same sections, and definitions that differ only in the values of the command. -/
structure Twin (v : Nat → Nat) (new : LinkOptions) (j j' : Job) : Prop where
  input : j'.source.input = j.source.input.give v
  parts : j'.parts = j.parts.map (givePart v)
  start : j'.start = j.start.give v
  options : j'.options = new
  absolute : j'.absolute = j.absolute

private theorem all_same {xs ys : List Nat} {p : Nat → Bool} (h : ∀ x, x ∈ ys ↔ x ∈ xs) : ys.all p = xs.all p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun a x m => a x ((h x).mpr m),fun a x m => a x ((h x).mp m)⟩

/-- The source before and after the sections that stay in any case are added to its roots. -/
private def base (gc : Bool) (opt : LinkOptions) (i : Input) (ps : List Part) (d : Defn) : Source := ⟨i,ps.map Part.block,opt.roots i d,gc,[]⟩
private def full (gc : Bool) (opt : LinkOptions) (i : Input) (ps : List Part) (d : Defn) : Source :=
  {base gc opt i ps d with roots := (base gc opt i ps d).roots ++ retainedRoots (base gc opt i ps d)}

private theorem pass {α : Type} {c : Bool} {m : String} {f : Unit → ResultOf α} {r : ResultOf α} (h : c = true) (next : f () = r) :
    (need c m >>= f) = r := by
  rw [h]
  exact next

private theorem after {α β : Type} {m : ResultOf α} {a : α} {f : α → ResultOf β} {r : ResultOf β} (h : m = .ok a) (next : f a = r) :
    (m >>= f) = r := by
  rw [h]
  exact next

private def target (i : Input) (placed : Nat → Bool) (k : Nat) (weak : Bool) : Bool :=
  match lookup i k with
  | some t => placed t.sectionId
  | none => weak && weakOnly i k

/-- Every reference of the live parts has a target. -/
private def ready (i : Input) (xs : List Absolute) (ids : List Nat) (active : List Part) (roots : List Nat) (d : Defn) : Bool :=
  let placed := fun id => id == 0 || ids.contains id || xs.any (fun sym => sym.defn.sectionId == id)
  ids.contains d.sectionId && !active.isEmpty && roots.all placed && active.all fun p =>
    p.block.linkOrder.all ids.contains && p.block.markers.all (fun m => target i placed m.key m.weak) &&
      p.block.sites.all (fun a => a.key.all (fun k => target i placed k a.weakUndef))

private theorem ready_given (f : Fixed v old i) (ids : List Nat) (active : List Part) {roots roots' : List Nat} (same : ∀ x, x ∈ roots' ↔ x ∈ roots)
    (d : Defn) : ready (i.give v) xs ids (active.map (givePart v)) roots' (d.give v) = ready i xs ids active roots d := by
  have reach (placed : Nat → Bool) (k : Nat) (weak : Bool) : target (i.give v) placed k weak = target i placed k weak := by
    unfold target
    rw [lookup_give f.rows,weakOnly_give f.rows]
    cases lookup i k with
    | none => rfl
    | some t => simp
  unfold ready
  simp only [Defn.give_section,List.isEmpty_map,all_same same,List.all_map,reach]
  rfl

private theorem selects {opt : LinkOptions} {gc : Bool} {i : Input} {ps : List Part} {xs : List Absolute} {j : Job} (script : opt.script = none) :
    selectParts gc opt .reference i ps xs = .ok j ↔ ∃ d, lookup i (key opt.start.bytes) = some d ∧ (valid i && opt.ranked i) = true ∧
      ready i xs ((kept (full gc opt i ps d) (lookup i)).map Block.id) (keptBy (full gc opt i ps d) (lookup i) Part.block ps) (full gc opt i ps d).roots d = true ∧
      j = {source := full gc opt i ps d, parts := keptBy (full gc opt i ps d) (lookup i) Part.block ps, start := d, options := opt, absolute := xs} := by
  have none_ (ps : List Part) : (if (opt.orphanPolicy == some .error) = true then opt.orphans i ps else []) = [] := by
    unfold LinkOptions.orphans
    simp [script]
  constructor
  · intro ok
    unfold selectParts at ok
    simp only [winners,LinkOptions.excluded,LinkOptions.scriptRoots,script,Option.bind_none,List.append_nil] at ok
    split at ok
    case h_2 => cases ok
    rename_i d win
    obtain ⟨_,valid_,ok⟩ := bind_read ok
    obtain ⟨_,live_,ok⟩ := bind_read ok
    obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok
    refine ⟨d,win,checked valid_,?_,rfl⟩
    exact checked live_
  · rintro ⟨d,win,valid_,live_,rfl⟩
    unfold selectParts
    simp only [winners,LinkOptions.excluded,LinkOptions.scriptRoots,script,Option.bind_none,List.append_nil]
    rw [win]
    exact pass valid_ (pass live_ (pass (List.isEmpty_iff.mpr (none_ _)) rfl))

private theorem ranked_given (g : Regiven v old new) (rows : Fixed v old i) (ok : old.ranked i = true) : new.ranked (i.give v) = true := by
  rw [LinkOptions.ranked_exact,g.flavor,unmasked_give rows.rows]
  have all := LinkOptions.ranked_exact.mp ok
  intro lld d md e me same ten
  obtain ⟨d',md',rfl⟩ := List.mem_map.mp md
  obtain ⟨e',me',rfl⟩ := List.mem_map.mp me
  rw [Defn.give_weak]
  refine all lld d' md' e' me' (by simpa using same) ?_
  rw [← ten]
  unfold Defn.give; split <;> rfl

/-- **The same sections stay, and the same references find a target.** -/
theorem parts_given {gc : Bool} {j : Job} (g : Regiven v old new) (f : Fixed v old i) (known : ∀ p ∈ ps, Known v old p.block.object)
    (ok : selectParts gc old .reference i ps xs = .ok j) :
    ∃ j', selectParts gc new .reference (i.give v) (ps.map (givePart v)) xs = .ok j' ∧ Twin v new j j' := by
  have look := lookup_give (v := v) (i := i) f.rows
  obtain ⟨d,win,valid_,live_,rfl⟩ := (selects g.script.1).mp ok
  have blocks : (ps.map (givePart v)).map Part.block = (ps.map Part.block).map (giveBlock v) := by simp [List.map_map,Function.comp_def,givePart]
  have named : ∀ b ∈ ps.map Part.block, Known v old b.object := fun b m => by
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    exact known p mp
  have first : Alike v old (base gc old i ps d) (base gc new (i.give v) (ps.map (givePart v)) (d.give v)) := by
    refine ⟨rfl,blocks,rfl,rfl,fun x => ?_,named,f⟩
    show x ∈ LinkOptions.roots new _ _ ↔ x ∈ LinkOptions.roots old _ _
    unfold LinkOptions.roots
    simp only [g.forced,look,Option.map_map,Function.comp_def,Defn.give_section,List.mem_cons,List.mem_append,g.hints]
  have retained : retainedRoots (base gc new (i.give v) (ps.map (givePart v)) (d.give v)) = retainedRoots (base gc old i ps d) := by
    unfold retainedRoots
    rw [selected_given first,List.filter_map,List.map_map]
    rfl
  have a : Alike v old (full gc old i ps d) (full gc new (i.give v) (ps.map (givePart v)) (d.give v)) := by
    refine ⟨rfl,blocks,rfl,rfl,fun x => ?_,named,f⟩
    show x ∈ (base gc new _ _ _).roots ++ retainedRoots _ ↔ x ∈ (base gc old _ _ _).roots ++ retainedRoots _
    rw [retained,List.mem_append,List.mem_append,first.roots]
  have active : keptBy (full gc new (i.give v) (ps.map (givePart v)) (d.give v)) (lookup (i.give v)) Part.block (ps.map (givePart v)) =
      (keptBy (full gc old i ps d) (lookup i) Part.block ps).map (givePart v) := kept_given a known
  have ids : (kept (full gc new (i.give v) (ps.map (givePart v)) (d.give v)) (lookup (i.give v))).map Block.id =
      (kept (full gc old i ps d) (lookup i)).map Block.id := blocks_given a
  refine ⟨_,(selects g.script.2).mpr ⟨d.give v,?_,?_,?_,rfl⟩,rfl,active,rfl,rfl,rfl⟩
  · rw [look,g.start,win]; rfl
  · obtain ⟨sound_,ranked_⟩ := (Bool.and_eq_true _ _).mp valid_
    rw [valid_give f.rows,sound_,ranked_given g f ranked_]; rfl
  · rw [ids,active,ready_given f _ _ a.roots]; exact live_

/-- The names of a choice with the values of `v`, and sections at the addresses of `place`. -/
def Choice.give (v place : Nat → Nat) (c : Choice) : Choice :=
  {c with
    value := fun s => v (key s.name.bytes)
    bounds := c.bounds.map fun x => ⟨x.edge,v (key x.edge.name.bytes),x.edge.ids.map fun id => (id,place id)⟩}

/-- `v` changes no value of the command line, and no name that stands for nothing. -/
def Leaves (v : Nat → Nat) (r : Request) (c : Choice) : Prop :=
  ∀ a ∈ r.options.definitions ++ ((if c.dynamic then [WeakDynamic.zero] else []) ++ c.omitted.map SectionBounds.dormant),
    v (key a.name.bytes) = a.value

def giveName (v : Nat → Nat) (a : Assignment) : Assignment := {a with value := v (key a.name.bytes)}

private theorem defn_given (a : Assignment) : (giveName v a).defn = a.defn.give v := by
  simp [giveName,Assignment.defn,Defn.give]

section
variable {r : Request} {c : Choice} {place : Nat → Nat}

private theorem kept_names {xs : List Assignment} (h : ∀ a ∈ xs, v (key a.name.bytes) = a.value) : xs.map (giveName v) = xs := by
  conv => rhs; rw [← List.map_id xs]
  exact List.map_congr_left fun a m => by unfold giveName; rw [h a m]; rfl

private theorem definitions_sections (leaves : Leaves v r c) : ((c.give v place).sections r).options.definitions =
    ((c.sections r).options.definitions).map (giveName v) := by
  have parts : ((c.give v place).sections r).options.definitions =
      (r.options.definitions ++ ((if c.dynamic then [WeakDynamic.zero] else []) ++ c.omitted.map SectionBounds.dormant)) ++
        (c.give v place).bounds.map SectionBounds.Binding.assignment := by
    simp [Choice.give,Choice.sections,SectionBounds.supply,WeakDynamic.supply]
    rfl
  have before : (c.sections r).options.definitions =
      (r.options.definitions ++ ((if c.dynamic then [WeakDynamic.zero] else []) ++ c.omitted.map SectionBounds.dormant)) ++
        c.bounds.map SectionBounds.Binding.assignment := by
    simp [Choice.sections,SectionBounds.supply,WeakDynamic.supply]
  rw [parts,before,List.map_append,kept_names leaves]
  refine append_eq rfl ?_
  simp only [Choice.give,List.map_map]
  rfl

theorem definitions_request (leaves : Leaves v r c) : ((c.give v place).request r).options.definitions =
    ((c.request r).options.definitions).map (giveName v) := by
  have : (c.give v place).symbols = c.symbols := rfl
  unfold Choice.request supply
  simp only [List.map_append,definitions_sections leaves,List.map_map,this]
  rfl

private theorem command_given {old new : LinkOptions} (defs : new.definitions = old.definitions.map (giveName v)) (start : new.start = old.start)
    (forced : new.forced = old.forced) : new.command = old.command.give v := by
  unfold LinkOptions.command Object.give
  simp only [defs,start,forced,List.map_map]
  simp only [Function.comp_def,defn_given]

private theorem hint_iff (opt : LinkOptions) (x : Nat) : x ∈ opt.hints.map Prod.fst ↔ ∃ m ∈ opt.markers, x ∈ m.bases.map Prod.fst := by
  unfold LinkOptions.hints
  simp only [List.mem_map,List.mem_eraseDups,List.mem_flatMap]
  constructor
  · rintro ⟨p,⟨m,mm,mp⟩,rfl⟩; exact ⟨m,mm,p,mp,rfl⟩
  · rintro ⟨m,mm,p,mp,rfl⟩; exact ⟨p,⟨m,mm,mp⟩,rfl⟩

private theorem hints_sections (bases : ∀ x ∈ c.bounds, x.target.bases.map Prod.fst = x.edge.ids) (x : Nat) :
    (∃ m ∈ ((c.give v place).sections r).options.markers, x ∈ m.bases.map Prod.fst) ↔ ∃ m ∈ (c.sections r).options.markers, x ∈ m.bases.map Prod.fst := by
  have one : ((c.give v place).sections r).options.markers = r.options.markers ++ c.bounds.map fun x =>
      ⟨x.edge.name,x.edge.ids.map fun id => (id,place id)⟩ := by
    simp only [Choice.give,Choice.sections,SectionBounds.supply,WeakDynamic.supply,List.map_map]
    rfl
  have two : (c.sections r).options.markers = r.options.markers ++ c.bounds.map SectionBounds.Binding.marker := rfl
  rw [one,two]
  simp only [List.mem_append,or_and_right,exists_or]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨m,mm,mx⟩
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mm
    refine ⟨_,List.mem_map_of_mem mb,?_⟩
    simp only [List.map_map,Function.comp_def,List.map_id'] at mx
    show x ∈ b.target.bases.map Prod.fst
    rw [bases b mb]; exact mx
  · rintro ⟨m,mm,mx⟩
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mm
    refine ⟨_,List.mem_map_of_mem mb,?_⟩
    simp only [List.map_map,Function.comp_def,List.map_id']
    rw [← bases b mb]; exact mx

private theorem sections_regiven (script : r.options.script = none) (leaves : Leaves v r c)
    (bases : ∀ x ∈ c.bounds, x.target.bases.map Prod.fst = x.edge.ids) :
    Regiven v (c.sections r).options ((c.give v place).sections r).options where
  command := command_given (definitions_sections leaves) rfl rfl
  mode := rfl
  flavor := rfl
  start := rfl
  forced := rfl
  script := ⟨script,script⟩
  hints x := by rw [hint_iff,hint_iff]; exact hints_sections bases x

private theorem request_regiven (script : r.options.script = none) (leaves : Leaves v r c)
    (bases : ∀ x ∈ c.bounds, x.target.bases.map Prod.fst = x.edge.ids) :
    Regiven v (c.request r).options ((c.give v place).request r).options where
  command := command_given (definitions_request leaves) rfl rfl
  mode := rfl
  flavor := rfl
  start := rfl
  forced := rfl
  script := ⟨script,script⟩
  hints x := by
    rw [hint_iff,hint_iff]
    show (∃ m ∈ c.symbols.filterMap Boundaries.marker? ++ ((c.give v place).sections r).options.markers, _) ↔
      ∃ m ∈ c.symbols.filterMap Boundaries.marker? ++ (c.sections r).options.markers, _
    simp only [List.mem_append,or_and_right,exists_or]
    exact or_congr Iff.rfl (hints_sections bases x)

private theorem surviving_given {i : Input} (f : Fixed v old i) {ps : List Part} (known : ∀ p ∈ ps, Known v old p.block.object) {opt opt' : LinkOptions}
    (one : opt.script = none) (two : opt'.script = none) :
    SectionBounds.surviving (i.give v) (ps.map (givePart v)) opt' = (SectionBounds.surviving i ps opt).map (givePart v) := by
  unfold SectionBounds.surviving LinkOptions.excluded
  simp only [one,two,Option.bind_none,selectBy_eq]
  rw [List.filter_map]
  refine congrArg _ (List.filter_congr fun p m => ?_)
  have a : Alike v old ⟨i,ps.map Part.block,[],false,[]⟩ ⟨i.give v,(ps.map (givePart v)).map Part.block,[],false,[]⟩ := by
    refine ⟨rfl,by simp [List.map_map,Function.comp_def,givePart],rfl,rfl,fun _ => Iff.rfl,fun b mb => ?_,f⟩
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mb
    exact known p mp
  exact belongs_given a (known p m)

private theorem finish_given : ∀ (ps : List Part) (n : Nat) (ds : List Nat), Packing.finish n (ps.map (givePart v)) ds = Packing.finish n ps ds
  | [],_,_ => rfl
  | p :: ps,n,ds => finish_given ps (Packing.start p (n + ds.headD 0) + p.size) ds.tail

private theorem candidates_same {i : Input} (f : Fixed v old i) {ps : List Part} (known : ∀ p ∈ ps, Known v old p.block.object) {q q' : Request}
    (script : q.options.script = none ∧ q'.options.script = none) (anchor : q'.arrayAnchor = q.arrayAnchor) :
    EmptyArrays.candidates q' (i.give v) (ps.map (givePart v)) = EmptyArrays.candidates q i ps := by
  unfold EmptyArrays.candidates
  rw [surviving_given f known (opt := {}) rfl rfl,script.1,script.2,anchor]
  generalize SectionBounds.surviving i ps = xs
  have absent (k : LinkArrays.Family) : EmptyArrays.absent (xs.map (givePart v)) k = EmptyArrays.absent xs k := by
    unfold EmptyArrays.absent
    rw [List.any_map]
    rfl
  have offset (k : LinkArrays.Family) (a : ArrayAnchor) : EmptyArrays.offset (xs.map (givePart v)) k a = EmptyArrays.offset xs k a := by
    have initial : EmptyArrays.initial (xs.map (givePart v)) = (EmptyArrays.initial xs).map (givePart v) := by
      unfold EmptyArrays.initial; rw [List.filter_map]; rfl
    have text : EmptyArrays.textParts (xs.map (givePart v)) = (EmptyArrays.textParts xs).map (givePart v) := by
      unfold EmptyArrays.textParts; rw [List.filter_map]; rfl
    have prior : EmptyArrays.prior (xs.map (givePart v)) k = EmptyArrays.prior xs k := by
      unfold EmptyArrays.prior; rw [List.filter_map,List.map_map]; rfl
    unfold EmptyArrays.offset
    split
    · unfold EmptyArrays.textOffset
      rw [initial,text,finish_given,List.foldl_map]
      rfl
    · exact prior
  simp only [offset,funext absent]

private theorem missing_given {i : Input} (f : Fixed v old i) {ps : List Part} (known : ∀ p ∈ ps, Known v old p.block.object) {q q' : Request}
    (script : q.options.script = none ∧ q'.options.script = none) (anchor : q'.arrayAnchor = q.arrayAnchor)
    (mode : q'.options.flavor = q.options.flavor ∧ q'.gc = q.gc) :
    Boundaries.missing q' (i.give v) (ps.map (givePart v)) = Boundaries.missing q i ps := by
  have refs : (select (i.give v)).flatMap Object.refs = (select i).flatMap Object.refs := by
    rw [select_same f,List.flatMap_map]; rfl
  have same : Boundaries.supplies q' = Boundaries.supplies q := by
    funext s; unfold Boundaries.supplies; rw [mode.1,mode.2]
  unfold Boundaries.missing Boundaries.available Boundaries.ipltSymbols
  rw [refs,same,candidates_same f known script anchor,script.1,script.2,anchor]
  simp only [lookup_give f.rows,Option.isNone_map]

private theorem index_given (xs : List Assignment) (k : Nat) :
    ((xs.map (giveName v)).find? fun a => a.defn.key == k).map Assignment.index = (xs.find? fun a => a.defn.key == k).map Assignment.index := by
  rw [List.find?_map]
  have : (fun a : Assignment => a.defn.key == k) ∘ giveName v = fun a => a.defn.key == k := rfl
  rw [this,Option.map_map]
  rfl

/-- **A choice stays one with other values.** The values can be those of another linker, if they fit into 64 bits. The program has
the same sections, and its definitions differ only in the values of these names. -/
theorem Resolves.revalue {j : Job} (found : Resolves r c j) (script : r.options.script = none) (leaves : Leaves v r c)
    (small : ∀ k, v k < 2^64) (place : Nat → Nat) :
    ∃ j', Resolves r (c.give v place) j' ∧ Twin v ((c.give v place).request r).options j j' := by
  obtain ⟨members,read,dynamic,edges,members',read',slots,bases,symbols,made,slots'⟩ := found
  have g₁ := sections_regiven (place := place) script leaves bases
  have g₂ := request_regiven (place := place) script leaves bases
  obtain ⟨again,rows,objects,known⟩ := decode_given g₁ read'
  have f₁ : Fixed v _ _ := ⟨rows,objects⟩
  -- The final job.
  unfold decodedJob at made
  obtain ⟨_,fits,made⟩ := bind_read made
  obtain ⟨ms,member,made⟩ := bind_read made
  obtain ⟨_,plain,made⟩ := bind_read made
  obtain ⟨k,parsed,made⟩ := bind_read made
  obtain ⟨_,plain',made⟩ := bind_read made
  cases made
  obtain ⟨⟨i,ps,xs⟩,new,pick⟩ := bind_read parsed
  obtain ⟨new',rows',objects',known'⟩ := decode_given g₂ new
  have f₂ : Fixed v _ _ := ⟨rows',objects'⟩
  obtain ⟨j',pick',twin⟩ := parts_given g₂ f₂ known' pick
  have input : j.source.input = i := (Targets.chosen pick).input
  have same_slots {o : LinkOptions} {i : Input} (f : Fixed v o i) : (select (i.give v)).map Object.fileSlot = (select i).map Object.fileSlot := by
    rw [select_same f,List.map_map]; rfl
  refine ⟨j',.intro members read dynamic ⟨?_,edges.2⟩ members' again ?_ ?_ ?_ ?_ ?_,twin⟩
  · rw [← edges.1]; simp [Choice.give,Function.comp_def]
  · rw [same_slots f₁]; exact slots
  · intro x mem
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
    simp [Function.comp_def]
  · rw [missing_given f₁ known (q := c.sections r) (q' := (c.give v place).sections r) ⟨script,script⟩ rfl ⟨rfl,rfl⟩]; exact symbols
  · have rules : Packing.ScriptLayout.rules ((c.give v place).request r).options = Packing.ScriptLayout.rules (c.request r).options := by
      unfold Packing.ScriptLayout.rules
      rw [g₂.script.1,g₂.script.2]
      rfl
    have fits := checked fits
    unfold decodedJob
    refine pass ?_ ?_
    · rw [definitions_request leaves,List.all_map]
      rw [List.all_eq_true] at fits ⊢
      intro a mem
      have := fits a mem
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Function.comp_def] at this ⊢
      refine ⟨small _,?_⟩
      unfold LinkOptions.assignmentIndex at this ⊢
      rw [definitions_request leaves,index_given]
      exact this.2
    · have parsed' : parseWith r.regular ms r.gc ((c.give v place).request r).options .reference = .ok j' := by
        unfold parseWith
        change decodeWith r.regular ms _ .reference = _ at new'
        rw [new']
        exact pick'
      have picked : selectedMembers r.regular.length ms j'.source.input = selectedMembers r.regular.length ms j.source.input := by
        unfold selectedMembers
        rw [twin.input,input,select_same f₂,give_slots]
      refine after (a := ms) member (after (by rw [rules]; exact plain) (after parsed' (after (a := ()) ?_ rfl)))
      rw [rules]
      exact (congrArg (Sequence.inspectAll _) picked).trans plain'
  · rw [twin.input,input,same_slots f₂,← input]; exact slots'
end

#print axioms Resolves.revalue
#print axioms definitions_request
#print axioms parts_given
#print axioms decode_given
end LinkReference.Named
