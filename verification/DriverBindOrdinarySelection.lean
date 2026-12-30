import SelectionStage
import SystemLinkPrepareProofs

/-! Follow strong owners from the actual GNU choice through name adjustment,
storage allocation and trimming. GNU overwrites three conventional names
even when objects define them. Exclude those spellings at the use site. -/
namespace LinkReference.Equivalence.DriverBindOrdinary
open SystemLink SystemLink.Meaning SystemLink.Stages
open CoreLink (bind_ok)

structure OrdinaryOptions (o : SystemLink.Options) : Prop where
  machine : o.machine = .x86
  gnu : o.lazy = false
  strict : o.multiple = false
  script : o.script = none
  defs : o.definitions = []
  versions : o.versions.active = false

variable {o : SystemLink.Options} {inputs : List Input} {c : Choosing}
  {p : Selection} {named : List Nat} {r t : Resolved}

/-- The global array keeps every index and spelling. -/
structure Preserved (c : Choosing) (q : SystemLink.Request) (t : Resolved) : Prop where
  files : t.files = c.files
  names : t.names = (q.collect c).names
  storage : t.storage = none
  has : ∀ k n, Resolved.Has (q.collect c) k n → Resolved.Has t k n
  owner : ∀ (k : Nat) (g : Global), t.globals[k]? = some g → g.name ∉ Resolved.assignedNames →
    ∀ f j, c.owner g.name = (.regular f j,false) → g.owner = .regular f j

variable {q : SystemLink.Request}

private theorem mapped (h : Preserved c q r) (step : Global → Global)
    (keep : ∀ g, (step g).name = g.name ∧
      (g.name ∉ Resolved.assignedNames → ∀ f j, g.owner = .regular f j →
        (step g).owner = .regular f j)) :
    Preserved c q {r with globals := r.globals.map step} := by
  refine ⟨h.files,h.names,h.storage,?_,?_⟩
  · intro k n has
    obtain ⟨a,ha,eq⟩ := h.has k n has
    exact ⟨step a,by simp [ha],(keep a).1.trans eq⟩
  intro k g row free f j win
  change (r.globals.map step)[k]? = some g at row
  rw [Array.getElem?_map] at row
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp row
  rw [(keep a).1] at free win
  exact (keep a).2 free f j (h.owner k a ha free f j win)

private theorem finish (script : q.source = none) :
    Preserved c q (q.finish (q.collect c)).1 ∧ (q.finish (q.collect c)).2 = none := by
  obtain ⟨_,noted,_⟩ := q.collect_noted c
  have start : Preserved c q (q.collect c) := by
    refine ⟨noted.same.1,rfl,noted.same.2.2.2.2.2,fun _ _ => id,?_⟩
    intro k g row _ f j win
    exact (Prod.mk.inj ((noted.marks row).1.trans win)).1
  unfold SystemLink.Request.finish
  dsimp only
  rw [script]
  refine ⟨mapped start _ ?_,rfl⟩
  intro g
  constructor
  · unfold Resolved.reserve
    repeat' first | rfl | split
  · intro _ f j own
    simp [Resolved.reserve,own]

private theorem adjust (defs : o.definitions = []) (h : Preserved c q r)
    (ok : r.adjust o = .ok t) : Preserved c q t := by
  unfold Resolved.adjust at ok
  obtain ⟨u,all,ok⟩ := bind_ok.mp ok
  rw [defs] at all
  cases all
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  refine mapped h _ ?_
  intro g
  constructor
  · split
    · rfl
    · unfold Resolved.overwrite
      split <;> rfl
  · intro free f j own
    simp [own,Resolved.overwrite,free]

private theorem noExtra (r : Resolved)
    (size : (Linkage.allocate r).files.size = r.files.size) : Linkage.allocate r = r := by
  unfold Linkage.allocate at size ⊢
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Id.run_bind,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one] at size ⊢
  generalize (forIn (m := Id) (List.range' 0 r.globals.size) _ _).run = result at size ⊢
  split <;> simp_all

set_option maxHeartbeats 1000000 in
private theorem settled (opts : OrdinaryOptions o)
    (search : (request o).choose inputs = .ok c)
    {first : Fate} {index : Std.HashMap String Nat}
    (settle : settleNames o inputs = .ok (first,index))
    (size : first.link.source.files.size = c.files.size) :
    Preserved c (request o) first.link.source := by
  unfold settleNames at settle
  obtain ⟨⟨r,script⟩,chosen,settle⟩ := bind_ok.mp settle
  have eq : (r,script) = (request o).finish ((request o).collect c) := by
    have strict : attempt o (request o) (supplied o inputs) = .ok ((request o).finish ((request o).collect c)) := by
      simp [attempt,opts.gnu,supplied,opts.machine,Resolved.run,search]; rfl
    exact Except.ok.inj (chosen.symm.trans (resolve_strict strict))
  have start := finish (c := c) (q := request o) opts.script
  rw [← eq] at start
  have none : script = none := start.2
  subst script
  dsimp only at settle
  obtain ⟨r1,one,settle⟩ := bind_ok.mp settle
  obtain ⟨_,_,settle⟩ := bind_ok.mp settle
  obtain ⟨r2,two,settle⟩ := bind_ok.mp settle
  cases settle
  have track := adjust (o := {o with script := none, interp := o.loader r})
    opts.defs start.1 one
  unfold Resolved.localize at two
  dsimp only at two
  rw [opts.versions] at two
  cases two
  have noThunk : ∀ l, Thunk.add {o with script := none, interp := o.loader r} l = l := by
    intro l
    simp [Thunk.add,opts.machine,Thunk.branches]
  rw [noThunk] at size ⊢
  let u := r1.beside o.lazy inputs
  change (Linkage.allocate u).files.size = _ at size
  change Preserved _ _ (Linkage.allocate u)
  rw [noExtra u (size.trans (congrArg Array.size track.files.symm)),show u = _ from Resolved.beside_gnu r1 opts.gnu inputs]
  exact ⟨track.files,track.names,track.storage,track.has,track.owner⟩

theorem selection (opts : OrdinaryOptions o)
    (search : (request o).choose inputs = .ok c)
    (run : Chosen.choose o inputs named = .ok p)
    (size : p.link.source.files.size = c.files.size) :
    Preserved c (request o) p.link.source := by
  unfold Chosen.choose at run
  obtain ⟨⟨first,index⟩,settle,run⟩ := bind_ok.mp run
  obtain ⟨⟨last,atoms⟩,trimmed,run⟩ := bind_ok.mp run
  cases run
  obtain ⟨_,_,kept⟩ := trim_exact trimmed
  change last.link.source.files.size = _ at size
  rw [kept.files] at size
  have h := settled opts search settle size
  change Preserved _ _ last.link.source
  rcases kept.source with ⟨gone,_,eq⟩ | ⟨rfl | ⟨_,_,eq⟩,_⟩
  · rw [eq]
    refine ⟨h.files,h.names,h.storage,?_,?_⟩
    · intro k n has
      obtain ⟨g,hg,rfl⟩ := h.has k n has
      simp only [Resolved.Has,Resolved.release,Array.getElem?_map,hg,Option.map_some,Option.some.injEq]
      cases g.owner <;> simp
    · intro k g row free f j win
      rw [← eq] at row
      obtain ⟨a,ha,same,change⟩ := kept.globals row
      have name := congrArg Global.name same
      change g.name = a.name at name
      rw [name] at free win
      have own := h.owner k a ha free f j win
      rcases change with (_ | ⟨_,_,_,_,lends,_⟩) | _
      · grind
      · obtain ⟨_,_,_,made⟩ := lends.owner
        rw [h.storage] at made; cases made
      · grind
  · exact h
  · -- No name has tentative storage.
    rw [eq]
    simp only [Fate.lent,h.storage,Option.isNone_none,Bool.or_true,Bool.true_or,ite_true]
    exact h

theorem selectedOwner (h : Preserved c q p.link.source)
    {k f j : Nat} (global : p.link.isGlobal k = true)
    (free : p.link.name k ∉ Resolved.assignedNames)
    (win : c.owner (p.link.name k) = (.regular f j,false)) :
    p.link.source.globals[k]!.owner = .regular f j := by
  simp only [Linkage.name,global,ite_true] at free win
  have lt : k < p.link.source.globals.size := by simpa [Linkage.isGlobal] using global
  exact h.owner k _ (by simp [lt]) free f j win

#print axioms selection
end LinkReference.Equivalence.DriverBindOrdinary
