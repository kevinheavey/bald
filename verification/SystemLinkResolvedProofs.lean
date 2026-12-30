import SystemLinkPrepareProofs

/-! `settleNames_exact` for the search that the link really made: its files, the names that a library needs, and which library supplies a name.
Nothing here is about the output. -/
namespace SystemLink
open Std
open CoreLink (bind_ok)

namespace Resolved

/-- Rows keep their name, and no step makes a library need one. -/
def Wants (r t : Resolved) : Prop := ∀ (k : Nat) (h : Global), t.globals[k]? = some h → h.wanted = true → ∃ g, r.globals[k]? = some g ∧ g.wanted = true ∧ g.name = h.name

variable {r t : Resolved}

theorem Wants.refl (r : Resolved) : Wants r r := fun _ h at_ yes => ⟨h,at_,yes,rfl⟩

theorem Wants.trans {a b c : Resolved} (x : Wants a b) (y : Wants b c) : Wants a c := by
  intro k h at_ yes
  obtain ⟨g,at_,yes,name⟩ := y k h at_ yes
  obtain ⟨f,at_,yes,name'⟩ := x k g at_ yes
  exact ⟨f,at_,yes,name'.trans name⟩

/-- A change of one row. -/
theorem wants_modify (k : Nat) (f : Global → Global) (same : ∀ g, (f g).wanted = g.wanted ∧ (f g).name = g.name) : Wants r {r with globals := r.globals.modify k f} := by
  intro j g at_ yes
  simp only [Array.getElem?_modify] at at_
  split at at_
  · obtain ⟨g',there,rfl⟩ := Option.map_eq_some_iff.mp at_
    exact ⟨g',there,(same g').1.symm.trans yes,(same g').2.symm⟩
  · exact ⟨g,at_,yes,rfl⟩

/-- A change of all rows. -/
theorem wants_map (f : Global → Global) (same : ∀ g, (f g).wanted = g.wanted ∧ (f g).name = g.name) : Wants r {r with globals := r.globals.map f} := by
  intro j g at_ yes
  simp only [Array.getElem?_map] at at_
  obtain ⟨g',there,rfl⟩ := Option.map_eq_some_iff.mp at_
  exact ⟨g',there,(same g').1.symm.trans yes,(same g').2.symm⟩

theorem script_wants (r : Resolved) (s : Scripted.Source) (d : List String) (lld : Bool) : Wants r (r.script s d lld).1 ∧ (r.script s d lld).1.files = r.files := by
  unfold script
  simp only [Id.run_bind,Id.run_pure]
  refine CoreLink.loop_run (P := fun _ (t : Resolved) => Wants r t ∧ t.files = r.files) ⟨.refl r,rfl⟩ fun _ x _ t _ h => ?_
  split
  · exact ⟨_,rfl,h.1.trans (wants_modify _ _ fun _ => ⟨rfl,rfl⟩),h.2⟩
  · exact ⟨_,rfl,h⟩

theorem reserve_same (names : List (String × Nat)) (sections : HashSet String) (g : Global) : (reserve names sections g).wanted = g.wanted ∧ (reserve names sections g).name = g.name := by
  unfold reserve
  repeat' split
  all_goals exact ⟨rfl,rfl⟩

theorem settle_same (names : HashSet String) (g : Global) : (settle names g).wanted = g.wanted ∧ (settle names g).name = g.name := by
  unfold settle
  repeat' split
  all_goals exact ⟨rfl,rfl⟩

theorem finish_wants (q : Request) (r : Resolved) : Wants r (q.finish r).1 ∧ (q.finish r).1.files = r.files := by
  unfold Request.finish
  dsimp only
  cases q.source with
  | none => exact ⟨wants_map _ fun g => reserve_same _ _ g,rfl⟩
  | some s =>
    simp only [Id.run_bind,Id.run_pure]
    have first := fun sections => (script_wants r s q.defined q.lld).1.trans
      (wants_map _ fun g => reserve_same q.boundaries sections g)
    split
    · exact ⟨first _,(script_wants r s q.defined q.lld).2⟩
    · exact ⟨(first _).trans (wants_map _ fun g => settle_same _ g),(script_wants r s q.defined q.lld).2⟩

theorem assign_wants {d : Definition} {lld : Bool} (ok : assign lld r d = .ok t) : Wants r t := by
  unfold assign at ok
  dsimp only at ok
  obtain ⟨⟨file,row⟩,_,ok⟩ := bind_ok.mp ok
  dsimp only at ok
  have first : Wants r (r.numbered d.name).1 := by
    unfold numbered
    split
    · exact .refl r
    · intro j h at_ yes
      simp only [Array.getElem?_push] at at_
      split at at_
      · cases at_; cases yes
      · exact ⟨h,at_,yes,rfl⟩
  generalize r.numbered d.name = p at first ok
  cases ok
  have same : (p.1.housed file).globals = p.1.globals := by unfold housed; split <;> rfl
  refine first.trans fun k h at_ yes => ?_
  refine wants_modify (r := p.1) p.2 _ (fun g => ⟨?_,?_⟩) k h (by rw [← same]; exact at_) yes
  · rfl
  · rfl

theorem adjust_wants {o : Options} (ok : r.adjust o = .ok t) : Wants r t := by
  unfold adjust at ok
  obtain ⟨u,all,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  have first : ∀ (ds : List Definition) (r : Resolved), ds.foldlM (assign o.lazy) r = .ok u → Wants r u := by
    intro ds
    induction ds with
    | nil => intro r ok; cases ok; exact .refl _
    | cons d ds ih =>
      intro r ok
      rw [List.foldlM_cons] at ok
      obtain ⟨v,one,ok⟩ := bind_ok.mp ok
      exact (assign_wants one).trans (ih v ok)
  refine (first _ r all).trans (wants_map _ fun g => ?_)
  split
  · exact ⟨rfl,rfl⟩
  · unfold overwrite; split <;> exact ⟨rfl,rfl⟩

theorem beside_wants (r : Resolved) (lld : Bool) (inputs : List Input) : Wants r (r.beside lld inputs) := by
  cases lld with
  | false => exact fun _ h at_ yes => ⟨h,at_,yes,rfl⟩
  | true =>
    refine fun k h at_ yes => wants_map (r := r) (forgo (passed (r.around true inputs)) r.libraries) (fun g => ?_) k h at_ yes
    unfold forgo
    repeat' split
    all_goals exact ⟨rfl,rfl⟩

theorem localize_wants {o : Options} (ok : r.localize o = .ok t) : Wants r t := by
  unfold localize at ok
  dsimp only at ok
  split at ok
  · cases ok; exact .refl r
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    exact wants_map _ fun g => by (repeat' split) <;> exact ⟨rfl,rfl⟩
  · cases ok
    exact wants_map _ fun g => by (repeat' split) <;> exact ⟨rfl,rfl⟩

end Resolved

/-- What the finished link says about one name, for the choice `c` of the search and the notes on names in `log`. -/
structure Decided (o : Options) (c : Choosing) (log : List Note) (g : Global) : Prop where
  /-- A library supplies the name exactly if it won, unless the layout or an option gives it an address or LLD leaves it undefined with an earlier library. -/
  shared : (∀ moves, g.owner ≠ .layout moves) → g.name ∉ o.definitions.map (·.name) → ¬Forgone o c g → ∀ l i, g.owner = .shared l i ↔ (c.owner g.name).1 = .shared l i
  strong : g.strong = true → ∃ n ∈ log, n.name = g.name ∧ n.strong = true
  needed : (∃ n ∈ log, n.name = g.name ∧ n.strong = true) → g.strong = true ∨ o.spares g.name ∨ g.name ∈ o.definitions.map (·.name)
  excused : g.excused = true → o.spares g.name
  wanted : g.wanted = true → ∃ n ∈ log, n.name = g.name ∧ n.wanted = true

/-- The names of a finished link, in terms of the search that it made. `r` has the files and names right after the search. -/
theorem settleNames_resolved {o : Options} {inputs : List Input} {fate : Fate} {index : HashMap String Nat} (ok : settleNames o inputs = .ok (fate,index)) :
    ∃ r script m files c es log, resolve o (supplied o inputs) = .ok (r,script) ∧ r.files = c.files ∧ Searched o inputs files ∧ (asking o m).Chooses files c es ∧
      fate.link.source.libraries = c.libraries ∧
      ((∀ n : Note, n ≠ {name := n.name} → (n ∈ log ↔ n ∈ Resolved.notes c (request o).wanted)) ∧
        fate.link.source.Indexed ∧ ∀ t ∈ log, (fate.link.source.index[t.name]?).isSome = true) ∧
      ∀ (k : Nat) (g : Global), fate.link.source.globals[k]? = some g → Decided o c log g := by
  unfold settleNames at ok
  obtain ⟨⟨r,script⟩,chosen,ok⟩ := bind_ok.mp ok
  obtain ⟨m,files,c,es,searched,h,eq⟩ := resolve_chooses chosen
  dsimp only at ok
  obtain ⟨r1,one,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨r2,two,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨log,noted,marks⟩ := (request o).collect_noted c
  let defs := o.definitions.map (·.name)
  have made : r = ((request o).finish ((request o).collect c)).1 := congrArg Prod.fst eq
  have r0 : Revised o.lazy defs o.spares ((request o).collect c) r := by rw [made]; exact Resolved.finish_revised ..
  have exact_ : ((request o).collect c).Indexed := fun n k hk => (noted.index n k).mp hk
  have a1 : Revised o.lazy defs o.spares r r1 := Resolved.adjust_revised (o := {o with script, interp := o.loader r}) (fun d hd => List.mem_map_of_mem hd) (fun _ h => h) (r0.index exact_) one
  have a2 : Revised o.lazy defs o.spares r1 r2 := by
    exact (Resolved.beside_revised r1 o.lazy inputs).trans (Resolved.localize_revised two)
  have all := (r0.trans a1).trans a2
  have wants : Resolved.Wants ((request o).collect c) r2 := by
    have last : Resolved.Wants r1 r2 := Resolved.Wants.trans (Resolved.beside_wants r1 o.lazy inputs) (Resolved.localize_wants two)
    refine .trans ?_ ((Resolved.adjust_wants one).trans last)
    rw [made]; exact (Resolved.finish_wants ..).1
  have store := Linkage.allocate_stored r2
  -- Storage for COMMON names changes nothing but their owner.
  have rows : ∀ (k : Nat) (g : Global), (Linkage.allocate r2).globals[k]? = some g → ∃ p, r2.globals[k]? = some p ∧ p.name = g.name ∧ p.strong = g.strong ∧ p.excused = g.excused ∧
      p.wanted = g.wanted ∧ (g.owner = p.owner ∧ (∀ n a, p.owner ≠ .common n a) ∨ ∃ n a f i, p.owner = .common n a ∧ g.owner = .regular f i) := by
    intro k g at_
    have lt : k < r2.globals.size := by rw [← store.size]; exact (Array.getElem?_eq_some_iff.mp at_).1
    have there : r2.globals[k]? = some r2.globals[k] := by simp [lt]
    generalize r2.globals[k] = p at there
    refine ⟨p,there,?_⟩
    by_cases com : ∃ n a, p.owner = .common n a
    · obtain ⟨n,a,e⟩ := com
      obtain ⟨i,x,_⟩ := store.own k p n a there e
      rw [at_] at x; cases x
      exact ⟨rfl,rfl,rfl,rfl,.inr ⟨n,a,_,i,e,rfl⟩⟩
    · have := store.same k p there fun n a e => com ⟨n,a,e⟩
      rw [at_] at this; cases this
      exact ⟨rfl,rfl,rfl,rfl,.inl ⟨rfl,fun n a e => com ⟨n,a,e⟩⟩⟩
  have free : ∀ (k : Nat) (g : Global), (Linkage.allocate r2).globals[k]? = some g → ∀ n a, g.owner ≠ .common n a := by
    intro k g at_ n a e
    obtain ⟨p,_,_,_,_,_,⟨own,no⟩ | ⟨_,_,_,_,_,own⟩⟩ := rows k g at_
    · exact no n a (own.symm.trans e)
    · rw [own] at e; cases e
  have carried := (Thunk.add_carried {o with script, interp := o.loader r} (Linkage.make r2) free).trans (Fate.make_carried {o with script, interp := o.loader r} _)
  have index : (Fate.make {o with script, interp := o.loader r} (Thunk.add {o with script, interp := o.loader r} (Linkage.make r2))).link.source.index = r2.index := by
    rw [carried.index,Linkage.make_source,store.index]
  have same_files : r.files = c.files := by rw [made,(Resolved.finish_wants ..).2]; exact noted.same.1
  refine ⟨r,script,m,files,c,es,log,chosen,same_files,searched,h,by rw [carried.libraries,Linkage.make_source,store.libraries,all.libraries,noted.same.2.2.1],
    ⟨marks,?_,fun t mem => ?_⟩,fun k g at_ => ?_⟩
  · intro n k at_
    rw [index] at at_
    obtain ⟨g,row,name⟩ := all.index exact_ n k at_
    rw [carried.globals,Linkage.make_source]
    by_cases com : ∃ n a, g.owner = .common n a
    · obtain ⟨n',a,e⟩ := com
      obtain ⟨i,x,_⟩ := store.own k g n' a row e
      exact ⟨_,x,name⟩
    · exact ⟨g,store.same k g row fun n a e => com ⟨n,a,e⟩,name⟩
  · rw [index]; exact all.keeps _ ((noted.seen t.name).mpr ⟨t,mem,rfl⟩)
  rw [carried.globals,Linkage.make_source] at at_
  obtain ⟨p,there,name,strong,excuse,wish,own⟩ := rows k g at_
  have wanted : g.wanted = true → ∃ n ∈ log, n.name = g.name ∧ n.wanted = true := by
    intro yes
    obtain ⟨b,row,yes,same⟩ := wants k p there (wish.trans yes)
    rw [← name,← same]
    exact (noted.marks row).2.2.2.mp yes
  rcases all.globals k p there with ⟨b,row,ch⟩ | ⟨new,weak⟩
  · obtain ⟨m1,m2,_,_⟩ := noted.marks row
    have bn : b.name = g.name := ch.name.symm.trans name
    rw [bn] at m1 m2
    refine ⟨fun placed outside bound l i => ?_,fun s => m2.mp (ch.strong (strong ▸ s)),fun s => ?_,fun e => ?_,wanted⟩
    · have first : p.owner = b.owner := by
        rcases ch.owner with ⟨x,_⟩ | ⟨moves,x⟩ | x | ⟨on,weak,x,n,s,y⟩
        · exact x
        · rcases own with ⟨e,_⟩ | ⟨n,a,_,_,e,_⟩
          · exact absurd (e.trans x) (placed moves)
          · rw [x] at e; cases e
        · exact absurd (bn ▸ x) outside
        · rcases own with ⟨e,_⟩ | ⟨_,_,_,_,e,_⟩
          · exact absurd ⟨on,strong ▸ weak,e.trans x,n,s,by rw [← m1]; exact y⟩ bound
          · rw [x] at e; cases e
      rw [← m1]
      dsimp only
      rw [← first]
      rcases own with ⟨e,_⟩ | ⟨n,a,f,j,e,e'⟩
      · rw [e]
      · rw [e,e']; constructor <;> intro no <;> cases no
    · rcases ch.lost (m2.mpr s) with t | t
      · exact .inl (strong ▸ t)
      · exact .inr (.inl (bn ▸ t))
    · rcases ch.excused (excuse ▸ e) with t | t
      · rw [noted.firm row] at t; cases t
      · exact bn ▸ t
  · rw [name] at new
    rw [strong,excuse,name] at weak
    exact ⟨fun _ outside _ => absurd new outside,fun s => (by rw [weak.1] at s; cases s),fun _ => .inr (.inr new),weak.2,wanted⟩

end SystemLink
