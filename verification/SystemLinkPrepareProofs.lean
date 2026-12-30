import SystemLink
import SystemLinkLazyProofs
import SystemLinkWinnerProofs
import SystemLinkNoteProofs
import SystemLinkLiveProofs

/-! From a command line to the planned image: which files and libraries are in
it, which definition each name has and which sections reach it. -/
namespace SystemLink
open Std
open CoreLink (bind_ok)
open Choosing (Pairs)

/-- The libraries that stay in LLD's order with section collection: the command names them without
--as-needed, or a section that stays needs one of their names. -/
def Remains (inputs : List Input) (fate : Fate) (atoms : List Atom) (n : Nat) : Prop :=
  n ∈ fate.link.demands atoms ∨ Lazy.firm (inputs.flatMap Lazy.flatten) fate.link.source.libraries[n]! = true

/-- Tentative storage of the program gives way to the variable `i` of library `l` for the name `k`: it is a link in GNU ld's order that makes a
program, the library came before every object with such storage and is the first one with the name, its variable is weak and has no version,
and some of these sections need a copy of it (`Machine.copies`). -/
structure Fate.Lends (fate : Fate) (atoms : List Atom) (k l i : Nat) : Prop where
  gnu : fate.options.lazy = false
  program : fate.options.kind ≠ .shared
  owner : ∃ f s, fate.link.source.globals[k]!.owner = .regular f s ∧ fate.link.source.storage = some f
  first : fate.link.source.ahead fate.link.source.globals[k]!.name = some (l,i)
  open_ : fate.link.source.globals[k]!.visibility = 0
  weak : fate.link.source.libraries[l]!.symbols[i]!.binding = 2
  plain : fate.link.source.libraries[l]!.symbols[i]!.version = none
  fixed : k ∈ fate.link.fixed fate.options.machine fate.options.kind.pic atoms

/-- What becomes of the libraries after section collection. In LLD's order, those that only dead sections need
go away, just as the limits of sections that all went away, and the sections that stay are chosen again. In GNU ld's order, storage can give way
to a library's variable. -/
structure Trimmed (inputs : List Input) (fate last : Fate) (index : HashMap String Nat) (stays : Nat → Bool) : Prop where
  options : last.options = fate.options
  table : last.table = fate.table
  source : (∃ gone : String → Bool, (∀ n, gone n = true → (Live.Graph.bounds n).isSome = true) ∧ last.link.source = fate.link.source.release stays gone) ∨
    (last = fate ∨ ∃ first, gather fate index = .ok first ∧ last.link.source = fate.link.source.lend (fate.lent first)) ∧
      ∀ n < fate.link.source.libraries.size, stays n = true
  /-- The first choice of sections, which decides. -/
  exact_ : ∃ first, gather fate index = .ok first ∧ ∀ n < fate.link.source.libraries.size,
    stays n = true ↔ (fate.options.gc = true → fate.options.lazy = true → Remains inputs fate first n)

/-- Only limits of sections go away. -/
theorem Fate.vacant_bounds {fate : Fate} {atoms : List Atom} {n : String} (mem : n ∈ fate.vacant atoms) : (Live.Graph.bounds n).isSome = true := by
  unfold Fate.vacant at mem
  split at mem
  · cases mem
  · dsimp only at mem
    split at mem
    · cases mem
    · obtain ⟨⟨m,s⟩,at_,rfl⟩ := List.mem_map.mp mem
      obtain ⟨g,_,eq⟩ := List.mem_filterMap.mp (List.mem_filter.mp at_).1
      obtain ⟨t,some_,eq⟩ := Option.bind_eq_some_iff.mp eq
      split at eq
      · cases eq; simp [some_]
      · cases eq

theorem lent_exact {fate : Fate} {atoms : List Atom} {k l i : Nat} (mem : (k,l,i) ∈ fate.lent atoms) : fate.Lends atoms k l i := by
  unfold Fate.lent at mem
  extract_lets r commons found fixed at mem
  split at mem
  · cases mem
  · rename_i on
    simp only [Bool.or_eq_true,beq_iff_eq,not_or,Bool.not_eq_true] at on
    split at mem
    · cases mem
    · obtain ⟨mem,holds⟩ := List.mem_filter.mp mem
      obtain ⟨j,hj,eq⟩ := List.mem_filterMap.mp mem
      obtain ⟨⟨m,n⟩,ahead,eq⟩ := Option.bind_eq_some_iff.mp eq
      dsimp only at eq
      split at eq
      · rename_i good
        cases eq
        simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at good
        obtain ⟨_,common⟩ := List.mem_filter.mp hj
        split at common
        · rename_i f s own
          exact ⟨on.1.1.1,on.1.1.2,⟨f,s,own,by simpa using (Bool.and_eq_true_iff.mp common).1⟩,ahead,by simpa using (Bool.and_eq_true_iff.mp common).2,good.1.1,good.1.2,
            List.contains_iff_mem.mp (by simpa [fixed,HashSet.contains_ofList] using holds)⟩
        · cases common
      · cases eq

namespace Resolved

/-- One name goes to a library. -/
private theorem lend_step (r : Resolved) (x : Key × Nat × Nat) : ∃ s : Resolved, r.lend [x] = s ∧ s.files = r.files ∧ s.names = r.names ∧ s.index = r.index ∧
    s.libraries = r.libraries ∧ s.outside = r.outside ∧ s.machine = r.machine ∧ s.globals.size = r.globals.size ∧ s.storage = r.storage ∧
    ∀ (k : Nat) (g : Global), s.globals[k]? = some g → r.globals[k]? = some g ∨ ∃ p, r.globals[k]? = some p ∧ k = x.1 ∧ g = {p with owner := .shared x.2.1 x.2.2} := by
  refine ⟨_,rfl,?_⟩
  simp only [lend,List.foldl_cons,List.foldl_nil]
  split
  · split
    · refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,by simp,rfl,fun k g at_ => ?_⟩
      simp only [Array.getElem?_modify] at at_
      split at at_
      · rename_i same
        obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp at_
        exact .inr ⟨p,hp,same.symm,rfl⟩
      · exact .inl at_
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => .inl⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => .inl⟩

/-- Names go to libraries, and nothing else changes but the sections that are left out and the note of their sizes. -/
theorem lend_exact (names : List (Key × Nat × Nat)) (r : Resolved) : (r.lend names).files = r.files ∧ (r.lend names).names = r.names ∧ (r.lend names).index = r.index ∧
    (r.lend names).libraries = r.libraries ∧ (r.lend names).outside = r.outside ∧ (r.lend names).machine = r.machine ∧ (r.lend names).globals.size = r.globals.size ∧
    (r.lend names).storage = r.storage ∧
    ∀ (k : Nat) (g : Global), (r.lend names).globals[k]? = some g → r.globals[k]? = some g ∨
      ∃ p l i, r.globals[k]? = some p ∧ (k,l,i) ∈ names ∧ g = {p with owner := .shared l i} := by
  induction names generalizing r with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => .inl⟩
  | cons x xs ih =>
    have step : r.lend (x::xs) = (r.lend [x]).lend xs := rfl
    obtain ⟨s,eq,a1,a2,a3,a4,a5,a6,a7,a9,a8⟩ := lend_step r x
    obtain ⟨b1,b2,b3,b4,b5,b6,b7,b9,b8⟩ := ih s
    rw [step,eq]
    refine ⟨b1.trans a1,b2.trans a2,b3.trans a3,b4.trans a4,b5.trans a5,b6.trans a6,b7.trans a7,b9.trans a9,fun k g at_ => ?_⟩
    rcases b8 k g at_ with same | ⟨p,l,i,hp,mem,rfl⟩
    · rcases a8 k g same with same | ⟨p,hp,rfl,rfl⟩
      · exact .inl same
      · exact .inr ⟨p,x.2.1,x.2.2,hp,.head _,rfl⟩
    · rcases a8 k p hp with same | ⟨q,hq,rfl,rfl⟩
      · exact .inr ⟨p,l,i,same,.tail _ mem,rfl⟩
      · exact .inr ⟨q,l,i,hq,.tail _ mem,rfl⟩

end Resolved

/-- Without libraries, no storage gives way. -/
theorem Fate.lent_alone {fate : Fate} {atoms : List Atom} (alone : fate.link.source.libraries = #[]) : fate.lent atoms = [] := by simp [Fate.lent,alone]

/-- Only a link in GNU ld's order gives storage up. -/
theorem Fate.lent_lazy {fate : Fate} {atoms : List Atom} (lazy : fate.options.lazy = true) : fate.lent atoms = [] := by simp [Fate.lent,lazy]

theorem trim_exact {inputs : List Input} {fate last : Fate} {index : HashMap String Nat} {atoms : List Atom} (ok : trim inputs fate index = .ok (last,atoms)) :
    gather last index = .ok atoms ∧ ∃ stays, Trimmed inputs fate last index stays := by
  unfold trim at ok
  obtain ⟨first,one,ok⟩ := bind_ok.mp ok
  have rule : ∀ n, ((HashSet.ofList (fate.link.demands first)).contains n || Lazy.firm (inputs.flatMap Lazy.flatten) fate.link.source.libraries[n]!) = true ↔
      Remains inputs fate first n := fun n => by
    simp [Remains,Bool.or_eq_true,HashSet.contains_ofList]
  by_cases on : fate.options.gc = true ∧ fate.options.lazy = true
  · have rel : fate.release inputs first = if ((HashSet.ofList (fate.vacant first)).isEmpty && (List.range fate.link.source.libraries.size).all (fun n =>
        (HashSet.ofList (fate.link.demands first)).contains n || Lazy.firm (inputs.flatMap Lazy.flatten) fate.link.source.libraries[n]!)) = true then none else
        some {fate with link := {fate.link with source := fate.link.source.release (fun n =>
          (HashSet.ofList (fate.link.demands first)).contains n || Lazy.firm (inputs.flatMap Lazy.flatten) fate.link.source.libraries[n]!) (HashSet.ofList (fate.vacant first)).contains}} := by
      unfold Fate.release
      rw [ite_eq_right (by simp [on])]
    have kept : fate.lend first = none := by simp [Fate.lend,Fate.lent_lazy on.2]
    rw [kept,Option.or_none,rel] at ok
    split at ok
    · rename_i none_
      split at none_
      · rename_i every
        cases ok
        refine ⟨one,_,rfl,rfl,.inr ⟨.inl rfl,fun n lt => List.all_eq_true.mp (Bool.and_eq_true_iff.mp every).2 n (List.mem_range.mpr lt)⟩,_,one,fun n _ => (rule n).trans ?_⟩
        exact ⟨fun h _ _ => h,fun h => h on.1 on.2⟩
      · cases none_
    · rename_i t some_
      split at some_
      · cases some_
      · cases some_
        obtain ⟨as,two,ok⟩ := bind_ok.mp ok
        cases ok
        exact ⟨two,_,rfl,rfl,.inl ⟨_,fun n h => Fate.vacant_bounds (HashSet.mem_ofList.mp h |> List.contains_iff_mem.mp),rfl⟩,first,one,fun n _ => (rule n).trans ⟨fun h _ _ => h,fun h => h on.1 on.2⟩⟩
  · have rel : fate.release inputs first = none := by
      unfold Fate.release
      rw [ite_eq_left (by rw [Bool.not_eq_true',Bool.and_eq_false_iff]; simp only [Bool.eq_false_iff]; exact Decidable.not_and_iff_not_or_not.mp on)]
    rw [rel,Option.none_or] at ok
    unfold Fate.lend at ok
    split at ok
    · cases ok
      exact ⟨one,fun _ => true,rfl,rfl,.inr ⟨.inl rfl,fun _ _ => rfl⟩,_,one,fun n _ => ⟨fun _ a b => absurd ⟨a,b⟩ on,fun _ => rfl⟩⟩
    · rename_i t some_
      split at some_
      · cases some_
      · cases some_
        obtain ⟨as,two,ok⟩ := bind_ok.mp ok
        cases ok
        exact ⟨two,fun _ => true,rfl,rfl,.inr ⟨.inr ⟨first,one,rfl⟩,fun _ _ => rfl⟩,_,one,fun n _ => ⟨fun _ a b => absurd ⟨a,b⟩ on,fun _ => rfl⟩⟩

namespace Trimmed
variable {inputs : List Input} {fate last : Fate} {index : HashMap String Nat} {stays : Nat → Bool}

/-- Without a library that goes away, everything stays but for names that a library takes over. -/
theorem same (h : (last = fate ∨ ∃ first, gather fate index = .ok first ∧ last.link.source = fate.link.source.lend (fate.lent first))) :
    last.link.source.files = fate.link.source.files ∧ last.link.source.names = fate.link.source.names ∧ last.link.source.index = fate.link.source.index ∧
      last.link.source.libraries = fate.link.source.libraries ∧ last.link.source.outside = fate.link.source.outside ∧
      ∀ (k : Nat) (g : Global), last.link.source.globals[k]? = some g → fate.link.source.globals[k]? = some g ∨
        ∃ first p l i, gather fate index = .ok first ∧ fate.link.source.globals[k]? = some p ∧ fate.Lends first k l i ∧ g = {p with owner := .shared l i} := by
  rcases h with rfl | ⟨first,one,eq⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => .inl⟩
  · obtain ⟨a,b,c,d,e,_,_,_,f⟩ := Resolved.lend_exact (fate.lent first) fate.link.source
    rw [eq]
    exact ⟨a,b,c,d,e,fun k g at_ => (f k g at_).imp id fun ⟨p,l,i,hp,mem,same⟩ => ⟨first,p,l,i,one,hp,lent_exact mem,same⟩⟩

/-- The libraries keep their order. -/
theorem libraries (h : Trimmed inputs fate last index stays) :
    last.link.source.libraries.toList = ((List.range fate.link.source.libraries.size).filter stays).map (fate.link.source.libraries[·]!) := by
  rcases h.source with ⟨_,_,eq⟩ | ⟨kept,all⟩
  · rw [eq]; simp [Resolved.release]
  · rw [(same kept).2.2.2.1,List.filter_eq_self.mpr fun n hn => all n (List.mem_range.mp hn)]
    apply List.ext_getElem?
    intro i
    by_cases lt : i < fate.link.source.libraries.size
    · simp [lt]
    · simp [lt]

theorem files (h : Trimmed inputs fate last index stays) : last.link.source.files = fate.link.source.files := by
  rcases h.source with ⟨_,_,eq⟩ | ⟨kept,_⟩
  · rw [eq]; rfl
  · exact (same kept).1

/-- A name keeps its definition unless a library had it. A library that goes away leaves the name undefined, just as
a section whose limits it stands for. Tentative storage can also give way to a library's variable (`Fate.Lends`). -/
theorem globals (h : Trimmed inputs fate last index stays) {k : Nat} {g : Global} (at_ : last.link.source.globals[k]? = some g) :
    ∃ p, fate.link.source.globals[k]? = some p ∧ g = {p with owner := g.owner} ∧
      ((g.owner = p.owner ∨ ∃ first l i, gather fate index = .ok first ∧ fate.Lends first k l i ∧ g.owner = .shared l i) ∨ (∃ moves, p.owner = .layout moves ∧ g.owner = .undefined ∧ (Live.Graph.bounds p.name).isSome = true) ∨ ∃ n s, p.owner = .shared n s ∧
        ((stays n = false ∧ g.owner = .undefined) ∨ (stays n = true ∧ g.owner = .shared ((List.range n).filter stays).length s))) := by
  rcases h.source with ⟨gone,limits,eq⟩ | ⟨kept,_⟩
  · rw [eq] at at_
    simp only [Resolved.release,Array.getElem?_map,Option.map_eq_some_iff] at at_
    obtain ⟨p,hp,rfl⟩ := at_
    refine ⟨p,hp,?_⟩
    split
    · rename_i n s own
      refine ⟨rfl,.inr (.inr ⟨n,s,own,?_⟩)⟩
      cases on : stays n <;> simp
    · rename_i moves own
      refine ⟨rfl,?_⟩
      cases on : gone p.name
      · exact .inl (.inl (by simp [own]))
      · exact .inr (.inl ⟨moves,own,by simp,limits _ on⟩)
    · exact ⟨rfl,.inl (.inl rfl)⟩
  · rcases (same kept).2.2.2.2.2 k g at_ with at_ | ⟨first,p,l,i,one,hp,lent,rfl⟩
    · exact ⟨g,at_,rfl,.inl (.inl rfl)⟩
    · exact ⟨p,hp,rfl,.inl (.inr ⟨first,l,i,one,lent,rfl⟩)⟩

/-- A library that goes away still counts for exports. -/
theorem outside (h : Trimmed inputs fate last index stays) (lib : SharedFile) :
    lib ∈ last.link.source.libraries ∨ lib ∈ last.link.source.outside ↔ lib ∈ fate.link.source.libraries ∨ lib ∈ fate.link.source.outside := by
  rcases h.source with ⟨_,_,eq⟩ | ⟨kept,_⟩
  · have all : lib ∈ fate.link.source.libraries ↔ ∃ n < fate.link.source.libraries.size, fate.link.source.libraries[n]! = lib := by
      constructor
      · intro mem
        obtain ⟨n,lt,rfl⟩ := Array.mem_iff_getElem.mp mem
        exact ⟨n,lt,by simp [lt]⟩
      · rintro ⟨n,lt,rfl⟩
        simp [lt]
    rw [eq,all]
    simp only [Resolved.release,List.mem_toArray,List.mem_append,List.mem_map,List.mem_filter,List.mem_range,Bool.not_eq_true']
    constructor
    · rintro (⟨n,⟨lt,_⟩,e⟩ | a | ⟨n,⟨lt,_⟩,e⟩)
      · exact .inl ⟨n,lt,e⟩
      · exact .inr a
      · exact .inl ⟨n,lt,e⟩
    · rintro (⟨n,lt,e⟩ | a)
      · cases s : stays n with
        | true => exact .inl ⟨n,⟨lt,s⟩,e⟩
        | false => exact .inr (.inr ⟨n,⟨lt,s⟩,e⟩)
      · exact .inr (.inl a)
  · rw [(same kept).2.2.2.1,(same kept).2.2.2.2.1]

end Trimmed

/-- The steps of a successful link. -/
theorem prepare_steps {o : Options} {inputs : List Input} {x : Image} (ok : prepare o inputs = .ok x) :
    ∃ fate index last atoms stays, settleNames o inputs = .ok (fate,index) ∧ Trimmed inputs fate last index stays ∧ gather last index = .ok atoms ∧
      x.plan.options = last.options ∧ x.plan.link = last.link ∧ x.plan.atoms = atoms.toArray := by
  unfold prepare at ok
  obtain ⟨⟨fate,index⟩,one,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨last,atoms⟩,two,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨p,three,ok⟩ := bind_ok.mp ok
  obtain ⟨y,four,ok⟩ := bind_ok.mp ok
  have same : y = x := by
    dsimp only at ok
    split at ok
    · split at ok
      · cases ok
      · cases ok; rfl
    · cases ok; rfl
  subst same
  obtain ⟨a,b,c⟩ := Plan.scan_same three
  rw [Image.build_plan four]
  obtain ⟨final,stays,trimmed⟩ := trim_exact two
  exact ⟨fate,index,last,atoms,stays,one,trimmed,final,a,b,c⟩

/-! ## Sections -/

/-- `b` is the section `a` with its bytes and relocations fitted to the output. -/
structure Fitted (a b : Atom) : Prop where
  file : b.file = a.file
  index : b.data.index = a.data.index
  name : b.data.name = a.data.name
  flags : b.data.flags = a.data.flags
  align : b.data.align = a.data.align
  size : b.data.size = a.data.size
  zero : a.data.zero = true → b.data.zero = true

theorem edit_fitted {o : Options} {l : Linkage} {a b : Atom} (ok : edit o l a = .ok b) : Fitted a b := by
  unfold edit at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,id⟩

theorem adapt_fitted {x : Fate} {a b : Atom} (ok : x.adapt a = .ok b) : Fitted a b := by
  unfold Fate.adapt at ok
  extract_lets c files at ok
  split at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  · split at ok <;> cases ok <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,id⟩

theorem Fitted.trans {a b c : Atom} (x : Fitted a b) (y : Fitted b c) : Fitted a c :=
  ⟨y.file.trans x.file,y.index.trans x.index,y.name.trans x.name,y.flags.trans x.flags,y.align.trans x.align,y.size.trans x.size,y.zero ∘ x.zero⟩

private theorem mapM_pairs {α β : Type} {f : α → Result β} {xs : List α} {ys : List β} {r : α → β → Prop} (each : ∀ x y, f x = .ok y → r x y) (ok : xs.mapM f = .ok ys) :
    Pairs r xs ys := by
  induction xs generalizing ys with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,one,ok⟩ := bind_ok.mp ok
    obtain ⟨zs,more,ok⟩ := bind_ok.mp ok
    cases ok
    exact .cons (each _ _ one) (ih more)

private theorem _root_.SystemLink.Choosing.Pairs.all {as bs cs : List Atom} (h : Pairs Fitted as bs) (k : Pairs Fitted bs cs) : Pairs Fitted as cs := by
  induction h generalizing cs with
  | nil => cases k; exact .nil
  | cons a _ ih => cases k with | cons b k => exact .cons (a.trans b) (ih k)

/-- The chosen sections are those that collection keeps, in the same order, and nothing else from the inputs. -/
theorem gather_sections {fate : Fate} {index : HashMap String Nat} {atoms : List Atom} (ok : gather fate index = .ok atoms) :
    ∃ out, Pairs Fitted (out.map (·.2)) atoms ∧ Live.Selection fate.link
      (fun f n => fate.options.gc = true → Live.Kept fate.link true (fate.kept index) fate.keeps f n) out := by
  unfold gather at ok
  obtain ⟨as,sel,ok⟩ := bind_ok.mp ok
  obtain ⟨bs,ad,ed⟩ := bind_ok.mp ok
  obtain ⟨out,list,sound⟩ := Live.select_exact sel
  have one : Pairs Fitted as.toList bs := mapM_pairs (fun _ _ => adapt_fitted) ad
  have two : Pairs Fitted bs atoms := mapM_pairs (fun _ _ => edit_fitted) ed
  exact ⟨out,by rw [← list]; exact one.all two,sound⟩

/-- The image has a section for each one that collection keeps, in the same
order, and nothing else from the inputs. -/
theorem prepare_sections {o : Options} {inputs : List Input} {x : Image} (ok : prepare o inputs = .ok x) :
    ∃ kept pinned out, Pairs Fitted (out.map (·.2)) x.plan.atoms.toList ∧
      Live.Selection x.plan.link (fun f n => x.plan.options.gc = true → Live.Kept x.plan.link true kept pinned f n) out ∧
      ∀ k ∈ exported x.plan.options x.plan.link, k ∈ kept := by
  obtain ⟨_,index,fate,atoms,_,_,_,two,a,b,c⟩ := prepare_steps ok
  obtain ⟨out,pairs,sound⟩ := gather_sections two
  refine ⟨fate.kept index,fate.keeps,out,by rw [c]; exact pairs,by rw [a,b]; exact sound,fun k hk => ?_⟩
  rw [a,b] at hk
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hk))

/-! ## Names -/

/-- What the options and a script can do to a name after the files are chosen:
give it a value of the layout, define it if it is one of `defs`, hide it, or do
without a definition of one of those that `spare` allows. -/
structure Changed (lazy : Bool) (defs : List String) (spare : String → Prop) (g h : Global) : Prop where
  name : h.name = g.name
  owner : (h.owner = g.owner ∧ h.weak = g.weak) ∨ (∃ moves, h.owner = .layout moves) ∨ g.name ∈ defs ∨
    -- LLD leaves a name without the library that it bound it to.
    lazy = true ∧ h.strong = false ∧ h.owner = .undefined ∧ ∃ n s, g.owner = .shared n s
  strong : h.strong = true → g.strong = true
  lost : g.strong = true → h.strong = true ∨ spare g.name
  excused : h.excused = true → g.excused = true ∨ spare g.name
  /-- Only a version script hides a definition, apart from the names of the layout. -/
  visible : h.visibility = g.visibility ∨ h.visibility = strict g.visibility 2 ∨ (∃ moves, h.owner = .layout moves) ∨ g.name ∈ defs

/-- The index finds rows with the name. -/
def Resolved.Indexed (r : Resolved) : Prop :=
  ∀ (n : String) (k : Nat), r.index[n]? = some k → ∃ g, r.globals[k]? = some g ∧ g.name = n

structure Revised (lazy : Bool) (defs : List String) (spare : String → Prop) (r t : Resolved) : Prop where
  libraries : t.libraries = r.libraries
  index : r.Indexed → t.Indexed
  keeps : ∀ n : String, (r.index[n]?).isSome = true → (t.index[n]?).isSome = true
  globals : ∀ (k : Nat) (h : Global), t.globals[k]? = some h →
    (∃ g, r.globals[k]? = some g ∧ Changed lazy defs spare g h) ∨ (h.name ∈ defs ∧ h.strong = false ∧ (h.excused = true → spare h.name))

theorem Changed.refl {lazy : Bool} {defs : List String} {spare : String → Prop} (g : Global) : Changed lazy defs spare g g :=
  ⟨rfl,.inl ⟨rfl,rfl⟩,id,.inl,.inl,.inl rfl⟩

private theorem strict_twice (v : Nat) : strict (strict v 2) 2 = strict v 2 := by
  unfold strict
  by_cases z : v = 0
  · simp [z]
  · simp [z]

theorem Changed.trans {lazy : Bool} {defs : List String} {spare : String → Prop} {a b c : Global} (x : Changed lazy defs spare a b) (y : Changed lazy defs spare b c) :
    Changed lazy defs spare a c := by
  refine ⟨y.name.trans x.name,?_,x.strong ∘ y.strong,fun h => ?_,fun h => ?_,?_⟩
  · rcases y.owner with ⟨p,q⟩ | p | p | ⟨on,weak,p,n,s,q⟩
    · rcases x.owner with ⟨u,v⟩ | ⟨m,u⟩ | u | ⟨on,weak,u,own⟩
      · exact .inl ⟨p.trans u,q.trans v⟩
      · exact .inr (.inl ⟨m,p.trans u⟩)
      · exact .inr (.inr (.inl u))
      · refine .inr (.inr (.inr ⟨on,?_,p.trans u,own⟩))
        cases hs : c.strong with
        | false => rfl
        | true => have := y.strong hs; rw [weak] at this; cases this
    · exact .inr (.inl p)
    · exact .inr (.inr (.inl (x.name ▸ p)))
    · rcases x.owner with ⟨u,_⟩ | ⟨m,u⟩ | u | ⟨_,_,u,_⟩
      · exact .inr (.inr (.inr ⟨on,weak,p,n,s,u.symm.trans q⟩))
      · rw [q] at u; cases u
      · exact .inr (.inr (.inl u))
      · rw [q] at u; cases u
  · rcases x.lost h with h | h
    · exact (y.lost h).imp id (x.name ▸ ·)
    · exact .inr h
  · rcases y.excused h with h | h
    · exact x.excused h
    · exact .inr (x.name ▸ h)
  · rcases y.visible with v | v | v | v
    · rcases x.visible with u | u | ⟨m,u⟩ | u
      · exact .inl (v.trans u)
      · exact .inr (.inl (v.trans u))
      · rcases y.owner with ⟨p,_⟩ | p | p | ⟨_,_,_,_,_,q⟩
        · exact .inr (.inr (.inl ⟨m,p.trans u⟩))
        · exact .inr (.inr (.inl p))
        · exact .inr (.inr (.inr (x.name ▸ p)))
        · rw [q] at u; cases u
      · exact .inr (.inr (.inr u))
    · rcases x.visible with u | u | ⟨m,u⟩ | u
      · exact .inr (.inl (by rw [v,u]))
      · exact .inr (.inl (by rw [v,u,strict_twice]))
      · rcases y.owner with ⟨p,_⟩ | p | p | ⟨_,_,_,_,_,q⟩
        · exact .inr (.inr (.inl ⟨m,p.trans u⟩))
        · exact .inr (.inr (.inl p))
        · exact .inr (.inr (.inr (x.name ▸ p)))
        · rw [q] at u; cases u
      · exact .inr (.inr (.inr u))
    · exact .inr (.inr (.inl v))
    · exact .inr (.inr (.inr (x.name ▸ v)))

theorem Revised.refl {lazy : Bool} {defs : List String} {spare : String → Prop} (r : Resolved) : Revised lazy defs spare r r :=
  ⟨rfl,id,fun _ => id,fun _ h e => .inl ⟨h,e,.refl h⟩⟩

theorem Revised.trans {lazy : Bool} {defs : List String} {spare : String → Prop} {a b c : Resolved} (x : Revised lazy defs spare a b) (y : Revised lazy defs spare b c) :
    Revised lazy defs spare a c := by
  refine ⟨y.libraries.trans x.libraries,y.index ∘ x.index,fun n => y.keeps n ∘ x.keeps n,fun k h e => ?_⟩
  rcases y.globals k h e with ⟨g,eg,cg⟩ | new
  · rcases x.globals k g eg with ⟨f,ef,cf⟩ | ⟨n,weak⟩
    · exact .inl ⟨f,ef,cf.trans cg⟩
    · refine .inr ⟨cg.name ▸ n,?_,fun e => (cg.excused e).elim (fun e => cg.name ▸ weak.2 e) (cg.name ▸ ·)⟩
      cases hs : h.strong with
      | false => rfl
      | true => have := cg.strong hs; rw [weak.1] at this; cases this
  · exact .inr new

namespace Resolved
variable {lazy : Bool} {defs : List String} {spare : String → Prop} {r t : Resolved}

/-- A change to one row. -/
theorem modify_revised (k : Nat) (f : Global → Global) (ok : ∀ g, r.globals[k]? = some g → Changed lazy defs spare g (f g)) :
    Revised lazy defs spare r {r with globals := r.globals.modify k f} := by
  refine ⟨rfl,fun exact_ n j hj => ?_,fun _ => id,fun j h e => .inl ?_⟩
  · obtain ⟨g,eg,name⟩ := exact_ n j hj
    simp only [Array.getElem?_modify]
    split
    · rename_i eq; subst eq; exact ⟨_,by rw [eg]; rfl,(ok g eg).name.trans name⟩
    · exact ⟨g,eg,name⟩
  simp only [Array.getElem?_modify] at e
  split at e
  · rename_i eq; subst eq
    obtain ⟨g,eg,rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨g,eg,ok g eg⟩
  · exact ⟨h,e,.refl h⟩

/-- A change to every row. -/
theorem map_revised (f : Global → Global) (ok : ∀ g, Changed lazy defs spare g (f g)) :
    Revised lazy defs spare r {r with globals := r.globals.map f} := by
  refine ⟨rfl,fun exact_ n j hj => ?_,fun _ => id,fun j h e => .inl ?_⟩
  · obtain ⟨g,eg,name⟩ := exact_ n j hj
    exact ⟨f g,by simp [eg],(ok g).name.trans name⟩
  simp only [Array.getElem?_map] at e
  obtain ⟨g,eg,rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨g,eg,ok g⟩

theorem script_revised (r : Resolved) (s : Scripted.Source) (d : List String) (lld : Bool) : Revised lazy defs spare r (r.script s d lld).1 := by
  unfold script
  simp only [Id.run_bind,Id.run_pure]
  refine CoreLink.loop_run (P := fun _ (t : Resolved) => Revised lazy defs spare r t) (.refl r) fun _ x _ t _ h => ?_
  split
  · exact ⟨_,rfl,h.trans (modify_revised _ _ fun g _ => ⟨rfl,.inr (.inl ⟨_,rfl⟩),id,.inl,.inl,.inr (.inr (.inl ⟨_,rfl⟩))⟩)⟩
  · exact ⟨_,rfl,h⟩

theorem reserve_changed (names : List (String × Nat)) (sections : HashSet String) (g : Global) : Changed lazy defs spare g (reserve names sections g) := by
  unfold reserve
  repeat' split
  all_goals first
    | exact .refl g
    | exact ⟨rfl,.inr (.inl ⟨_,rfl⟩),id,.inl,.inl,.inr (.inr (.inl ⟨_,rfl⟩))⟩

theorem settle_changed (names : HashSet String) (g : Global) : Changed lazy defs spare g (settle names g) := by
  unfold settle
  split
  · exact .refl g
  split
  · exact ⟨rfl,.inl ⟨rfl,rfl⟩,id,.inl,.inl,.inr (.inl rfl)⟩
  · by_cases h : g.strong = true
    · exact ⟨rfl,.inl ⟨by simp [h],rfl⟩,id,.inl,.inl,.inr (.inl rfl)⟩
    · exact ⟨rfl,.inr (.inl ⟨false,by simp [h]⟩),id,.inl,.inl,.inr (.inl rfl)⟩
  · exact .refl g

theorem overwrite_changed (o : Options) (g : Global) : Changed lazy defs spare g (overwrite o g) := by
  unfold overwrite
  split
  · exact ⟨rfl,.inr (.inl ⟨_,rfl⟩),id,.inl,.inl,.inr (.inr (.inl ⟨_,rfl⟩))⟩
  · exact .refl g

theorem finish_revised (q : Request) (r : Resolved) : Revised lazy defs spare r (q.finish r).1 := by
  unfold Request.finish
  dsimp only
  cases q.source with
  | none => exact map_revised _ fun g => reserve_changed _ _ g
  | some s =>
    simp only [Id.run_bind,Id.run_pure]
    have first := fun sections => (script_revised (lazy := lazy) (defs := defs) (spare := spare) r s q.defined q.lld).trans
      (map_revised _ fun g => reserve_changed q.boundaries sections g)
    split
    · exact first _
    · exact (first _).trans (map_revised _ fun g => settle_changed _ g)

theorem numbered_revised {n : String} (listed : n ∈ defs) (exact_ : r.Indexed) :
    Revised lazy defs spare r (r.numbered n).1 ∧ ∃ g, (r.numbered n).1.globals[(r.numbered n).2]? = some g ∧ g.name = n := by
  unfold numbered
  split
  · rename_i k h; exact ⟨.refl r,exact_ n k h⟩
  · refine ⟨⟨rfl,fun _ m j hj => ?_,fun m has => by simp only [HashMap.getElem?_insert]; split <;> simp_all,fun j h e => ?_⟩,{name := n},by simp,rfl⟩
    · simp only [HashMap.getElem?_insert] at hj
      split at hj
      · rename_i e; cases hj; exact ⟨{name := n},by simp,by simpa using e⟩
      · obtain ⟨g,eg,name⟩ := exact_ m j hj
        have := (Array.getElem?_eq_some_iff.mp eg).1
        exact ⟨g,by simp only [Array.getElem?_push]; rw [ite_eq_right (by omega)]; exact eg,name⟩
    · simp only [Array.getElem?_push] at e
      split at e
      · cases e; exact .inr ⟨listed,rfl,by simp⟩
      · exact .inl ⟨h,e,.refl h⟩

theorem assign_revised {d : Definition} {lld : Bool} (listed : d.name ∈ defs) (exact_ : r.Indexed) (ok : assign lld r d = .ok t) : Revised lazy defs spare r t := by
  obtain ⟨first,g,eg,name⟩ := numbered_revised (lazy := lazy) (spare := spare) listed exact_
  unfold assign at ok
  dsimp only at ok
  obtain ⟨⟨file,row⟩,_,ok⟩ := bind_ok.mp ok
  dsimp only at ok
  generalize r.numbered d.name = p at first eg ok
  have change : ∀ (n v : Nat) (u : Resolved), u.libraries = p.1.libraries → u.index = p.1.index →
      u.globals = p.1.globals.modify p.2 (fun g => {g with owner := .regular file n, weak := false, regular := true, visibility := strict g.visibility v}) → Revised lazy defs spare p.1 u := by
    intro n v u a b c
    have one := modify_revised (r := p.1) (lazy := lazy) (defs := defs) (spare := spare) p.2
      (fun g => {g with owner := .regular file n, weak := false, regular := true, visibility := strict g.visibility v}) fun h eh => by
        rw [eg] at eh; cases eh; exact ⟨rfl,.inr (.inr (.inl (name ▸ listed))),id,.inl,.inl,.inr (.inr (.inr (name ▸ listed)))⟩
    refine ⟨a,fun e n k => ?_,fun n => by rw [b]; exact id,fun k h e => ?_⟩
    · rw [b,c]; exact one.index e n k
    · rw [c] at e; exact one.globals k h e
  cases ok
  have same : (p.1.housed file).libraries = p.1.libraries ∧ (p.1.housed file).index = p.1.index ∧ (p.1.housed file).globals = p.1.globals := by
    unfold housed; split <;> exact ⟨rfl,rfl,rfl⟩
  exact first.trans (change ((p.1.housed file).files[file]!).symbols.size row.visibility _ same.1 same.2.1 (by rw [← same.2.2]; rfl))

theorem adjust_revised {o : Options} (listed : ∀ d ∈ o.definitions, d.name ∈ defs)
    (spares : ∀ n, o.tolerant = true ∨ n ∈ o.ignored → spare n) (exact_ : r.Indexed) (ok : r.adjust o = .ok t) : Revised lazy defs spare r t := by
  unfold adjust at ok
  obtain ⟨u,all,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  have first : ∀ (ds : List Definition) (r : Resolved), r.Indexed → (∀ d ∈ ds, d.name ∈ defs) → ds.foldlM (assign o.lazy) r = .ok u → Revised lazy defs spare r u := by
    intro ds
    induction ds with
    | nil => intro r _ _ ok; cases ok; exact .refl _
    | cons d ds ih =>
      intro r exact_ listed ok
      rw [List.foldlM_cons] at ok
      obtain ⟨v,one,ok⟩ := bind_ok.mp ok
      have head := assign_revised (lazy := lazy) (spare := spare) (listed d List.mem_cons_self) exact_ one
      exact head.trans (ih v (head.index exact_) (fun e h => listed e (List.mem_cons_of_mem _ h)) ok)
  refine (first _ r exact_ listed all).trans (map_revised _ fun g => ?_)
  split
  · rename_i c
    simp only [Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem] at c
    exact ⟨rfl,.inl ⟨rfl,rfl⟩,(by simp),fun _ => .inr (spares _ c.1.2),fun _ => .inr (spares _ c.1.2),.inl rfl⟩
  · exact overwrite_changed o g

theorem forgo_changed (on : lazy = true) (places : HashMap String Nat) (libraries : Array SharedFile) (g : Global) :
    Changed lazy defs spare g (forgo places libraries g) := by
  unfold forgo
  split
  · rename_i n s own
    split
    · rename_i lost
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at lost
      exact ⟨rfl,.inr (.inr (.inr ⟨on,lost.1.2,rfl,n,s,own⟩)),id,.inl,.inl,.inl rfl⟩
    · exact .refl g
  · exact .refl g

/-- In GNU mode, no name is lost with a library. -/
theorem beside_gnu (r : Resolved) {lld : Bool} (gnu : lld = false) (inputs : List Input) : r.beside lld inputs = {r with outside := r.around lld inputs} := by
  subst gnu; rfl

theorem beside_revised (r : Resolved) (lld : Bool) (inputs : List Input) : Revised lld defs spare r (r.beside lld inputs) := by
  cases lld with
  | false => exact ⟨rfl,id,fun _ => id,fun _ h e => .inl ⟨h,e,.refl h⟩⟩
  | true =>
    have := map_revised (r := r) (lazy := true) (defs := defs) (spare := spare) (forgo (passed (r.around true inputs)) r.libraries) (forgo_changed rfl _ _)
    exact ⟨this.libraries,this.index,this.keeps,this.globals⟩

theorem localize_revised {o : Options} (ok : r.localize o = .ok t) : Revised lazy defs spare r t := by
  unfold localize at ok
  dsimp only at ok
  split at ok
  · cases ok; exact .refl r
  have last : ∀ (f : Global → Global), (∀ g, ∃ v, (v = g.visibility ∨ v = strict g.visibility 2) ∧ f g = {g with visibility := v}) → Revised lazy defs spare r {r with globals := r.globals.map f} :=
    fun f h => map_revised f fun g => by obtain ⟨v,kept,e⟩ := h g; rw [e]; exact ⟨rfl,.inl ⟨rfl,rfl⟩,id,.inl,.inl,kept.imp id .inl⟩
  have rows : ∀ g : Global, ∀ (a b : Bool), ∃ w, (w = g.visibility ∨ w = strict g.visibility 2) ∧ (if a then g else if b then {g with visibility := strict g.visibility 2} else g) = {g with visibility := w} := by
    intro g a b
    cases a <;> cases b <;> first | exact ⟨_,.inl rfl,rfl⟩ | exact ⟨_,.inr rfl,rfl⟩
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    exact last _ fun g => rows g _ _
  · cases ok
    exact last _ fun g => rows g _ _

end Resolved

/-! ## Storage for tentative definitions -/

/-- The new file of `allocate`: a section and a symbol for each name `k` that
only has tentative definitions. -/
structure Stored (r t : Resolved) : Prop where
  libraries : t.libraries = r.libraries
  outside : t.outside = r.outside
  index : t.index = r.index
  files : ∀ f < r.files.size, t.files[f]? = r.files[f]?
  size : t.globals.size = r.globals.size
  data : ∀ x, t.files[r.files.size]? = some x → ∀ c ∈ x.sections, c.code = false
  same : ∀ (k : Nat) (g : Global), r.globals[k]? = some g → (∀ n a, g.owner ≠ .common n a) → t.globals[k]? = some g
  own : ∀ (k : Nat) (g : Global) (n a : Nat), r.globals[k]? = some g → g.owner = .common n a → ∃ i,
    t.globals[k]? = some {g with owner := .regular r.files.size i} ∧
    ((t.files[r.files.size]!).symbols[i]!) = ⟨g.name,1,1,0,.inside i,0,n,0⟩ ∧
    ∃ owner, (t.files[r.files.size]!).sections[i]? = some ⟨i,".bss",8,3,a,n,0,owner,.empty,#[]⟩

namespace Linkage

private structure Building (r : Resolved) (j : Nat) (ss : Array Contribution) (ys : Array InputSymbol) (gs : Array Global) : Prop where
  sizes : ss.size = ys.size ∧ 1 ≤ ss.size ∧ gs.size = r.globals.size
  data : ∀ c ∈ ss, c.code = false
  rest : ∀ k, j ≤ k → gs[k]? = r.globals[k]?
  same : ∀ (k : Nat) (g : Global), r.globals[k]? = some g → (∀ n a, g.owner ≠ .common n a) → gs[k]? = some g
  own : ∀ (k : Nat) (g : Global) (n a : Nat), k < j → r.globals[k]? = some g → g.owner = .common n a → ∃ i, 1 ≤ i ∧
    gs[k]? = some {g with owner := .regular r.files.size i} ∧ ys[i]? = some ⟨g.name,1,1,0,.inside i,0,n,0⟩ ∧
    ∃ owner, ss[i]? = some ⟨i,".bss",8,3,a,n,0,owner,.empty,#[]⟩

/-- The file with storage comes behind all others. -/
theorem allocate_storage (r : Resolved) : (allocate r).storage = r.storage ∨ (allocate r).storage = some r.files.size := by
  unfold allocate
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Id.run_bind,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  generalize (forIn (m := Id) (List.range' 0 r.globals.size) _ _).run = p
  split
  · exact .inl rfl
  · exact .inr rfl

theorem allocate_stored (r : Resolved) : Stored r (allocate r) := by
  unfold allocate
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Id.run_bind,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  generalize hp : (forIn (m := Id) (List.range' 0 r.globals.size) _ _).run = p
  have built : Building r r.globals.size p.1 p.2.1 p.2.2.2 := by
    suffices h : Building r (List.range' 0 r.globals.size).length p.1 p.2.1 p.2.2.2 by simpa using h
    rw [← hp]
    apply CoreLink.loop_run (P := fun is (p : Array Contribution × Array InputSymbol × Array (Option Nat) × Array Global) =>
        Building r is.length p.1 p.2.1 p.2.2.2)
    · exact ⟨⟨rfl,by simp,rfl⟩,by simp [Contribution.code],fun _ _ => rfl,fun _ _ h _ => h,fun _ _ _ _ h => by simp at h⟩
    intro before k after p split ⟨sizes,data,rest,same,own⟩
    have here : k = before.length := by
      have lt : before.length < r.globals.size := by
        have := congrArg List.length split
        simp only [List.length_range',List.length_append,List.length_cons] at this
        omega
      have at_ : (List.range' 0 r.globals.size)[before.length]? = some k := by simp [split]
      rw [List.getElem?_range' lt] at at_
      simp only [Option.some.injEq] at at_
      omega
    subst here
    have inside : before.length < r.globals.size := by
      have := congrArg List.length split
      simp only [List.length_range',List.length_append,List.length_cons] at this
      omega
    have row : r.globals[before.length]? = some r.globals[before.length]! := by simp [getElem!_pos,inside]
    cases ho : (r.globals[before.length]!).owner with
    | common n a =>
      refine ⟨_,rfl,?_⟩
      rw [List.length_append,List.length_singleton]
      refine ⟨⟨by simp [sizes.1],by simp,by simp [sizes.2.2]⟩,fun c hc => (Array.mem_push.mp hc).elim (data c) (fun e => by rw [e]; simp [Contribution.code]),fun k lt => ?_,fun k g hk no => ?_,fun k g n' a' lt hk eq => ?_⟩
      · simp only [Array.getElem?_modify]
        rw [ite_eq_right (by omega)]; exact rest k (by omega)
      · simp only [Array.getElem?_modify]
        rw [ite_eq_right (fun e => by subst e; rw [row] at hk; cases hk; exact no _ _ ho)]; exact same k g hk no
      · by_cases last : k = before.length
        · subst last
          rw [row] at hk; cases hk
          rw [ho] at eq; cases eq
          refine ⟨p.1.size,sizes.2.1,?_,?_,r.files.findIdx (fun f => f.symbols.any fun s =>
            s.location == .common && s.size == n && s.name == (r.globals[before.length]!).name),?_⟩
          · simp only [Array.getElem?_modify,ite_true,rest _ (Nat.le_refl _)]
            rw [row]; rfl
          · simp only [sizes.1]; simp
          · simp only [Array.getElem?_push,ite_true]
        · obtain ⟨i,pos,x,y,w,z⟩ := own k g n' a' (by omega) hk eq
          have l1 := (Array.getElem?_eq_some_iff.mp y).1
          have l2 := (Array.getElem?_eq_some_iff.mp z).1
          refine ⟨i,pos,?_,?_,w,?_⟩
          · simp only [Array.getElem?_modify]; rw [ite_eq_right (by omega)]; exact x
          · simp only [Array.getElem?_push]; rw [ite_eq_right (by omega)]; exact y
          · simp only [Array.getElem?_push]; rw [ite_eq_right (by omega)]; exact z
    | _ =>
      refine ⟨p,rfl,?_⟩
      rw [List.length_append,List.length_singleton]
      refine ⟨sizes,data,fun k lt => rest k (by omega),same,fun k g n' a' lt hk eq => ?_⟩
      by_cases last : k = before.length
      · subst last; rw [row] at hk; cases hk; rw [ho] at eq; cases eq
      · exact own k g n' a' (by omega) hk eq
  clear hp
  obtain ⟨sizes,data,_,same,own⟩ := built
  have lt : ∀ {k : Nat} {g : Global}, r.globals[k]? = some g → k < r.globals.size := fun h => (Array.getElem?_eq_some_iff.mp h).1
  split
  · rename_i one
    simp only [beq_iff_eq] at one
    refine ⟨rfl,rfl,rfl,fun _ _ => rfl,rfl,fun x hx => by simp at hx,fun _ _ h _ => h,fun k g n a h eq => ?_⟩
    obtain ⟨i,pos,_,_,w,z⟩ := own k g n a (lt h) h eq
    have := (Array.getElem?_eq_some_iff.mp z).1
    omega
  · refine ⟨rfl,rfl,rfl,fun f h => ?_,sizes.2.2,fun x hx => by
        change (r.files.push _)[r.files.size]? = some x at hx
        rw [Array.getElem?_push,ite_eq_left rfl] at hx; cases hx; exact data,same,fun k g n a h eq => ?_⟩
    · change (r.files.push _)[f]? = _
      rw [Array.getElem?_push,ite_eq_right (by omega)]
    · obtain ⟨i,_,x,y,w,z⟩ := own k g n a (lt h) h eq
      refine ⟨i,x,?_,w,?_⟩
      · change ((r.files.push _)[r.files.size]!).symbols[i]! = _
        rw [getElem!_def] ; simp [y]
      · change ((r.files.push _)[r.files.size]!).sections[i]? = _
        simpa using z

theorem make_source (r : Resolved) : (make r).source = allocate r := rfl

end Linkage

/-! ## The rest of the way -/

/-- The names and libraries stay, and so does each file without code. -/
structure Carried (r t : Resolved) : Prop where
  libraries : t.libraries = r.libraries
  outside : t.outside = r.outside
  index : t.index = r.index
  globals : t.globals = r.globals
  files : ∀ (f : Nat) (x : ObjectFile), r.files[f]? = some x → (∀ c ∈ x.sections, c.code = false) →
    ∃ y, t.files[f]? = some y ∧ y.sections = x.sections ∧ y.symbols = x.symbols

theorem Carried.refl (r : Resolved) : Carried r r := ⟨rfl,rfl,rfl,rfl,fun _ x h _ => ⟨x,h,rfl,rfl⟩⟩

theorem Carried.trans {a b c : Resolved} (x : Carried a b) (y : Carried b c) : Carried a c := by
  refine ⟨y.libraries.trans x.libraries,y.outside.trans x.outside,y.index.trans x.index,y.globals.trans x.globals,fun f z h data => ?_⟩
  obtain ⟨u,hu,s1,s2⟩ := x.files f z h data
  obtain ⟨v,hv,t1,t2⟩ := y.files f u hu (by rw [s1]; exact data)
  exact ⟨v,hv,t1.trans s1,t2.trans s2⟩

namespace Thunk

private theorem file_quiet (p : Plan) (near : Bool) (f : Nat) (data : ∀ c ∈ (p.link.source.files[f]!).sections, c.code = false) :
    (file p near f).2 = 0 := by
  unfold file
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Id.run_bind,Id.run_pure]
  generalize hp : (forIn (m := Id) (List.range' 0 _) _ _).run = r
  suffices h : r.2.2.1 = (p.link.source.files[f]!).symbols by simp [h]
  rw [← hp]
  apply CoreLink.loop_run (P := fun _ (r : Array Contribution × Array Contribution × Array InputSymbol × _) => r.2.2.1 = (p.link.source.files[f]!).symbols)
  · rfl
  · intro before i after r split h
    have lt : i < (p.link.source.files[f]!).sections.size := by
      have : i ∈ List.range' 0 (((p.link.source.files[f]!).sections.size-0+1-1)/1) := by rw [split]; simp
      simpa using this
    have quiet : ((p.link.source.files[f]!).sections[i]!).code = false := data _ (by rw [getElem!_pos _ i lt]; exact Array.getElem_mem lt)
    exact ⟨r,by simp [quiet],h⟩

/-- Extra code goes behind the code that needs it. -/
theorem add_carried (o : Options) (l : Linkage) (free : ∀ (k : Nat) (g : Global), l.source.globals[k]? = some g → ∀ n a, g.owner ≠ .common n a) :
    Carried l.source (add o l).source := by
  have again : ∀ r : Resolved, r.globals = l.source.globals → Carried r (Linkage.make r).source := by
    intro r eq
    have h := Linkage.allocate_stored r
    refine ⟨h.libraries,h.outside,h.index,?_,fun f x hx _ => ⟨x,?_,rfl,rfl⟩⟩
    · apply Array.ext_getElem?
      intro k
      rw [Linkage.make_source]
      cases hk : r.globals[k]? with
      | some g => exact h.same k g hk (free k g (eq ▸ hk))
      | none =>
        have := Array.getElem?_eq_none_iff.mp hk
        exact Array.getElem?_eq_none (by rw [h.size]; exact this)
    · rw [Linkage.make_source,h.files f (Array.getElem?_eq_some_iff.mp hx).1]; exact hx
  unfold add
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  split
  · exact .refl _
  split
  · exact .refl _
  have loop := CoreLink.loop_run (P := fun _ (r : Resolved) => Carried l.source r) (xs := List.range' 0 [0:l.source.files.size].size) (b := l.source)
    (f := fun f r => if ((file {options := o, link := l, atoms := #[]} (compact o l.source) f).2 != 0) = true then
        pure (ForInStep.yield {r with
          files := r.files.set! f (file {options := o, link := l, atoms := #[]} (compact o l.source) f).1
          names := r.names.modify f (· ++ Array.replicate (file {options := o, link := l, atoms := #[]} (compact o l.source) f).2 none)})
      else pure (ForInStep.yield r)) (.refl _) (by
    intro _ f _ r _ h
    by_cases more : ((file {options := o, link := l, atoms := #[]} (compact o l.source) f).2 != 0) = true
    · refine ⟨{r with
          files := r.files.set! f (file {options := o, link := l, atoms := #[]} (compact o l.source) f).1
          names := r.names.modify f (· ++ Array.replicate (file {options := o, link := l, atoms := #[]} (compact o l.source) f).2 none)},
        by rw [ite_eq_left more]; rfl,h.libraries,h.outside,h.index,h.globals,fun g x hx data => ?_⟩
      obtain ⟨y,hy,a,b⟩ := h.files g x hx data
      by_cases same : f = g
      · subst same
        have quiet := file_quiet {options := o, link := l, atoms := #[]} (compact o l.source) f (by
          rw [show l.source.files[f]! = x by simp [getElem!_def,hx]]; exact data)
        rw [quiet] at more
        simp at more
      · exact ⟨y,by simp only [Array.set!_eq_setIfInBounds]; rw [Array.getElem?_setIfInBounds_ne same]; exact hy,a,b⟩
    · exact ⟨r,by rw [ite_eq_right more]; rfl,h⟩)
  exact loop.trans (again _ loop.globals)

end Thunk

theorem Fate.make_carried (o : Options) (l : Linkage) : Carried l.source (Fate.make o l).link.source := by
  unfold Fate.make
  cases o.script with
  | none => exact .refl _
  | some s =>
    simp only [Std.Legacy.Range.forIn_eq_forIn_range',Id.run_bind]
    generalize hr : (forIn (m := Id) (List.range' 0 _) l.source _).run = r
    have h : Carried l.source r := by
      rw [← hr]
      apply CoreLink.loop_run (P := fun _ (r : Resolved) => Carried l.source r) (.refl _)
      intro _ f _ r _ h
      exact ⟨_,rfl,h.libraries,h.outside,h.index,h.globals,h.files⟩
    split
    · refine h.trans ⟨rfl,rfl,rfl,rfl,fun f x hx _ => ⟨{x with features := 0, markers := []},?_,rfl,rfl⟩⟩
      simp [hx]
    · exact h

/-- Whether an option lets the link do without a definition of the name. -/
def Options.spares (o : Options) (n : String) : Prop := o.tolerant = true ∨ n ∈ o.ignored

/-- The strictest visibility that the notes on a name have. -/
def noted (log : List Note) (n : String) : Nat := (log.filter (·.name == n)).foldl (fun v m => strict v m.visibility) 0

/-- In LLD mode, a weak reference finds nothing if --as-needed leaves out the first library that supplies the name. -/
def Forgone (o : Options) (c : Choosing) (g : Global) : Prop :=
  o.lazy = true ∧ g.strong = false ∧ g.owner = .undefined ∧ ∃ n s, (c.owner g.name).1 = .shared n s

/-- What the search says about a name, in the finished link. -/
structure Settled (o : Options) (c : Choosing) (log : List Note) (t : Resolved) (g : Global) : Prop where
  /-- Its owner is the one that won, with storage for a tentative definition,
  unless the layout or an option gives it a value. -/
  owner : ((g.owner,g.weak) = c.owner g.name ∧ ∀ n a, g.owner ≠ .common n a) ∨
    (∃ n a f i, (c.owner g.name).1 = .common n a ∧ g.owner = .regular f i ∧
      ((t.files[f]!).symbols[i]!) = ⟨g.name,1,1,0,.inside i,0,n,0⟩ ∧
      ∃ first, (t.files[f]!).sections[i]? = some ⟨i,".bss",8,3,a,n,0,first,.empty,#[]⟩) ∨
    (∃ moves, g.owner = .layout moves) ∨ g.name ∈ o.definitions.map (·.name) ∨ Forgone o c g
  /-- It is needed only if an object or the command says so. -/
  strong : g.strong = true → ∃ n ∈ log, n.name = g.name ∧ n.strong = true
  /-- And if one says so, unless an option allows the name to be missing or defines it. -/
  needed : (∃ n ∈ log, n.name = g.name ∧ n.strong = true) → g.strong = true ∨ o.spares g.name ∨ g.name ∈ o.definitions.map (·.name)
  excused : g.excused = true → o.spares g.name
  /-- It is as visible as all that mention it allow, unless a version script hides it. -/
  visible : (∃ moves, g.owner = .layout moves) ∨ g.name ∈ o.definitions.map (·.name) ∨ g.visibility = noted log g.name ∨ g.visibility = strict (noted log g.name) 2

/-- The search excuses no name. -/
theorem Resolved.Noted.firm {c : Choosing} {r : Resolved} {log : List Note} (h : r.Noted c log) {k : Nat} {g : Global} (at_ : r.globals[k]? = some g) : g.excused = false := by
  have fold : ∀ (ns : List Note) (g : Global), (ns.foldl (fun g n => n.apply g) g).excused = g.excused := by
    intro ns
    induction ns with
    | nil => intro g; rfl
    | cons n ns ih => intro g; rw [List.foldl_cons,ih]; rfl
  rw [h.row k g at_,fold]; rfl

theorem Resolved.Noted.visible {c : Choosing} {r : Resolved} {log : List Note} (h : r.Noted c log) {k : Nat} {g : Global} (at_ : r.globals[k]? = some g) :
    g.visibility = noted log g.name := by
  have fold : ∀ (ns : List Note) (g : Global), (ns.foldl (fun g n => n.apply g) g).visibility = ns.foldl (fun v m => strict v m.visibility) g.visibility := by
    intro ns
    induction ns with
    | nil => intro g; rfl
    | cons n ns ih => intro g; rw [List.foldl_cons,ih]; rfl
  have := congrArg Global.visibility (h.row k g at_)
  rw [fold] at this
  exact this

theorem Request.collect_noted (q : Request) (c : Choosing) :
    ∃ log, Resolved.Noted c (q.collect c) log ∧
      ∀ n : Note, n ≠ {name := n.name} → (n ∈ log ↔ n ∈ Resolved.notes c q.wanted) := by
  have fold : ∀ (ns : List String) (r : Resolved) (log : List Note), Resolved.Noted c r log →
      ∃ log', Resolved.Noted c (ns.foldl (fun r n => (r.intern c n id).1) r) log' ∧ ∀ n : Note, n ≠ {name := n.name} → (n ∈ log' ↔ n ∈ log) := by
    intro ns
    induction ns with
    | nil => intro r log h; exact ⟨log,h,fun _ _ => Iff.rfl⟩
    | cons m ns ih =>
      intro r log h
      have same : (id : Global → Global) = Note.apply {name := m} := by
        funext g
        cases g
        simp [Note.apply,strict]
      have next := (Resolved.intern_noted h {name := m}).1
      simp only [Resolved.note,← same] at next
      obtain ⟨log',h',marks⟩ := ih _ _ next
      refine ⟨log',h',fun n strong => (marks n strong).trans ?_⟩
      rw [List.mem_append,List.mem_singleton]
      exact ⟨fun a => a.elim id fun e => by rw [e] at strong; simp at strong,.inl⟩
  obtain ⟨log,h,marks⟩ := fold q.assigned _ _ (Resolved.collect_noted c q.wanted).1
  obtain ⟨log',h',more⟩ := fold (Resolved.longest _) _ _ h
  obtain ⟨log'',h'',last⟩ := fold (q.shadowed _) _ _ h'
  exact ⟨log'',h'',fun n strong => (last n strong).trans ((more n strong).trans (marks n strong))⟩

/-- The inputs among which the search chose. In LLD's order, groups do not matter
and only the --as-needed libraries that some object needs take part. -/
def Searched (o : Options) (inputs files : List Input) : Prop :=
  if o.lazy then files.Sublist (((supplied o inputs).flatMap Lazy.flatten).map fun | .shared lib _ => .shared lib false | x => x)
  else files = supplied o inputs

/-! The option for several definitions changes nothing else in a request. -/
section
variable (q : Request) (m : Bool)
theorem Request.multiple_finish (r : Resolved) : ({q with multiple := m} : Request).finish r = q.finish r := rfl
theorem Request.multiple_collect (c : Choosing) : ({q with multiple := m} : Request).collect c = q.collect c := rfl
end

/-- The Lean linker takes the strict choice, or one in which some names have several definitions that are all the same number. -/
theorem resolve_attempt {o : Options} {inputs : List Input} {out : Resolved × Option Scripted.Source} (ok : resolve o inputs = .ok out) :
    ∃ m, attempt o (asking o m) inputs = .ok out ∧
      (m = o.multiple ∨ (if o.lazy then Lazy.harmless (request o) inputs else (request o).harmless inputs) = true) := by
  unfold resolve at ok
  cases strict : attempt o (request o) inputs with
  | ok r =>
    rw [strict] at ok
    cases ok
    exact ⟨o.multiple,strict,.inl rfl⟩
  | error e =>
    rw [strict] at ok
    dsimp only at ok
    by_cases yes : (!o.multiple && if o.lazy then Lazy.harmless (request o) inputs else (request o).harmless inputs) = true
    · rw [ite_eq_left yes] at ok
      cases loose : attempt o (asking o true) inputs with
      | ok r =>
        rw [loose] at ok
        cases ok
        exact ⟨true,loose,.inr (Bool.and_eq_true_iff.mp yes).2⟩
      | error => rw [loose] at ok; cases ok
    · rw [ite_eq_right yes] at ok; cases ok

/-- If the strict choice succeeds, it is taken. -/
theorem resolve_strict {o : Options} {inputs : List Input} {out : Resolved × Option Scripted.Source} (ok : attempt o (request o) inputs = .ok out) :
    resolve o inputs = .ok out := by
  unfold resolve; rw [ok]

/-- If it fails for another reason than equal numbers, so does the link. -/
theorem resolve_refuses {o : Options} {inputs : List Input} {e : String} (no : attempt o (request o) inputs = .error e)
    (harm : (if o.lazy then Lazy.harmless (request o) inputs else (request o).harmless inputs) = false) : resolve o inputs = .error e := by
  unfold resolve; rw [no]; simp [harm]

theorem resolve_chooses {o : Options} {inputs : List Input} {out : Resolved × Option Scripted.Source}
    (ok : resolve o (supplied o inputs) = .ok out) :
    ∃ m files c es, Searched o inputs files ∧ (asking o m).Chooses files c es ∧ out = (request o).finish ((request o).collect c) := by
  obtain ⟨m,ok,_⟩ := resolve_attempt ok
  refine ⟨m,?_⟩
  unfold attempt at ok
  unfold Searched
  split at ok
  · rename_i l
    obtain ⟨files,c,es,sub,h,eq⟩ := Lazy.run_chooses ok
    exact ⟨files,c,es,by rw [ite_eq_left l]; exact sub,h,by rw [eq]; unfold asking; rw [Request.multiple_finish,Request.multiple_collect]⟩
  · rename_i l
    obtain ⟨c,es,h,eq,_⟩ := Resolved.run_chooses ok
    exact ⟨_,c,es,by rw [ite_eq_right l],h,by rw [eq]; unfold asking; rw [Request.multiple_finish,Request.multiple_collect]⟩

theorem Resolved.localize_same {r t : Resolved} {o : Options} (ok : r.localize o = .ok t) : t.files = r.files ∧ t.outside = r.outside := by
  unfold localize at ok
  dsimp only at ok
  split at ok
  · cases ok; exact ⟨rfl,rfl⟩
  · split at ok
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; exact ⟨rfl,rfl⟩
    · cases ok; exact ⟨rfl,rfl⟩

/-- The files, libraries and names of a finished link, in terms of the search
in GNU ld's or LLD's order. -/
theorem settleNames_exact {o : Options} {inputs : List Input} {fate : Fate} {index : HashMap String Nat} (ok : settleNames o inputs = .ok (fate,index)) :
    ∃ m files c es log, Searched o inputs files ∧ (asking o m).Chooses files c es ∧
      (fate.link.source.libraries = c.libraries ∧ ∃ r : Resolved, r.libraries = c.libraries ∧ fate.link.source.outside = r.around o.lazy inputs) ∧
      ((∀ n : Note, n ≠ {name := n.name} → (n ∈ log ↔ n ∈ Resolved.notes c (request o).wanted)) ∧
        -- The index has each name that is mentioned, and finds the row of that name.
        fate.link.source.Indexed ∧ ∀ t ∈ log, (fate.link.source.index[t.name]?).isSome = true) ∧
      ∀ (k : Nat) (g : Global), fate.link.source.globals[k]? = some g → Settled o c log fate.link.source g := by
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
  have r0 : Revised o.lazy defs o.spares ((request o).collect c) r := by
    have := Resolved.finish_revised (lazy := o.lazy) (defs := defs) (spare := o.spares) (request o) ((request o).collect c)
    rwa [← eq] at this
  have exact_ : ((request o).collect c).Indexed := fun n k hk => (noted.index n k).mp hk
  have a1 : Revised o.lazy defs o.spares r r1 := Resolved.adjust_revised (o := {o with script, interp := o.loader r}) (fun d hd => List.mem_map_of_mem hd) (fun _ h => h) (r0.index exact_) one
  have a2 : Revised o.lazy defs o.spares r1 r2 := by
    exact (Resolved.beside_revised r1 o.lazy inputs).trans (Resolved.localize_revised two)
  have all := (r0.trans a1).trans a2
  have store := Linkage.allocate_stored r2
  have free : ∀ (k : Nat) (g : Global), (Linkage.allocate r2).globals[k]? = some g → ∀ n a, g.owner ≠ .common n a := by
    intro k g hk n a eq
    have lt : k < r2.globals.size := by rw [← store.size]; exact (Array.getElem?_eq_some_iff.mp hk).1
    have hr : r2.globals[k]? = some r2.globals[k] := by simp [lt]
    by_cases com : ∃ n a, (r2.globals[k]).owner = .common n a
    · obtain ⟨n',a',e⟩ := com
      obtain ⟨i,x,_⟩ := store.own k _ n' a' hr e
      rw [hk] at x; cases x; cases eq
    · have := store.same k _ hr fun n a e => com ⟨n,a,e⟩
      rw [hk] at this; cases this; exact com ⟨n,a,eq⟩
  have carried := (Thunk.add_carried {o with script, interp := o.loader r} (Linkage.make r2) free).trans (Fate.make_carried {o with script, interp := o.loader r} _)
  have index : (Fate.make {o with script, interp := o.loader r} (Thunk.add {o with script, interp := o.loader r} (Linkage.make r2))).link.source.index = r2.index := by
    rw [carried.index,Linkage.make_source,store.index]
  refine ⟨m,files,c,es,log,searched,h,?_,⟨marks,?_,fun t mem => ?_⟩,fun k g hg => ?_⟩
  rotate_left
  · intro n k at_
    rw [index] at at_
    obtain ⟨g,hg,name⟩ := all.index exact_ n k at_
    rw [carried.globals,Linkage.make_source]
    by_cases com : ∃ n a, g.owner = .common n a
    · obtain ⟨n',a,e⟩ := com
      obtain ⟨i,x,_⟩ := store.own k g n' a hg e
      exact ⟨_,x,name⟩
    · exact ⟨g,store.same k g hg fun n a e => com ⟨n,a,e⟩,name⟩
  · rw [index]; exact all.keeps _ ((noted.seen t.name).mpr ⟨t,mem,rfl⟩)
  rotate_right
  · exact ⟨by rw [carried.libraries,Linkage.make_source,store.libraries,all.libraries,noted.same.2.2.1],r1,
      by rw [(r0.trans a1).libraries,noted.same.2.2.1],
      by rw [carried.outside,Linkage.make_source,store.outside,(Resolved.localize_same two).2]; rfl⟩
  rw [carried.globals,Linkage.make_source] at hg
  have lt : k < r2.globals.size := by rw [← store.size]; exact (Array.getElem?_eq_some_iff.mp hg).1
  have hr : r2.globals[k]? = some r2.globals[k] := by simp [lt]
  generalize r2.globals[k] = p at hr
  -- What the row says before it gets storage.
  have before : p.name = g.name ∧ p.strong = g.strong ∧ p.excused = g.excused ∧ p.visibility = g.visibility ∧ (((g.owner = p.owner ∧ g.weak = p.weak) ∧ ∀ n a, p.owner ≠ .common n a) ∨
      ∃ n a f i, p.owner = .common n a ∧ g.owner = .regular f i ∧
        (((Fate.make {o with script, interp := o.loader r} (Thunk.add {o with script, interp := o.loader r} (Linkage.make r2))).link.source.files[f]!).symbols[i]!) = ⟨g.name,1,1,0,.inside i,0,n,0⟩ ∧
        ∃ first, (((Fate.make {o with script, interp := o.loader r} (Thunk.add {o with script, interp := o.loader r} (Linkage.make r2))).link.source.files[f]!).sections[i]?) =
          some ⟨i,".bss",8,3,a,n,0,first,.empty,#[]⟩) := by
    by_cases com : ∃ n a, p.owner = .common n a
    · obtain ⟨n,a,e⟩ := com
      obtain ⟨i,x,y,first,z⟩ := store.own k p n a hr e
      rw [hg] at x; cases x
      refine ⟨rfl,rfl,rfl,rfl,.inr ⟨n,a,_,i,e,rfl,?_⟩⟩
      have some_ : ∃ x, (Linkage.allocate r2).files[r2.files.size]? = some x := by
        cases hx : (Linkage.allocate r2).files[r2.files.size]? with
        | some x => exact ⟨x,rfl⟩
        | none =>
          rw [show (Linkage.allocate r2).files[r2.files.size]! = default by simp [getElem!_def,hx]] at z
          exact absurd (Array.getElem?_eq_some_iff.mp z).1 (Nat.not_lt_zero _)
      obtain ⟨x,hx⟩ := some_
      rw [show (Linkage.allocate r2).files[r2.files.size]! = x by simp [getElem!_def,hx]] at y z
      obtain ⟨w,hw,s1,s2⟩ := carried.files _ x hx (store.data x hx)
      rw [show ((Fate.make {o with script, interp := o.loader r} (Thunk.add {o with script, interp := o.loader r} (Linkage.make r2))).link.source.files[r2.files.size]!) = w by
        simp [getElem!_def,hw],s1,s2]
      exact ⟨y,first,z⟩
    · have := store.same k p hr fun n a e => com ⟨n,a,e⟩
      rw [hg] at this; cases this
      exact ⟨rfl,rfl,rfl,rfl,.inl ⟨⟨rfl,rfl⟩,fun n a e => com ⟨n,a,e⟩⟩⟩
  obtain ⟨name,strong,excuse,seen,own⟩ := before
  rcases all.globals k p hr with ⟨b,hb,ch⟩ | ⟨new,weak⟩
  · obtain ⟨m1,m2,_,_⟩ := noted.marks hb
    have bn : b.name = g.name := ch.name.symm.trans name
    rw [bn] at m1 m2
    refine ⟨?_,fun s => m2.mp (ch.strong (strong ▸ s)),fun s => ?_,fun e => ?_,?_⟩
    · rcases ch.owner with ⟨x,y⟩ | ⟨m,x⟩ | x | ⟨on,weak,x,n,s,y⟩
      · rcases own with ⟨⟨eo,ew⟩,no⟩ | ⟨n,a,f,i,u,v,w⟩
        · exact .inl ⟨by rw [eo,ew,x,y]; exact m1,fun n a e => no n a (eo ▸ e)⟩
        · refine .inr (.inl ⟨n,a,f,i,?_,v,w⟩)
          rw [← m1,← x]; exact u
      · rcases own with ⟨⟨eo,_⟩,_⟩ | ⟨n,a,f,i,u,_⟩
        · exact .inr (.inr (.inl ⟨m,eo.trans x⟩))
        · rw [x] at u; cases u
      · exact .inr (.inr (.inr (.inl (bn ▸ x))))
      · rcases own with ⟨⟨eo,_⟩,_⟩ | ⟨_,_,_,_,u,_⟩
        · exact .inr (.inr (.inr (.inr ⟨on,strong ▸ weak,eo.trans x,n,s,by rw [← m1]; exact y⟩)))
        · rw [x] at u; cases u
    · rcases ch.lost (m2.mpr s) with t | t
      · exact .inl (strong ▸ t)
      · exact .inr (.inl (bn ▸ t))
    · rcases ch.excused (excuse ▸ e) with t | t
      · rw [noted.firm hb] at t; cases t
      · exact bn ▸ t
    · have := noted.visible hb
      rw [bn] at this
      rw [← this,← seen]
      rcases ch.visible with t | t | ⟨m,t⟩ | t
      · exact .inr (.inr (.inl t))
      · exact .inr (.inr (.inr t))
      · rcases own with ⟨⟨eo,_⟩,_⟩ | ⟨n,a,f,i,u,_⟩
        · exact .inl ⟨m,eo.trans t⟩
        · rw [t] at u; cases u
      · exact .inr (.inl (bn ▸ t))
  · rw [name] at new
    rw [strong,excuse,name] at weak
    exact ⟨.inr (.inr (.inr (.inl new))),fun s => (by rw [weak.1] at s; cases s),fun _ => .inr (.inr new),weak.2,.inr (.inl new)⟩

end SystemLink
