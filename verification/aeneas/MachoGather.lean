import MachoList
import MachoSteps

/-! `gather` in `bald-macho-section-merge`, on each thread: what becomes of the input sections of some files, and the atoms that stay by the names of their output sections. -/
open Aeneas Aeneas.Std Result bald_macho_section_merge
open LoopInverse (step got rounds indexed)
open MachoSteps (next_is numbered_is pushed both_at both_set)
open MachoRoutes (Named Knows)
open MachoSettle (kind modulus_is picked)
open bald_macho_ids (AtomId)
namespace MachoGather
-- Some steps below are needed in only one of the two overflow modes.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Sec := bald_macho_input.MachoSection

/-- An atom that gets a place of its own. -/
structure Alive (rules : parallel.Rules) (atom : AtomId) (sec : Sec) : Prop where
  own : rules.folds atom = none
  linked : is_dropped sec = ok false
  live : ∀ l, rules.live = some l → bald_macho_live_state.LiveSections.get l atom = ok (some true)

/-- What a row has of its section. -/
structure RowOf (row : parallel.Row) (sec : Sec) : Prop where
  size : row.size = sec.size
  flags : row.flags = sec.flags
  align : row.align_pow2.val = sec.align_pow2.val
  small : sec.align_pow2.val < 32
  modulus : ∃ m, bald_macho_input.MachoSection.alignment_modulus sec = ok m ∧ row.modulus.val = m.val%2^32

/-- **A group**: atoms that stay, for an output section with the names `n`. -/
structure Grouped (rules : parallel.Rules) (done : List (AtomId × Sec)) (n : Str × Str) (g : parallel.Group) : Prop where
  rows : ∀ r ∈ g.rows.val, ∃ sec, (r.atom,sec) ∈ done ∧ Alive rules r.atom sec ∧ RowOf r sec ∧ section_names sec rules.separate_cstrings rules.routing = ok n ∧ kind sec.flags = kind g.flags
  some_ : g.rows.val ≠ []

/-- What a spot says about its section. -/
def Tells (rules : parallel.Rules) (groups : List parallel.Group) (x : AtomId × Sec) : parallel.Spot → Prop
  | .Folded => rules.folds x.1 ≠ none
  | .None => rules.folds x.1 = none ∧ ¬ Alive rules x.1 x.2
  | .Row g r => Alive rules x.1 x.2 ∧ ∃ G R, groups[g.val]? = some G ∧ G.rows.val[r.val]? = some R ∧ R.atom = x.1

/-- Groups only grow. -/
def Grows (old new : List parallel.Group) : Prop := ∀ (i : Nat) G, old[i]? = some G → ∃ G', new[i]? = some G' ∧ G.rows.val <+: G'.rows.val

theorem Grows.rfl {l : List parallel.Group} : Grows l l := fun _ G h => ⟨G,h,List.prefix_rfl⟩

theorem Tells.grow {rules : parallel.Rules} {old new : List parallel.Group} (h : Grows old new) {x : AtomId × Sec} : ∀ {s : parallel.Spot}, Tells rules old x s → Tells rules new x s
  | .Folded, t => t
  | .None, t => t
  | .Row _ _, ⟨a,G,R,g,r,at_⟩ => by
    obtain ⟨G',g',pre⟩ := h _ G g
    refine ⟨a,G',R,g',?_,at_⟩
    obtain ⟨rest,e⟩ := pre
    rw [← e,List.getElem?_append_left (List.getElem?_eq_some_iff.mp r).1]; exact r

theorem Grouped.more {rules : parallel.Rules} {done more : List (AtomId × Sec)} {n : Str × Str} {g : parallel.Group} (h : Grouped rules done n g) : Grouped rules (done ++ more) n g :=
  ⟨fun r m => by obtain ⟨s,a,rest⟩ := h.rows r m; exact ⟨s,List.mem_append_left _ a,rest⟩,h.some_⟩

theorem kinds {f g : Std.U32} (h : (f ^^^ g) &&& bald_macho_types.SECTION_TYPE = 0#u32) : kind g = kind f := by
  have h := congrArg UScalar.bv h
  change (f.bv ^^^ g.bv) &&& bald_macho_types.SECTION_TYPE.bv = 0#32 at h
  apply UScalar.eq_of_val_eq
  show (g.bv &&& bald_macho_types.SECTION_TYPE.bv).toNat = (f.bv &&& bald_macho_types.SECTION_TYPE.bv).toNat
  congr 1
  generalize bald_macho_types.SECTION_TYPE.bv = t at *
  change BitVec 32 at t
  apply BitVec.eq_of_getElem_eq; intro i _
  have := congrArg (·[i]) h
  simp only [BitVec.getElem_and,BitVec.getElem_xor,BitVec.getElem_zero] at this ⊢
  revert this
  cases f.bv[i] <;> cases g.bv[i] <;> cases t[i] <;> simp

/-- The atoms of all groups. -/
def total (l : List parallel.Group) : Nat := (l.map fun g => g.rows.val.length).sum

theorem total_set : ∀ {l : List parallel.Group} {i : Nat} {g g'}, l[i]? = some g → total (l.set i g')+g.rows.val.length = total l+g'.rows.val.length
  | [], i, _, _, h => by simp at h
  | a :: l, 0, g, g', h => by
    obtain rfl : a = g := by simpa using h
    simp [total]; omega
  | a :: l, i+1, g, g', h => by
    have := total_set (l := l) (i := i) (g := g) (g' := g') h
    simp [total] at this ⊢; omega

theorem Grouped.few {rules : parallel.Rules} {done : List (AtomId × Sec)} {ns : List (Str × Str)} {l : List parallel.Group} (h : List.Forall₂ (Grouped rules done) ns l) :
    l.length ≤ total l ∧ ∀ g ∈ l, g.rows.val.length ≤ total l := by
  induction h with
  | nil => simp [total]
  | @cons n g _ l one _ ih =>
    have : 0 < g.rows.val.length := List.length_pos_iff.mpr one.some_
    have e : total (g :: l) = g.rows.val.length+total l := by simp [total]
    refine ⟨by rw [e,List.length_cons]; omega,fun g' m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := ih.2 g' m; omega

/-- **`add`** puts an atom at the end of its group. -/
theorem add_is {rules : parallel.Rules} {done : List (AtomId × Sec)} {ns : List (Str × Str)} {groups groups' : alloc.vec.Vec parallel.Group} {index : Std.Usize} {atom : AtomId} {sec : Sec}
    {spot : parallel.Spot} {n : Str × Str} (h : List.Forall₂ (Grouped rules done) ns groups.val) (few : total groups.val < 2^32)
    (alive : Alive rules atom sec) (names : section_names sec rules.separate_cstrings rules.routing = ok n)
    (at_ : ns[index.val]? = some n ∨ index.val = ns.length) (run : parallel.add groups index atom sec = ok (some spot,groups')) :
    List.Forall₂ (Grouped rules (done ++ [(atom,sec)])) (if index.val = ns.length then ns ++ [n] else ns) groups'.val ∧ Tells rules groups'.val (atom,sec) spot ∧ Grows groups.val groups'.val ∧
      total groups'.val = total groups.val+1 := by
  have long := h.length_eq
  obtain ⟨fewer,rows⟩ := Grouped.few h
  unfold parallel.add at run
  split at run
  · simp at run
  split at run
  · simp at run
  rename_i _ small
  have small : sec.align_pow2.val < 32 := by
    have : ¬ (32#u32).val ≤ sec.align_pow2.val := small
    exact Nat.lt_of_not_le this
  obtain ⟨groups1,start,run1⟩ := step run
  obtain ⟨⟨g,back⟩,g_,run2⟩ := step run1
  obtain ⟨g_,back_⟩ := picked g_
  obtain ⟨x,x_,run3⟩ := step run2
  obtain rfl := got x_
  obtain ⟨y,y_,run4⟩ := step run3
  obtain rfl := got y_
  split at run4
  · simp at run4
  rename_i same
  have same : kind sec.flags = kind g.flags := kinds (by simpa only [bne_iff_ne,ne_eq,Decidable.not_not] using same)
  obtain ⟨i3,i3_,run5⟩ := step run4
  obtain ⟨i5,i5_,run6⟩ := step run5
  obtain ⟨m,m_,run7⟩ := step run6
  obtain ⟨i7,i7_,run8⟩ := step run7
  obtain ⟨i8,i8_,run9⟩ := step run8
  obtain ⟨v,v_,run10⟩ := step run9
  obtain rfl := got i3_
  obtain rfl := got i5_
  obtain rfl := got i7_
  obtain rfl := got i8_
  obtain ⟨rfl,rfl⟩ : parallel.Spot.Row _ _ = spot ∧ _ = groups' := by simpa using got run10
  let R : parallel.Row := ⟨atom,sec.size,UScalar.cast .U32 m,sec.flags,UScalar.cast .U8 sec.align_pow2⟩
  have row : RowOf R sec := by
    refine ⟨rfl,rfl,?_,small,m,m_,UScalar.cast_val_eq ..⟩
    show (UScalar.cast .U8 sec.align_pow2 : Std.U8).val = _
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))
  have v_ : v.val = g.rows.val ++ [R] := pushed v_
  have mine : ∃ s, (R.atom,s) ∈ done ++ [(atom,sec)] ∧ Alive rules R.atom s ∧ RowOf R s ∧ section_names s rules.separate_cstrings rules.routing = ok n ∧ kind s.flags = kind g.flags :=
    ⟨sec,List.mem_append_right _ (by simp [R]),alive,row,names,same⟩
  have short : index.val < 2^32 → (UScalar.cast .U32 index).val = index.val := fun h => by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
  have tells : ∀ {l : List parallel.Group}, l[index.val]? = some { g with rows := v } → index.val < 2^32 → g.rows.val.length < 2^32 →
      Tells rules l (atom,sec) (.Row (UScalar.cast .U32 index) (UScalar.cast .U32 (alloc.vec.Vec.len g.rows))) := by
    intro l l_ h1 h2
    refine ⟨alive,_,R,by rw [short h1]; exact l_,?_,rfl⟩
    have : (UScalar.cast .U32 (alloc.vec.Vec.len g.rows)).val = g.rows.val.length := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h2
    rw [this]
    show v.val[_]? = _
    rw [v_]; simp
  by_cases new : index.val = ns.length
  · rw [ite_eq_left (show index = alloc.vec.Vec.len groups from UScalar.eq_of_val_eq (new.trans long))] at start
    have g1 := pushed start
    have here : groups1.val[index.val]? = some ⟨sec.flags,alloc.vec.Vec.new _⟩ := by rw [g1,new,long]; simp
    obtain rfl := Option.some.inj (here.symm.trans g_)
    have all : (back { (⟨sec.flags,alloc.vec.Vec.new _⟩ : parallel.Group) with rows := v }).val = groups.val ++ [⟨sec.flags,v⟩] := by
      rw [back_,g1,new,long]; simp
    have v_ : v.val = [R] := v_
    rw [ite_eq_left new,all]
    refine ⟨List.rel_append (h.imp fun _ _ g => g.more) (.cons ⟨fun r m => ?_,by simp [v_]⟩ .nil),tells ?_ (by omega) (by simp),fun i G e => ⟨G,?_,List.prefix_rfl⟩,by simp [total,v_]⟩
    · obtain rfl := List.mem_singleton.mp (v_ ▸ m); exact mine
    · rw [new,long]; simp
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e
  · have n_ := at_.resolve_right new
    rw [ite_eq_right (show ¬ index = alloc.vec.Vec.len groups from fun e => new ((congrArg UScalar.val e).trans long.symm))] at start
    obtain rfl := got start
    have less := (List.getElem?_eq_some_iff.mp g_).1
    rw [ite_eq_right new,back_]
    have old : Grouped rules done n g := both_at h n_ g_
    refine ⟨?_,tells (List.getElem?_set_self less) (by omega) (Nat.lt_of_le_of_lt (rows g (List.mem_of_getElem? g_)) few),fun i G e => ?_,by have := total_set (g' := { g with rows := v }) g_; simp only [v_,List.length_append,List.length_singleton] at this; omega⟩
    · refine both_set (h.imp fun _ _ g => g.more) fun a a_ => ?_
      obtain rfl := Option.some.inj (n_.symm.trans a_)
      refine ⟨fun r m => ?_,by simp [v_]⟩
      have m : r ∈ g.rows.val ++ [R] := v_ ▸ m
      rcases List.mem_append.mp m with m | m
      · exact old.more.rows r m
      · obtain rfl := List.mem_singleton.mp m; exact mine
    · by_cases i_ : i = index.val
      · subst i_
        obtain rfl := Option.some.inj (g_.symm.trans e)
        exact ⟨_,List.getElem?_set_self less,by rw [v_]; exact List.prefix_append ..⟩
      · exact ⟨G,by rw [List.getElem?_set_ne (Ne.symm i_)]; exact e,List.prefix_rfl⟩

/-- **What `Names` remembers**: the groups by their names `ns`, and what the names of the section before mean. -/
structure Remembers (rules : parallel.Rules) (names : parallel.Names) (ns : List (Str × Str)) : Prop where
  knows : Knows Eq names.routes rules.separate_cstrings rules.routing ns
  key : ∀ k, names.key = some k → ∀ s, Named s → input_key s = ok k → is_dropped s = ok names.dropped ∧
    ∀ g, names.group = some g → ∃ n, section_names s rules.separate_cstrings rules.routing = ok n ∧ ns[g.val]? = some n

/-- What is dropped goes by names. -/
theorem dropped_same {s t : Sec} (one : s.segname = t.segname) (two : s.sectname = t.sectname) : is_dropped s = is_dropped t := by
  unfold is_dropped bald_macho_input.MachoSection.in_segment bald_macho_input.MachoSection.is_section bald_macho_input.MachoSection.is_addrsig
  simp only [one,two]

/-- **One section.** -/
theorem visit_is {rules : parallel.Rules} {done : List (AtomId × Sec)} {ns : List (Str × Str)} {state state' : parallel.Run} {names names' : parallel.Names} {atom : AtomId} {sec : Sec}
    {spot : parallel.Spot} (h : List.Forall₂ (Grouped rules done) ns state.groups.val) (few : total state.groups.val < 2^32) (r : Remembers rules names ns) (fits : Named sec)
    (run : parallel.visit state names atom sec rules = ok (some spot,names',state')) :
    ∃ ns', List.Forall₂ (Grouped rules (done ++ [(atom,sec)])) ns' state'.groups.val ∧ Tells rules state'.groups.val (atom,sec) spot ∧ Grows state.groups.val state'.groups.val ∧
      Remembers rules names' ns' ∧ state'.spots = state.spots ∧ total state'.groups.val ≤ total state.groups.val+1 := by
  unfold parallel.visit bald_macho_folds.Folds.contains_key at run
  obtain ⟨b,b_,run1⟩ := step run
  obtain rfl := got b_
  have still {l : List (AtomId × Sec)} (h : List.Forall₂ (Grouped rules done) ns state.groups.val) : List.Forall₂ (Grouped rules (done ++ l)) ns state.groups.val := h.imp fun _ _ g => g.more
  cases own : rules.folds atom with
  | some other =>
    rw [own] at run1
    obtain ⟨rfl,rfl,rfl⟩ : parallel.Spot.Folded = spot ∧ names = names' ∧ state = state' := by simpa using run1
    exact ⟨ns,still h,by simp [Tells,own],Grows.rfl,r,rfl,by omega⟩
  | none =>
  rw [own] at run1
  simp only [Option.isSome_none,Bool.false_eq_true,ite_false] at run1
  obtain ⟨key,key_,run2⟩ := step run1
  obtain ⟨b1,b1_,run3⟩ := step run2
  obtain ⟨⟨o,b2,b3,o1⟩,middle,run4⟩ := step run3
  have known : o = some key ∧ is_dropped sec = ok b2 ∧ Remembers rules { names with key := o, dropped := b2, frames := b3, group := o1 } ns := by
    cases b1 with
    | true =>
      obtain ⟨d,d_,m1⟩ := step (show (is_dropped sec >>= _) = _ from middle)
      obtain ⟨f,_,m2⟩ := step m1
      obtain ⟨rfl,rfl,rfl,rfl⟩ : some key = o ∧ d = b2 ∧ f = b3 ∧ none = o1 := by simpa using got m2
      refine ⟨rfl,d_,r.knows,fun k k_ s s_ k' => ⟨?_,by simp⟩⟩
      obtain rfl := Option.some.inj k_
      obtain ⟨one,two,_⟩ := MachoRoutes.key_fields s_ fits k' key_
      exact (dropped_same one two).trans d_
    | false =>
      have same : names.key = some key := by
        obtain ⟨c,c_,m⟩ := step (show (core.option.PartialEqOption.eq _ names.key (some key) >>= fun b => ok (decide ¬ b = true)) = ok false from b1_)
        have c1 : c = true := by simpa using got m
        subst c1
        unfold core.option.PartialEqOption.eq at c_
        cases kept : names.key with
        | none => rw [kept] at c_; simp at c_
        | some k =>
          rw [kept] at c_
          exact congrArg some ((MachoRoutes.key_law _ _ _ c_).mp rfl)
      obtain ⟨rfl,rfl,rfl,rfl⟩ : names.key = o ∧ names.dropped = b2 ∧ names.frames = b3 ∧ names.group = o1 := by simpa using got (show ok _ = ok _ from middle)
      exact ⟨same,(r.key _ same sec fits key_).1,r⟩
  obtain ⟨rfl,dropped,r⟩ := known
  cases b2 with
  | true =>
    obtain ⟨rfl,rfl,rfl⟩ : parallel.Spot.None = spot ∧ _ = names' ∧ state = state' := by simpa using run4
    refine ⟨ns,still h,⟨own,fun a => ?_⟩,Grows.rfl,r,rfl,by omega⟩
    have := got (a.linked.symm.trans dropped)
    simp at this
  | false =>
  obtain ⟨b4,b4_,run5⟩ := step run4
  cases b4 with
  | true =>
    obtain ⟨rfl,rfl,rfl⟩ : parallel.Spot.None = spot ∧ _ = names' ∧ state = state' := by simpa using run5
    refine ⟨ns,still h,⟨own,fun a => ?_⟩,Grows.rfl,r,rfl,by omega⟩
    cases live : rules.live with
    | none => rw [live] at b4_; simp [core.option.Option.is_some_and] at b4_
    | some l =>
      rw [live] at b4_
      obtain ⟨o,o_,b5⟩ := step (show parallel.visit.closure.Insts.CoreOpsFunctionFnOnceTupleShared2LiveSectionsBool.call_once atom l = ok true from b4_)
      obtain rfl := got (o_.symm.trans (a.live l live))
      have := got (b5.symm.trans ((MachoList.differs _).mpr rfl))
      simp at this
  | false =>
  have alive : Alive rules atom sec := by
    refine ⟨own,dropped,fun l live => ?_⟩
    rw [live] at b4_
    obtain ⟨o,o_,b5⟩ := step (show parallel.visit.closure.Insts.CoreOpsFunctionFnOnceTupleShared2LiveSectionsBool.call_once atom l = ok false from b4_)
    exact o_.trans (congrArg ok ((MachoList.differs _).mp b5))
  obtain ⟨state1,state1_,run6⟩ := step run5
  have same : state1.groups = state.groups ∧ state1.spots = state.spots := by
    cases b3 with
    | true =>
      obtain ⟨_,_,m⟩ := step (show ((state.frames + sec.size : Result Std.U64) >>= _) = _ from state1_)
      rw [← got m]; exact ⟨rfl,rfl⟩
    | false => rw [← got (show ok _ = ok _ from state1_)]; exact ⟨rfl,rfl⟩
  obtain ⟨⟨routes,group⟩,found,run7⟩ := step run6
  obtain ⟨⟨o2,v⟩,added,run8⟩ := step run7
  obtain ⟨rfl,rfl,rfl⟩ : o2 = some spot ∧ _ = names' ∧ _ = state' := by simpa using got run8
  rw [same.1] at added
  have look : ∃ n, section_names sec rules.separate_cstrings rules.routing = ok n ∧ ((ns[group.val]? = some n ∧ Knows Eq routes rules.separate_cstrings rules.routing ns) ∨
      (group.val = ns.length ∧ Knows Eq routes rules.separate_cstrings rules.routing (ns ++ [n]))) := by
    cases o1 with
    | some g =>
      obtain ⟨rfl,rfl⟩ : names.routes = routes ∧ g = group := by simpa using got (show ok _ = ok _ from found)
      obtain ⟨n,n_,at_⟩ := (r.key _ rfl sec fits key_).2 g rfl
      exact ⟨n,n_,.inl ⟨at_,r.knows⟩⟩
    | none =>
      obtain ⟨⟨g,routes1⟩,look,m⟩ := step (show (Routes.look_up _ _ _ _ _ >>= _) = _ from found)
      obtain ⟨rfl,rfl⟩ : routes1 = routes ∧ g = group := by simpa using got m
      obtain ⟨n,n_,_,cases_⟩ := MachoRoutes.look_up_is r.knows fits key_ look
      refine ⟨n,n_,?_⟩
      rcases cases_ with ⟨⟨t,at_,rfl⟩,k⟩ | ⟨at_,k⟩
      · exact .inl ⟨at_,k⟩
      · exact .inr ⟨at_,k n rfl⟩
  obtain ⟨n,n_,look⟩ := look
  obtain ⟨g1,t1,w1,c1⟩ := add_is h few alive n_ (look.imp (·.1) (·.1)) added
  refine ⟨_,g1,t1,w1,?_,same.2,by show total v.val ≤ _; omega⟩
  have at_ : (if group.val = ns.length then ns ++ [n] else ns)[group.val]? = some n := by
    split
    · rename_i e; rw [e]; simp
    · rename_i e; exact (look.resolve_right fun h => e h.1).1
  refine ⟨?_,fun k k_ s s_ k' => ?_⟩
  · split
    · rename_i e
      rcases look with ⟨bad,_⟩ | ⟨_,k⟩
      · rw [e] at bad; simp at bad
      · exact k
    · rename_i e; exact (look.resolve_right fun h => e h.1).2
  · obtain rfl := Option.some.inj k_
    obtain ⟨one,two,_⟩ := MachoRoutes.key_fields s_ fits k' key_
    refine ⟨(dropped_same one two).trans dropped,fun g g_ => ⟨n,(MachoRoutes.key_names s_ fits k' key_ ..).trans n_,?_⟩⟩
    obtain rfl := Option.some.inj g_
    exact at_

/-- The section `i` of file `f`, as atoms name it. -/
def atomAt (f i : Nat) : AtomId := ⟨⟨BitVec.ofNat 32 f⟩,⟨BitVec.ofNat 32 i⟩⟩

theorem atomAt_is {f i : Std.Usize} {a} (run : AtomId.from_indices_unchecked f i = ok a) : a = atomAt f.val i.val := by
  unfold AtomId.from_indices_unchecked bald_macho_ids.ObjectId.from_usize_unchecked bald_macho_ids.InputSectionId.from_usize_unchecked AtomId.new at run
  simp only [lift,bind_ok] at run
  have is : a = ⟨UScalar.cast .U32 f,UScalar.cast .U32 i⟩ := by
    first
    | exact (got run).symm
    | obtain ⟨_,one,run1⟩ := step run
      obtain ⟨_,_,one1⟩ := step one
      obtain rfl := got one1
      obtain ⟨_,two,run2⟩ := step run1
      obtain ⟨_,_,two1⟩ := step two
      obtain rfl := got two1
      exact (got run2).symm
  rw [is]
  unfold atomAt
  congr 1 <;> (apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; exact (BitVec.toNat_ofNat ..).symm)

/-- The sections of a file with their atoms. -/
def listing (f : Nat) (l : List Sec) : List (AtomId × Sec) := l.mapIdx fun i s => (atomAt f i,s)

theorem listing_more {f : Nat} {l : List Sec} {i : Nat} {s : Sec} (h : l[i]? = some s) : listing f (l.take (i+1)) = listing f (l.take i) ++ [(atomAt f i,s)] := by
  rw [List.take_add_one,h]
  unfold listing
  rw [Option.toList_some,List.mapIdx_append]
  have : (l.take i).length = i := List.length_take_of_le (Nat.le_of_lt (List.getElem?_eq_some_iff.mp h).1)
  simp [this]

/-- **What holds after some sections.** -/
structure Gathered (rules : parallel.Rules) (done : List (AtomId × Sec)) (state : parallel.Run) (ns : List (Str × Str)) : Prop where
  groups : List.Forall₂ (Grouped rules done) ns state.groups.val
  spots : List.Forall₂ (Tells rules state.groups.val) done state.spots.val
  count : total state.groups.val ≤ done.length

/-- **The sections of a file.** -/
theorem gather_file_is {rules : parallel.Rules} {done : List (AtomId × Sec)} {ns : List (Str × Str)} {state state' : parallel.Run} {names names' : parallel.Names} {file : Std.Usize}
    {sections : Slice Sec} (h : Gathered rules done state ns) (r : Remembers rules names ns) (fits : ∀ s ∈ sections.val, Named s) (few : done.length+sections.val.length ≤ 2^32)
    (run : parallel.gather_file state names file sections rules = ok (some (),names',state')) :
    ∃ ns', Gathered rules (done ++ listing file.val sections.val) state' ns' ∧ Remembers rules names' ns' := by
  unfold parallel.gather_file parallel.gather_file_loop at run
  obtain ⟨it0,begin0,run1⟩ := step run
  obtain rfl : (⟨sections,0⟩ : core.slice.iter.Iter _) = it0 := got begin0
  obtain ⟨it1,begin1,run2⟩ := step run1
  obtain rfl : (⟨⟨sections,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter _)) = it1 := got begin1
  obtain ⟨⟨o,state1,names1⟩,looped,run3⟩ := step run2
  obtain ⟨rfl,rfl,rfl⟩ : o = some () ∧ names1 = names' ∧ state1 = state' := by simpa using got run3
  refine rounds (left := fun x => sections.val.length-x.1.iter.i)
    (keeps := fun x => x.1.iter.slice = sections ∧ x.1.count.val = x.1.iter.i ∧ ∃ ns', Gathered rules (done ++ listing file.val (sections.val.take x.1.iter.i)) x.2.1 ns' ∧
      Remembers rules x.2.2 ns')
    (post := fun x => x.1 = some () → ∃ ns', Gathered rules (done ++ listing file.val sections.val) x.2.1 ns' ∧ Remembers rules x.2.2 ns') ?_ ?_ _ _
    ⟨rfl,rfl,ns,by simpa [listing] using h,r⟩ looped rfl
  · rintro ⟨it,st,nm⟩ ⟨it',st',nm'⟩ ⟨sl,at_,ns',h',r'⟩ one
    change parallel.gather_file_loop.body _ _ _ _ _ _ _ _ _ _ = _ at one
    unfold parallel.gather_file_loop.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    dsimp only at sl at_ h' r'
    rcases numbered_is next with ⟨rfl,_⟩ | ⟨s,rfl,s_,sl',i',c'⟩
    · simp at one1
    rw [sl] at s_
    obtain ⟨a,a_,one2⟩ := step one1
    obtain rfl := atomAt_is a_
    obtain ⟨⟨o2,nm1,st1⟩,seen,one3⟩ := step one2
    cases o2 with
    | none => simp [core.option.Try.branch] at one3
    | some spot =>
    simp only [uncurry,core.option.Try.branch,bind_ok] at one3
    obtain ⟨v,v_,one4⟩ := step one3
    obtain ⟨rfl,rfl,rfl⟩ : it1 = it' ∧ _ = st' ∧ nm1 = nm' := by simpa using got one4
    have less := (List.getElem?_eq_some_iff.mp s_).1
    have size : (done ++ listing file.val (sections.val.take it.iter.i)).length = done.length+it.iter.i := by
      rw [List.length_append]; simp [listing]; omega
    obtain ⟨ns1,g1,t1,w1,r1,e1,c1⟩ := visit_is h'.groups (by have := h'.count; omega) r' (fits s (List.mem_of_getElem? s_)) seen
    have grown : done ++ listing file.val (sections.val.take (it.iter.i+1)) = (done ++ listing file.val (sections.val.take it.iter.i)) ++ [(atomAt file.val it.count.val,s)] := by
      rw [listing_more s_,at_,List.append_assoc]
    refine ⟨⟨sl'.trans sl,by dsimp only; omega,ns1,?_,r1⟩,by dsimp only; omega⟩
    dsimp only
    rw [i',grown]
    refine ⟨g1,?_,?_⟩
    · show List.Forall₂ (Tells rules st1.groups.val) _ v.val
      rw [pushed v_,e1]
      exact List.rel_append (h'.spots.imp fun _ _ t => t.grow w1) (.cons t1 .nil)
    · show total st1.groups.val ≤ _
      rw [List.length_append]; have := h'.count; simp only [List.length_singleton]; omega
  · rintro ⟨it,st,nm⟩ ⟨o0,st',nm'⟩ ⟨sl,at_,ns',h',r'⟩ one fine
    obtain rfl : o0 = some () := fine
    change parallel.gather_file_loop.body _ _ _ _ _ _ _ _ _ _ = _ at one
    unfold parallel.gather_file_loop.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    dsimp only at sl at_ h' r'
    rcases numbered_is next with ⟨rfl,past⟩ | ⟨s,rfl,_⟩
    · obtain ⟨rfl,rfl⟩ : st = st' ∧ nm = nm' := by simpa using got one1
      rw [List.take_of_length_le (by rw [← sl]; exact past)] at h'
      exact ⟨ns',h',r'⟩
    · obtain ⟨_,_,one2⟩ := step one1
      obtain ⟨⟨o2,_,_⟩,_,one3⟩ := step one2
      cases o2 with
      | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at one3
      | some spot =>
        simp only [uncurry,core.option.Try.branch,bind_ok] at one3
        obtain ⟨_,_,one4⟩ := step one3
        simp at one4

/-- The sections of a file, if there is one with this number. -/
def sectionsOf (objects : List bald_macho_input.MachoObject) (f : Nat) : List Sec := ((objects[f]?).map (·.sections.val)).getD []

/-- The sections of some files with their atoms. -/
def listings (objects : List bald_macho_input.MachoObject) (files : List Nat) : List (AtomId × Sec) := files.flatMap fun f => listing f (sectionsOf objects f)

/-- **`gather`**: every section of the files has its spot, and the atoms that stay are in groups, each for one pair of names. -/
theorem gather_is {rules : parallel.Rules} {objects : Slice bald_macho_input.MachoObject} {files : Slice Std.Usize} {state : parallel.Run}
    (fits : ∀ o ∈ objects.val, ∀ s ∈ o.sections.val, Named s) (few : (listings objects.val (files.val.map (·.val))).length ≤ 2^32)
    (run : parallel.gather objects files rules = ok (some state)) : ∃ ns, Gathered rules (listings objects.val (files.val.map (·.val))) state ns := by
  unfold parallel.gather parallel.gather_loop at run
  obtain ⟨_,_,run1⟩ := step run
  obtain ⟨_,_,run2⟩ := step run1
  obtain ⟨_,_,run3⟩ := step run2
  obtain ⟨names,names_,run4⟩ := step run3
  obtain ⟨it0,begin_,run5⟩ := step run4
  obtain rfl : (⟨files,0⟩ : core.slice.iter.Iter _) = it0 := got begin_
  have fresh : names = ⟨none,false,false,none,⟨none,⟨[]⟩,⟨[]⟩⟩⟩ := by
    unfold parallel.Names.Insts.CoreDefaultDefault.default at names_
    obtain ⟨_,a,n1⟩ := step names_
    obtain ⟨_,b,n2⟩ := step n1
    obtain ⟨_,c,n3⟩ := step n2
    obtain ⟨_,d,n4⟩ := step n3
    unfold Routes.Insts.CoreDefaultDefault.default at d
    obtain ⟨_,e,d1⟩ := step d
    obtain ⟨_,f,d2⟩ := step d1
    obtain ⟨_,g,d3⟩ := step d2
    obtain rfl := got n4
    obtain rfl := got a
    obtain rfl := got b
    obtain rfl := got c
    obtain rfl := got d3
    obtain rfl := got e
    obtain rfl := got f
    obtain rfl := got g
    rfl
  subst fresh
  have upto : ∀ i, (listings objects.val ((files.val.take i).map (·.val))).length ≤ (listings objects.val (files.val.map (·.val))).length := by
    intro i
    have : files.val.map (·.val) = (files.val.take i).map (·.val) ++ (files.val.drop i).map (·.val) := by rw [← List.map_append,List.take_append_drop]
    rw [this]; unfold listings; rw [List.flatMap_append,List.length_append]; omega
  refine rounds (left := fun x => files.val.length-x.1.i)
    (keeps := fun x => x.1.slice = files ∧ ∃ ns, Gathered rules (listings objects.val ((files.val.take x.1.i).map (·.val))) x.2.1 ns ∧ Remembers rules x.2.2 ns)
    (post := fun r => ∀ state, r = some state → ∃ ns, Gathered rules (listings objects.val (files.val.map (·.val))) state ns) ?_ ?_ _ _
    ⟨rfl,[],⟨.nil,by simp [listings,alloc.vec.Vec.with_capacity],by simp [total]⟩,.none,by simp⟩ run5 state rfl
  · rintro ⟨it,st,nm⟩ ⟨it',st',nm'⟩ ⟨sl,ns,h,r⟩ one
    change parallel.gather_loop.body _ _ _ _ _ _ _ _ _ _ = _ at one
    unfold parallel.gather_loop.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    dsimp only at sl h r
    rcases MachoSteps.next_is next with ⟨rfl,_⟩ | ⟨f,rfl,f_,sl',i'⟩
    · simp at one1
    rw [sl] at f_
    obtain ⟨secs,secs_,one2⟩ := step one1
    obtain ⟨⟨o2,nm1,st1⟩,seen,one3⟩ := step one2
    cases o2 with
    | none => simp [core.option.Try.branch] at one3
    | some u =>
    simp only [uncurry,core.option.Try.branch,bind_ok] at one3
    obtain ⟨rfl,rfl,rfl⟩ : it1 = it' ∧ st1 = st' ∧ nm1 = nm' := by simpa using got one3
    unfold parallel.sections at secs_
    obtain ⟨m,m_,secs1⟩ := step secs_
    obtain rfl := got secs1
    have there := indexed m_
    have less := (List.getElem?_eq_some_iff.mp f_).1
    have grown : listings objects.val ((files.val.take (it.i+1)).map (·.val)) = listings objects.val ((files.val.take it.i).map (·.val)) ++ listing f.val m.sections.val := by
      rw [List.take_add_one,f_]
      simp [listings,sectionsOf,there]
    have same : (alloc.vec.Vec.deref m.sections).val = m.sections.val := by simp [alloc.vec.Vec.deref]
    have most := upto (it.i+1)
    rw [grown,List.length_append] at most
    obtain ⟨ns1,h1,r1⟩ := gather_file_is h r (by rw [same]; exact fits m (List.mem_of_getElem? there)) (by
      rw [same]
      have : (listing f.val m.sections.val).length = m.sections.val.length := by simp [listing]
      omega) seen
    rw [same] at h1
    refine ⟨⟨sl'.trans sl,ns1,?_,r1⟩,by dsimp only; omega⟩
    dsimp only
    rw [i',grown]; exact h1
  · rintro ⟨it,st,nm⟩ out ⟨sl,ns,h,r⟩ one state rfl
    change parallel.gather_loop.body _ _ _ _ _ _ _ _ _ _ = _ at one
    unfold parallel.gather_loop.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    dsimp only at sl h r
    rcases MachoSteps.next_is next with ⟨rfl,past⟩ | ⟨f,rfl,_⟩
    · obtain rfl : st = state := by simpa using got one1
      rw [List.take_of_length_le (by rw [← sl]; exact past)] at h
      exact ⟨ns,h⟩
    · obtain ⟨_,_,one2⟩ := step one1
      obtain ⟨⟨o2,_,_⟩,_,one3⟩ := step one2
      cases o2 <;> simp [core.option.Try.branch,core.option.FromResidual.from_residual] at one3

#print axioms gather_is
end MachoGather
