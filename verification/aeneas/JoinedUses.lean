import FoundReferences
/-! Bald puts the uses of undefined names of all files together, in the order of the files: where each name is used first, and the places that an error lists. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_undefined_diagnose.bald_undefined_collect
open bald_input_types (GlobalId)
open bald_undefined_references (Locations)
open core.iter.traits.iterator
open std.collections.hash.map (HashMap)
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- A place: a file, a section and an offset. -/
abbrev Site := Std.Usize × Std.Usize × Std.U64

/-- What a map says about a key. -/
def look {V : Type} (m : HashMap GlobalId V) (k : GlobalId) : Option V := (m.entries.find? fun e => decide (k = e.1)).map Prod.snd

/-- The places of one name. -/
def sites (us : List (GlobalId × Site)) (g : GlobalId) : List Site := (us.filter fun u => decide (u.1 = g)).map Prod.snd

theorem sites_append (us vs : List (GlobalId × Site)) (g : GlobalId) : sites (us ++ vs) g = sites us g ++ sites vs g := by simp [sites]

/-- The maps list these uses. -/
structure Lists (limit : Nat) (us : List (GlobalId × Site)) (first : HashMap GlobalId Std.Usize) (all : HashMap GlobalId Locations) : Prop where
  first : ∀ g, look first g = (sites us g).head?.map (·.1)
  none_ : ∀ g, sites us g = [] → look all g = none
  some_ : ∀ g, sites us g ≠ [] → ∃ l, look all g = some l ∧ l.sites.val = (sites us g).take limit ∧ l.count.val = (sites us g).length

theorem few (us : List (GlobalId × Site)) (g : GlobalId) : (sites us g).length ≤ us.length := by
  simp only [sites,List.length_map]; exact List.length_filter_le _ _

/-- One more use. -/
theorem use_added (limit : Std.Usize) (file sec : Std.Usize) (offset : Std.U64) (g : GlobalId) {us : List (GlobalId × Site)} (room : us.length < Std.Usize.max) {first : HashMap GlobalId Std.Usize}
    {all : HashMap GlobalId Locations} (lists : Lists limit.val us first all) (it rest : alloc.vec.into_iter.IntoIter (GlobalId × Std.Usize × Std.U64))
    (next : alloc.vec.into_iter.IteratorIntoIter.next it = ok (some (g,sec,offset),rest)) :
    ∃ first' all', join_loop0_loop0.body limit file it first all = ok (cont (rest,first',all')) ∧ Lists limit.val (us ++ [(g,file,sec,offset)]) first' all' := by
  have eq (x : GlobalId) : bald_input_types.GlobalId.Insts.CoreCmpEq.partialEqInst.eq g x = ok (decide (g = x)) := rfl
  obtain ⟨e,put,re,ri,after⟩ := HashMap.entry_or_insert.spec bald_input_types.GlobalId.Insts.CoreCmpEq first g file eq
  let fresh : Locations := ⟨alloc.vec.Vec.new _,0#usize⟩
  obtain ⟨e',put',re',ri',after'⟩ := HashMap.entry_or_insert.spec bald_input_types.GlobalId.Insts.CoreCmpEq all g fresh eq
  let old : Locations := (look all g).getD fresh
  have facts : old.sites.val = (sites us g).take limit.val ∧ old.count.val = (sites us g).length := by
    by_cases h : sites us g = []
    · simp only [old,lists.none_ g h,h]; simp [fresh]
    · obtain ⟨l,is,a,b⟩ := lists.some_ g h
      simp only [old,is]; exact ⟨a,b⟩
  have limited := few us g
  obtain ⟨n,add,add',vn⟩ := Straight.plusSize old.count 1#usize (by change old.count.val + 1 ≤ _; omega)
  replace vn : n.val = old.count.val + 1 := vn
  obtain ⟨v,push,is⟩ : ∃ v, (if alloc.vec.Vec.len old.sites < limit then alloc.vec.Vec.push old.sites (file,sec,offset) else ok old.sites) = ok v ∧
      v.val = (sites us g ++ [(file,sec,offset)]).take limit.val := by
    have size : (alloc.vec.Vec.len old.sites).val = old.sites.val.length := by simp
    have len := congrArg List.length facts.1
    rw [List.length_take] at len
    by_cases more : alloc.vec.Vec.len old.sites < limit
    · rw [UScalar.lt_equiv,size] at more
      obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec old.sites (file,sec,offset) (by omega))
      refine ⟨v,by simp only [show alloc.vec.Vec.len old.sites < limit by rw [UScalar.lt_equiv,size]; exact more,ite_true,push],?_⟩
      have short : (sites us g).length < limit.val := by omega
      rw [show v.val = old.sites.val ++ [(file,sec,offset)] by simpa using is,facts.1,List.take_of_length_le (by omega),List.take_of_length_le (by simp; omega)]
    · refine ⟨old.sites,by simp only [more,ite_false],?_⟩
      rw [UScalar.lt_equiv,size] at more
      rw [facts.1,List.take_append_of_le_length (by omega)]
  refine ⟨⟨(put ((look first g).getD file)).entries⟩,⟨(put' ⟨v,n⟩).entries⟩,?_,?_⟩
  · unfold join_loop0_loop0.body
    have pushed : Locations.push old (file,sec,offset) limit = ok ⟨v,n⟩ := by
      unfold Locations.push
      simp only [push,add,add',lift,bind_ok,bind_tc_ok]
    have default_ : bald_undefined_references.Locations.Insts.CoreDefaultDefault.default = ok fresh := by
      simp [bald_undefined_references.Locations.Insts.CoreDefaultDefault.default,fresh,alloc.vec.Vec.Insts.CoreDefaultDefault.default,core.default.DefaultUsize.default]
      rfl
    have pushed : Locations.push (((all.entries.find? fun e => decide (g = e.1)).map Prod.snd).getD fresh) (file,sec,offset) limit = ok ⟨v,n⟩ := pushed
    simp only [next,uncurry,bind_ok,bind_tc_ok,re,ri,re',std.collections.hash.map.EntryAKVGlobal.or_default,default_,ri',pushed]
    rfl
  · have one (k : GlobalId) : sites (us ++ [(g,file,sec,offset)]) k = sites us k ++ if g = k then [(file,sec,offset)] else [] := by
      rw [sites_append]; congr 1; by_cases h : g = k <;> simp [sites,h]
    constructor
    · intro k
      rw [one]
      change ((put ((look first g).getD file)).entries.find? _).map _ = _
      rw [after]
      by_cases h : k = g
      · subst h
        simp only [ite_true]
        rw [lists.first k]
        cases sites us k <;> simp
      · simp only [h,ite_false,show ¬g = k from fun x => h x.symm,List.append_nil]; exact lists.first k
    · intro k none_
      rw [one,List.append_eq_nil_iff] at none_
      have h : ¬k = g := by rintro rfl; simp at none_
      change ((put' _).entries.find? _).map _ = _
      rw [after']; simp only [h,ite_false]
      exact lists.none_ k none_.1
    · intro k some_
      rw [one] at some_ ⊢
      by_cases h : k = g
      · subst h
        refine ⟨⟨v,n⟩,?_,?_,?_⟩
        · change ((put' _).entries.find? _).map _ = _
          rw [after']; simp
        · simp only [ite_true]; exact is
        · simp only [ite_true,List.length_append,List.length_cons,List.length_nil]
          rw [vn,facts.2]
      · have h' : ¬g = k := fun x => h x.symm
        simp only [h',ite_false,List.append_nil] at some_ ⊢
        obtain ⟨l,a,b⟩ := lists.some_ k some_
        refine ⟨l,?_,b⟩
        change ((put' _).entries.find? _).map _ = _
        rw [after']; simp only [h,ite_false]; exact a

/-- The uses in one file. -/
def placed (file : Std.Usize) (l : List Use) : List (GlobalId × Site) := l.map fun u => (u.1,file,u.2.1,u.2.2)

theorem file_exact (limit file : Std.Usize) {it : alloc.vec.into_iter.IntoIter Use} {l : List Use} (h : (IteratorVecIntoIter Use).Yields it l) :
    ∀ {us : List (GlobalId × Site)} {first : HashMap GlobalId Std.Usize} {all : HashMap GlobalId Locations}, us.length + l.length ≤ Std.Usize.max → Lists limit.val us first all →
      ∃ first' all', join_loop0_loop0 it first all limit file = ok (first',all') ∧ Lists limit.val (us ++ placed file l) first' all' := by
  induction h with
  | nil stop =>
    intro us first all _ lists
    refine ⟨first,all,?_,by simpa [placed] using lists⟩
    have stop : alloc.vec.into_iter.IteratorIntoIter.next _ = _ := stop
    unfold join_loop0_loop0
    refine LoopRounds.last ?_
    simp only [join_loop0_loop0.body,stop,uncurry,bind_ok,bind_tc_ok]
  | @cons s rest x xs next _ ih =>
    intro us first all room lists
    obtain ⟨g,sec,offset⟩ := x
    simp only [List.length_cons] at room
    obtain ⟨f1,a1,body,lists1⟩ := use_added limit file sec offset g (by omega) lists s rest next
    obtain ⟨f2,a2,run,lists2⟩ := ih (us := us ++ [(g,file,sec,offset)]) (by simp; omega) lists1
    refine ⟨f2,a2,?_,by simpa [placed,List.append_assoc] using lists2⟩
    unfold join_loop0_loop0 at run ⊢
    exact (LoopRounds.more body).trans run

private abbrev extend := std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectExtend.extend bald_input_types.GlobalId.Insts.CoreCmpEq bald_input_types.GlobalId.Insts.CoreHashHash
  rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.iter.traits.collect.IntoIteratorVec GlobalId)

/-- The set of the names with a use in a discarded section. -/
theorem extended (v : alloc.vec.Vec GlobalId) (s : std.collections.hash.set.HashSet GlobalId) : ∃ s', extend s v = ok s' ∧ ∀ g, g ∈ s'.keys ↔ g ∈ s.keys ∨ g ∈ v.val := by
  obtain ⟨f,start,round⟩ : ∃ f : alloc.vec.into_iter.IntoIter GlobalId × std.collections.hash.set.HashSet GlobalId → Result (ControlFlow _ (std.collections.hash.set.HashSet GlobalId)),
      extend s v = (ok v >>= fun i => loop f (i,s)) ∧ ∀ it s, f (it,s) = (do
        let (o,i) ← alloc.vec.into_iter.IteratorIntoIter.next it
        match o with
        | none => ok (.done s)
        | some x => do
          let (_,s) ← std.collections.hash.set.HashSet.insert bald_input_types.GlobalId.Insts.CoreCmpEq s x
          ok (.cont (i,s))) := ⟨_,rfl,fun it s => by
    refine congrArg (Bind.bind (alloc.vec.into_iter.IteratorIntoIter.next it)) (funext fun p => ?_)
    obtain ⟨o,i⟩ := p
    cases o <;> rfl⟩
  rw [start]
  suffices go : ∀ {it l}, (IteratorVecIntoIter GlobalId).Yields it l → ∀ s, ∃ s', loop f (it,s) = ok s' ∧ ∀ g, g ∈ s'.keys ↔ g ∈ s.keys ∨ g ∈ l by
    obtain ⟨s',run,mem⟩ := go (Iterator.Yields.ofVec v) s
    exact ⟨s',(bind_tc_ok _ _).trans run,mem⟩
  intro it l h
  induction h with
  | nil stop =>
    have stop : alloc.vec.into_iter.IteratorIntoIter.next _ = _ := stop
    exact fun s => ⟨s,LoopRounds.last (by rw [round]; simp only [stop,uncurry,bind_ok,bind_tc_ok]),by simp⟩
  | @cons i rest x xs next _ ih =>
    intro s
    have next : alloc.vec.into_iter.IteratorIntoIter.next i = _ := next
    have look : std.collections.hash.set.search (core.borrow.Borrow.Blanket GlobalId) bald_input_types.GlobalId.Insts.CoreCmpEq x s.keys = ok (decide (x ∈ s.keys)) := by
      have := std.collections.hash.set.HashSet.contains.spec (core.borrow.Borrow.Blanket GlobalId) bald_input_types.GlobalId.Insts.CoreCmpEq s x id (fun _ _ => rfl) (fun _ => rfl)
      simpa [std.collections.hash.set.HashSet.contains] using this
    obtain ⟨b,s1,ins,in1⟩ : ∃ b s1, std.collections.hash.set.HashSet.insert bald_input_types.GlobalId.Insts.CoreCmpEq s x = ok (b,s1) ∧ ∀ g, g ∈ s1.keys ↔ g ∈ s.keys ∨ g = x := by
      by_cases there : x ∈ s.keys
      · refine ⟨false,s,by simp [std.collections.hash.set.HashSet.insert,look,there],fun g => ⟨.inl,?_⟩⟩
        rintro (h | rfl)
        · exact h
        · exact there
      · refine ⟨true,⟨x :: s.keys⟩,by simp [std.collections.hash.set.HashSet.insert,look,there],fun g => ?_⟩
        simp only [List.mem_cons]; exact or_comm
    obtain ⟨s2,run,in2⟩ := ih s1
    refine ⟨s2,(LoopRounds.more (y := (rest,s1)) ?_).trans run,fun g => ?_⟩
    · rw [round]; simp only [next,ins,uncurry,bind_ok,bind_tc_ok]
    · rw [in2,in1,List.mem_cons,or_assoc]

/-- The number of a file. -/
def numbered (n : Nat) : Std.Usize := ⟨BitVec.ofNat _ n⟩

theorem numbered_val {n : Nat} {i : Std.Usize} (is : i.val = n) : i = numbered n := by
  apply UScalar.eq_of_val_eq
  rw [is]
  change n = (BitVec.ofNat _ n).toNat
  rw [BitVec.toNat_ofNat,← is]
  exact (Nat.mod_eq_of_lt i.hBounds).symm

/-- All uses, in the order of the files, which are numbered from `n`. -/
def joined : Nat → List Uses → List (GlobalId × Site)
  | _,[] => []
  | n,f :: fs => placed (numbered n) f.1.val ++ joined (n + 1) fs

private theorem files_exact (limit : Std.Usize) {it : alloc.vec.into_iter.IntoIter Uses} {fs : List Uses} (h : (IteratorVecIntoIter Uses).Yields it fs) :
    ∀ {n : Std.Usize} {us : List (GlobalId × Site)} {first : HashMap GlobalId Std.Usize} {all : HashMap GlobalId Locations} {dead : std.collections.hash.set.HashSet GlobalId},
      n.val + fs.length ≤ Std.Usize.max → us.length + (joined n.val fs).length ≤ Std.Usize.max → Lists limit.val us first all →
        ∃ first' dead' all', join_loop0 ⟨it,n⟩ first dead all limit = ok (first',dead',all') ∧ Lists limit.val (us ++ joined n.val fs) first' all' ∧
          ∀ g, g ∈ dead'.keys ↔ g ∈ dead.keys ∨ ∃ f ∈ fs, g ∈ f.2.val := by
  induction h with
  | nil stop =>
    intro n us first all dead _ _ lists
    have stop : alloc.vec.into_iter.IteratorIntoIter.next _ = _ := stop
    refine ⟨first,dead,all,?_,by simpa [joined] using lists,by simp⟩
    unfold join_loop0
    refine LoopRounds.last ?_
    simp only [join_loop0.body,core.iter.adapters.enumerate.IteratorEnumerate.next,stop,uncurry,bind_ok,bind_tc_ok]
  | @cons s rest x xs next _ ih =>
    intro n us first all dead size room lists
    have next : alloc.vec.into_iter.IteratorIntoIter.next s = _ := next
    obtain ⟨live,gone⟩ := x
    simp only [List.length_cons] at size
    simp only [joined,List.length_append] at room
    have same := numbered_val (n := n.val) (i := n) rfl
    obtain ⟨m,add,add',vm⟩ := Straight.plusSize n 1#usize (by change n.val + 1 ≤ _; omega)
    replace vm : m.val = n.val + 1 := vm
    obtain ⟨f1,a1,run1,lists1⟩ := file_exact limit n (Iterator.Yields.ofVec live) (us := us) (by simp [placed] at room; omega) lists
    obtain ⟨d1,run2,in1⟩ := extended gone dead
    obtain ⟨f2,d2,a2,run,lists2,in2⟩ := ih (n := m) (us := us ++ placed n live.val) (first := f1) (all := a1) (dead := d1) (by omega)
      (by rw [vm,List.length_append]; rw [← same] at room; omega) lists1
    refine ⟨f2,d2,a2,?_,?_,?_⟩
    · unfold join_loop0 at run ⊢
      refine (LoopRounds.more ?_).trans run
      have live_ : alloc.vec.IntoIteratorVec.into_iter live = ok live := rfl
      have gone_ : std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectExtend.extend bald_input_types.GlobalId.Insts.CoreCmpEq bald_input_types.GlobalId.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.iter.traits.collect.IntoIteratorVec GlobalId) dead gone = ok d1 := run2
      simp only [join_loop0.body,core.iter.adapters.enumerate.IteratorEnumerate.next,next,add,uncurry,bind_ok,bind_tc_ok,live_,gone_,lift,add']
      refine (bind_tc_ok _ _).trans ?_
      simp only [run1,uncurry,bind_ok,bind_tc_ok]
    · rw [vm,List.append_assoc] at lists2
      simpa only [joined,← same] using lists2
    · intro g
      rw [in2,in1]
      simp only [List.mem_cons,exists_eq_or_imp,or_assoc]

/-- **The uses of all files.** For each name, `join` returns the file that uses it first and the first places of its uses: six in GNU mode, of which the last only says that there
are more, and three in LLD mode. It knows every name with a use, and the names that a discarded section uses. -/
theorem join_exact (files : alloc.vec.Vec Uses) (lld : Bool) (room : (joined 0 files.val).length ≤ Std.Usize.max) : ∃ first dead all, join files lld = ok (first,dead,all) ∧
    Lists (if lld then 3 else 6) (joined 0 files.val) first all ∧ ∀ g, g ∈ dead.keys ↔ ∃ f ∈ files.val, g ∈ f.2.val := by
  let limit : Std.Usize := if lld then 3#usize else 6#usize
  have empty : Lists limit.val [] (⟨[]⟩ : HashMap GlobalId Std.Usize) (⟨[]⟩ : HashMap GlobalId Locations) := ⟨by simp [look,sites],by simp [look],by simp [sites]⟩
  obtain ⟨first,dead,all,run,lists,in_⟩ := files_exact limit (Iterator.Yields.ofVec files) (n := 0#usize) (us := []) (first := ⟨[]⟩) (all := ⟨[]⟩) (dead := ⟨[]⟩)
    (by change 0 + _ ≤ _; have := files.property; scalar_tac) (by simpa using room) empty
  refine ⟨first,dead,all,?_,?_,by simpa using in_⟩
  · unfold join
    have start : core.iter.traits.iterator.Iterator.enumerate.trait_default (IteratorVecIntoIter Uses) files = ok ⟨files,0#usize⟩ := rfl
    have into : alloc.vec.IntoIteratorVec.into_iter files = ok files := rfl
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,into,bind_ok,bind_tc_ok]
    rw [show (if lld = true then ok 3#usize else ok 6#usize : Result Std.Usize) = ok limit by cases lld <;> rfl]
    refine (bind_tc_ok _ _).trans ((bind_tc_ok _ _).trans ?_)
    change (Iterator.enumerate.trait_default (IteratorVecIntoIter Uses) files >>= _) = _
    rw [start]
    exact (bind_tc_ok _ _).trans run
  · have : limit.val = if lld then 3 else 6 := by cases lld <;> rfl
    rw [this] at lists; simpa using lists

/-- A name with a use has a file and a place, so GNU mode has something to report. -/
theorem used_found {limit : Nat} (some_ : 0 < limit) {us : List (GlobalId × Site)} {first : HashMap GlobalId Std.Usize} {all : HashMap GlobalId Locations} (lists : Lists limit us first all)
    {g : GlobalId} {place : Site} (mem : (g,place) ∈ us) : (look first g).isSome ∧ ∃ l, look all g = some l ∧ l.sites.val ≠ [] := by
  have used : sites us g ≠ [] := by
    intro e
    have : place ∈ sites us g := by simp only [sites,List.mem_map,List.mem_filter]; exact ⟨(g,place),⟨mem,by simp⟩,rfl⟩
    rw [e] at this; cases this
  obtain ⟨l,is,listed,_⟩ := lists.some_ g used
  refine ⟨?_,l,is,?_⟩
  · rw [lists.first]; cases e : sites us g with
    | nil => exact absurd e used
    | cons => rfl
  · rw [listed]; cases e : sites us g with
    | nil => exact absurd e used
    | cons a rest => cases limit with
      | zero => omega
      | succ => simp

#print axioms join_exact
#print axioms used_found
end bald_undefined_diagnose.bald_undefined_collect
