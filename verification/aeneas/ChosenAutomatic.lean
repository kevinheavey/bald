import ChosenExports

/-! **What a DLL exports that nobody named.** `add_automatic` exports a definition, unless something else has that name already and does not give
way to it, and `only_objects` says which names give way: those that only objects export. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_export_merge
open bald_pe_export_merge.bald_pe_export_request (ExportRequest)
open std.collections.hash.map (HashMap)
open std.collections.hash.set (HashSet)
open PartialLoop (bound returns)
open ParseRun (same)
open PeParts (spelled)
open ChosenMerge (left_over told windows_merged settle_mem)
open ChosenRequest ChosenMaps ChosenFate ChosenNumbers PeLink.Link PeLink.Meaning
namespace ChosenAutomatic
set_option linter.unusedSimpArgs false

private theorem same_as (a b : Name) : bstr.bstring.BString.Insts.CoreCmpEq.partialEqInst.eq a b = ok (decide (a = b)) := by
  change bstr.bstring.BString.Insts.CoreCmpPartialEqBString.eq a b = _
  rw [name_eq,ok.injEq]
  exact Bool.eq_iff_iff.mpr (by simp [same_name])

private theorem equal (a b : Name) : bstr.bstring.BString.Insts.CoreCmpPartialEqBString.eq a b = ok (decide (a = b)) := same_as a b

private theorem borrowed (a : Name) : core.borrow.Borrow.Blanket.borrow a = ok a := rfl

/-! ## Sets of names -/

private theorem searched (s : List Name) (k : Name) : std.collections.hash.set.search (core.borrow.Borrow.Blanket Name)
    bstr.bstring.BString.Insts.CoreCmpEq k s = ok (decide (k ∈ s)) := by
  have := HashSet.contains.spec (core.borrow.Borrow.Blanket Name) bstr.bstring.BString.Insts.CoreCmpEq ⟨s⟩ k id (fun _ _ => rfl) fun x => same_as x k
  rwa [List.map_id] at this

theorem put_ok (s : HashSet Name) (k : Name) : ∃ b s', HashSet.insert bstr.bstring.BString.Insts.CoreCmpEq s k = ok (b,s') ∧
    ∀ j, j ∈ s'.keys ↔ j = k ∨ j ∈ s.keys := by
  refine ⟨_,_,HashSet.insert.spec _ s k fun y => same_as y k,fun j => ?_⟩
  split
  · exact ⟨.inr,fun h => h.elim (fun h => h ▸ ‹_›) id⟩
  · simp

/-- Taking a name out says whether it was there. -/
theorem remove_ok {S H : Type} {hash hash' : core.hash.Hash Name} {build : core.hash.BuildHasher S H} (s : HashSet Name) (k : Name) :
    ∃ s', bald_pe_export_merge.std.collections.hash.set.HashSet.remove bstr.bstring.BString.Insts.CoreCmpEq hash build (core.borrow.Borrow.Blanket Name) hash'
      bstr.bstring.BString.Insts.CoreCmpEq s k = ok (decide (k ∈ s.keys),s') ∧ ∀ j, j ∈ s'.keys ↔ j ∈ s.keys ∧ j ≠ k := by
  have loop (l : List Name) : (l.foldrM (fun (x : Name) (ks : List Name) => do
      let k' ← (core.borrow.Borrow.Blanket Name).borrow x
      let b ← bstr.bstring.BString.Insts.CoreCmpEq.partialEqInst.eq k' k
      ok (if b then ks else x :: ks)) []) = ok (l.filter fun x => decide (x ≠ k)) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.foldrM_cons,ih]
      by_cases is : x = k <;> simp [borrowed,equal,is]
  refine ⟨⟨s.keys.filter fun x => decide (x ≠ k)⟩,?_,fun j => by simp⟩
  unfold bald_pe_export_merge.std.collections.hash.set.HashSet.remove
  rw [searched,bind_ok,loop,bind_ok]

/-! ## Names that only objects export -/

/-- **A name gives way if one of the first `n` requests has it and no other one.** -/
theorem only_objects_ok {requests : Slice ExportRequest} {n : Std.Usize} {out} (ran : automatic.only_objects requests n = ok out) :
    ∀ k, k ∈ out.keys ↔ (∃ r ∈ requests.val.take n.val, r.name = k) ∧ ∀ r ∈ requests.val.drop n.val, r.name ≠ k := by
  unfold automatic.only_objects at ran
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  unfold automatic.only_objects_loop at ran
  refine returns (fun s => s.1.iter.slice = requests ∧ s.1.count.val = s.1.iter.i ∧ ∀ k, k ∈ s.2.keys ↔
      (∃ r ∈ (requests.val.take s.1.iter.i).take n.val, r.name = k) ∧ ∀ r ∈ (requests.val.take s.1.iter.i).drop n.val, r.name ≠ k)
    (fun out => ∀ k, k ∈ out.keys ↔ (∃ r ∈ requests.val.take n.val, r.name = k) ∧ ∀ r ∈ requests.val.drop n.val, r.name ≠ k) ?_ ⟨rfl,rfl,by simp⟩ ran
  rintro ⟨it,names⟩ r ⟨whole,counted,inv⟩ ran
  dsimp only at whole counted inv
  unfold automatic.only_objects_loop.body at ran
  obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at took
  obtain ⟨⟨x,rest⟩,next,took⟩ := bound took
  obtain ⟨still,ended,here⟩ := PartialLoop.next_element _ next
  cases x with
  | none =>
    cases same took
    cases same ran
    have := (ended rfl).1
    rw [whole] at this
    rwa [List.take_of_length_le this] at inv
  | some x =>
    obtain ⟨at_,step⟩ := here x rfl
    obtain ⟨count,more,took⟩ := bound took
    cases same took
    have plus : count.val = it.count.val+1 := by simpa using ParseRun.plus more
    rw [whole] at at_ still
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
    have longer : requests.val.take (it.iter.i+1) = requests.val.take it.iter.i ++ [x] := by rw [List.take_add_one,at_]; rfl
    have long : (requests.val.take it.iter.i).length = it.iter.i := by simp; omega
    dsimp only at ran step still
    by_cases small : it.count < n
    · change (if it.count < n then _ else _) = _ at ran
      rw [ite_eq_left small] at ran
      have small : it.count.val < n.val := small
      obtain ⟨_,e,ran⟩ := bound ran
      rw [name_clone] at e
      cases same e
      obtain ⟨b,s',put,mem⟩ := put_ok names x.name
      obtain ⟨_,e,ran⟩ := bound ran
      rw [put] at e
      cases same e
      cases same ran
      refine ⟨still,by dsimp only; omega,fun k => ?_⟩
      dsimp only
      rw [step,longer,mem,inv]
      generalize requests.val.take it.iter.i = so_far at long
      have : (so_far ++ [x]).length = it.iter.i+1 := by simp [long]
      rw [List.take_of_length_le (l := so_far ++ [x]) (by omega),List.drop_of_length_le (l := so_far ++ [x]) (by omega),
        List.take_of_length_le (l := so_far) (by omega),List.drop_of_length_le (l := so_far) (by omega)]
      constructor
      · rintro (rfl | ⟨⟨r,there,rfl⟩,_⟩)
        · exact ⟨⟨x,by simp,rfl⟩,by simp⟩
        · exact ⟨⟨r,by simp [there],rfl⟩,by simp⟩
      · rintro ⟨⟨r,there,rfl⟩,_⟩
        rcases List.mem_append.mp there with there | there
        · exact .inr ⟨⟨r,there,rfl⟩,by simp⟩
        · exact .inl (by rw [List.mem_singleton.mp there])
    · change (if it.count < n then _ else _) = _ at ran
      rw [ite_eq_right small] at ran
      have small : ¬it.count.val < n.val := small
      obtain ⟨s',cut,mem⟩ := remove_ok (hash := bstr.bstring.BString.Insts.CoreHashHash) (hash' := bstr.bstring.BString.Insts.CoreHashHash)
        (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher) names x.name
      obtain ⟨_,e,ran⟩ := bound ran
      rw [cut] at e
      cases same e
      cases same ran
      refine ⟨still,by dsimp only; omega,fun k => ?_⟩
      dsimp only
      rw [step,longer,mem,inv,List.take_append_of_le_length (by omega),List.drop_append_of_le_length (by omega)]
      simp only [List.mem_append,List.mem_singleton,and_assoc]
      refine and_congr_right fun _ => ⟨fun h r mem => ?_,fun h => ⟨fun r mem => h r (.inl mem),fun e => h x (.inr rfl) e.symm⟩⟩
      rcases mem with mem | rfl
      · exact h.1 r mem
      · exact fun e => h.2 e.symm

/-! ## One definition -/

/-- A request for a definition that nobody named. -/
def unnamed («name» target : Name) (data : Bool) : ExportRequest := ⟨«name»,target,.Local,.Auto,data,false,false,none⟩

/-- **A definition gets its name, unless something that does not give way has it already.** -/
theorem add_ok (m : HashMap Name ExportRequest) (s : HashSet Name) (k target : Name) (data : Bool) :
    ∃ m' s', automatic.add_automatic m s k target data = ok (m',s') ∧ (Once m → Once m') ∧ (∀ j, j ∈ s'.keys ↔ j ∈ s.keys ∧ j ≠ k) ∧
      ∀ q, held m' q = if q = k.bytes.val then (if k ∈ s.keys then none else held m q).or (some (unnamed k target data)) else held m q := by
  have look (m : HashMap Name ExportRequest) : MapLooks.look m k = held m k.bytes.val := by
    unfold MapLooks.look held
    congr 2
    funext e
    exact decide_eq_decide.mpr (by rw [same_name]; exact eq_comm)
  obtain ⟨s',cut,mem⟩ := remove_ok (hash := bstr.bstring.BString.Insts.CoreHashHash) (hash' := bstr.bstring.BString.Insts.CoreHashHash)
    (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher) s k
  -- What the map has once an object's request is gone.
  have gone : ∃ m1, (if decide (k ∈ s.keys) = true then (do
        let (_,m2) ← bald_pe_export_merge.std.collections.hash.map.HashMap.remove bstr.bstring.BString.Insts.CoreCmpEq bstr.bstring.BString.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket Name) bstr.bstring.BString.Insts.CoreHashHash
          bstr.bstring.BString.Insts.CoreCmpEq m k
        ok m2) else ok m) = ok m1 ∧ (Once m → Once m1) ∧
      ∀ q, held m1 q = if q = k.bytes.val ∧ k ∈ s.keys then none else held m q := by
    by_cases is : k ∈ s.keys
    · refine ⟨⟨m.entries.filter fun e => decide (k ≠ e.1)⟩,?_,fun h => List.Pairwise.filter _ h,fun q => ?_⟩
      · rw [ite_eq_left (by simpa using is)]
        unfold bald_pe_export_merge.std.collections.hash.map.HashMap.remove
        rw [MapLooks.found _ _ _ (same_as k),bind_ok]
        have : (fun (e : Name × ExportRequest) (es : List (Name × ExportRequest)) => (do
            let j ← (core.borrow.Borrow.Blanket Name).borrow e.1
            let b ← bstr.bstring.BString.Insts.CoreCmpEq.partialEqInst.eq k j
            ok (if b then es else e :: es) : Result _)) = fun (e : Name × ExportRequest) (es : List (Name × ExportRequest)) => (do
            let b ← bstr.bstring.BString.Insts.CoreCmpEq.partialEqInst.eq k e.1
            ok (if b then es else e :: es) : Result _) := by
          funext e es
          change (ok e.1 >>= _) = _
          rw [bind_tc_ok]
        rw [this,MapLooks.filtered _ k (same_as k)]
        simp only [bind_ok,bind_tc_ok]
        rfl
      · simp only [is,and_true]
        by_cases eq : q = k.bytes.val
        · rw [ite_eq_left eq]
          unfold held
          rw [Option.map_eq_none_iff,List.find?_eq_none]
          intro e there
          have := (List.mem_filter.mp there).2
          simp only [ne_eq,decide_not,Bool.not_eq_true',decide_eq_false_iff_not] at this
          simpa [eq] using fun h => this (same_name.mpr h.symm)
        · rw [ite_eq_right eq]
          unfold held
          rw [List.find?_filter]
          congr 2
          funext e
          by_cases at_ : e.1.bytes.val = q
          · have : k ≠ e.1 := fun h => eq (by rw [h,at_])
            simp [at_,this]
          · simp [at_]
    · exact ⟨m,ite_eq_right (by simpa using is),id,fun q => by simp [is]⟩
  obtain ⟨m1,run,once1,held1⟩ := gone
  have entered := MapLooks.entered bstr.bstring.BString.Insts.CoreCmpEq m1 k (same_as k)
  unfold automatic.add_automatic
  rw [look] at entered
  rcases entered with ⟨n,j,r,is,_,entry⟩ | ⟨is,entry⟩
  · refine ⟨m1,s',?_,once1,mem,fun q => ?_⟩
    · rw [cut,bind_ok]
      refine (congrArg (· >>= _) run).trans ?_
      rw [bind_tc_ok,entry,bind_ok]
      rfl
    · rw [held1] at is ⊢
      by_cases eq : q = k.bytes.val
      · subst eq
        by_cases old : k ∈ s.keys <;> simp_all
      · simp [eq]
  · refine ⟨⟨(k,unnamed k target data) :: m1.entries⟩,s',?_,fun h => ?_,mem,fun q => ?_⟩
    · rw [cut,bind_ok]
      refine (congrArg (· >>= _) run).trans ?_
      rw [bind_tc_ok,entry,bind_ok]
      simp only [bald_pe_export_merge.std.collections.hash.map.VacantEntry.key,name_clone,bind_ok,bind_tc_ok,bald_pe_export_request.ExportRequest.new,
        std.collections.hash.map.VacantEntry.insert]
      rfl
    · refine List.pairwise_cons.mpr ⟨fun e there same_ => ?_,once1 h⟩
      unfold held at is
      rw [Option.map_eq_none_iff,List.find?_eq_none] at is
      exact is e there (by simpa using same_.symm)
    · by_cases eq : q = k.bytes.val
      · subst eq
        have now : held ⟨(k,unnamed k target data) :: m1.entries⟩ k.bytes.val = some (unnamed k target data) := by simp [held]
        rw [now]
        rw [held1] at is
        by_cases old : k ∈ s.keys <;> simp_all
      · have later : held ⟨(k,unnamed k target data) :: m1.entries⟩ q = held m1 q := by simp [held,Ne.symm eq]
        rw [later,held1]
        simp [eq]

/-! ## All of them -/

/-- Definitions in the order of the objects: name, symbol, and whether it is data. -/
def adds : List (Name × Name × Bool) → HashMap Name ExportRequest → HashSet Name → Result (HashMap Name ExportRequest × HashSet Name)
  | [], m, s => ok (m,s)
  | d :: ds, m, s => do
    let (m,s) ← automatic.add_automatic m s d.1 d.2.1 d.2.2
    adds ds m s

/-- The request for the first definition with a name. -/
def first (ds : List (Name × Name × Bool)) (q : List Std.U8) : Option ExportRequest :=
  (ds.find? fun d => decide (d.1.bytes.val = q)).map fun d => unnamed d.1 d.2.1 d.2.2

/-- **The first definition with a name gets it, unless a request that does not give way has it.** -/
theorem adds_ok {ds : List (Name × Name × Bool)} : ∀ {m m' : HashMap Name ExportRequest} {s s' : HashSet Name}, adds ds m s = ok (m',s') → (Once m → Once m') ∧
    ∀ q, held m' q = match first ds q with
      | none => held m q
      | some r => (if ∃ k ∈ s.keys, k.bytes.val = q then none else held m q).or (some r) := by
  induction ds with
  | nil =>
    intro m m' s s' ran
    cases same ran
    exact ⟨id,fun q => rfl⟩
  | cons d ds ih =>
    intro m m' s s' ran
    unfold adds at ran
    obtain ⟨m1,s1,run,once,mem,holds⟩ := add_ok m s d.1 d.2.1 d.2.2
    obtain ⟨_,e,ran⟩ := bound ran
    rw [run] at e
    cases same e
    obtain ⟨once',holds'⟩ := ih ran
    refine ⟨once' ∘ once,fun q => ?_⟩
    rw [holds',holds]
    have given : (∃ k ∈ s1.keys, k.bytes.val = q) ↔ q ≠ d.1.bytes.val ∧ ∃ k ∈ s.keys, k.bytes.val = q := by
      constructor
      · rintro ⟨k,there,rfl⟩
        have := (mem k).mp there
        exact ⟨fun h => this.2 (same_name.mpr h),k,this.1,rfl⟩
      · rintro ⟨ne,k,there,rfl⟩
        exact ⟨k,(mem k).mpr ⟨there,fun h => ne (by rw [h])⟩,rfl⟩
    have own : (∃ k ∈ s.keys, k.bytes.val = d.1.bytes.val) ↔ d.1 ∈ s.keys :=
      ⟨fun ⟨k,there,is⟩ => same_name.mpr is ▸ there,fun h => ⟨_,h,rfl⟩⟩
    by_cases eq : q = d.1.bytes.val
    · subst eq
      have now : first (d :: ds) d.1.bytes.val = some (unnamed d.1 d.2.1 d.2.2) := by simp [first]
      rw [now]
      simp only [given,own,ite_true,ne_eq,not_true_eq_false,false_and,ite_false]
      cases first ds d.1.bytes.val <;> cases (if d.1 ∈ s.keys then none else held m d.1.bytes.val) <;> rfl
    · have later : first (d :: ds) q = first ds q := by simp [first,Ne.symm eq]
      rw [later]
      simp only [given,eq,ite_false,ne_eq,not_false_eq_true,true_and]

/-! ## With the requests that somebody made -/

/-- What the table shows of a wish. -/
def shown (w : Wish) : Wish := {w with marks := [], directive := false}

/-- The map has the requests that are wished. -/
structure Has (m : HashMap Name ExportRequest) (W : List Wish) : Prop where
  once : Once m
  key : ∀ k r, held m k = some r → listed r = k
  all : ∀ w ∈ W, ∃ k r, held m k = some r ∧ shown (wish (fun _ => []) (r,false)) = shown w
  none_else : ∀ k r, held m k = some r → ∃ w ∈ W, shown (wish (fun _ => []) (r,false)) = shown w

/-- What a DLL wishes for a definition. -/
def own (d : Name × Name × Bool) : Wish := {«name» := spelled d.1.bytes.val, target := spelled d.2.1.bytes.val}

private theorem unnamed_wish (d : Name × Name × Bool) : shown (wish (fun _ => []) (unnamed d.1 d.2.1 d.2.2,false)) = shown (own d) := rfl

/-- **Definitions join the requests as the claim says**, if a name leads to one symbol, and the names that give way are those that the claim has. -/
theorem joined_ok {ds : List (Name × Name × Bool)} {m m' : HashMap Name ExportRequest} {s s' : HashSet Name} {W : List Wish} {replace : Bool} (has : Has m W)
    (ran : adds ds m s = ok (m',s')) (single : ∀ a ∈ ds, ∀ b ∈ ds, a.1 = b.1 → a.2.1 = b.2.1)
    (gives : ∀ w ∈ W, (replace = true ∧ w.directive = true) ↔ ∃ k ∈ s.keys, spelled k.bytes.val = w.name) : Has m' (joined replace W (ds.map own)) := by
  obtain ⟨once,holds⟩ := adds_ok ran
  have called {w : Wish} {r : ExportRequest} (h : shown (wish (fun _ => []) (r,false)) = shown w) : w.name = spelled (listed r) := (congrArg Wish.name h).symm
  have text {a b : List Std.U8} : spelled a = spelled b ↔ a = b := ⟨SpelledOrder.spelled_inj,congrArg spelled⟩
  -- The definitions with a name.
  have some_first {q : List Std.U8} {r : ExportRequest} (h : first ds q = some r) : ∃ d ∈ ds, d.1.bytes.val = q ∧ r = unnamed d.1 d.2.1 d.2.2 := by
    obtain ⟨d,found,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨d,List.mem_of_find?_eq_some found,by simpa using List.find?_some found,rfl⟩
  have no_first {q : List Std.U8} (h : first ds q = none) : ∀ d ∈ ds, d.1.bytes.val ≠ q := by
    simpa [first] using h
  have among {q : List Std.U8} : (ds.map own).any (·.name == spelled q) = true ↔ ∃ d ∈ ds, d.1.bytes.val = q := by
    simp [own,text]
  -- What stays of the requests.
  have stays {w : Wish} : w ∈ W.filter (fun w => !(replace && w.directive && (ds.map own).any (·.name == w.name))) ↔
      w ∈ W ∧ ¬((replace = true ∧ w.directive = true) ∧ (ds.map own).any (·.name == w.name) = true) := by
    rw [List.mem_filter]
    simp only [Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true]
  have none_left {q : List Std.U8} (h : (if ∃ k ∈ s.keys, k.bytes.val = q then none else held m q) = none) (some_ : ∃ d ∈ ds, d.1.bytes.val = q) :
      (W.filter fun w => !(replace && w.directive && (ds.map own).any (·.name == w.name))).any (·.name == spelled q) = false := by
    refine List.any_eq_false.mpr fun w mem is => ?_
    have is : w.name = spelled q := by simpa using is
    obtain ⟨mem,no⟩ := stays.mp mem
    rw [is,among] at no
    have no : ¬(replace = true ∧ w.directive = true) := fun h => no ⟨h,some_⟩
    rw [gives w mem,is] at no
    simp only [text] at no
    rw [ite_eq_right no] at h
    obtain ⟨k,r,at_,same_⟩ := has.all w mem
    have := has.key k r at_
    rw [called same_,text] at is
    rw [← is,this,at_] at h
    cases h
  refine ⟨once has.once,fun k r at_ => ?_,fun w mem => ?_,fun k r at_ => ?_⟩
  · rw [holds] at at_
    cases is : first ds k with
    | none => rw [is] at at_; exact has.key k r at_
    | some x =>
      rw [is] at at_
      obtain ⟨d,_,here,rfl⟩ := some_first is
      cases old : (if ∃ j ∈ s.keys, j.bytes.val = k then none else held m k) with
      | none => simp only [old,Option.none_or,Option.some.injEq] at at_; rw [← at_]; exact here
      | some y =>
        simp only [old,Option.some_or,Option.some.injEq] at at_
        split at old
        · cases old
        · exact has.key k r (at_ ▸ old)
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨there,no⟩ := stays.mp mem
      obtain ⟨k,r,at_,same_⟩ := has.all w there
      refine ⟨k,r,?_,same_⟩
      rw [holds]
      cases is : first ds k with
      | none => exact at_
      | some x =>
        obtain ⟨d,md,here,_⟩ := some_first is
        have name_ : w.name = spelled k := by rw [called same_,has.key k r at_]
        rw [name_,among] at no
        have no : ¬(replace = true ∧ w.directive = true) := fun h => no ⟨h,d,md,here⟩
        rw [gives w there,name_] at no
        simp only [text] at no
        simp only [ite_eq_right no,at_,Option.some_or]
    · obtain ⟨mem,no⟩ := List.mem_filter.mp mem
      obtain ⟨d,md,rfl⟩ := List.mem_map.mp mem
      cases is : first ds d.1.bytes.val with
      | none => exact absurd rfl (no_first is d md)
      | some x =>
        obtain ⟨d',md',here,rfl⟩ := some_first is
        refine ⟨d.1.bytes.val,unnamed d'.1 d'.2.1 d'.2.2,?_,?_⟩
        · rw [holds,is]
          cases old : (if ∃ j ∈ s.keys, j.bytes.val = d.1.bytes.val then none else held m d.1.bytes.val) with
          | none => simp only [old,Option.none_or]
          | some r =>
            exfalso
            split at old
            · cases old
            · rename_i none_
              obtain ⟨w,mw,same_⟩ := has.none_else _ r old
              have name_ : w.name = spelled d.1.bytes.val := by rw [called same_,has.key _ r old]
              have : ¬(replace = true ∧ w.directive = true) := by
                rw [gives w mw,name_]
                simpa only [text] using none_
              have there := stays.mpr ⟨mw,fun h => this h.1⟩
              simp only [Bool.not_eq_true',List.any_eq_false] at no
              exact no w there (by simp [name_,own])
        · rw [unnamed_wish]
          have e : d'.1 = d.1 := same_name.mpr here
          simp only [own,e,single d' md' d md e]
  · rw [holds] at at_
    cases is : first ds k with
    | none =>
      rw [is] at at_
      obtain ⟨w,mw,same_⟩ := has.none_else k r at_
      have name_ : w.name = spelled k := by rw [called same_,has.key _ r at_]
      refine ⟨w,List.mem_append_left _ (stays.mpr ⟨mw,fun h => ?_⟩),same_⟩
      rw [name_,among] at h
      obtain ⟨_,d,md,here⟩ := h
      exact no_first is d md here
    | some x =>
      rw [is] at at_
      obtain ⟨d,md,here,rfl⟩ := some_first is
      cases old : (if ∃ j ∈ s.keys, j.bytes.val = k then none else held m k) with
      | none =>
        simp only [old,Option.none_or,Option.some.injEq] at at_
        subst at_
        refine ⟨own d,List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map_of_mem md,?_⟩),unnamed_wish d⟩
        have := none_left old ⟨d,md,here⟩
        rw [← here] at this
        simpa only [own,Bool.not_eq_true'] using this
      | some y =>
        simp only [old,Option.some_or,Option.some.injEq] at at_
        subst at_
        split at old
        · cases old
        · rename_i none_
          obtain ⟨w,mw,same_⟩ := has.none_else k y old
          have name_ : w.name = spelled k := by rw [called same_,has.key _ y old]
          refine ⟨w,List.mem_append_left _ (stays.mpr ⟨mw,fun h => none_ ?_⟩),same_⟩
          simpa only [name_,text] using (gives w mw).mp h.1

/-! ## The table -/

/-- For every wish there is one row, and for every row a wish. -/
theorem rows_ok {m : HashMap Name ExportRequest} {W : List Wish} (has : Has m W) {gnu numbered entries} (counted : assign_ordinals m gnu = ok (.Ok numbered))
    (table : table_entries numbered.deref = ok entries) :
    (∀ w ∈ W, ∃ r ∈ entries.val.map ChosenExports.row, r.Grants {w with directive := false}) ∧
      ∀ r ∈ entries.val.map ChosenExports.row, ∃ w ∈ W, r.Grants {w with directive := false} := by
  obtain ⟨rs,perm,made⟩ := numbers_ok counted
  have listed_ := entries_ok table (rs := rs) (by rwa [PeBytes.viewed])
  have there (r : ExportRequest) : r ∈ rs ↔ ∃ k, held m k = some r := by
    rw [perm.mem_iff,List.mem_map]
    constructor
    · rintro ⟨e,mem,rfl⟩
      exact ⟨_,(held_iff has.once).mpr ⟨e,mem,rfl,rfl⟩⟩
    · rintro ⟨k,at_⟩
      obtain ⟨e,mem,_,is⟩ := (held_iff has.once).mp at_
      exact ⟨e,mem,is⟩
  have fits {r : ExportRequest} {e : bald_pe_export.Entry} {w : Wish} (h : Lists r e) (same_ : shown (wish (fun _ => []) (r,false)) = shown w) :
      (ChosenExports.row e).Grants {w with directive := false} := by
    obtain ⟨called,nameless_,ordinal,target⟩ := ChosenExports.grants (marks := fun _ => []) h
    simp only [shown,Wish.mk.injEq] at same_
    obtain ⟨one,two,three,four,five,_⟩ := same_
    refine ⟨called.trans one,nameless_.trans five,?_,?_⟩
    · rw [← four]; exact ordinal
    · dsimp only
      rw [← three,← two]; exact target
  constructor
  · intro w mem
    obtain ⟨k,r,at_,same_⟩ := has.all w mem
    obtain ⟨i,lt,is⟩ := List.getElem_of_mem ((there r).mpr ⟨k,at_⟩)
    have lt' : i < entries.val.length := listed_.length_eq ▸ lt
    have here := listed_.get lt lt'
    simp only [List.get_eq_getElem,is] at here
    exact ⟨_,List.mem_map_of_mem (List.getElem_mem lt'),fits here same_⟩
  · intro r mem
    obtain ⟨e,there',rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,lt,is⟩ := List.getElem_of_mem there'
    have lt' : i < rs.length := listed_.length_eq ▸ lt
    obtain ⟨k,at_⟩ := (there _).mp (List.getElem_mem lt')
    obtain ⟨w,mw,same_⟩ := has.none_else k _ at_
    have here := listed_.get lt' lt
    simp only [List.get_eq_getElem,is] at here
    exact ⟨w,mw,fits here same_⟩

/-- A request that is left is one of the list, and an object made it unless one of the command has its name. -/
private theorem kept_from {marks : ExportRequest → List String} {requests : List ExportRequest} {n : Nat} {a : ExportRequest × Bool} (mem : a ∈ left_over marks requests n) :
    a.1 ∈ requests ∧ (a.2 = true ↔ (∃ r ∈ requests.take n, listed r = listed a.1) ∧ ∀ r ∈ requests.drop n, listed r ≠ listed a.1) := by
  obtain ⟨single,stands⟩ := windows_standing (wish marks) (fun a => (a.1,false)) (told requests n) fun _ => rfl
  have at_ := (standing_iff (wish marks) single).mpr ⟨mem,rfl⟩
  rw [stands] at at_
  obtain ⟨b,found,is⟩ := Option.map_eq_some_iff.mp at_
  have from_ : ∀ {l : List (ExportRequest × Bool)} {s b}, l.foldl (settle (wish marks)) s = some b → s = some b ∨ b ∈ l := settle_mem marks
  have inside : b ∈ told requests n := by
    rcases from_ found with h | h
    · cases h
    · have h := (List.mem_filter.mp h).1
      rw [List.partition_eq_filter_filter] at h
      rcases List.mem_append.mp h with h | h <;> exact (List.mem_filter.mp h).1
  have named {x : ExportRequest × Bool} : (wish marks x).name = (wish marks a).name ↔ listed x.1 = listed a.1 := ⟨SpelledOrder.spelled_inj,congrArg spelled⟩
  have first_ : b.1 = a.1 := by
    split at is
    · have := congrArg (fun x : ExportRequest × Bool => x.1) is
      exact this
    · rw [is]
  have command : (∃ x ∈ told requests n, (wish marks x).directive = false ∧ (wish marks x).name = (wish marks a).name) ↔ ∃ r ∈ requests.drop n, listed r = listed a.1 := by
    constructor
    · rintro ⟨x,mx,no,is⟩
      rcases List.mem_append.mp mx with mx | mx
      · obtain ⟨r,_,rfl⟩ := List.mem_map.mp mx
        cases no
      · obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mx
        exact ⟨r,mr,named.mp is⟩
    · rintro ⟨r,mr,is⟩
      exact ⟨(r,false),List.mem_append_right _ (List.mem_map_of_mem mr),rfl,named.mpr is⟩
  simp only [command] at is
  refine ⟨?_,?_⟩
  · rw [← first_]
    rcases List.mem_append.mp inside with h | h
    · obtain ⟨r,mr,rfl⟩ := List.mem_map.mp h
      exact List.mem_of_mem_take mr
    · obtain ⟨r,mr,rfl⟩ := List.mem_map.mp h
      exact List.mem_of_mem_drop mr
  · by_cases other_ : ∃ r ∈ requests.drop n, listed r = listed a.1
    · rw [ite_eq_left other_] at is
      obtain ⟨r,mr,e⟩ := other_
      constructor
      · intro h; rw [← is] at h; cases h
      · exact fun h => absurd e (h.2 r mr)
    · rw [ite_eq_right other_] at is
      subst is
      have none_ : ∀ r ∈ requests.drop n, listed r ≠ listed b.1 := fun r mr e => other_ ⟨r,mr,e⟩
      rcases List.mem_append.mp inside with h | h
      · obtain ⟨r,mr,rfl⟩ := List.mem_map.mp h
        exact ⟨fun _ => ⟨⟨r,mr,rfl⟩,none_⟩,fun _ => rfl⟩
      · obtain ⟨r,mr,rfl⟩ := List.mem_map.mp h
        exact absurd rfl (none_ r mr)

/-- **The rows of a DLL that exports every definition, with LLD's rules.** Requests must not list another name than their own. -/
theorem windows_all {marks : ExportRequest → List String} {requests : alloc.vec.Vec ExportRequest} {n : Std.Usize} {w d w' d' m s m' s' numbered entries}
    {ds : List (Name × Name × Bool)} (tells : Faithful marks requests.val) (plain : ∀ r ∈ requests.val, ChosenGnu.other r = none)
    (merged : merge_requests requests n w d = ok (.Ok m,w',d')) (gives : automatic.only_objects requests.deref n = ok s) (ran : adds ds m s = ok (m',s'))
    (single : ∀ a ∈ ds, ∀ b ∈ ds, a.1 = b.1 → a.2.1 = b.2.1) (counted : assign_ordinals m' false = ok (.Ok numbered)) (table : table_entries numbered.deref = ok entries) :
    (∀ x ∈ joined true (ChosenExports.wishes marks requests.val n.val) (ds.map own), ∃ r ∈ entries.val.map ChosenExports.row, r.Grants {x with directive := false}) ∧
      ∀ r ∈ entries.val.map ChosenExports.row, ∃ x ∈ joined true (ChosenExports.wishes marks requests.val n.val) (ds.map own), r.Grants {x with directive := false} := by
  obtain ⟨once,holds⟩ := windows_merged marks tells merged
  have views : ChosenExports.wishes marks requests.val n.val = (left_over marks requests.val n.val).map (wish marks) :=
    (windows_wishes (wish marks) (fun a => (a.1,false)) ({· with directive := false}) _ fun _ => rfl).symm
  have gone := only_objects_ok gives
  rw [PeBytes.viewed] at gone
  have has : Has m (ChosenExports.wishes marks requests.val n.val) := by
    rw [views]
    refine ⟨once,fun k r at_ => ((holds k r).mp at_).1,fun w mem => ?_,fun k r at_ => ?_⟩
    · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
      exact ⟨_,a.1,(holds _ _).mpr ⟨rfl,a,ma,rfl⟩,rfl⟩
    · obtain ⟨_,a,ma,rfl⟩ := (holds k r).mp at_
      exact ⟨_,List.mem_map_of_mem ma,rfl⟩
  refine rows_ok (joined_ok has ran single fun w mem => ?_) counted table
  rw [views] at mem
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
  obtain ⟨inside,flag⟩ := kept_from ma
  have called {r : ExportRequest} (h : r ∈ requests.val) : listed r = r.name.bytes.val := ChosenGnu.named_plain (plain r h)
  change (true = true ∧ a.2 = true) ↔ ∃ k ∈ s.keys, spelled k.bytes.val = spelled (listed a.1)
  simp only [true_and]
  rw [flag]
  constructor
  · rintro ⟨⟨r,mr,e⟩,no⟩
    refine ⟨r.name,(gone _).mpr ⟨⟨r,mr,rfl⟩,fun x mx is => no x mx ?_⟩,by rw [← called (List.mem_of_mem_take mr),e]⟩
    rw [called (List.mem_of_mem_drop mx),is,← called (List.mem_of_mem_take mr),e]
  · rintro ⟨k,mk,e⟩
    have e := SpelledOrder.spelled_inj e
    obtain ⟨⟨r,mr,is⟩,no⟩ := (gone k).mp mk
    refine ⟨⟨r,mr,by rw [called (List.mem_of_mem_take mr),is,e]⟩,fun x mx same_ => no x mx ?_⟩
    rw [same_name,e,← same_,called (List.mem_of_mem_drop mx)]

/-- What GNU ld's rules leave of the requests. -/
theorem gnu_has {requests : alloc.vec.Vec ExportRequest} {n : Std.Usize} {w w' m} (plain : ∀ r ∈ requests.val, ChosenGnu.other r = none)
    (merged : merge_gnu_requests requests n w = ok (.Ok m,w')) : Has m (ChosenGnu.wishes requests.val n.val) := by
  obtain ⟨once,called,all,none_else,_⟩ := ChosenGnu.gnu_merged plain merged
  refine ⟨once,called,fun w mem => ?_,fun k r at_ => ?_⟩
  · obtain ⟨e,me,is⟩ := all w mem
    exact ⟨_,e.2,(held_iff once).mpr ⟨e,me,rfl,rfl⟩,(congrArg shown is).trans rfl⟩
  · obtain ⟨e,me,_,rfl⟩ := (held_iff once).mp at_
    obtain ⟨w,mw,is⟩ := none_else e me
    exact ⟨w,mw,(congrArg shown is).trans rfl⟩

/-- **The same with GNU ld's rules**, where nothing gives way. -/
theorem gnu_all {requests : alloc.vec.Vec ExportRequest} {n : Std.Usize} {w w' m s m' s' numbered entries}
    {ds : List (Name × Name × Bool)} (plain : ∀ r ∈ requests.val, ChosenGnu.other r = none) (merged : merge_gnu_requests requests n w = ok (.Ok m,w'))
    (none_ : s.keys = []) (ran : adds ds m s = ok (m',s')) (single : ∀ a ∈ ds, ∀ b ∈ ds, a.1 = b.1 → a.2.1 = b.2.1)
    (counted : assign_ordinals m' true = ok (.Ok numbered)) (table : table_entries numbered.deref = ok entries) :
    (∀ x ∈ joined false (ChosenGnu.wishes requests.val n.val) (ds.map own), ∃ r ∈ entries.val.map ChosenExports.row, r.Grants {x with directive := false}) ∧
      ∀ r ∈ entries.val.map ChosenExports.row, ∃ x ∈ joined false (ChosenGnu.wishes requests.val n.val) (ds.map own), r.Grants {x with directive := false} := by
  exact rows_ok (joined_ok (gnu_has plain merged) ran single fun w _ => by simp [none_]) counted table

#print axioms only_objects_ok
#print axioms add_ok
#print axioms adds_ok
#print axioms joined_ok
#print axioms windows_all
#print axioms gnu_has
#print axioms gnu_all
end ChosenAutomatic
