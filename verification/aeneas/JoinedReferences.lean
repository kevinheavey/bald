import FoundReferences
import LoopRounds

/-! The uses of undefined names, put together for all files (`join`). -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_undefined_collect
open std.collections.hash.map (HashMap Entry place)
open std.collections.hash.set (HashSet)
open bald_input_types (GlobalId)
open bald_undefined_references (Locations)
set_option maxHeartbeats 1000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem unbind {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem equal {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private abbrev eq : core.cmp.Eq GlobalId := bald_input_types.GlobalId.Insts.CoreCmpEq

private theorem compare (a b : GlobalId) : bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq a b = ok (decide (a = b)) := by
  simp [bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq]

/-- What a map holds for a name. -/
def lookup {V : Type} (m : HashMap GlobalId V) (g : GlobalId) : Option V := (m.entries.find? fun e => decide (g = e.1)).map Prod.snd

private theorem placed {V : Type} (g : GlobalId) (es : List (GlobalId × V)) : ∃ r, place eq g es = ok r ∧ match r with
    | none => es.find? (fun e => decide (g = e.1)) = none
    | some n => ∃ v, es[n]? = some (g,v) ∧ es.find? (fun e => decide (g = e.1)) = some (g,v) ∧
        ∀ y g', (es.set n (g,y)).find? (fun e => decide (g' = e.1)) = if g' = g then some (g,y) else es.find? fun e => decide (g' = e.1) := by
  induction es with
  | nil => exact ⟨none,rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨k,v⟩ := e
    obtain ⟨r,run,rest⟩ := ih
    by_cases h : g = k
    · subst h
      refine ⟨some 0,by simp [place,compare],v,rfl,by simp,fun y g' => ?_⟩
      by_cases e : g' = g <;> simp [e]
    · cases r with
      | none => exact ⟨none,by simp [place,compare,h,run],by simpa [h] using rest⟩
      | some n =>
        obtain ⟨w,at_,found,set_⟩ := rest
        refine ⟨some (n+1),by simp [place,compare,h,run],w,by simpa using at_,by simpa [h] using found,fun y g' => ?_⟩
        have := set_ y g'
        by_cases e : g' = k
        · subst e
          have : ¬ g' = g := fun x => h x.symm
          simp [this]
        · simp only [List.set_cons_succ,List.find?_cons,e,decide_false]
          exact this

/-- `entry(g).or_insert(v)`: the value of the name, or `v` if it has none. The caller stores a new one. -/
private theorem entered {V : Type} {m : HashMap GlobalId V} {g v e back x put} (one : HashMap.entry eq m g = ok (e,back))
    (two : Entry.or_insert e v = ok (x,put)) :
    x = (lookup m g).getD v ∧ ∀ y g', lookup (back (put y)) g' = if g' = g then some y else lookup m g' := by
  obtain ⟨r,run,rest⟩ := placed g m.entries
  unfold HashMap.entry at one
  rw [run] at one
  obtain ⟨n0,a,one⟩ := unbind one
  obtain rfl := equal a
  have one := equal one
  simp only [Prod.mk.injEq] at one
  obtain ⟨rfl,rfl⟩ := one
  cases r with
  | none =>
    have two := equal two
    simp only [Prod.mk.injEq] at two
    obtain ⟨rfl,rfl⟩ := two
    refine ⟨by simp [lookup,rest],fun y g' => ?_⟩
    by_cases e : g' = g <;> simp [lookup,Entry.entries,e]
  | some n =>
    obtain ⟨w,at_,found,set_⟩ := rest
    simp only [Entry.or_insert,at_] at two
    have two := equal two
    simp only [Prod.mk.injEq] at two
    obtain ⟨rfl,rfl⟩ := two
    refine ⟨by simp [lookup,found],fun y g' => ?_⟩
    simp only [lookup,Entry.entries,set_]
    split <;> rfl

/-- A use of a name: the name, the file, the section and the offset. -/
abbrev Site := GlobalId × Nat × Std.Usize × Std.U64

/-- What the maps hold after these uses. -/
private structure Held (limit : Nat) (xs : List Site) (referenced : HashMap GlobalId Std.Usize) (locations : HashMap GlobalId Locations) : Prop where
  first : ∀ g, (lookup referenced g).map (·.val) = (xs.find? fun x => decide (g = x.1)).map (·.2.1)
  sites : ∀ g, let mine := xs.filter fun x => decide (g = x.1)
    (mine = [] ∧ lookup locations g = none) ∨ (mine ≠ [] ∧ ∃ l, lookup locations g = some l ∧
      l.sites.val.map (fun s => (s.1.val,s.2)) = (mine.map (·.2)).take limit ∧ l.count.val = mine.length % 2^UScalarTy.Usize.numBits)

private theorem popped {α : Type} {it it' : alloc.vec.into_iter.IntoIter α} {o} (h : alloc.vec.into_iter.IteratorIntoIter.next it = ok (o,it')) :
    (alloc.vec.Vec.val it = [] ∧ o = none) ∨ ∃ x, alloc.vec.Vec.val it = x :: alloc.vec.Vec.val it' ∧ o = some x := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · cases equal h; exact .inl ⟨by assumption,rfl⟩
  · rename_i hd tl is
    cases equal h; exact .inr ⟨hd,is.trans (congrArg (hd :: ·) (alloc.vec.Vec.from_val tl _).symm),rfl⟩

private theorem pushed {l l' : Locations} {site : Std.Usize × Std.Usize × Std.U64} {limit : Std.Usize} (h : Locations.push l site limit = ok l') :
    l'.sites.val = (if l.sites.val.length < limit.val then l.sites.val ++ [site] else l.sites.val) ∧ l'.count.val = (l.count.val + 1) % 2^UScalarTy.Usize.numBits := by
  unfold Locations.push at h
  obtain ⟨v,grow,h⟩ := unbind h
  obtain ⟨n,sum,h⟩ := unbind h
  have h := equal h
  subst h
  have count : n.val = (l.count.val + 1) % 2^UScalarTy.Usize.numBits := by
    first
      | (have := UScalar.add_equiv l.count 1#usize
         rw [sum] at this
         have a : n.val = l.count.val + 1 := by simpa using this.2.1
         rw [← a]
         exact (Nat.mod_eq_of_lt n.hBounds).symm)
      | (obtain rfl := equal sum
         rfl)
  refine ⟨?_,count⟩
  have len : alloc.vec.Vec.len l.sites < limit ↔ l.sites.val.length < limit.val := by simp [UScalar.lt_equiv]
  simp only [len] at grow
  split at grow
  · rename_i lt
    rw [ite_eq_left lt]
    unfold alloc.vec.Vec.push at grow
    by_cases room : (decide (l.sites.val.length + 1 ≤ U32.max) || decide (l.sites.val.length + 1 ≤ Usize.max)) = true
    · rw [dite_eq_left room] at grow
      rw [← equal grow]; simp
    · rw [dite_eq_right room] at grow
      simp at grow
  · rename_i ge
    rw [ite_eq_right ge,← equal grow]

private theorem live_loop {limit file : Std.Usize} (some_ : 0 < limit.val) (ys : List (GlobalId × Std.Usize × Std.U64)) :
    ∀ {it : alloc.vec.into_iter.IntoIter (GlobalId × Std.Usize × Std.U64)} {xs referenced locations out}, alloc.vec.Vec.val it = ys →
      Held limit.val xs referenced locations → join_loop0_loop0 it referenced locations limit file = ok out →
      Held limit.val (xs ++ ys.map fun y => (y.1,file.val,y.2)) out.1 out.2 := by
  induction ys with
  | nil =>
    intro it xs referenced locations out is held ran
    rw [join_loop0_loop0,loop.eq_def] at ran
    simp only [join_loop0_loop0.body] at ran
    obtain ⟨r,body,ran⟩ := unbind ran
    obtain ⟨⟨o,it'⟩,next,body⟩ := unbind body
    rcases popped next with ⟨_,rfl⟩ | ⟨x,e,_⟩
    · have body := equal body
      subst body
      have ran := equal ran
      subst ran
      simpa using held
    · rw [is] at e; cases e
  | cons y ys ih =>
    intro it xs referenced locations out is held ran
    rw [join_loop0_loop0,loop.eq_def] at ran
    simp only [join_loop0_loop0.body] at ran
    obtain ⟨r,body,ran⟩ := unbind ran
    obtain ⟨⟨o,it'⟩,next,body⟩ := unbind body
    rcases popped next with ⟨e,_⟩ | ⟨x,e,rfl⟩
    · rw [is] at e; cases e
    · rw [is] at e
      obtain ⟨rfl,rest⟩ := List.cons.inj e
      obtain ⟨g,sec,off⟩ := y
      obtain ⟨⟨e1,back1⟩,first,body⟩ := unbind body
      obtain ⟨⟨i,put1⟩,ins,body⟩ := unbind body
      obtain ⟨⟨e2,back2⟩,second,body⟩ := unbind body
      obtain ⟨⟨l,put2⟩,dflt,body⟩ := unbind body
      obtain ⟨l1,push_,body⟩ := unbind body
      have body := equal body
      subst body
      obtain ⟨d,empty,dflt⟩ := unbind dflt
      obtain ⟨rfl,now1⟩ := entered first ins
      obtain ⟨rfl,now2⟩ := entered second dflt
      have none_ : d.sites.val = [] ∧ d.count.val = 0 := by
        obtain ⟨v,made,empty⟩ := unbind empty
        have empty := equal empty
        subst empty
        have : v = alloc.vec.Vec.new _ := (equal (by simpa [alloc.vec.Vec.Insts.CoreDefaultDefault.default] using made)).symm
        subst this
        exact ⟨rfl,rfl⟩
      obtain ⟨grown,count⟩ := pushed push_
      have step : Held limit.val (xs ++ [(g,file.val,sec,off)]) (back1 (put1 ((lookup referenced g).getD file))) (back2 (put2 l1)) := by
        refine ⟨fun g' => ?_,fun g' => ?_⟩
        · rw [now1,List.find?_append]
          have old := held.first g'
          by_cases h : g' = g
          · subst h
            cases f : xs.find? (fun x => decide (g' = x.1)) <;> rw [f] at old <;> cases k : lookup referenced g' <;> simp_all
          · simp only [h,ite_false,old,List.find?_cons,decide_false,List.find?_nil]
            simp
        · intro mine
          rw [now2]
          have old := held.sites g'
          by_cases h : g' = g
          · subst h
            have is : mine = (xs.filter fun x => decide (g' = x.1)) ++ [(g',file.val,sec,off)] := by simp [mine,List.filter_append]
            refine .inr ⟨by rw [is]; simp,l1,by simp,?_,?_⟩
            · rw [grown,is]
              rcases old with ⟨a,b⟩ | ⟨a,l0,b,c,_⟩
              · rw [a,b]
                simp [none_.1,some_]
              · rw [b]
                have len := congrArg List.length c
                simp only [List.length_map,List.length_take] at len
                simp only [Option.getD_some,List.map_append,List.map_cons,List.map_nil]
                split
                · rename_i lt
                  rw [List.map_append,c,List.take_of_length_le (by simp; omega),List.take_of_length_le (by simp; omega)]
                  rfl
                · rename_i ge
                  rw [c,List.take_append_of_le_length (by simp; omega)]
            · rw [count,is]
              rcases old with ⟨a,b⟩ | ⟨a,l0,b,_,c⟩
              · rw [a,b]; simp [none_.2]
              · rw [b]; simp only [Option.getD_some,c,List.length_append,List.length_singleton]; rw [Nat.mod_add_mod]
          · have is : mine = xs.filter fun x => decide (g' = x.1) := by simp [mine,List.filter_append,h]
            rw [is]
            simpa [h] using old
      have := ih rest.symm step ran
      simpa [List.append_assoc] using this

private theorem dead_loop (ys : List GlobalId) : ∀ {it : alloc.vec.into_iter.IntoIter GlobalId} {s out : HashSet GlobalId}, alloc.vec.Vec.val it = ys →
    join_loop0_loop1 it s = ok out → ∀ g, g ∈ out.keys ↔ g ∈ s.keys ∨ g ∈ ys := by
  induction ys with
  | nil =>
    intro it s out is ran
    rw [join_loop0_loop1,loop.eq_def] at ran
    simp only [join_loop0_loop1.body] at ran
    obtain ⟨r,body,ran⟩ := unbind ran
    obtain ⟨⟨o,it'⟩,next,body⟩ := unbind body
    rcases popped next with ⟨_,rfl⟩ | ⟨x,e,_⟩
    · have body := equal body
      subst body
      have ran := equal ran
      subst ran
      simp
    · rw [is] at e; cases e
  | cons y ys ih =>
    intro it s out is ran
    rw [join_loop0_loop1,loop.eq_def] at ran
    simp only [join_loop0_loop1.body] at ran
    obtain ⟨r,body,ran⟩ := unbind ran
    obtain ⟨⟨o,it'⟩,next,body⟩ := unbind body
    rcases popped next with ⟨e,_⟩ | ⟨x,e,rfl⟩
    · rw [is] at e; cases e
    · rw [is] at e
      obtain ⟨rfl,rest⟩ := List.cons.inj e
      obtain ⟨⟨b,s1⟩,ins,body⟩ := unbind body
      have body := equal body
      subst body
      intro g
      rw [ih rest.symm ran g]
      have grown : ∀ g, g ∈ s1.keys ↔ g ∈ s.keys ∨ g = y := by
        have found : ∀ ks : List GlobalId, std.collections.hash.set.search (core.borrow.Borrow.Blanket GlobalId) eq y ks = ok (decide (y ∈ ks)) := by
          intro ks
          induction ks with
          | nil => simp [std.collections.hash.set.search]
          | cons k ks hyp =>
            have one : std.collections.hash.set.search (core.borrow.Borrow.Blanket GlobalId) eq y (k :: ks) =
                (if y = k then ok true else std.collections.hash.set.search (core.borrow.Borrow.Blanket GlobalId) eq y ks) := by
              by_cases h : y = k
              · simp [std.collections.hash.set.search,core.borrow.Borrow.Blanket,core.borrow.Borrow.Blanket.borrow,compare,h]
              · have no : ¬ k = y := fun e => h e.symm
                simp [std.collections.hash.set.search,core.borrow.Borrow.Blanket,core.borrow.Borrow.Blanket.borrow,compare,h,no]
            rw [one,hyp]
            by_cases h : y = k <;> simp [h]
        unfold HashSet.insert at ins
        rw [found] at ins
        obtain ⟨f,a,ins⟩ := unbind ins
        obtain rfl := equal a
        intro g
        by_cases has : y ∈ s.keys
        · simp only [has,decide_true,ite_true] at ins
          have ins := congrArg Prod.snd (equal ins)
          dsimp only at ins
          subst ins
          exact ⟨.inl,fun h => h.elim id fun e => e ▸ has⟩
        · simp only [has,decide_false,Bool.false_eq_true,ite_false] at ins
          have ins := congrArg Prod.snd (equal ins)
          dsimp only at ins
          subst ins
          simp [or_comm]
      rw [grown,List.mem_cons,or_assoc]

/-- All uses in the files from number `k` on, in order. -/
def sites (k : Nat) : List (alloc.vec.Vec (GlobalId × Std.Usize × Std.U64) × alloc.vec.Vec GlobalId) → List Site
  | [] => []
  | f :: fs => f.1.val.map (fun y => (y.1,k,y.2)) ++ sites (k+1) fs

private theorem all_files {limit : Std.Usize} (some_ : 0 < limit.val) (fs : List (alloc.vec.Vec (GlobalId × Std.Usize × Std.U64) × alloc.vec.Vec GlobalId)) :
    ∀ {it : core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter (alloc.vec.Vec (GlobalId × Std.Usize × Std.U64) × alloc.vec.Vec GlobalId))}
      {xs referenced dead locations out}, alloc.vec.Vec.val it.iter = fs → Held limit.val xs referenced locations →
      join_loop0 it referenced dead locations limit = ok out →
      Held limit.val (xs ++ sites it.count.val fs) out.1 out.2.2 ∧ ∀ g, g ∈ out.2.1.keys ↔ g ∈ dead.keys ∨ ∃ f ∈ fs, g ∈ f.2.val := by
  induction fs with
  | nil =>
    intro it xs referenced dead locations out is held ran
    rw [join_loop0,loop.eq_def] at ran
    simp only [join_loop0.body] at ran
    obtain ⟨r,body,ran⟩ := unbind ran
    obtain ⟨⟨o,it'⟩,next,body⟩ := unbind body
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next at next
    obtain ⟨⟨o1,i1⟩,inner,next⟩ := unbind next
    rcases popped inner with ⟨_,rfl⟩ | ⟨x,e,_⟩
    · have next := congrArg Prod.fst (equal next)
      dsimp only at next
      subst next
      have body := equal body
      subst body
      have ran := equal ran
      subst ran
      exact ⟨by simpa [sites] using held,by simp⟩
    · rw [is] at e; cases e
  | cons f fs ih =>
    intro it xs referenced dead locations out is held ran
    rw [join_loop0,loop.eq_def] at ran
    simp only [join_loop0.body] at ran
    obtain ⟨r,body,ran⟩ := unbind ran
    obtain ⟨⟨o,it'⟩,next,body⟩ := unbind body
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next at next
    obtain ⟨⟨o1,i1⟩,inner,next⟩ := unbind next
    rcases popped inner with ⟨e,_⟩ | ⟨x,e,rfl⟩
    · rw [is] at e; cases e
    · rw [is] at e
      obtain ⟨rfl,rest⟩ := List.cons.inj e
      obtain ⟨n,sum,next⟩ := unbind next
      have next := equal next
      simp only [Prod.mk.injEq] at next
      obtain ⟨rfl,rfl⟩ := next
      have count : n.val = it.count.val + 1 := by
        have := UScalar.add_equiv it.count 1#usize
        rw [sum] at this
        simpa using this.2.1
      obtain ⟨live,dead_⟩ := f
      obtain ⟨it2,start,body⟩ := unbind body
      obtain rfl := equal start
      obtain ⟨⟨r1,l1⟩,one,body⟩ := unbind body
      obtain ⟨it3,start,body⟩ := unbind body
      obtain rfl := equal start
      obtain ⟨d1,two,body⟩ := unbind body
      have body := equal body
      subst body
      have held1 := live_loop some_ live.val rfl held one
      have dead1 := dead_loop dead_.val rfl two
      obtain ⟨held2,dead2⟩ := ih rest.symm held1 ran
      refine ⟨by simpa [sites,count,List.append_assoc] using held2,fun g => ?_⟩
      rw [dead2,dead1]
      simp [or_assoc]

/-- **`join` puts the uses of all files together.** Each name that a file uses has the first file that uses it, and its first uses
in the order of the files, 6 in GNU mode and 3 in LLD mode, and their number (modulo 2^64). So the list of places of a used name is not
empty. The names that only dropped code uses are those of all files. -/
theorem joined {per_file : alloc.vec.Vec (alloc.vec.Vec (GlobalId × Std.Usize × Std.U64) × alloc.vec.Vec GlobalId)} {lld : Bool}
    {referenced : HashMap GlobalId Std.Usize} {dead : HashSet GlobalId} {locations : HashMap GlobalId Locations}
    (ran : join per_file lld = ok (referenced,dead,locations)) :
    (∀ g, (lookup referenced g).map (·.val) = ((sites 0 per_file.val).find? fun x => decide (g = x.1)).map (·.2.1)) ∧
    (∀ g, g ∈ dead.keys ↔ ∃ f ∈ per_file.val, g ∈ f.2.val) ∧
    ∀ g, let mine := (sites 0 per_file.val).filter fun x => decide (g = x.1)
      (mine = [] ∧ lookup locations g = none) ∨ (mine ≠ [] ∧ ∃ l, lookup locations g = some l ∧
        l.sites.val.map (fun s => (s.1.val,s.2)) = (mine.map (·.2)).take (if lld then 3 else 6) ∧ l.count.val = mine.length % 2^UScalarTy.Usize.numBits) := by
  obtain ⟨r0,a,ran⟩ := unbind ran
  obtain rfl := equal a
  obtain ⟨s0,a,ran⟩ := unbind ran
  obtain rfl := equal a
  obtain ⟨l0,a,ran⟩ := unbind ran
  obtain rfl := equal a
  obtain ⟨limit,a,ran⟩ := unbind ran
  have size : limit.val = if lld then 3 else 6 := by cases lld <;> (obtain rfl := equal a; rfl)
  obtain ⟨i0,b,ran⟩ := unbind ran
  obtain rfl := equal b
  obtain ⟨i1,b,ran⟩ := unbind ran
  obtain rfl := equal b
  have start : Held limit.val [] (⟨[]⟩ : HashMap GlobalId Std.Usize) (⟨[]⟩ : HashMap GlobalId Locations) :=
    ⟨fun g => rfl,fun g => .inl ⟨rfl,rfl⟩⟩
  obtain ⟨held,dead_⟩ := all_files (by rw [size]; split <;> decide) per_file.val rfl start ran
  refine ⟨by simpa using held.first,fun g => by simpa using dead_ g,?_⟩
  rw [← size]
  simpa using held.sites

/-- Any use puts a name into the list. -/
theorem located {per_file : alloc.vec.Vec (alloc.vec.Vec (GlobalId × Std.Usize × Std.U64) × alloc.vec.Vec GlobalId)} {lld : Bool}
    {referenced : HashMap GlobalId Std.Usize} {dead : HashSet GlobalId} {locations : HashMap GlobalId Locations}
    (ran : join per_file lld = ok (referenced,dead,locations)) {file : Nat} {g sec off} {f : alloc.vec.Vec (GlobalId × Std.Usize × Std.U64) × alloc.vec.Vec GlobalId}
    (at_ : per_file.val[file]? = some f) (use : (g,sec,off) ∈ f.1.val) : ∃ l, lookup locations g = some l ∧ l.sites.val ≠ [] := by
  have mem : ∀ (fs : List (alloc.vec.Vec (GlobalId × Std.Usize × Std.U64) × alloc.vec.Vec GlobalId)) (k i : Nat), fs[i]? = some f →
      (g,k+i,sec,off) ∈ sites k fs := by
    intro fs
    induction fs with
    | nil => intro k i h; simp at h
    | cons x fs ih =>
      intro k i h
      cases i with
      | zero =>
        obtain rfl := Option.some.inj h
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_,use,rfl⟩)
      | succ i =>
        have := ih (k+1) i h
        rw [show k + (i+1) = k + 1 + i by omega]
        exact List.mem_append_right _ this
  have here := mem _ 0 file at_
  rcases (joined ran).2.2 g with ⟨none_,_⟩ | ⟨full,l,found,list,_⟩
  · exact absurd (show decide (g = g) = true by simp) (List.filter_eq_nil_iff.mp none_ _ here)
  · refine ⟨l,found,fun empty => ?_⟩
    rw [empty,List.map_nil] at list
    rcases List.take_eq_nil_iff.mp list.symm with z | z
    · cases lld <;> simp at z
    · exact full (List.map_eq_nil_iff.mp z)

/-- **Bald skips a file exactly if none of its names is a candidate.** -/
theorem names_exact {globals : Slice (Slice GlobalId)} {candidate : Slice Bool} {file : Std.Usize} {b : Bool}
    (ran : names_candidate globals candidate file = ok b) :
    ∃ ids, globals.val[file.val]? = some ids ∧ (b = true ↔ ∃ id ∈ ids.val, candidate.val[(show Std.U32 from id).val]? = some true) := by
  have indexed {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
    by_cases inside : i.val < s.val.length
    · simp [Slice.index_usize,inside] at h
      rw [List.getElem?_eq_getElem inside,h]
    · simp [Slice.index_usize,inside] at h
  obtain ⟨ids,read,ran⟩ := unbind ran
  obtain ⟨it,start,ran⟩ := unbind ran
  obtain rfl := equal start
  obtain ⟨⟨b',it'⟩,any,ran⟩ := unbind ran
  obtain rfl := equal ran
  refine ⟨ids,indexed read,?_⟩
  unfold core.slice.iter.IteratorSliceIter.any core.iter.traits.iterator.Iterator.any.default at any
  obtain ⟨⟨found,rest⟩,search,any⟩ := unbind any
  obtain rfl := congrArg Prod.fst (equal any)
  have walk : ∀ (n k : Nat), ids.val.length - k = n → ∀ {out : Option GlobalId × core.slice.iter.Iter GlobalId},
      core.iter.traits.iterator.Iterator.find.default (core.iter.traits.iterator.IteratorSliceIter GlobalId)
        names_candidate.closure.Insts.CoreOpsFunctionFnMutTupleShared3GlobalIdBool ⟨ids,k⟩ candidate = ok out →
      (out.1.isSome = true ↔ ∃ id ∈ ids.val.drop k, candidate.val[(show Std.U32 from id).val]? = some true) := by
    intro n
    induction n with
    | zero =>
      intro k left out ran
      have none_ : ids.val.drop k = [] := List.drop_eq_nil_of_le (by omega)
      have stop := LoopRounds.noItem ids k none_
      unfold core.iter.traits.iterator.Iterator.find.default at ran
      rw [loop.eq_def] at ran
      obtain ⟨r,body,ran⟩ := unbind ran
      obtain ⟨x,next,body⟩ := unbind body
      obtain rfl := equal (stop.symm.trans next)
      have body := equal body
      subst body
      have ran := equal ran
      subst ran
      simp [none_]
    | succ n ih =>
      intro k left out ran
      have inside : k < ids.val.length := by omega
      have list := List.drop_eq_getElem_cons inside
      obtain ⟨item,_,_⟩ := LoopRounds.item ids k _ _ list
      unfold core.iter.traits.iterator.Iterator.find.default at ran
      rw [loop.eq_def] at ran
      obtain ⟨r,body,ran⟩ := unbind ran
      obtain ⟨x,next,body⟩ := unbind body
      obtain rfl := equal (item.symm.trans next)
      obtain ⟨⟨y,c⟩,look,body⟩ := unbind body
      obtain ⟨at_,number,look⟩ := unbind look
      obtain ⟨v,here,look⟩ := unbind look
      have look := equal look
      simp only [Prod.mk.injEq] at look
      obtain ⟨rfl,rfl⟩ := look
      have here := indexed here
      have wide : at_.val = (show Std.U32 from ids.val[k]).val := by
        simp only [bald_input_types.GlobalId.index] at number
        rw [← equal number]; simp
      rw [wide] at here
      rw [list]
      cases v with
      | true =>
        have body := equal body
        subst body
        have ran := equal ran
        subst ran
        simp only [List.mem_cons,exists_eq_or_imp,here,true_or,Option.isSome_some]
      | false =>
        have body := equal body
        subst body
        rw [ih (k+1) (by omega) ran]
        simp only [List.mem_cons,exists_eq_or_imp,here,Option.some.injEq,Bool.false_eq_true,false_or]
  simpa using walk _ 0 rfl search

#print axioms names_exact
#print axioms joined
#print axioms located
end bald_undefined_collect
