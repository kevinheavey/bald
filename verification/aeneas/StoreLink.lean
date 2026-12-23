import StoreInput

/-! Every section holds its inputs in the order of the link, packed as if no other section existed. This holds for each way to
look a section up that keeps to `Rule`, so for GNU and LLD mode. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
open OutputLookup (Table bound insert' inserts_dups)
open StoreInput
namespace StoreLink

/-- A lookup, and what decides which inputs share a section. -/
structure Lookup where
  Key : Type
  same : DecidableEq Key
  lld : Bool
  get : OutSecs → Item → Result (OutputSectionId × OutSecs)
  key : Item → Key
  keyOf : OutputSection → Key
  /-- The type that a new section gets from its first input. -/
  kind : Item → Std.U32
  /-- The inputs that get to the lookup. -/
  Fit : Item → Prop

instance (r : Lookup) : DecidableEq r.Key := r.same

def Lookup.keys (r : Lookup) (out : OutSecs) : List r.Key := out.secs.val.map r.keyOf

/-- What the table says of the inputs so far. -/
structure Stands (r : Lookup) (out : OutSecs) (past : List Place) : Prop where
  table : Table out
  mode : out.append_descriptions = false
  holds : ∀ k s, out.secs.val[k]? = some s → Holds r.kind s (past.filter (·.2.1 == k)) ∧ ∃ m ∈ past, m.2.1 = k
  homes : ∀ m ∈ past, (r.keys out)[m.2.1]? = some (r.key m.1)
  order : r.keys out = (past.map (r.key ·.1)).foldl insert' []

/-- The lookup finds the section with the input's key, or adds one at the end. -/
structure Found (r : Lookup) (out mid : OutSecs) (past : List Place) (x : Item) (i : OutputSectionId) (s : OutputSection) : Prop where
  table : Table mid
  mode : mid.append_descriptions = out.append_descriptions
  size : mid.secs.val.length ≤ out.secs.val.length + 1
  order : r.keys mid = insert' (r.keys out) (r.key x)
  here : mid.secs.val[i.val]? = some s
  waits : Awaits r.kind s (past.filter (·.2.1 == i.val)) x
  home : r.keyOf s = r.key x
  others : ∀ k t, k ≠ i.val → mid.secs.val[k]? = some t → out.secs.val[k]? = some t

structure Rule (r : Lookup) : Prop where
  finds : ∀ out past x, Stands r out past → out.secs.val.length + 1 < 2^32 → r.Fit x →
    ∃ i mid s, r.get out x = ok (i,mid) ∧ Found r out mid past x i s
  keeps : ∀ old new x offset, Took r.lld old new x offset → r.keyOf old = r.key x → r.keyOf new = r.keyOf old
  own : ∀ x, r.Fit x → r.kind x = 8#u32 → x.kind = 8#u32

/-- What the serial loop does with the inputs of a link, one after the other. -/
inductive Filled (r : Lookup) : OutSecs → List Item → List (OutputSectionId × Std.U64) → OutSecs → Prop
  | nil (out) : Filled r out [] [] out
  | cons {out mid last x xs i j o s s' ps} : r.get out x = ok (i,mid) → OutputSectionId.index i = ok j →
      mid.secs.val[j.val]? = some s → store s x.stored 62#u16 false r.lld = ok (.Ok o,s') →
      Filled r {mid with secs := mid.secs.set j s'} xs ps last → Filled r out (x :: xs) ((i,o) :: ps) last

private theorem index_val (i : OutputSectionId) : ∃ j : Std.Usize, OutputSectionId.index i = ok j ∧ j.val = i.val :=
  ⟨UScalar.cast .Usize i,rfl,by simp⟩

private theorem set_map {α β : Type} (f : α → β) (l : List α) (i : Nat) (s t : α) (h : l[i]? = some s) (e : f t = f s) :
    (l.set i t).map f = l.map f := by
  rw [List.map_set,e]
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_set]
  split
  · rename_i e; subst e
    rw [ite_eq_left (by simpa using (List.getElem?_eq_some_iff.mp h).1),List.getElem?_map,h]; rfl
  · rfl

variable {r : Lookup}

private theorem insert_keeps (ks : List r.Key) (k : r.Key) (n : Nat) (v : r.Key) (h : ks[n]? = some v) : (insert' ks k)[n]? = some v := by
  unfold insert'; split
  · exact h
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

/-- A new section holds nothing yet. -/
theorem new_awaits {out : OutSecs} {past : List Place} (st : Stands r out past) {i : OutputSectionId} {s : OutputSection} {x : Item}
    (here : i.val = out.secs.val.length) (flags : s.flags.bv &&& spread.bv = x.flags.bv &&& spread.bv) (size : s.size = 0#u64) (align : s.align = 1#u64)
    (kind : r.kind x = 8#u32 → s.sh_type = 8#u32) : Awaits r.kind s (past.filter (·.2.1 == i.val)) x := by
  have empty : past.filter (·.2.1 == i.val) = [] := by
    rw [List.filter_eq_nil_iff]
    intro m mem e
    have := st.homes m mem
    rw [show m.2.1 = i.val by simpa using e,here,List.getElem?_eq_none (by simp [Lookup.keys])] at this
    cases this
  rw [empty]
  exact ⟨by simp [RunPacking.pack,size],by simp [align],fun _ _ h => (by cases h),fun _ h => kind h,by rw [flags]; simp⟩

theorem only_new {out mid : OutSecs} {i : OutputSectionId} {s : OutputSection} (secs : mid.secs.val = out.secs.val ++ [s])
    (here : i.val = out.secs.val.length) : ∀ (k : Nat) t, k ≠ i.val → mid.secs.val[k]? = some t → out.secs.val[k]? = some t := by
  intro k t ne e
  rw [secs,List.getElem?_append] at e
  split at e
  · exact e
  · have : k - out.secs.val.length ≠ 0 := by omega
    rw [List.getElem?_singleton,ite_eq_right this] at e; cases e

/-- After every input, each section holds its inputs. -/
theorem filled_stands (rule : Rule r) {out last : OutSecs} {xs : List Item} {ps : List (OutputSectionId × Std.U64)} (f : Filled r out xs ps last)
    {past : List Place} (st : Stands r out past) (room : out.secs.val.length + xs.length < 2^32) (fit : ∀ x ∈ xs, r.Fit x) :
    Stands r last (past ++ (xs.zip ps).map fun e => (e.1,e.2.1.val,e.2.2.val)) := by
  induction f generalizing past with
  | nil => simpa using st
  | @cons out mid last x xs i j o s s' ps run isJ at_ put _ ih =>
    simp only [List.length_cons] at room
    obtain ⟨j',isJ',jv⟩ := index_val i
    rw [isJ] at isJ'
    cases (by simpa using isJ' : j = j')
    obtain ⟨i',mid',t,run',found⟩ := rule.finds out past x st (by omega) (fit x (by simp))
    rw [run] at run'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (by simpa using run')
    have here := found.here
    rw [jv,here] at at_; cases at_
    obtain ⟨q,s'',put',took⟩ := store_exact r.lld s x
    rw [put] at put'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (by simpa using put')
    have took := took o rfl
    have low : i.val < mid.secs.val.length := (List.getElem?_eq_some_iff.mp here).1
    have secs : ({mid with secs := mid.secs.set j s'} : OutSecs).secs.val = mid.secs.val.set i.val s' := by simp [jv]
    have keys_ : r.keys {mid with secs := mid.secs.set j s'} = r.keys mid := by
      unfold Lookup.keys
      rw [secs]; exact set_map r.keyOf _ _ s s' here (rule.keeps _ _ _ _ took found.home)
    have next : Stands r {mid with secs := mid.secs.set j s'} (past ++ [(x,i.val,o.val)]) := by
      refine ⟨⟨fun n => ?_,?_⟩,found.mode.trans st.mode,?_,?_,?_⟩
      · have named : ∀ l : List OutputSection, l.findIdx? (OutputLookup.named n) = (l.map (·.name)).findIdx? (fun m => decide (m = n)) :=
          fun l => by rw [List.findIdx?_map]; rfl
        rw [secs,named,set_map (·.name) _ _ s s' here took.called,← named]
        exact found.table.first n
      · intro u mem
        rw [secs] at mem
        rcases List.mem_or_eq_of_mem_set mem with mem | e
        · exact found.table.plain u mem
        · show u.script_command = none
          rw [e,took.plain]; exact found.table.plain _ (List.mem_of_getElem? here)
      · intro k u at_
        rw [secs,List.getElem?_set] at at_
        split at at_
        · rename_i e; subst e
          cases at_
          rw [List.filter_append]
          simp only [List.filter_cons,List.filter_nil,beq_self_eq_true,↓reduceIte]
          exact ⟨holds_step i.val found.waits took (rule.own x (fit x (by simp))),(x,i.val,o.val),by simp,rfl⟩
        · rename_i ne
          obtain ⟨h,m,mem,e⟩ := st.holds k u (found.others k u (Ne.symm ne) at_)
          rw [List.filter_append]
          have : (((x,i.val,o.val) : Place).2.1 == k) = false := by simpa using ne
          simp only [List.filter_cons,List.filter_nil,this,Bool.false_eq_true,↓reduceIte,List.append_nil]
          exact ⟨h,m,by simp [mem],e⟩
      · intro m mem
        rw [keys_]
        rcases List.mem_append.mp mem with mem | mem
        · rw [found.order]; exact insert_keeps _ _ _ _ (st.homes m mem)
        · rw [List.mem_singleton.mp mem]
          show (r.keys mid)[i.val]? = _
          unfold Lookup.keys; rw [List.getElem?_map,here,Option.map_some,found.home]
      · rw [keys_,found.order,st.order,List.map_append,List.foldl_append]; rfl
    have size := found.size
    have := ih next (by rw [secs]; simp; omega) fun y m => fit y (by simp [m])
    simpa [List.append_assoc] using this

/-- The table before the first input. -/
def Start (out : OutSecs) : Prop := out.secs.val = [] ∧ out.by_name = [] ∧ out.append_descriptions = false

/-- The inputs of a link with their places. -/
def places (xs : List Item) (ps : List (OutputSectionId × Std.U64)) : List Place := (xs.zip ps).map fun e => (e.1,e.2.1.val,e.2.2.val)

/-- What a link without a linker script decides. There is one section for each key, in the order in which the inputs bring the
keys. Each section holds exactly the inputs with its key, in the order of the link. Each input is aligned, lies inside its
section and ends before the next one starts. -/
structure Laid (r : Lookup) (last : OutSecs) (all : List Place) : Prop where
  keys : r.keys last = (all.map (r.key ·.1)).eraseDups
  homes : ∀ m ∈ all, (r.keys last)[m.2.1]? = some (r.key m.1)
  holds : ∀ k s, last.secs.val[k]? = some s → Holds r.kind s (all.filter (·.2.1 == k))
  inside : ∀ m ∈ all, m.2.2 % m.1.align.val = 0 ∧ ∃ s, last.secs.val[m.2.1]? = some s ∧ m.2.2 + m.1.room.val ≤ s.size.val
  apart : all.Pairwise fun a b => a.2.1 = b.2.1 → a.2.2 + a.1.room.val ≤ b.2.2

theorem filled_laid (rule : Rule r) {out last : OutSecs} {xs : List Item} {ps : List (OutputSectionId × Std.U64)} (f : Filled r out xs ps last)
    (start : Start out) (room : xs.length < 2^32) (fit : ∀ x ∈ xs, r.Fit x) : Laid r last (places xs ps) := by
  have empty : Stands r out [] := ⟨⟨fun n => by simp [bound,start.1,start.2.1],by simp [start.1]⟩,start.2.2,fun k s h => by simp [start.1] at h,
    (fun _ h => by cases h),by simp [Lookup.keys,start.1]⟩
  have st := filled_stands rule f empty (by simpa [start.1] using room) fit
  rw [List.nil_append] at st
  change Stands r last (places xs ps) at st
  have packs : ∀ (mine : List Place), ∀ x ∈ mine.map (·.1.item), 0 < x.align := by
    intro mine x h
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp h
    exact m.1.power.pos
  have lows : ∀ m ∈ places xs ps, m.2.1 < last.secs.val.length := fun m mem => by
    obtain ⟨low,_⟩ := List.getElem?_eq_some_iff.mp (st.homes m mem)
    simpa [Lookup.keys] using low
  refine ⟨st.order.trans (inserts_dups _),st.homes,fun k s h => (st.holds k s h).1,fun m mem => ?_,?_⟩
  · have low := lows m mem
    have h := (st.holds m.2.1 _ (List.getElem?_eq_getElem low)).1
    have fits := RunPacking.pack_fits 0 _ (packs ((places xs ps).filter (·.2.1 == m.2.1)))
    rw [← h.packed,List.zip_map'] at fits
    have := fits _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,by simp⟩ : m ∈ (places xs ps).filter (·.2.1 == m.2.1)))
    exact ⟨this.2.1,_,List.getElem?_eq_getElem low,this.2.2⟩
  · refine List.pairwise_iff_forall_sublist.mpr fun {a b} sub same => ?_
    have low := lows a (sub.subset (by simp))
    have h := (st.holds a.2.1 _ (List.getElem?_eq_getElem low)).1
    have ordered := RunPacking.pack_ordered 0 _ (packs ((places xs ps).filter (·.2.1 == a.2.1)))
    rw [← h.packed,List.zip_map',List.pairwise_map] at ordered
    have sub' := sub.filter (·.2.1 == a.2.1)
    simp only [List.filter_cons,List.filter_nil,beq_self_eq_true,↓reduceIte,show (b.2.1 == a.2.1) = true by simp [same]] at sub'
    exact List.pairwise_iff_forall_sublist.mp ordered sub'

/-- The loop never panics. It ends, or `store` refuses an input. -/
theorem next_exact (rule : Rule r) {out : OutSecs} {past : List Place} (st : Stands r out past) (room : out.secs.val.length + 1 < 2^32) (x : Item)
    (fit : r.Fit x) : ∃ i mid j s q s', r.get out x = ok (i,mid) ∧ OutputSectionId.index i = ok j ∧
      mid.secs.val[j.val]? = some s ∧ store s x.stored 62#u16 false r.lld = ok (q,s') := by
  obtain ⟨i,mid,s,run,found⟩ := rule.finds out past x st room fit
  obtain ⟨j,isJ,jv⟩ := index_val i
  obtain ⟨q,s',put,_⟩ := store_exact r.lld s x
  exact ⟨i,mid,j,s,q,s',run,isJ,by rw [jv]; exact found.here,put⟩

#print axioms filled_stands
#print axioms filled_laid
#print axioms next_exact
end StoreLink
