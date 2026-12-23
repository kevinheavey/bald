import ChunkSearch

/-! A file's chunks and its table stay right when a chunk is added or takes
another section. -/
open Aeneas Aeneas.Std Result bald_layout_bin_chunks
namespace ChunkTable
open ChunkTypes (together)
open ChunkKeys (Rank)
open ChunkOwners ChunkSearch
open std.collections.hash.map (HashMap)
-- Subtraction is checked or wraps, depending on the build.
set_option linter.unusedSimpArgs false

/-- What a chunk asks of a table. -/
def ask (c : Chunk) : Ask := ⟨c.name,c.rank,c.first_flags,c.sh_type⟩

theorem joins_self (look : lookup.ChunkLookup) (c : Chunk) : Joins look c (ask c) := ⟨rfl,rfl,.inr (together_refl _ _ _)⟩

/-- Sections of these runs go to the same places. -/
structure Like (look : lookup.ChunkLookup) (c d : Chunk) : Prop where
  «name» : d.name = c.name
  rank : d.rank = c.rank
  continued : d.continued = c.continued
  class_ : Plain look c.name ∨ together look.lld d.first_flags d.sh_type c.first_flags c.sh_type = true

theorem Like.refl (look : lookup.ChunkLookup) (c : Chunk) : Like look c c := ⟨rfl,rfl,rfl,.inr (together_refl _ _ _)⟩

theorem Like.joins {look : lookup.ChunkLookup} {c d : Chunk} (l : Like look c d) (q : Ask) : Joins look d q ↔ Joins look c q := by
  obtain ⟨n,r,_,k⟩ := l
  unfold Joins
  rw [n,r]
  refine and_congr_right fun e => and_congr_right fun _ => ?_
  rcases k with p | k
  · exact ⟨fun _ => .inl (e ▸ p),fun _ => .inl (e ▸ p)⟩
  · exact or_congr_right ⟨fun h => together_trans (together_symm k) h,fun h => together_trans k h⟩

/-- The same chunks, except for their sizes and types within a class. -/
def Alike (look : lookup.ChunkLookup) (cs ds : List Chunk) : Prop :=
  ds.length = cs.length ∧ ∀ (i : Nat) (c d : Chunk), cs[i]? = some c → ds[i]? = some d → Like look c d

theorem Alike.back {look : lookup.ChunkLookup} {cs ds : List Chunk} (a : Alike look cs ds) {i : Nat} {d : Chunk}
    (h : ds[i]? = some d) : ∃ c, cs[i]? = some c ∧ Like look c d := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  have there : cs[i]? = some (cs[i]'(a.1 ▸ lt)) := List.getElem?_eq_getElem _
  exact ⟨_,there,a.2 i _ d there h⟩

theorem Alike.on {look : lookup.ChunkLookup} {cs ds : List Chunk} (a : Alike look cs ds) {i : Nat} {c : Chunk}
    (h : cs[i]? = some c) : ∃ d, ds[i]? = some d ∧ Like look c d := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  have there : ds[i]? = some (ds[i]'(a.1 ▸ lt)) := List.getElem?_eq_getElem _
  exact ⟨_,there,a.2 i c _ h there⟩

theorem Alike.owner {look : lookup.ChunkLookup} {cs ds : List Chunk} (a : Alike look cs ds) (q : Ask) (i : Nat) :
    Owner look ds q i ↔ Owner look cs q i := by
  constructor
  · rintro ⟨d,there,start,j⟩
    obtain ⟨c,here,l⟩ := a.back there
    exact ⟨c,here,by rw [← l.continued]; exact start,(l.joins q).mp j⟩
  · rintro ⟨c,here,start,j⟩
    obtain ⟨d,there,l⟩ := a.on here
    exact ⟨d,there,by rw [l.continued]; exact start,(l.joins q).mpr j⟩

theorem joins_ask {look : lookup.ChunkLookup} {b c d : Chunk} (l : Like look c d) :
    Joins look b (ask d) ↔ Joins look b (ask c) := by
  obtain ⟨n,r,_,k⟩ := l
  unfold Joins ask
  simp only [n,r]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rcases k with p | k
  · exact ⟨fun _ => .inl p,fun _ => .inl p⟩
  · exact or_congr_right ⟨fun h => together_trans h k,fun h => together_trans h (together_symm k)⟩

theorem ready_alike {look : lookup.ChunkLookup} {cs ds : List Chunk} (r : Ready look cs) (a : Alike look cs ds) : Ready look ds := by
  refine ⟨r.mode,?_,?_,?_,?_⟩
  · intro i j c d ci dj cf df h
    obtain ⟨c',ci',lc⟩ := a.back ci
    obtain ⟨d',dj',ld⟩ := a.back dj
    exact r.apart i j c' d' ci' dj' (lc.continued ▸ cf) (ld.continued ▸ df) ((lc.joins _).mp ((joins_ask ld).mp h))
  · intro i c ci
    obtain ⟨c',ci',lc⟩ := a.back ci
    obtain ⟨j,d',le,dj',df,dn,dr⟩ := r.first i c' ci'
    obtain ⟨d,dj,ld⟩ := a.on dj'
    exact ⟨j,d,le,dj,ld.continued.trans df,by rw [ld.name,lc.name,dn],by rw [ld.rank,lc.rank,dr]⟩
  · intro m table key k i h
    obtain ⟨c',f,t,ci',cf,run,j⟩ := r.leads m table key k i h
    obtain ⟨c,ci,lc⟩ := a.on ci'
    exact ⟨c,f,t,ci,lc.continued.trans cf,by rw [lc.rank]; exact run,(lc.joins _).mpr (by rw [lc.rank]; exact j)⟩
  · intro m table i c k ci cf other run
    obtain ⟨c',ci',lc⟩ := a.back ci
    obtain ⟨k',run',_⟩ := ChunkKeys.key_exact c'.rank c'.sh_type c'.first_flags look.lld
    rw [lc.name] at other ⊢
    have := (ChunkKeys.keys_exact run run').mpr ⟨lc.rank,lc.class_.resolve_left other⟩
    rw [this]
    exact r.covers m table i c' k' ci' (lc.continued ▸ cf) other run'

/-! ## Another chunk -/

theorem snoc {cs : List Chunk} {c d : Chunk} {i : Nat} (h : (cs ++ [c])[i]? = some d) :
    cs[i]? = some d ∨ i = cs.length ∧ d = c := by
  rcases Nat.lt_trichotomy i cs.length with lt | eq | gt
  · rw [List.getElem?_append_left lt] at h
    exact .inl h
  · subst eq
    simp at h
    exact .inr ⟨rfl,h.symm⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h
    cases h

theorem kept {cs : List Chunk} {c d : Chunk} {i : Nat} (h : cs[i]? = some d) : (cs ++ [c])[i]? = some d := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem?_append_left lt]
  exact h

/-- A run that follows another of its name needs no place in the table. -/
theorem ready_continued {look : lookup.ChunkLookup} {cs : List Chunk} (r : Ready look cs) (c : Chunk) (next : c.continued = true)
    (before : ∃ (j : Nat) (d : Chunk), cs[j]? = some d ∧ d.continued = false ∧ d.name = c.name ∧ d.rank = c.rank) :
    Ready look (cs ++ [c]) := by
  have old {i : Nat} {d : Chunk} (h : (cs ++ [c])[i]? = some d) (f : d.continued = false) : cs[i]? = some d := by
    rcases snoc h with h | ⟨_,rfl⟩
    · exact h
    · rw [next] at f
      cases f
  refine ⟨r.mode,?_,?_,?_,?_⟩
  · intro i j a b ai bj af bf h
    exact r.apart i j a b (old ai af) (old bj bf) af bf h
  · intro i d h
    rcases snoc h with h | ⟨rfl,rfl⟩
    · obtain ⟨j,e,le,there,rest⟩ := r.first i d h
      exact ⟨j,e,le,kept there,rest⟩
    · obtain ⟨j,e,there,rest⟩ := before
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp there
      exact ⟨j,e,Nat.le_of_lt lt,kept there,rest⟩
  · intro m table key k i h
    obtain ⟨d,f,t,there,rest⟩ := r.leads m table key k i h
    exact ⟨d,f,t,kept there,rest⟩
  · intro m table i d k h f
    exact r.covers m table i d k (old h f) f

/-- A section that no run takes starts one. -/
theorem ready_first {look : lookup.ChunkLookup} {cs : List Chunk} (r : Ready look cs) (c : Chunk) (start : c.continued = false)
    (none_ : ∀ i, ¬Owner look cs (ask c) i) (bare : look.hashed = none) : Ready look (cs ++ [c]) := by
  refine ⟨r.mode,?_,?_,?_,?_⟩
  · intro i j a b ai bj af bf h
    rcases snoc ai with ai' | ⟨il,ac⟩ <;> rcases snoc bj with bj' | ⟨jl,bc⟩
    · exact r.apart i j a b ai' bj' af bf h
    · exact absurd ⟨a,ai',af,bc ▸ h⟩ (none_ i)
    · subst ac
      refine absurd ⟨b,bj',bf,h.1.symm,h.2.1.symm,?_⟩ (none_ j)
      rcases h.2.2 with p | t
      · exact .inl (by simp only [ask,h.1]; exact p)
      · exact .inr (together_symm t)
    · rw [il,jl]
  · intro i d h
    rcases snoc h with h | ⟨rfl,rfl⟩
    · obtain ⟨j,e,le,there,rest⟩ := r.first i d h
      exact ⟨j,e,le,kept there,rest⟩
    · exact ⟨_,d,Nat.le_refl _,h,start,rfl,rfl⟩
  · intro m table
    rw [bare] at table
    cases table
  · intro m table
    rw [bare] at table
    cases table

/-! ## The table of all chunks -/

/-- Runs that the table has to know, with their places. -/
def listed (l : Bool) (cs : List Chunk) : List ((Slice Std.U8 × Std.U64) × Std.Usize) → Prop := fun es =>
  (∀ e ∈ es, ∃ c : Chunk, cs[e.2.val]? = some c ∧ c.continued = false ∧ e.1.1 = c.name ∧
    lookup.rank_key c.rank c.sh_type c.first_flags l = ok e.1.2) ∧
  ∀ (i : Nat) (c : Chunk) k, cs[i]? = some c → c.continued = false →
    lookup.rank_key c.rank c.sh_type c.first_flags l = ok k → ∃ e ∈ es, e.1 = (c.name,k) ∧ e.2.val = i

private theorem remember_exact (l : Bool) (cs : Slice Chunk) : ∀ (n : Nat) (count : Std.Usize)
    (m : HashMap (Slice Std.U8 × Std.U64) Std.Usize), count.val = n → n ≤ cs.val.length →
    ∃ es, lookup.remember m cs count l = ok ⟨es ++ m.entries⟩ ∧ listed l (cs.val.take n) es := by
  intro n
  induction n with
  | zero =>
    intro count m zero _
    refine ⟨[],?_,by simp,by simp⟩
    rw [lookup.remember]
    simp [show count = 0#usize from UScalar.eq_of_val_eq (by simpa using zero)]
  | succ n ih =>
    intro count m value le
    obtain ⟨i,sub,wrap,iv⟩ := Straight.minusSize count 1#usize (by scalar_tac)
    replace iv : i.val = n := by scalar_tac
    obtain ⟨c,fetch,is⟩ := Straight.result (Slice.index_usize_spec cs i (by change i.val < cs.val.length; omega))
    have here : cs.val[n]? = some c := by rw [is]; simp [iv]
    obtain ⟨k,key,_⟩ := ChunkKeys.key_exact c.rank c.sh_type c.first_flags l
    have more : ¬count = 0#usize := fun h => by rw [h] at value; simp at value
    have step : lookup.remember m cs count l =
        lookup.remember (if c.continued then m else add m (c.name,k) i) cs i l := by
      rw [lookup.remember]
      simp only [more,ite_false,sub,wrap,lift,bind_ok,fetch]
      cases c.continued <;> simp [key,insert_exact]
    obtain ⟨es,run,inside,covers⟩ := ih i (if c.continued then m else add m (c.name,k) i) iv (by omega)
    have split_ : cs.val.take (n+1) = cs.val.take n ++ [c] := by rw [List.take_add_one,here]; rfl
    have long : (cs.val.take n).length = n := List.length_take_of_le (by omega)
    rw [step,run,split_]
    cases next : c.continued with
    | true =>
      refine ⟨es,by simp,?_,?_⟩
      · intro e me
        obtain ⟨d,there,rest⟩ := inside e me
        exact ⟨d,kept there,rest⟩
      · intro j d k' there start run'
        rcases snoc there with there | ⟨_,rfl⟩
        · exact covers j d k' there start run'
        · rw [next] at start
          cases start
    | false =>
      refine ⟨es ++ [((c.name,k),i)],by simp [add],?_,?_⟩
      · intro e me
        rcases List.mem_append.mp me with me | me
        · obtain ⟨d,there,rest⟩ := inside e me
          exact ⟨d,kept there,rest⟩
        · obtain rfl := List.mem_singleton.mp me
          refine ⟨c,?_,next,rfl,key⟩
          simp [iv,long]
      · intro j d k' there start run'
        rcases snoc there with there | ⟨at_,rfl⟩
        · obtain ⟨e,me,rest⟩ := covers j d k' there start run'
          exact ⟨e,List.mem_append_left _ me,rest⟩
        · refine ⟨_,List.mem_append_right _ (List.mem_singleton_self _),?_,by rw [at_,long]; exact iv⟩
          rw [Result.ok.injEq.mp (key.symm.trans run')]

/-- A file that switches to a table puts all of its first runs there. -/
theorem promote_exact (look : lookup.ChunkLookup) (cs : Slice Chunk) (capacity : Std.Usize) (r : Ready look cs.val) :
    ∃ new, look.promote cs capacity = ok new ∧ Kept look new ∧ Ready new cs.val := by
  obtain ⟨es,run,inside,covers⟩ := remember_exact look.lld cs cs.val.length (Slice.len cs) ⟨[]⟩ (by simp) (Nat.le_refl _)
  rw [List.take_length] at inside covers
  refine ⟨{look with hashed := some ⟨es⟩},?_,⟨rfl,rfl⟩,ready_table r _ ?_ ?_⟩
  · unfold lookup.ChunkLookup.promote
    simp only [rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default,
      std.collections.hash.map.HashMapKVSGlobal.with_capacity_and_hasher,Chunks.as_slice,bind_ok,run,List.append_nil]
  · intro key k i h
    obtain ⟨e,found_,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨c,there,start,name_,run'⟩ := inside e (List.mem_of_find?_eq_some found_)
    have same : (key,k) = e.1 := by simpa using List.find?_some found_
    refine ⟨c,c.first_flags,c.sh_type,there,start,by rw [run',← same],?_⟩
    have : key = c.name := by rw [← name_,← same]
    rw [this]
    exact joins_self look c
  · intro i c k there start other run'
    obtain ⟨e,me,same,at_⟩ := covers i c k there start run'
    cases f : es.find? fun e => decide ((c.name,k) = e.1) with
    | none =>
      have := List.find?_eq_none.mp f e me
      simp [same] at this
    | some e' =>
      obtain ⟨d,there',start',name_,key'⟩ := inside e' (List.mem_of_find?_eq_some f)
      have same' : (c.name,k) = e'.1 := by simpa using List.find?_some f
      have : i = e'.2.val := by
        refine r.apart i e'.2.val c d there there' start start' ⟨by rw [← name_,← same'],?_⟩
        have := (ChunkKeys.keys_exact run' key').mp (by rw [← same'])
        exact ⟨this.1,.inr this.2⟩
      simp [seek,f,this]

/-- After the first section of a name, the table knows its run. -/
theorem inserted_exact (look : lookup.ChunkLookup) (cs : Slice Chunk) (old : List Chunk) (c : Chunk) (i seen total : Std.Usize)
    (r : Ready look old) (start : c.continued = false) (none_ : ∀ i, ¬Owner look old (ask c) i)
    (is : cs.val = old ++ [c]) (at_ : i.val = old.length) :
    ∃ new, look.inserted cs i seen total = ok new ∧ Kept look new ∧ Ready new cs.val := by
  unfold lookup.ChunkLookup.inserted
  cases table : look.hashed with
  | none =>
    have ready : Ready look cs.val := by rw [is]; exact ready_first r c start none_ table
    have stay : ∃ new, (ok look : Result _) = ok new ∧ Kept look new ∧ Ready new cs.val := ⟨look,rfl,⟨rfl,rfl⟩,ready⟩
    simp only [Chunks.as_slice,bind_ok]
    split
    · split
      · have capacity (x : Result Std.Usize) (h : ∃ n, x = ok n) :
            ∃ new, (do let n ← x; look.promote cs n) = ok new ∧ Kept look new ∧ Ready new cs.val := by
          obtain ⟨n,rfl⟩ := h
          rw [bind_ok]
          exact promote_exact look cs n ready
        obtain ⟨n,run,wrap,_⟩ := Straight.timesSize lookup.HASHED_NAME_LOOKUP_THRESHOLD 2#usize
          (by simp only [lookup.HASHED_NAME_LOOKUP_THRESHOLD]; scalar_tac)
        simp only [run,wrap,lift,bind_ok]
        apply capacity
        split
        · simp [core.cmp.impls.OrdUsize.clamp,UScalar.clamp,lookup.HASHED_NAME_LOOKUP_THRESHOLD]
          split_ifs <;> exact ⟨_,rfl⟩
        · exact ⟨_,rfl⟩
      · exact stay
    · exact stay
  | some m =>
    obtain ⟨c',fetch,here⟩ := Straight.result (Slice.index_usize_spec cs i (by change i.val < cs.val.length; rw [is]; simp [at_]))
    obtain rfl : c' = c := by rw [here]; simp [is,at_]
    obtain ⟨k,key,_⟩ := ChunkKeys.key_exact c'.rank c'.sh_type c'.first_flags look.lld
    have bare : Ready {look with hashed := none} old :=
      ⟨r.mode,r.apart,r.first,fun _ e => (by cases e),fun _ e => (by cases e)⟩
    have ready := ready_first bare c' start none_ rfl
    refine ⟨{look with hashed := some (add m (c'.name,k) i)},?_,⟨rfl,rfl⟩,?_⟩
    · simp only [Chunks.as_slice,bind_ok,fetch,key,insert_exact,uncurry]
    rw [is]
    refine ready_table (look := {look with hashed := none}) ready _ ?_ ?_
    · intro name_ k' j h
      rw [seek_add] at h
      split at h
      · rename_i same
        cases h
        cases same
        exact ⟨c',c'.first_flags,c'.sh_type,by simp [at_],start,key,joins_self look c'⟩
      · obtain ⟨d,f,t,there,rest⟩ := r.leads m table _ _ _ h
        exact ⟨d,f,t,kept there,rest⟩
    · intro j d k' there start' other run'
      rw [seek_add]
      rcases snoc there with there | ⟨rfl,rfl⟩
      · rw [ite_eq_right]
        · exact r.covers m table j d k' there start' other run'
        · intro same
          obtain ⟨dn,rfl⟩ := Prod.mk.inj same
          have := (ChunkKeys.keys_exact run' key).mp rfl
          exact none_ j ⟨d,there,start',dn,this.1,.inr this.2⟩
      · rw [Result.ok.injEq.mp (key.symm.trans run')]
        simp [at_]

#print axioms inserted_exact
end ChunkTable
