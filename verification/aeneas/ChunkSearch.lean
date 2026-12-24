import ChunkOwners

/-! `first_run` finds the run that owns a section and keeps the table right. -/
open Aeneas Aeneas.Std Result bald_layout_bin_chunks
namespace ChunkSearch
open ChunkTypes (together)
open ChunkKeys (Rank)
open ChunkOwners
open std.collections.hash.map (HashMap)
set_option linter.unusedSimpArgs false
noncomputable local instance (a b : Rank) : Decidable (a = b) := Classical.propDecidable _

private theorem compared (key : Slice Std.U8) {n : Std.Usize} (x : Array Std.U8 n) (m : Std.Usize)
    (f : Std.I32 → Result Bool) (a : Slice.len key = m) (b : n.val = m.val) (rest : ∀ i, ∃ b, f i = ok b) :
    ∃ b, (do let s ← lift (Array.to_slice x); let i ← core.intrinsics.slice_prefix_mismatch key s m; f i) = ok b := by
  have a' : key.length = m.val := by rw [← a]; simp
  obtain ⟨i,run,_⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec key (Array.to_slice x) m
    (by omega) (by simp [b]))
  rw [lift,bind_ok,run,bind_ok]
  exact rest i

private theorem either {c : Prop} [Decidable c] {x y : Result Bool} (yes : c → ∃ b, x = ok b) (no : ¬c → ∃ b, y = ok b) :
    ∃ b, (if c then x else y) = ok b := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem statement_total (key : Slice Std.U8) : ∃ b, bald_layout_section_init.default_statement key = ok b := by
  unfold bald_layout_section_init.default_statement
  repeat' first
    | exact ⟨_,rfl⟩
    | refine either (fun _ => ?_) (fun _ => ?_)
    | refine compared key _ _ _ (by assumption) rfl (fun i => ?_)
    | split

theorem slice_eq (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  obtain ⟨r,run,is⟩ := Straight.result (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
    (fun x y => by simp [core.cmp.PartialEqU8]))
  rw [run]
  congr 1
  rw [Bool.eq_iff_iff,is,decide_eq_true_eq]

private theorem pair_eq (x y : Slice Std.U8 × Std.U64) :
    (Pair.Insts.CoreCmpEq (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) core.cmp.EqU64).partialEqInst.eq x y =
      ok (decide (x = y)) := by
  obtain ⟨a,i⟩ := x
  obtain ⟨b,j⟩ := y
  change (do let same ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b
             if same then core.cmp.PartialEqU64.eq i j else ok false) = _
  simp only [slice_eq,bind_tc_ok]
  by_cases h : a = b <;> by_cases k : i = j <;> simp [h,k,core.cmp.PartialEqU64]

theorem get_exact (m : HashMap (Slice Std.U8 × Std.U64) Std.Usize) (key : Slice Std.U8 × Std.U64) :
    std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket (Slice Std.U8 × Std.U64))
      (Pair.Insts.CoreCmpEq (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) core.cmp.EqU64) m key =
        ok (seek m key) := by
  rw [std.collections.hash.map.HashMap.get.spec _ _ m key id (fun _ _ => rfl) (pair_eq key)]
  rfl

/-- The newest entry of a key counts. -/
def add (m : HashMap (Slice Std.U8 × Std.U64) Std.Usize) (key : Slice Std.U8 × Std.U64) (i : Std.Usize) :
    HashMap (Slice Std.U8 × Std.U64) Std.Usize := ⟨(key,i) :: m.entries⟩

theorem insert_exact (m : HashMap (Slice Std.U8 × Std.U64) Std.Usize) (key : Slice Std.U8 × Std.U64) (i : Std.Usize) :
    std.collections.hash.map.HashMap.insert (Pair.Insts.CoreCmpEq
      (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) core.cmp.EqU64)
      (Pair.Insts.CoreHashHash (Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash))
        U64.Insts.CoreHashHash) rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m key i =
      ok (seek m key,add m key i) := by
  have old := get_exact m key
  unfold std.collections.hash.map.HashMap.get at old
  unfold std.collections.hash.map.HashMap.insert
  rw [old,bind_ok]
  rfl

theorem seek_add (m : HashMap (Slice Std.U8 × Std.U64) Std.Usize) (key other : Slice Std.U8 × Std.U64) (i : Std.Usize) :
    seek (add m key i) other = if other = key then some i else seek m other := by
  unfold seek add
  by_cases h : other = key <;> simp [h]

/-! ## Finding -/

/-- The options that the search reads stay the same. -/
def Kept (a b : lookup.ChunkLookup) : Prop := b.lld = a.lld ∧ b.default_script = a.default_script

theorem Kept.joins {a b : lookup.ChunkLookup} (k : Kept a b) (c : Chunk) (q : Ask) : Joins b c q ↔ Joins a c q := by
  unfold Joins Plain
  rw [k.1,k.2]

theorem Kept.owner {a b : lookup.ChunkLookup} (k : Kept a b) (cs : List Chunk) (q : Ask) (i : Nat) :
    Owner b cs q i ↔ Owner a cs q i := by
  unfold Owner
  simp only [k.joins]

theorem find_exact (look : lookup.ChunkLookup) (cs : Slice Chunk) (r : Ready look cs.val) (q : Ask) :
    ∃ o, look.find cs ⟨q.name,q.kind⟩ q.rank q.flags = ok o ∧ (∀ i, o = some i → Owner look cs.val q i.val) ∧
      (o = none → ¬Plain look q.name → ∀ i, ¬Owner look cs.val q i) := by
  unfold lookup.ChunkLookup.find
  simp only [bald_layout_bin_names.FoldedSection.parts,bind_ok,uncurry]
  cases table : look.hashed with
  | none =>
    obtain ⟨o,run,is⟩ := ChunkTypes.found look cs q.name q.kind q.rank q.flags
    refine ⟨o,by simpa only [Chunks.as_slice,bind_ok] using run,?_⟩
    obtain ⟨yes,no⟩ := by_class (look := look) (cs := cs.val) q _ (by convert is)
    exact ⟨fun i h => yes i.val (by rw [h]; rfl),fun h => no (by rw [h]; rfl)⟩
  | some m =>
    obtain ⟨k,key,_⟩ := ChunkKeys.key_exact q.rank q.kind q.flags look.lld
    refine ⟨seek m (q.name,k),?_,by_table r q table key⟩
    simp only [key,bind_ok,get_exact]
    cases seek m (q.name,k) <;> rfl

/-- Another table for the same chunks. -/
theorem ready_table {look : lookup.ChunkLookup} {cs : List Chunk} (r : Ready look cs)
    (m : HashMap (Slice Std.U8 × Std.U64) Std.Usize)
    (leads : ∀ key k i, seek m (key,k) = some i → ∃ (c : Chunk) (f : Std.U64) (t : Std.U32), cs[i.val]? = some c ∧
      c.continued = false ∧ lookup.rank_key c.rank t f look.lld = ok k ∧ Joins look c ⟨key,c.rank,f,t⟩)
    (covers : ∀ (i : Nat) (c : Chunk) k, cs[i]? = some c → c.continued = false → ¬Plain look c.name →
      lookup.rank_key c.rank c.sh_type c.first_flags look.lld = ok k → (seek m (c.name,k)).map (·.val) = some i) :
    Ready {look with hashed := some m} cs :=
  ⟨r.mode,r.apart,r.first,fun _ e => by cases e; exact leads,fun _ e => by cases e; exact covers⟩

private theorem default_position (cs : Slice Chunk) (want : Slice Std.U8) (rank : Rank) :
    ∃ o it, core.slice.iter.IteratorSliceIter.position
        lookup.ChunkLookup.find_default.closure.Insts.CoreOpsFunctionFnMutTupleShared2ChunkBool ⟨cs,0⟩ (want,rank) = ok (o,it) ∧
      o.map (·.val) = cs.val.findIdx? fun c => decide (c.name = want) && decide (c.rank = rank) := by
  let key : Chunk → Bool := fun c => decide (c.name = want) && decide (c.rank = rank)
  have pure : ∀ c : Chunk, lookup.ChunkLookup.find_default.closure.Insts.CoreOpsFunctionFnMutTupleShared2ChunkBool.call_mut
      (want,rank) c = ok (key c,(want,rank)) := by
    intro c
    unfold lookup.ChunkLookup.find_default.closure.Insts.CoreOpsFunctionFnMutTupleShared2ChunkBool.call_mut
    simp only [slice_eq,bind_ok,ChunkTypes.ranks,key]
    by_cases a : c.name = want <;> by_cases b : c.rank = rank <;> simp [a,b] <;> rfl
  have run := core.slice.iter.IteratorSliceIter.position_eq
    lookup.ChunkLookup.find_default.closure.Insts.CoreOpsFunctionFnMutTupleShared2ChunkBool (want,rank) key pure cs
  rw [show core.slice.iter.IteratorSliceIter.position _ _ _ = _ from run]
  rw [show (fun c : Chunk => decide (c.name = want) && decide (c.rank = rank)) = key from rfl]
  split
  · rename_i h
    refine ⟨_,_,rfl,?_⟩
    rw [List.findIdx?_eq_guard_findIdx_lt]
    simp [Option.guard,h]
  · rename_i h
    refine ⟨_,_,rfl,?_⟩
    rw [List.findIdx?_eq_guard_findIdx_lt]
    simp [Option.guard,h]

/-- A name of the default script finds its run in the table from now on. -/
theorem find_default_exact (look : lookup.ChunkLookup) (cs : Slice Chunk) (r : Ready look cs.val) (q : Ask) :
    ∃ o new, look.find_default cs ⟨q.name,q.kind⟩ q.rank q.flags = ok (o,new) ∧ Kept look new ∧ Ready new cs.val ∧
      ∀ i, o.map (·.val) = some i ↔ Plain look q.name ∧ Owner look cs.val q i := by
  unfold lookup.ChunkLookup.find_default
  simp only [bald_layout_bin_names.FoldedSection.parts,bind_ok,uncurry]
  obtain ⟨b,statement⟩ := statement_total q.name
  by_cases plain : Plain look q.name
  swap
  · refine ⟨none,look,?_,⟨rfl,rfl⟩,r,fun i => ⟨fun h => (by cases h),fun h => absurd h.1 plain⟩⟩
    by_cases d : look.default_script = true
    · have : b = false := by
        cases b
        · rfl
        · exact absurd ⟨d,statement⟩ plain
      simp [d,statement,this]
    · simp [d]
  · obtain ⟨o,it,run,is⟩ := default_position cs q.name q.rank
    have own := by_name r plain _ is
    simp only [plain.1,plain.2,ite_true,bind_ok,Chunks.as_slice,core.slice.Slice.iter,run,uncurry]
    cases o with
    | none =>
      exact ⟨none,look,by simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok],⟨rfl,rfl⟩,r,fun i => ⟨fun h => ⟨plain,(own i).mp h⟩,fun h => (own i).mpr h.2⟩⟩
    | some i =>
      cases table : look.hashed with
      | none =>
        exact ⟨some i,look,by simp only [core.option.Try.branch,bind_ok],⟨rfl,rfl⟩,r,fun i => ⟨fun h => ⟨plain,(own i).mp h⟩,fun h => (own i).mpr h.2⟩⟩
      | some m =>
        obtain ⟨k,key,_⟩ := ChunkKeys.key_exact q.rank q.kind q.flags look.lld
        refine ⟨some i,{look with hashed := some (add m (q.name,k) i)},?_,⟨rfl,rfl⟩,ready_table r _ ?_ ?_,
          fun i => ⟨fun h => ⟨plain,(own i).mp h⟩,fun h => (own i).mpr h.2⟩⟩
        · simp only [core.option.Try.branch,bind_ok,key,insert_exact,uncurry,plain.1]
        · intro other k' j h
          rw [seek_add] at h
          split at h
          · rename_i same
            cases h
            cases same
            obtain ⟨c,there,start,cn,cr,_⟩ := (own i.val).mp rfl
            exact ⟨c,q.flags,q.kind,there,start,by rw [cr]; exact key,cn,rfl,.inl plain⟩
          · exact r.leads m table _ _ _ h
        · intro j c k' there start other run'
          rw [seek_add,ite_eq_right]
          · exact r.covers m table j c k' there start other run'
          · intro same
            exact other (by rw [(Prod.mk.inj same).1]; exact plain)

/-- The run that owns the section, if there is one. -/
theorem first_run_exact (look : lookup.ChunkLookup) (cs : Slice Chunk) (r : Ready look cs.val) (q : Ask) :
    ∃ o new, look.first_run cs ⟨q.name,q.kind⟩ q.rank q.flags = ok (o,new) ∧ Kept look new ∧ Ready new cs.val ∧
      ∀ i, o.map (·.val) = some i ↔ Owner look cs.val q i := by
  obtain ⟨o,run,yes,no⟩ := find_exact look cs r q
  unfold lookup.ChunkLookup.first_run
  simp only [run,bind_ok]
  cases o with
  | some i =>
    refine ⟨some i,look,by simp [core.option.Option.is_some],⟨rfl,rfl⟩,r,fun j => ⟨?_,fun own => ?_⟩⟩
    · intro h
      cases h
      exact yes i rfl
    · exact congrArg some (owner_unique r (yes i rfl) own)
  | none =>
    obtain ⟨o,new,run',kept,ready,is⟩ := find_default_exact look cs r q
    refine ⟨o,new,by simpa [core.option.Option.is_some] using run',kept,ready,fun i => (is i).trans ⟨fun h => h.2,fun own => ⟨?_,own⟩⟩⟩
    by_contra other
    exact no rfl other i own

#print axioms first_run_exact
end ChunkSearch
