import PeQueueSplit
import PeQueuePieces
import PeLevelTurns
import ParLaws

/-! Many files taken together do what they do one after another (`bald_pe_extract_level::take`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue
namespace PeLevelRust
open PeQueueRust
-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open bald_pe_extract_level (What Job Turn Event PartFound)
open PeLevel (Act Fetch Names Before Cut Taken)

/-! ## The jobs -/

/-- The jobs that some files are listed in, one after another. -/
inductive JobsOf (known : Nat → Bool) : List Turn → List Job → List (List Raw × List Raw) → Prop
  | nil : JobsOf known [] [] []
  | cons {ts j raws gap us js xs} (one : JobOf known ts j raws gap) (rest : JobsOf known us js xs) : JobsOf known (ts ++ us) (j::js) ((raws,gap)::xs)

theorem each_all {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, bald_par.each f xs = ok ys → List.Forall₂ (fun x y => f x = ok y) xs ys
  | [], ys, h => by cases same h; exact .nil
  | x::xs, ys, h => by
    unfold bald_par.each at h
    obtain ⟨y,one,h⟩ := bind_ok.mp h
    obtain ⟨zs,rest,h⟩ := bind_ok.mp h
    cases same h
    exact .cons one (each_all rest)

theorem numbered_all {α : Type} : ∀ {xs : List α} {n : Nat} {ys : List (Std.Usize × α)}, bald_par.numbered n xs = ok ys →
    ys.map (fun y => (y.2,y.1.val)) = xs.zipIdx n
  | [], n, ys, h => by cases same h; rfl
  | x::xs, n, ys, h => by
    unfold bald_par.numbered at h
    obtain ⟨i,one,h⟩ := bind_ok.mp h
    obtain ⟨zs,rest,h⟩ := bind_ok.mp h
    cases same h
    have i_ : i.val = n := by
      unfold bald_par.index at one
      split at one
      · cases same one; simp
      · simp at one
    simp [numbered_all rest,i_,List.zipIdx_cons]

/-- **`list_all`** -/
theorem list_all_ok (wide : System.Platform.numBits = 64) {par} {l : bald_archive_extract.IdState} {line : Slice Bool} {turns : Slice Turn} {repeats : Slice (Std.Usize × Std.Usize)}
    {jobs : alloc.vec.Vec Job} (h : bald_pe_extract_level.list_all par l line turns repeats = ok jobs)
    {known : Nat → Bool} (is : ∀ id, known id = decide (bits l.bits.val id &&& 1 ≠ 0)) : ∃ xs, JobsOf known turns.val jobs.val xs := by
  unfold bald_pe_extract_level.list_all at h
  obtain ⟨b,none_,h⟩ := bind_ok.mp h
  split at h
  · obtain ⟨j,one,h⟩ := bind_ok.mp h
    obtain ⟨_,c,h⟩ := bind_ok.mp h
    cases same c
    cases same h
    obtain ⟨raws,gap,job⟩ := list_ok wide one is
    refine ⟨[(raws,gap)],?_⟩
    have : ∀ s : Slice Job, (alloc.slice.Slice.into_vec s).val = s.val := fun _ => rfl
    have one : (Std.Array.to_slice (Array.make 1#usize [j] : Array Job 1#usize)).val = [j] := by simp [Std.Array.to_slice]
    rw [this,one]
    simpa using JobsOf.cons job .nil
  · obtain ⟨c,chunks,h⟩ := bind_ok.mp h
    have size : bald_pe_extract_level.JOB = 32#usize := by unfold bald_pe_extract_level.JOB; rfl
    rw [size,ParLaws.chunks_ok _ _ (by decide)] at chunks
    cases same chunks
    obtain ⟨_,c,h⟩ := bind_ok.mp h
    cases same c
    obtain ⟨_,c,h⟩ := bind_ok.mp h
    cases same c
    obtain ⟨_,c,h⟩ := bind_ok.mp h
    cases same c
    obtain ⟨ys,num,n1,n2⟩ := ParLaws.numbered_ok (bald_par.pieces 32 turns) 0 (by
      rw [ParLaws.pieces_length]
      have := turns.property
      omega)
    have gives : ParLaws.Gives (rayon.iter.len.MaxLen.Insts.RayonIterParallelIterator
        (rayon.iter.enumerate.Enumerate.Insts.RayonIterIndexedParallelIteratorPairUsizeClause0_Clause0_Item
        (rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Turn))) ⟨⟨⟨par,turns,32#usize⟩⟩⟩ ys :=
      ParLaws.gives_enumerate (ParLaws.gives_chunks par turns 32#usize) num
    have all := each_all (ParLaws.collect_map gives _ _ h)
    have chunks := congrArg (List.map Prod.fst) (numbered_all num)
    simp only [List.map_map,Function.comp_def,List.zipIdx_map_fst] at chunks
    rw [← ParLaws.pieces_flatten 32 (by decide) turns,← chunks]
    clear num gives h chunks n1 n2
    generalize jobs.val = js at all
    induction all with
    | nil => exact ⟨[],by simpa using JobsOf.nil⟩
    | cons one _ ih =>
      obtain ⟨xs,ih⟩ := ih
      dsimp only at one
      unfold bald_pe_extract_level.list_all.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared6SliceTurnJob.call at one
      dsimp only at one
      obtain ⟨_,_,one⟩ := bind_ok.mp one
      obtain ⟨_,_,one⟩ := bind_ok.mp one
      obtain ⟨_,_,one⟩ := bind_ok.mp one
      obtain ⟨_,_,one⟩ := bind_ok.mp one
      obtain ⟨_,_,one⟩ := bind_ok.mp one
      -- Without overflow checks a product is there twice.
      first
      | refine (list_ok wide one is).elim fun raws x => ?_
        exact x.elim fun gap job => ⟨_,by simpa using JobsOf.cons job ih⟩
      | obtain ⟨_,_,one⟩ := bind_ok.mp one
        refine (list_ok wide one is).elim fun raws x => ?_
        exact x.elim fun gap job => ⟨_,by simpa using JobsOf.cons job ih⟩

/-- **`names_of`** -/
theorem names_of_ok {jobs : Slice Job} {n : Std.Usize} (wide : System.Platform.numBits = 64) (h : bald_pe_extract_level.names_of jobs = ok n) (small : ∀ j ∈ jobs.val, j.last.val < 2^32 - 1) :
    jobs.val.length < 2^32 ∧ ∀ j ∈ jobs.val, j.last.val < n.val := by
  unfold bald_pe_extract_level.names_of at h
  obtain ⟨m,c,h⟩ := bind_ok.mp h
  have m_ : m.val = 2^32 - 1 := by
    cases same c
    rw [cast_long wide]; rfl
  obtain ⟨_,asserted,h⟩ := bind_ok.mp h
  have asserted : jobs.val.length ≤ 2^32 - 1 := by
    unfold massert at asserted
    split at asserted
    · rename_i lt; rw [← m_]; simpa [Slice.len] using lt
    · simp at asserted
  refine ⟨by omega,?_⟩
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  unfold bald_pe_extract_level.names_of_loop at h
  refine ForLoops.over (rem := ForLoops.left) (inv := fun seen n => ∀ j ∈ seen, j.last.val < n.val) (post := fun n => ∀ j ∈ jobs.val, j.last.val < n.val) h (by simp) ?_
  rintro seen jt n r cut here run
  unfold bald_pe_extract_level.names_of_loop.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := ForLoops.reads _ _ _ next
  cases o with
  | none => cases same run; exact ⟨next,fun x => by simpa [ForLoops.left] using x⟩
  | some j =>
    dsimp only at next
    obtain ⟨i,add,run⟩ := bind_ok.mp run
    have here_ : j ∈ jobs.val := by
      have : j ∈ ForLoops.left (⟨jobs,0⟩ : core.slice.iter.Iter Job) := by rw [cut,next]; simp
      simpa [ForLoops.left] using this
    have add : i.val = j.last.val + 1 := by
      have := small j here_
      first
      | exact add_checked add
      | exact add_usize wide add (by show _ + 1 < _; omega)
    obtain ⟨_,c,run⟩ := bind_ok.mp run
    cases same c
    cases same run
    refine ⟨j,next,fun x m => ?_⟩
    rw [larger]
    rcases List.mem_append.mp m with m | m
    · have := here x m; omega
    · simp at m; subst m; omega

/-- **`ends_of`** -/
theorem ends_of_ok {jobs : Slice Job} {n : Std.Usize} {ends : alloc.vec.Vec (Std.U32 × Std.U32)} (h : bald_pe_extract_level.ends_of jobs n = ok ends) (few : jobs.val.length < 2^32) :
    ends.val.map (fun e => (e.1.val,e.2.val)) = jobs.val.zipIdx.flatMap fun x => x.1.ends.val.map fun e => (x.2,e.val) := by
  unfold bald_pe_extract_level.ends_of at h
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  unfold bald_pe_extract_level.ends_of_loop0 at h
  have whole : ForLoops.numbered (⟨⟨jobs,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Job)) = jobs.val.zipIdx := by
    simp [ForLoops.numbered,ForLoops.left]
  let k : List (Job × Nat) → List (Nat × Nat) := fun l => l.flatMap fun x => x.1.ends.val.map fun e => (x.2,e.val)
  refine ForLoops.over (rem := ForLoops.numbered) (inv := fun seen (ends : alloc.vec.Vec (Std.U32 × Std.U32)) => ends.val.map (fun e => (e.1.val,e.2.val)) = k seen)
    (post := fun ends => ends.val.map (fun e => (e.1.val,e.2.val)) = k jobs.val.zipIdx) h rfl ?_
  rintro seen jt es r cut here run
  unfold bald_pe_extract_level.ends_of_loop0.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := ForLoops.reads_numbered _ _ _ next
  cases o with
  | none => cases same run; exact ⟨next,fun x => by rw [whole] at x; exact x⟩
  | some x =>
    obtain ⟨job,j⟩ := x
    dsimp only at next run
    obtain ⟨it2,into,run⟩ := bind_ok.mp run
    obtain ⟨es1,ran,run⟩ := bind_ok.mp run
    cases same run
    have at_ : (j,job.val) ∈ jobs.val.zipIdx := by rw [← whole,cut,next]; simp
    have at_ := List.mem_zipIdx at_
    have num : (UScalar.cast .U32 job).val = job.val := short32 (by omega)
    have left_ : ForLoops.left it2 = j.ends.val := by
      cases same into
      simp [ForLoops.left,deref_part]
    have : es1.val.map (fun e => (e.1.val,e.2.val)) = k seen ++ j.ends.val.map fun e => (job.val,e.val) := by
      unfold bald_pe_extract_level.ends_of_loop0_loop0 at ran
      refine ForLoops.over (rem := ForLoops.left) (inv := fun done_ (ends : alloc.vec.Vec (Std.U32 × Std.U32)) => ends.val.map (fun e => (e.1.val,e.2.val)) = k seen ++ done_.map fun e => (job.val,e.val))
        (post := fun ends => ends.val.map (fun e => (e.1.val,e.2.val)) = k seen ++ j.ends.val.map fun e => (job.val,e.val)) ran (by simpa using here) ?_
      rintro done_ kt fs r cut here run
      unfold bald_pe_extract_level.ends_of_loop0_loop0.body at run
      obtain ⟨⟨o,it3⟩,next,run⟩ := bind_ok.mp run
      have next := ForLoops.reads _ _ _ next
      cases o with
      | none => cases same run; exact ⟨next,fun x => by rw [left_] at x; exact x⟩
      | some e =>
        obtain ⟨_,c,run⟩ := bind_ok.mp run
        cases same c
        obtain ⟨es2,push,run⟩ := bind_ok.mp run
        cases same run
        exact ⟨e,next,by rw [PartialLoop.pushed _ push,List.map_append,here]; simp [num]⟩
    exact ⟨_,next,by rw [this]; simp [k]⟩

/-! ## The fetches in order -/

theorem compare_packed {a b c d B : Nat} (hb : b < B) (hd : d < B) : compare (a*B+b) (c*B+d) = (compare a c).then (compare b d) := by
  rcases Nat.lt_trichotomy a c with h | h | h
  · have : a*B+b < c*B+d := by have := Nat.mul_le_mul_right B (show a+1 ≤ c from h); rw [Nat.succ_mul] at this; omega
    rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr this]; rfl
  · subst h
    rw [Nat.compare_eq_eq.mpr rfl]
    rcases Nat.lt_trichotomy b d with k | k | k
    · rw [Nat.compare_eq_lt.mpr k,Nat.compare_eq_lt.mpr (by omega)]; rfl
    · subst k; rw [Nat.compare_eq_eq.mpr rfl,Nat.compare_eq_eq.mpr rfl]; rfl
    · rw [Nat.compare_eq_gt.mpr k,Nat.compare_eq_gt.mpr (by omega)]; rfl
  · have : c*B+d < a*B+b := by have := Nat.mul_le_mul_right B (show c+1 ≤ a from h); rw [Nat.succ_mul] at this; omega
    rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr this]; rfl

/-- The numbers of a fetch as one, in the order in which Bald sorts by them. -/
def sortKey (f : (Std.U32 × Std.U32) × Std.Usize × (Std.Usize × Std.U64)) : Nat :=
  (f.1.1.val*2^32 + f.1.2.val)*2^192 + (f.2.1.val*2^128 + (f.2.2.1.val*2^64 + f.2.2.2.val))

theorem key_ok (wide : System.Platform.numBits = 64) (a b : (Std.U32 × Std.U32) × Std.Usize × (Std.Usize × Std.U64)) :
    (TupleVUT.Insts.CoreCmpOrd (Pair.Insts.CoreCmpOrd core.cmp.OrdU32 core.cmp.OrdU32) core.cmp.OrdUsize (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdU64)).cmp a b =
      ok (compare (sortKey a) (sortKey b)) := by
  obtain ⟨⟨a1,a2⟩,a3,a4,a5⟩ := a
  obtain ⟨⟨b1,b2⟩,b3,b4,b5⟩ := b
  have u32 : ∀ x : Std.U32, x.val < 2^32 := fun x => by simpa using x.hBounds
  have u64 : ∀ x : Std.U64, x.val < 2^64 := fun x => by simpa using x.hBounds
  have us : ∀ x : Std.Usize, x.val < 2^64 := fun x => by have := x.hBounds; simpa [UScalarTy.numBits,wide] using this
  have := u32 a1; have := u32 a2; have := u32 b1; have := u32 b2
  have := us a3; have := us b3; have := us a4; have := us b4; have := u64 a5; have := u64 b5
  unfold sortKey
  dsimp only
  rw [compare_packed (B := 2^192) (by omega) (by omega),compare_packed (B := 2^32) (by omega) (by omega),compare_packed (B := 2^128) (by omega) (by omega),
    compare_packed (B := 2^64) (by omega) (by omega)]
  simp only [core.tuple.OrdTriple.cmp,core.tuple.OrdPair.cmp,liftFun2,core.cmp.impls.OrdU32.cmp,core.cmp.impls.OrdUsize.cmp,core.cmp.impls.OrdU64.cmp]
  generalize compare a1.val b1.val = o1
  generalize compare a2.val b2.val = o2
  generalize compare a3.val b3.val = o3
  generalize compare a4.val b4.val = o4
  generalize compare a5.val b5.val = o5
  cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> simp [Ordering.then]

theorem key_lt (wide : System.Platform.numBits = 64) {a b : (Std.U32 × Std.U32) × Std.Usize × (Std.Usize × Std.U64)} (h : Before (fetchOf a).1 (fetchOf b).1) :
    sortKey a < sortKey b := by
  obtain ⟨⟨a1,a2⟩,a3,a4,a5⟩ := a
  obtain ⟨⟨b1,b2⟩,b3,b4,b5⟩ := b
  have u32 : ∀ x : Std.U32, x.val < 2^32 := fun x => by simpa using x.hBounds
  have u64 : ∀ x : Std.U64, x.val < 2^64 := fun x => by simpa using x.hBounds
  have us : ∀ x : Std.Usize, x.val < 2^64 := fun x => by have := x.hBounds; simpa [UScalarTy.numBits,wide] using this
  have := u32 a2; have := u32 b2
  have := us a3; have := us a4; have := u64 a5
  unfold Before fetchOf at h
  dsimp only at h
  unfold sortKey
  dsimp only
  omega

/-- A vector that another one is added to. -/
theorem extended {α : Type} {v w r : alloc.vec.Vec α} (h : alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorVec α) v w = ok r) : r.val = v.val ++ w.val := by
  unfold alloc.vec.Vec.extend at h
  obtain ⟨it,into,h⟩ := bind_ok.mp h
  cases same into
  refine PartialLoop.returns (fun x => x.1.val ++ alloc.vec.Vec.val x.2 = v.val ++ w.val) (fun r => r.val = v.val ++ w.val) ?_ rfl h
  rintro ⟨u,it⟩ r here run
  unfold alloc.vec.Vec.extendStep at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := ForLoops.reads_vec _ _ _ next
  cases o with
  | none => cases same run; dsimp only at here next; rw [next,List.append_nil] at here; exact here
  | some x =>
    obtain ⟨u',push,run⟩ := bind_ok.mp run
    cases same run
    dsimp only at here next ⊢
    rw [PartialLoop.pushed _ push,← here,next]; simp

/-- **`join`**: what the parts fetch, in the order of the places. -/
theorem join_ok (wide : System.Platform.numBits = 64) {par} {found : alloc.vec.Vec PartFound} {ends : alloc.vec.Vec (Std.U32 × Std.U32)} {f}
    (h : bald_pe_extract_level.join par found ends = ok f) {all : List Fetch} (same_ : (found.val.flatMap fun p => p.fetches.val.map fetchOf).Perm all)
    (strict : (all.map (·.1)).Pairwise Before) : f.fetches.val.map fetchOf = all ∧ f.ends = ends := by
  unfold bald_pe_extract_level.join at h
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨⟨fetches,claims,suspects,missed⟩,ran,h⟩ := bind_ok.mp h
  have ran : fetches.val.map fetchOf = found.val.flatMap fun p => p.fetches.val.map fetchOf := by
    unfold bald_pe_extract_level.join_loop at ran
    refine ForLoops.over (rem := fun v : alloc.vec.into_iter.IntoIter PartFound => alloc.vec.Vec.val v)
      (inv := fun seen x => x.1.val.map fetchOf = seen.flatMap fun p => p.fetches.val.map fetchOf)
      (post := fun x => x.1.val.map fetchOf = found.val.flatMap fun p => p.fetches.val.map fetchOf) ran rfl ?_
    rintro seen jt ⟨a,b,c,d⟩ r cut here run
    unfold bald_pe_extract_level.join_loop.body at run
    obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
    have next := ForLoops.reads_vec _ _ _ next
    cases o with
    | none => cases same run; exact ⟨next,fun x => x⟩
    | some p =>
      obtain ⟨a',one,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      cases same run
      dsimp only at here ⊢
      exact ⟨p,next,by rw [extended one,List.map_append,here]; simp⟩
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨sorted_,sort,h⟩ := bind_ok.mp h
  have order := ParLaws.order_nat (xs := fetches.slice.val) sortKey fun a _ b _ => key_ok wide a b
  obtain ⟨out,run,perm,le⟩ := ParLaws.unstable_ok (s := fetches.slice) order
  have sort : sorted_ = out := by
    unfold bald_par.Par.sort_unstable at sort
    exact (same (run.symm.trans sort)).symm
  subst sort
  have result : sorted_.val.map fetchOf = all := by
    refine PeLevel.sorted_same (((perm.map fetchOf).trans (ran ▸ List.Perm.refl _)).trans same_) ?_ strict
    rw [List.pairwise_map]
    refine le.imp fun {a b} h before => ?_
    simp only [decide_eq_false_iff_not] at h
    apply h
    exact key_lt wide before
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  cases same h
  exact ⟨result,rfl⟩

/-! ## The parts -/

theorem Cells.piece {n B k : Nat} {s : List Std.U8} {w : List Std.U64} {sp} {P} {g : Names} (h : Cells 0 n s w sp P g) :
    Cells (k*B) (min B (n - k*B)) ((s.drop (k*B)).take B) ((w.drop (k*B)).take B) sp P g := by
  have a : ∀ i, i < min B (n - k*B) → bits ((s.drop (k*B)).take B) i = bits s (0 + (k*B+i)) := fun i lt => by
    unfold bits; rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,Nat.zero_add]
  have b : ∀ i, i < min B (n - k*B) → wordAt ((w.drop (k*B)).take B) i = wordAt w (0 + (k*B+i)) := fun i lt => by
    unfold wordAt; rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,Nat.zero_add]
  obtain ⟨⟨l1,l2⟩,d,e,f,p,q⟩ := h
  simp only [Nat.zero_add] at d e f p q a b
  refine ⟨by simp [l1,l2],fun i lt => ?_,fun i lt => ?_,fun i lt => ?_,fun i lt => ?_,fun i lt => ?_⟩
  · rw [a i lt]; exact d _ (by omega)
  · rw [a i lt]; exact e _ (by omega)
  · rw [b i lt]; exact f _ (by omega)
  · rw [b i lt]; exact p _ (by omega)
  · rw [b i lt]; exact q _ (by omega)

/-- What a worker did with its part. -/
theorem worker_ok (wide : System.Platform.numBits = 64) {jobs : Slice Job} {spilled : Slice (Std.Usize × Std.U64)} {part : Std.Usize} {b b' : Slice Std.U8} {w w' : Slice Std.U64} {f0 fd : PartFound}
    (h : bald_pe_extract_level.go_all.closure.Insts.CoreOpsFunctionFnTuplePairUsizePairPairMut5SliceU8Mut6SliceU64Mut7PartFoundTuple.call (jobs,spilled) (part,((b,w),f0)) = ok (b',w',fd))
    {P} {g : Names} {n : Nat} {K : List PeLevel.Event} (few : jobs.val.length < 2^32) (parts : partOf jobs.val part.val = K.filter fun e => decide (e.id / 2^16 = part.val))
    (cells : Cells (part.val*2^16) n b.val w.val spilled.val P g) (small : part.val*2^16 < 2^64) (le : n ≤ 2^16) :
    Cells (part.val*2^16) n b'.val w'.val spilled.val P (g.after P K) ∧ fd.fetches.val.map fetchOf = (g.fetches P K).filter fun f => decide (f.2.1 / 2^16 = part.val) := by
  unfold bald_pe_extract_level.go_all.closure.Insts.CoreOpsFunctionFnTuplePairUsizePairPairMut5SliceU8Mut6SliceU64Mut7PartFoundTuple.call at h
  dsimp only at h
  obtain ⟨⟨p,back⟩,new,h⟩ := bind_ok.mp h
  unfold bald_archive_extract.Part.new at new
  cases same new
  obtain ⟨⟨fd1,p1,b1,w1,b2⟩,went,h⟩ := bind_ok.mp h
  cases same h
  obtain ⟨cells',i1,i2,fs⟩ := go_ok wide went few (fun j m e at_ => by
    obtain ⟨k,lt,is⟩ := List.getElem_of_mem m
    have : eventOf k e ∈ partOf jobs.val part.val := by
      refine List.mem_flatMap.mpr ⟨(j,k),?_,List.mem_map_of_mem at_⟩
      rw [← is]
      exact List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem lt])
    rw [parts] at this
    have := of_decide_eq_true (List.mem_filter.mp this).2
    change e.id.val / 2^16 = part.val at this
    omega) rfl cells small
  rw [parts] at cells' fs
  obtain ⟨one,two⟩ := PeLevel.part_same P (fun id => decide (id / 2^16 = part.val)) K (g := g) (h := g) fun _ _ => ⟨rfl,rfl,rfl⟩
  refine ⟨?_,by rw [fs]; exact two⟩
  rw [i1,i2]
  obtain ⟨l,d,e,f,p,q⟩ := cells'
  have mine : ∀ i, i < n → decide ((part.val*2^16 + i) / 2^16 = part.val) = true := fun i lt => by
    simp only [decide_eq_true_eq]; omega
  exact ⟨l,fun i lt => (one _ (mine i lt)).1.trans (d i lt),fun i lt => (one _ (mine i lt)).2.1.trans (e i lt),
    fun i lt => (one _ (mine i lt)).2.2.trans (f i lt),p,q⟩

/-- **`go_all`**: the workers together do everything. -/
theorem go_all_ok (wide : System.Platform.numBits = 64) {par} {jobs : Slice Job} {state state' : Slice Std.U8} {words words' : Slice Std.U64} {spilled : Slice (Std.Usize × Std.U64)}
    {found : alloc.vec.Vec PartFound} (h : bald_pe_extract_level.go_all par jobs state (words,spilled) = ok (found,state',words'))
    {P} {g : Names} {n : Nat} {K : List PeLevel.Event} (few : jobs.val.length < 2^32) (parts : ∀ k, partOf jobs.val k = K.filter fun e => decide (e.id / 2^16 = k))
    (cells : Cells 0 n state.val words.val spilled.val P g) (inside : ∀ e ∈ K, e.id < n) (small : n < 2^64) :
    Cells 0 n state'.val words'.val spilled.val P (g.after P K) ∧ (found.val.flatMap fun p => p.fetches.val.map fetchOf).Perm (g.fetches P K) := by
  unfold bald_pe_extract_level.go_all at h
  dsimp only at h
  obtain ⟨width,shift,h⟩ := bind_ok.mp h
  have width_ : width.val = 2^16 := by
    have : width.val = (1#usize : Std.Usize).val * 2^16 := by
      first
      | exact shl16 wide shift (by decide)
      | exact shl16_wraps wide shift (by decide)
    simpa using this
  have pos : 0 < width.val := by rw [width_]; decide
  obtain ⟨count,_,h⟩ := bind_ok.mp h
  obtain ⟨blank,_,h⟩ := bind_ok.mp h
  obtain ⟨⟨cm,back0⟩,c,h⟩ := bind_ok.mp h
  rw [ParLaws.chunks_mut_ok _ _ pos] at c
  cases same c
  obtain ⟨⟨cm1,back1⟩,c,h⟩ := bind_ok.mp h
  rw [ParLaws.chunks_mut_ok _ _ pos] at c
  cases same c
  obtain ⟨⟨states,back2,back3⟩,c,h⟩ := bind_ok.mp h
  cases same ((ParLaws.zip_parallel _ (ParLaws.gives_chunks_mut par state width)).symm.trans c)
  obtain ⟨⟨all_,back4⟩,c,h⟩ := bind_ok.mp h
  have back4_ : ∀ x : Slice PartFound, (back4 x).val = x.val := by
    simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexRangeFullSlice.index_mut] at c
    obtain ⟨⟨_,_⟩,c1,c⟩ := bind_ok.mp c
    cases same c1
    cases same c
    exact fun _ => rfl
  obtain ⟨⟨im,back5⟩,c,h⟩ := bind_ok.mp h
  rw [ParLaws.iter_mut_ok] at c
  cases same c
  obtain ⟨⟨ml,back6⟩,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨⟨both,back7,back8,back9⟩,c,h⟩ := bind_ok.mp h
  have zipped := ParLaws.gives_zip (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U8)
    (right := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U64) (ParLaws.gives_chunks_mut par state width) (ParLaws.gives_chunks_mut par words width)
  cases same ((ParLaws.zip_parallel (left := rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair _ _) _ zipped).symm.trans c)
  obtain ⟨⟨e,back10,back11,back12⟩,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨⟨e1,e2,e3⟩,c,h⟩ := bind_ok.mp h
  cases same h
  have both := ParLaws.gives_zip (left := rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair
      (rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U8) (rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U64))
    (right := rayon.iter.len.MaxLen.Insts.RayonIterIndexedParallelIterator (rayon.slice.IterMut.Insts.RayonIterIndexedParallelIteratorMutT PartFound))
    (b := ⟨⟨par,all_⟩⟩) zipped (ParLaws.gives_iter_mut par all_)
  obtain ⟨zs,num,_n1,_n2⟩ := ParLaws.numbered_ok (((bald_par.pieces width.val state).zip (bald_par.pieces width.val words)).zip all_.val) 0 (by
    have := all_.property
    rw [List.length_zip]
    omega)
  obtain ⟨items,drive,all_is⟩ := ParLaws.gives_enumerate (inst := rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair _ _) both num
  simp only [rayon.iter.ParallelIterator.for_each.default,rayon.iter.ParallelIterator.ForEach.run] at c
  obtain ⟨items',drive',c⟩ := bind_ok.mp c
  cases same (drive.symm.trans drive')
  obtain ⟨out,calls,c⟩ := bind_ok.mp c
  obtain ⟨after,put,c⟩ := bind_ok.mp c
  cases same c
  rw [all_is] at calls
  have calls := each_all calls
  have nums := numbered_all num
  clear c
  -- What the workers wrote goes back to each table.
  unfold bald_par.LendsThree.put at put
  obtain ⟨z,put1,c1⟩ := bind_ok.mp put
  cases same c1
  obtain ⟨ab,left1,put2⟩ := bind_ok.mp put1
  obtain ⟨m,right1,c2⟩ := bind_ok.mp put2
  cases same c2
  obtain ⟨a1,one,left2⟩ := bind_ok.mp left1
  obtain ⟨b1,two,c3⟩ := bind_ok.mp left2
  cases same c3
  obtain ⟨m1,three,c4⟩ := bind_ok.mp right1
  cases same c4
  have three := ParLaws.iter_mut_put three
  simp only [List.map_map] at one two
  obtain ⟨many,states_⟩ := pieces_back width_ one rfl
  obtain ⟨_,words_⟩ := pieces_back width_ two rfl
  dsimp only at three ⊢
  rw [cells.long.1] at many
  simp only [Function.comp_def] at states_ words_
  rw [width_] at nums
  have worker : ∀ k (lt : k < out.length), Cells (k*2^16) (min (2^16) (n - k*2^16)) out[k].1.val out[k].2.1.val spilled.val P (g.after P K) ∧
      out[k].2.2.fetches.val.map fetchOf = (g.fetches P K).filter fun f => decide (f.2.1 / 2^16 = k) := by
    intro k lt
    have ltz : k < zs.length := by rw [calls.length_eq]; exact lt
    have call := (List.forall₂_iff_get.mp calls).2 k ltz lt
    simp only [List.get_eq_getElem] at call
    have item := congrArg (·[k]?) nums
    simp only [List.getElem?_map,List.getElem?_eq_getElem ltz,Option.map_some,List.getElem?_zipIdx,Nat.zero_add] at item
    generalize zs[k] = z at call item
    obtain ⟨part,⟨b,w⟩,f0⟩ := z
    obtain ⟨q,q_,item⟩ := Option.map_eq_some_iff.mp item.symm
    obtain ⟨rfl,k_⟩ := Prod.mk.inj item
    dsimp only at k_
    obtain ⟨u_,_⟩ := List.getElem?_zip_eq_some.mp q_
    obtain ⟨b_,w_⟩ := List.getElem?_zip_eq_some.mp u_
    dsimp only at b_ w_
    have b_ : b.val = (state.val.drop (k*2^16)).take (2^16) := by
      obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp b_
      exact ParLaws.pieces_get ..
    have w_ : w.val = (words.val.drop (k*2^16)).take (2^16) := by
      obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp w_
      exact ParLaws.pieces_get ..
    have small_ : part.val*2^16 < 2^64 := by rw [← k_]; omega
    have := worker_ok wide (part := part) (n := min (2^16) (n - k*2^16)) (P := P) (g := g) (K := K) call few (parts _)
      (by rw [← k_,b_,w_]; exact cells.piece) small_ (Nat.min_le_left ..)
    rw [← k_] at this
    exact this
  have part_ : ∀ id, id < n → id / 2^16 < out.length := fun id lt => by omega
  constructor
  · have at_ : ∀ id (lt : id < n), bits a1.slice.val id = bits (out[id/2^16]'(part_ id lt)).1.val (id % 2^16) ∧
        wordAt b1.slice.val id = wordAt (out[id/2^16]'(part_ id lt)).2.1.val (id % 2^16) := by
      intro id lt
      have lt' := part_ id lt
      obtain ⟨c,_⟩ := worker _ lt'
      have inner : id % 2^16 < min (2^16) (n - id/2^16*2^16) := by omega
      have e : id/2^16*2^16 + id%2^16 = id := by omega
      have x := states_.value (id/2^16) (id%2^16) lt' (by rw [List.getElem?_eq_getElem lt']; exact Nat.lt_of_lt_of_eq inner c.long.1.symm)
      have y := words_.value (id/2^16) (id%2^16) lt' (by rw [List.getElem?_eq_getElem lt']; exact Nat.lt_of_lt_of_eq inner c.long.2.symm)
      rw [e,List.getElem?_eq_getElem lt'] at x y
      exact ⟨by unfold bits; rw [x]; rfl,by unfold wordAt; rw [y]; rfl⟩
    have inner : ∀ id, id < n → id % 2^16 < min (2^16) (n - id/2^16*2^16) := fun id lt => by omega
    have e : ∀ id, id/2^16*2^16 + id%2^16 = id := fun id => by omega
    refine ⟨⟨states_.same.trans cells.long.1,words_.same.trans cells.long.2⟩,fun id lt => ?_,fun id lt => ?_,fun id lt => ?_,fun id lt => ?_,fun id lt => ?_⟩ <;>
      obtain ⟨c,_⟩ := worker _ (part_ id lt) <;> obtain ⟨x,y⟩ := at_ id lt <;> rw [Nat.zero_add]
    · have := c.defined _ (inner id lt); rw [e] at this; rw [this,x]
    · have := c.needed _ (inner id lt); rw [e] at this; rw [this,x]
    · have := c.settled _ (inner id lt); rw [e] at this; rw [this,y]
    · have := c.provider _ (inner id lt); rw [e] at this; rw [this,y]
    · have := c.sound _ (inner id lt); rw [e] at this; rw [this,y]
  · rw [back4_,three]
    have : (out.map (·.2.2)).flatMap (fun p => p.fetches.val.map fetchOf) = (List.range out.length).flatMap fun k => (g.fetches P K).filter fun f => decide (f.2.1 / 2^16 = k) := by
      rw [List.flatMap_def,List.flatMap_def]
      congr 1
      apply List.ext_getElem (by simp)
      intro k h1 h2
      simp only [List.getElem_map,List.getElem_range]
      exact (worker k (by simpa using h1)).2
    rw [this]
    refine PeLevel.parts_perm _ _ _ fun f m => part_ _ ?_
    obtain ⟨x,xm,is⟩ := PeLevel.fetches_ids P K g f m
    rw [is]; exact inside x xm
#print axioms join_ok

end PeLevelRust
