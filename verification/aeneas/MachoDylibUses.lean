import MachoDylibCombine
import IteratorStream

/-! What the names that a link imports mean for its libraries: which are unused, and which can be missing at run time. -/
open Aeneas Aeneas.Std Result
open bald_macho_dylib_plan
open MachoDylibCombine (step got rounds indexed at_ at_mut pushed useOf plain)
open IteratorStream (Reads)
namespace MachoDylibUses
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A loop over what an iterator gives. `keeps seen` holds after the items `seen`. -/
theorem walk {I T S R : Type} {next : I → Result (Option T × I)} {body : I × S → Result (ControlFlow (I × S) R)} {keeps : List T → S → Prop} {post : List T → R → Prop}
    (go : ∀ i x j s y seen, next i = ok (some x,j) → keeps seen s → body (i,s) = ok (.cont y) → y.1 = j ∧ keeps (seen ++ [x]) y.2)
    (quits : ∀ i x j s r, next i = ok (some x,j) → body (i,s) ≠ ok (.done r))
    (ends : ∀ i j s y, next i = ok (none,j) → body (i,s) ≠ ok (.cont y))
    (stop : ∀ i j s r seen, next i = ok (none,j) → keeps seen s → body (i,s) = ok (.done r) → post seen r) {i xs} (reads : Reads next i xs) :
    ∀ {s seen r}, keeps seen s → loop body (i,s) = ok r → post (seen ++ xs) r := by
  induction reads with
  | nil last =>
    intro s seen r k run
    cases first : body (_,s) with
    | ret c =>
      cases c with
      | cont y => exact absurd first (ends _ _ _ _ last)
      | done q =>
        rw [LoopRounds.last first] at run
        obtain rfl := got run
        rw [List.append_nil]
        exact stop _ _ _ _ _ last k first
    | vis => rw [loop.eq_def,first] at run; simp at run
    | div => rw [loop.eq_def,first] at run; simp at run
  | @cons i j x xs one _ ih =>
    intro s seen r k run
    cases first : body (i,s) with
    | ret c =>
      cases c with
      | done q => exact absurd first (quits _ _ _ _ _ one)
      | cont y =>
        obtain ⟨j',s'⟩ := y
        rw [LoopRounds.more first] at run
        obtain ⟨rfl,k'⟩ := go _ _ _ _ _ _ one k first
        have := ih k' run
        rwa [List.append_assoc] at this
    | vis => rw [loop.eq_def,first] at run; simp at run
    | div => rw [loop.eq_def,first] at run; simp at run

/-- The place of the library that a name comes from. -/
def From (ordinals : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal) (count : Std.Usize) (title : bald_macho_names.NameId) (k : Nat) : Prop :=
  ∃ i, source ordinals title count = ok (some i) ∧ i.val = k

/-- That is the library whose number the table of imports has, counted from one. Other numbers mean no library. -/
theorem from_is {ordinals count title k} (got_ : ∃ o, bald_macho_name_map.NameMap.get ordinals title = ok o) : From ordinals count title k ↔
    ∃ o : Std.I64, bald_macho_name_map.NameMap.get ordinals title = ok (some o) ∧ o.val = k+1 ∧ k < count.val := by
  obtain ⟨o,o_⟩ := got_
  unfold From source
  rw [o_]
  cases o with
  | none =>
    refine ⟨fun ⟨i,h,_⟩ => ?_,fun ⟨o,h,_⟩ => by simp at h⟩
    simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h
  | some x =>
    simp only [core.option.Try.branch,bind_ok,bald_macho_ids.DylibOrdinal.raw]
    have size := count.hBounds
    have large := x.hBounds
    have wide : (UScalar.cast .U64 count : Std.U64).val = count.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le size (Nat.pow_le_pow_right (by omega) (by
        change System.Platform.numBits ≤ 64; rcases System.Platform.numBits_eq with h | h <;> omega)))
    by_cases positive : 0 < x.val
    · obtain ⟨y,y_,same⟩ := Straight.result (IScalar.hcast_inBounds_spec .U64 x ⟨by omega,by scalar_tac⟩)
      obtain rfl := got y_
      by_cases few : x.val ≤ count.val
      · obtain ⟨z,z_,same2⟩ := Straight.result (IScalar.hcast_inBounds_spec .Usize x ⟨by omega,by have := count.hBounds; scalar_tac⟩)
        obtain rfl := got z_
        obtain ⟨i,sub,wsub,i_⟩ := Straight.minusSize (IScalar.hcast .Usize x) 1#usize (by change 1 ≤ _; omega)
        have i_ : i.val = (IScalar.hcast .Usize x).val - 1 := i_
        have run : (do
            let b : Bool ← (if x > 0#i64 then do
                let i ← lift (IScalar.hcast .U64 x)
                let i1 ← lift (UScalar.cast .U64 count)
                ok (decide (i <= i1))
              else ok false)
            core.bool.Bool.then source.closure.Insts.CoreOpsFunctionFnOnceTupleUsize b x) = ok (some i) := by
          have a : x > 0#i64 := positive
          have c : (IScalar.hcast .U64 x : Std.U64) ≤ UScalar.cast .U64 count := by
            change (IScalar.hcast .U64 x : Std.U64).val ≤ (UScalar.cast .U64 count : Std.U64).val; omega
          simp only [a,ite_true,lift,bind_ok,c,decide_true,core.bool.Bool.then,source.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once,sub,wsub]
          simp
        refine ⟨fun ⟨j,h,j_⟩ => ⟨x,rfl,?_,?_⟩,fun ⟨o,h,o_,_⟩ => ⟨i,run,?_⟩⟩
        · have := Option.some.inj (got (run.symm.trans h)); subst this; omega
        · have := Option.some.inj (got (run.symm.trans h)); subst this; omega
        · obtain rfl := Option.some.inj (got h); omega
      · have run : (do
            let b : Bool ← (if x > 0#i64 then do
                let i ← lift (IScalar.hcast .U64 x)
                let i1 ← lift (UScalar.cast .U64 count)
                ok (decide (i <= i1))
              else ok false)
            core.bool.Bool.then source.closure.Insts.CoreOpsFunctionFnOnceTupleUsize b x) = ok none := by
          have a : x > 0#i64 := positive
          have c : ¬ (IScalar.hcast .U64 x : Std.U64) ≤ UScalar.cast .U64 count := by
            change ¬ (IScalar.hcast .U64 x : Std.U64).val ≤ (UScalar.cast .U64 count : Std.U64).val; omega
          simp only [a,ite_true,lift,bind_ok,c,decide_false,core.bool.Bool.then]; rfl
        refine ⟨fun ⟨j,h,_⟩ => (by have := got (run.symm.trans h); cases this),fun ⟨o,h,o_,_⟩ => ?_⟩
        obtain rfl := Option.some.inj (got h); omega
    · have run : (do
          let b : Bool ← (if x > 0#i64 then do
              let i ← lift (IScalar.hcast .U64 x)
              let i1 ← lift (UScalar.cast .U64 count)
              ok (decide (i <= i1))
            else ok false)
          core.bool.Bool.then source.closure.Insts.CoreOpsFunctionFnOnceTupleUsize b x) = ok none := by
        have a : ¬ x > 0#i64 := positive
        simp only [a,ite_false,bind_ok,core.bool.Bool.then]; rfl
      refine ⟨fun ⟨j,h,_⟩ => (by have := got (run.symm.trans h); cases this),fun ⟨o,h,o_,_⟩ => ?_⟩
      obtain rfl := Option.some.inj (got h); omega

section
variable {T0 J : Type} {inst : core.iter.traits.collect.IntoIterator T0 bald_macho_names.NameId J} {ordinals : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal}

/-- **Unused** libraries are those that no import comes from. -/
theorem unused_is {imports : T0} {i xs} (into : inst.into_iter imports = ok i) (reads : Reads inst.iteratorInst.next i xs) {count : Std.Usize} {r}
    (run : unused inst count imports ordinals = ok r) : ∀ k, k ∈ r.val.map (·.val) ↔ k < count.val ∧ ¬ ∃ n ∈ xs, From ordinals count n k := by
  unfold unused at run
  obtain ⟨used,used_,run⟩ := step run
  obtain ⟨i',i_,run⟩ := step run
  rw [into] at i_
  obtain rfl := got i_
  obtain ⟨used1,looped,tail⟩ := step run
  clear run
  obtain ⟨v,v_,is⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false count (by simp [core.clone.CloneBool]))
  rw [v_] at used_
  obtain rfl := got used_
  have marks : used1.val.length = count.val ∧ ∀ (k : Nat), used1.val[k]? = some true ↔ k < count.val ∧ ∃ n ∈ xs, From ordinals count n k := by
    unfold unused_loop0 at looped
    refine walk (seen := []) (keeps := fun seen (u : alloc.vec.Vec Bool) => u.val.length = count.val ∧ ∀ (k : Nat), u.val[k]? = some true ↔ k < count.val ∧ ∃ n ∈ seen, From ordinals count n k)
      (post := fun seen (u : alloc.vec.Vec Bool) => u.val.length = count.val ∧ ∀ (k : Nat), u.val[k]? = some true ↔ k < count.val ∧ ∃ n ∈ seen, From ordinals count n k)
      ?_ ?_ ?_ ?_ reads ⟨by simp [is.1],fun k => by simp [is.1,List.getElem?_replicate]⟩ looped
    · rintro i x j u y seen one ⟨size,k⟩ body
      dsimp only at body
      unfold unused_loop0.body at body
      rw [one] at body
      simp only [bind_ok,uncurry] at body
      obtain ⟨o,o_,body⟩ := step body
      cases o with
      | none =>
        obtain rfl : (j,u) = y := by simpa using body
        refine ⟨rfl,size,fun q => (k q).trans (and_congr_right fun _ => ?_)⟩
        constructor
        · rintro ⟨n,h,f⟩; exact ⟨n,List.mem_append_left _ h,f⟩
        · rintro ⟨n,h,f⟩
          rcases List.mem_append.mp h with h | h
          · exact ⟨n,h,f⟩
          · obtain rfl := List.mem_singleton.mp h
            obtain ⟨p,p_,_⟩ := f
            rw [o_] at p_; simp at p_
      | some p =>
        obtain ⟨⟨old,back⟩,m,body⟩ := step body
        obtain rfl : (j,back true) = y := by simpa using body
        obtain ⟨m1,m2⟩ := at_mut m
        refine ⟨rfl,by rw [m2,List.length_set,size],fun q => ?_⟩
        rw [m2,List.getElem?_set]
        have inside := (List.getElem?_eq_some_iff.mp m1).1
        split
        · rename_i e
          subst e
          simp only [inside,ite_true,true_iff]
          exact ⟨by omega,x,by simp,p,o_,rfl⟩
        · rename_i e
          refine (k q).trans (and_congr_right fun _ => ?_)
          constructor
          · rintro ⟨n,h,f⟩; exact ⟨n,List.mem_append_left _ h,f⟩
          · rintro ⟨n,h,f⟩
            rcases List.mem_append.mp h with h | h
            · exact ⟨n,h,f⟩
            · obtain rfl := List.mem_singleton.mp h
              obtain ⟨p',p_,same⟩ := f
              rw [o_] at p_
              obtain rfl := Option.some.inj (got p_)
              exact absurd same e
    · intro i x j u r one body
      dsimp only at body
      unfold unused_loop0.body at body
      rw [one] at body
      simp only [bind_ok,uncurry] at body
      obtain ⟨o,o_,body⟩ := step body
      cases o with
      | none => simp at body
      | some p => obtain ⟨⟨old,back⟩,m,body⟩ := step body; simp at body
    · intro i j u y one body
      dsimp only at body
      unfold unused_loop0.body at body
      rw [one] at body
      simp at body
    · intro i j u r seen one k body
      dsimp only at body
      unfold unused_loop0.body at body
      rw [one] at body
      obtain rfl : u = r := by simpa using body
      exact k
  obtain ⟨size,marks⟩ := marks
  have most : ∀ k, k ∈ r.val.map (·.val) ↔ k < count.val ∧ used1.val[k]? ≠ some true := by
    unfold unused_loop1 at tail
    clear looped marks
    refine rounds (α := alloc.vec.Vec Std.Usize × Std.Usize) (left := fun x => count.val-x.2.val) (keeps := fun x => x.2.val ≤ count.val ∧ ∀ k, k ∈ x.1.val.map (·.val) ↔ k < x.2.val ∧ used1.val[k]? ≠ some true)
      (post := fun r => ∀ k, k ∈ r.val.map (·.val) ↔ k < count.val ∧ used1.val[k]? ≠ some true) ?_ ?_ _ r ⟨by simp,by simp⟩ tail
    · rintro ⟨l,index⟩ y ⟨le_,k⟩ body
      dsimp only at *
      unfold unused_loop1.body at body
      split at body
      rotate_left
      · simp at body
      rename_i less
      have less : index.val < count.val := by simpa using less
      have top := count.hBounds
      obtain ⟨b,b_,body⟩ := step body
      have b_ := at_ b_
      obtain ⟨l2,put,body⟩ := step body
      obtain ⟨next,add,body⟩ := step body
      obtain ⟨j,add',wadd,j_⟩ := Straight.plusSize index 1#usize (by change index.val+1 ≤ _; scalar_tac)
      have j_ : j.val = index.val+1 := j_
      obtain rfl : j = next := by
        simp only [add',wadd,lift] at add
        exact got add
      obtain rfl : (l2,j) = y := by simpa using body
      refine ⟨⟨by dsimp only; omega,?_⟩,by dsimp only; omega⟩
      dsimp only
      intro q
      cases b with
      | true =>
        obtain rfl := got put
        rw [k q,j_]
        constructor
        · rintro ⟨a,b⟩; exact ⟨by omega,b⟩
        · rintro ⟨a,b⟩
          refine ⟨?_,b⟩
          by_contra no
          obtain rfl : q = index.val := by omega
          exact b b_
      | false =>
        rw [pushed put,List.map_append,List.mem_append,k q,j_]
        constructor
        · rintro (⟨a,b⟩ | h)
          · exact ⟨by omega,b⟩
          · obtain rfl : q = index.val := by simpa using h
            exact ⟨by omega,by rw [b_]; simp⟩
        · rintro ⟨a,b⟩
          by_cases e : q = index.val
          · right; simp [e]
          · left; exact ⟨by omega,b⟩
    · rintro ⟨l,index⟩ r ⟨le_,k⟩ body
      dsimp only at *
      unfold unused_loop1.body at body
      split at body
      · obtain ⟨_,_,body⟩ := step body
        obtain ⟨_,_,body⟩ := step body
        obtain ⟨_,_,body⟩ := step body
        simp at body
      · rename_i more
        have more : ¬ index.val < count.val := by simpa using more
        obtain rfl : l = r := by simpa using body
        have : index.val = count.val := by omega
        rwa [this] at k
  intro k
  rw [most k]
  refine and_congr_right fun less => not_congr ((marks k).trans ⟨fun h => h.2,fun h => ⟨less,h⟩⟩)


/-- A name that the link can do without if no library has it. -/
def Spare (spares : bald_macho_name_map.NameSet) (title : bald_macho_names.NameId) : Prop := bald_macho_name_map.NameSet.contains spares title = ok true

/-- What the names so far say of each library: whether anything comes from it, and whether something does that the link needs. -/
def Marked (ordinals : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal) (spares : bald_macho_name_map.NameSet) (count : Std.Usize) (seen : List bald_macho_names.NameId)
    (marks : alloc.vec.Vec (Bool × Bool)) : Prop :=
  marks.val.length = count.val ∧ ∀ (k : Nat) any strong, marks.val[k]? = some (any,strong) →
    (any = true ↔ ∃ n ∈ seen, From ordinals count n k) ∧ (strong = true ↔ ∃ n ∈ seen, From ordinals count n k ∧ ¬ Spare spares n)

theorem marked_loop {i xs} (reads : Reads inst.iteratorInst.next i xs) {uses : Slice bald_macho_core.DylibUse} {spares : bald_macho_name_map.NameSet} {marks marks'}
    (k : Marked ordinals spares (Slice.len uses) [] marks) (run : weaken_optional_loop0 inst i uses ordinals spares marks = ok marks') :
    Marked ordinals spares (Slice.len uses) xs marks' := by
  unfold weaken_optional_loop0 at run
  refine walk (seen := []) (keeps := Marked ordinals spares (Slice.len uses)) (post := Marked ordinals spares (Slice.len uses)) ?_ ?_ ?_ ?_ reads k run
  · rintro i x j u y seen one ⟨size,k⟩ body
    dsimp only at body
    unfold weaken_optional_loop0.body at body
    rw [one] at body
    simp only [bind_ok,uncurry] at body
    obtain ⟨o,o_,body⟩ := step body
    cases o with
    | none =>
      obtain rfl : (j,u) = y := by simpa using body
      have never : ∀ q, ¬ From ordinals (Slice.len uses) x q := by
        rintro q ⟨p,p_,_⟩
        rw [o_] at p_; simp at p_
      refine ⟨rfl,size,fun q any strong h => ?_⟩
      obtain ⟨a,b⟩ := k q any strong h
      refine ⟨a.trans ⟨fun ⟨n,h,f⟩ => ⟨n,List.mem_append_left _ h,f⟩,fun ⟨n,h,f⟩ => ?_⟩,b.trans ⟨fun ⟨n,h,f⟩ => ⟨n,List.mem_append_left _ h,f⟩,fun ⟨n,h,f⟩ => ?_⟩⟩
      · rcases List.mem_append.mp h with h | h
        · exact ⟨n,h,f⟩
        · obtain rfl := List.mem_singleton.mp h; exact absurd f (never q)
      · rcases List.mem_append.mp h with h | h
        · exact ⟨n,h,f⟩
        · obtain rfl := List.mem_singleton.mp h; exact absurd f.1 (never q)
    | some p =>
      have sole : ∀ q, From ordinals (Slice.len uses) x q ↔ p.val = q := by
        intro q
        constructor
        · rintro ⟨p',p_,same⟩
          rw [o_] at p_
          obtain rfl := Option.some.inj (got p_)
          exact same
        · exact fun e => ⟨p,o_,e⟩
      obtain ⟨⟨any0,strong0⟩,m0,body⟩ := step body
      have m0 := at_ m0
      obtain ⟨b,b_,body⟩ := step body
      obtain ⟨⟨old,back⟩,m,body⟩ := step body
      obtain rfl : (j,back (true,b)) = y := by simpa using body
      obtain ⟨m1,m2⟩ := at_mut m
      have b_ : b = true ↔ strong0 = true ∨ ¬ Spare spares x := by
        cases strong0 with
        | true => obtain rfl := got b_; simp
        | false =>
          obtain ⟨c,c_,b_⟩ := step b_
          obtain rfl := got b_
          unfold Spare
          rw [c_]
          cases c <;> simp
      refine ⟨rfl,by rw [m2,List.length_set,size],fun q any strong h => ?_⟩
      rw [m2,List.getElem?_set] at h
      split at h
      · rename_i e
        subst e
        split at h
        · cases h
          obtain ⟨-,s⟩ := k _ _ _ m0
          refine ⟨⟨fun _ => ⟨x,by simp,(sole _).mpr rfl⟩,fun _ => rfl⟩,b_.trans ⟨?_,?_⟩⟩
          · rintro (h | h)
            · obtain ⟨n,h,f⟩ := s.mp h; exact ⟨n,List.mem_append_left _ h,f⟩
            · exact ⟨x,by simp,(sole _).mpr rfl,h⟩
          · rintro ⟨n,h,f⟩
            rcases List.mem_append.mp h with h | h
            · exact .inl (s.mpr ⟨n,h,f⟩)
            · obtain rfl := List.mem_singleton.mp h; exact .inr f.2
        · cases h
      · rename_i e
        obtain ⟨a,b⟩ := k q any strong h
        refine ⟨a.trans ⟨fun ⟨n,h,f⟩ => ⟨n,List.mem_append_left _ h,f⟩,fun ⟨n,h,f⟩ => ?_⟩,b.trans ⟨fun ⟨n,h,f⟩ => ⟨n,List.mem_append_left _ h,f⟩,fun ⟨n,h,f⟩ => ?_⟩⟩
        · rcases List.mem_append.mp h with h | h
          · exact ⟨n,h,f⟩
          · obtain rfl := List.mem_singleton.mp h; exact absurd ((sole q).mp f) e
        · rcases List.mem_append.mp h with h | h
          · exact ⟨n,h,f⟩
          · obtain rfl := List.mem_singleton.mp h; exact absurd ((sole q).mp f.1) e
  · intro i x j u r one body
    dsimp only at body
    unfold weaken_optional_loop0.body at body
    rw [one] at body
    simp only [bind_ok,uncurry] at body
    obtain ⟨o,o_,body⟩ := step body
    cases o with
    | none => simp at body
    | some p =>
      obtain ⟨⟨_,_⟩,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨⟨_,_⟩,_,body⟩ := step body
      simp at body
  · intro i j u y one body
    dsimp only at body
    unfold weaken_optional_loop0.body at body
    rw [one] at body
    simp at body
  · intro i j u r seen one k body
    dsimp only at body
    unfold weaken_optional_loop0.body at body
    rw [one] at body
    obtain rfl : u = r := by simpa using body
    exact k

/-- A use whose library can be missing if `b`. -/
def lifted (u : bald_macho_core.DylibUse) (b : Bool) : bald_macho_core.DylibUse := { u with weak := u.weak || b, optional := b }

theorem lift_loop {marks : alloc.vec.Vec (Bool × Bool)} {uses uses' : Slice bald_macho_core.DylibUse} (run : weaken_optional_loop1 uses marks 0#usize = ok uses') :
    uses'.val.length = uses.val.length ∧ ∀ (k : Nat) u, uses.val[k]? = some u → ∃ any strong, marks.val[k]? = some (any,strong) ∧
      uses'.val[k]? = some (lifted u (!u.weak && any && !strong)) := by
  unfold weaken_optional_loop1 at run
  refine rounds (α := Slice bald_macho_core.DylibUse × Std.Usize) (left := fun x => uses.val.length-x.2.val)
    (keeps := fun x => x.2.val ≤ uses.val.length ∧ x.1.val.length = uses.val.length ∧ (∀ (k : Nat), x.2.val ≤ k → x.1.val[k]? = uses.val[k]?) ∧
      ∀ (k : Nat) u, k < x.2.val → uses.val[k]? = some u → ∃ any strong, marks.val[k]? = some (any,strong) ∧ x.1.val[k]? = some (lifted u (!u.weak && any && !strong)))
    (post := fun r => r.val.length = uses.val.length ∧ ∀ (k : Nat) u, uses.val[k]? = some u → ∃ any strong, marks.val[k]? = some (any,strong) ∧
      r.val[k]? = some (lifted u (!u.weak && any && !strong))) ?_ ?_ _ uses' ⟨by simp,rfl,fun _ _ => rfl,fun k u h => by simp at h⟩ run
  · rintro ⟨l,index⟩ y ⟨le_,size,later,past⟩ body
    dsimp only at body later past size le_
    unfold weaken_optional_loop1.body at body
    dsimp only at body
    split at body
    rotate_left
    · simp at body
    rename_i less
    have less : index.val < l.val.length := by simpa using less
    have top : l.val.length ≤ Std.Usize.max := l.property
    obtain ⟨⟨any,strong⟩,m,body⟩ := step body
    have m := at_ m
    obtain ⟨⟨u,back⟩,u_,body⟩ := step body
    obtain ⟨v,v_,u_⟩ := step u_
    have v_ := indexed v_
    obtain ⟨rfl,rfl⟩ : v = u ∧ Slice.set l index = back := by simpa using u_
    obtain ⟨b,b_,body⟩ := step body
    have b_ : b = (!v.weak && any && !strong) := by
      revert b_; cases v.weak <;> cases any <;> cases strong <;> intro h <;> simpa using (got h).symm
    obtain ⟨next,add,body⟩ := step body
    obtain ⟨j,add',wadd,j_⟩ := Straight.plusSize index 1#usize (by change index.val+1 ≤ _; omega)
    have j_ : j.val = index.val+1 := j_
    obtain rfl : j = next := by
      simp only [add',wadd,lift] at add
      exact got add
    obtain rfl : (Slice.set l index (lifted v b),j) = y := by simpa [lifted] using body
    have value : (Slice.set l index (lifted v b)).val = l.val.set index.val (lifted v b) := by simp
    refine ⟨⟨by dsimp only; omega,by dsimp only; rw [value,List.length_set]; exact size,fun k hk => ?_,fun k u hk hu => ?_⟩,by dsimp only; omega⟩
    · dsimp only at hk ⊢
      rw [value,List.getElem?_set_ne (by omega)]
      exact later k (by omega)
    · dsimp only at hk ⊢
      rw [value]
      by_cases e : k = index.val
      · subst e
        have := later index.val (Nat.le_refl _)
        rw [v_,hu] at this
        obtain rfl := Option.some.inj this
        exact ⟨any,strong,m,by rw [List.getElem?_set_self less,b_]⟩
      · rw [List.getElem?_set_ne (by omega)]
        exact past k u (by omega) hu
  · rintro ⟨l,index⟩ r ⟨le_,size,later,past⟩ body
    dsimp only at body later past size le_
    unfold weaken_optional_loop1.body at body
    dsimp only at body
    split at body
    · obtain ⟨⟨_,_⟩,_,body⟩ := step body
      obtain ⟨⟨_,_⟩,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      simp at body
    · rename_i more
      have more : ¬ index.val < l.val.length := by simpa using more
      obtain rfl : l = r := by simpa using body
      exact ⟨size,fun k u h => past k u (by have := (List.getElem?_eq_some_iff.mp h).1; omega) h⟩

/-- **Libraries that can be missing.** One becomes weak if something is imported from it, and the link can do without all of that. Nothing else changes. -/
theorem weaken_is {imports : T0} {i xs} (into : inst.into_iter imports = ok i) (reads : Reads inst.iteratorInst.next i xs) {uses uses' : Slice bald_macho_core.DylibUse}
    {spares : bald_macho_name_map.NameSet} (run : weaken_optional inst uses imports ordinals spares = ok uses') :
    uses'.val.length = uses.val.length ∧ ∀ (k : Nat) u, uses.val[k]? = some u → ∃ b : Bool, uses'.val[k]? = some (lifted u b) ∧
      (b = true ↔ u.weak = false ∧ (∃ n ∈ xs, From ordinals (Slice.len uses) n k) ∧ ∀ n ∈ xs, From ordinals (Slice.len uses) n k → Spare spares n) := by
  unfold weaken_optional at run
  obtain ⟨marks,marks_,run⟩ := step run
  obtain ⟨i',i_,run⟩ := step run
  rw [into] at i_
  obtain rfl := got i_
  obtain ⟨marked,looped,tail⟩ := step run
  clear run
  obtain ⟨v,v_,is⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneTuple2 core.clone.CloneBool core.clone.CloneBool) (false,false) (Slice.len uses) (by simp [core.clone.CloneTuple2,core.clone.CloneBool,core.clone.CloneTuple2.clone]))
  rw [v_] at marks_
  obtain rfl := got marks_
  have k := marked_loop reads (marks := v) ⟨by simp [is.1],fun k any strong h => by
    rw [is.1,List.getElem?_replicate] at h
    split at h <;> simp at h
    simp [h]⟩ looped
  obtain ⟨size,all⟩ := lift_loop tail
  refine ⟨size,fun q u h => ?_⟩
  obtain ⟨any,strong,m,is⟩ := all q u h
  obtain ⟨a,b⟩ := k.2 _ _ _ m
  refine ⟨_,is,?_⟩
  have b : strong = false ↔ ∀ n ∈ xs, From ordinals (Slice.len uses) n q → Spare spares n := by
    rw [← Bool.not_eq_true,b]
    constructor
    · intro no n h f; by_contra s; exact no ⟨n,h,f,s⟩
    · rintro all ⟨n,h,f,s⟩; exact s (all n h f)
  rw [← a,← b]
  cases u.weak <;> cases any <;> cases strong <;> simp

end
#print axioms from_is
#print axioms unused_is
#print axioms weaken_is
end MachoDylibUses
