import JobCounts

/-! Staging one file's copies, and giving each staged copy its slot. -/
open Aeneas Aeneas.Std Result
namespace bald_output_build
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- One input section: its index, its output section, its offset and the size left after deletions. -/
structure Input where
  index : Std.Usize
  target : Std.U32
  offset : Std.U64
  size : Std.U64

/-- What a staged copy is for. -/
def Input.key (e : Input) : Nat × Nat := (e.index.val,e.target.val)
def StagedJob.key (j : StagedJob) : Nat × Nat := (j.shndx.val,j.outsec.val)

/-- The sections that still have bytes to copy. -/
def copies (file : List Input) : List (Nat × Nat) := (file.filter (·.size.val ≠ 0)).map Input.key

/-- How many jobs go to a section. -/
def jobs (keys : List (Nat × Nat)) (s : Nat) : Nat := keys.countP (·.2 = s)

/-- Stage every section of a file in order. -/
def stage (file : List Input) (out : alloc.vec.Vec StagedJob) (counts : Table) : Result (alloc.vec.Vec StagedJob × Table) :=
  match file with
  | [] => ok (out,counts)
  | e :: file => do
    let (out,counts) ← stage_copy out counts e.index e.target e.offset e.size
    stage file out counts

theorem index_id (s : Std.U32) : ∃ i, bald_layout_merge_types.OutputSectionId.index s = ok i ∧ i.val = s.val :=
  ⟨_,rfl,by simp⟩

theorem section_id (i : Std.Usize) (small : i.val ≤ Std.U32.max) :
    ∃ s : Std.U32, bald_input_types.SectionId.from_usize_unchecked i = ok s ∧ s.val = i.val := by
  have m := top32
  refine ⟨UScalar.cast .U32 i,?_,?_⟩
  · unfold bald_input_types.SectionId.from_usize_unchecked
    first
    | exact Straight.pass rfl _
    | (refine (Straight.pass rfl _).trans ?_
       refine (Straight.pass (Straight.holds _ (by rw [UScalar.le_equiv,m]; exact small)) _).trans ?_
       exact Straight.pass rfl _)
  · rw [UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt ?_
    change i.val < 4294967296
    scalar_tac

theorem stage_one (e : Input) (out : alloc.vec.Vec StagedJob) (c : Table) (n : Nat) (f : Nat → Nat) (hc : Holds c n f)
    (inside : e.target.val < n) (small : e.index.val ≤ Std.U32.max) (space : out.val.length < Std.Usize.max)
    (room : f e.target.val < Std.U32.max) :
    ∃ out' c', stage_copy out c e.index e.target e.offset e.size = ok (out',c') ∧
      out'.val.map StagedJob.key = out.val.map StagedJob.key ++ copies [e] ∧
      Holds c' n (fun s => f s + jobs (copies [e]) s) := by
  obtain ⟨index,target,offset,size⟩ := e
  unfold stage_copy
  by_cases none_ : size.val = 0
  · refine ⟨out,c,?_,by simp [copies,none_],hc.congr fun _ _ => by simp [copies,none_,jobs]⟩
    refine (Straight.pass (x := none) ?_ _).trans rfl
    simp [core.num.nonzero.NonZero.new,core.num.nonzero.ZeroablePrimitiveU64,none_]
  · obtain ⟨nz,made⟩ : ∃ nz, core.num.nonzero.NonZero.new core.num.nonzero.ZeroablePrimitiveU64 size = ok (some nz) := by
      refine ⟨⟨⟨size,none_⟩⟩,?_⟩
      simp [core.num.nonzero.NonZero.new,core.num.nonzero.ZeroablePrimitiveU64,none_]
    obtain ⟨s,sr,sv⟩ := section_id index small
    obtain ⟨o,offr⟩ : ∃ o, InlineU32.new offset = ok o := by
      unfold InlineU32.new
      cases h : core.convert.num.TryFromU32U64.try_from offset with
      | ret r => cases r <;> exact ⟨_,Straight.pass rfl _⟩
      | vis e k => simp [core.convert.num.TryFromU32U64.try_from,core.num.tryFromUScalar] at h; split at h <;> simp at h
      | div => simp [core.convert.num.TryFromU32U64.try_from,core.num.tryFromUScalar] at h; split at h <;> simp at h
    obtain ⟨l,lr⟩ : ∃ l, CopyLength.new nz = ok l :=
      ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans (Straight.pass rfl _))⟩
    obtain ⟨out',pushed,val⟩ := Straight.result (alloc.vec.Vec.push_spec out (⟨s,o,l,target⟩ : StagedJob) (by simpa using space))
    obtain ⟨i,ir,iv⟩ := index_id target
    obtain ⟨x,xr,xv⟩ := hc.read i (iv ▸ inside)
    obtain ⟨y,yr,yw,yv⟩ := Straight.plus32 x 1#u32 (by rw [xv,iv]; exact room)
    obtain ⟨c',cr,_,hc'⟩ := hc.write i (iv ▸ inside) y
    refine ⟨out',c',?_,?_,?_⟩
    · refine (Straight.pass made _).trans ((Straight.pass sr _).trans ((Straight.pass rfl _).trans ((Straight.pass offr _).trans ?_)))
      refine (Straight.pass lr _).trans ((Straight.pass pushed _).trans ((Straight.pass ir _).trans ((Straight.pass xr _).trans ?_)))
      refine (Straight.pass (x := y) (by first | exact yr | exact congrArg ok yw) _).trans ?_
      exact Straight.pass cr _
    · rw [val]; simp [copies,none_,Input.key,StagedJob.key,sv]
    · refine hc'.congr fun j _ => ?_
      have yv : y.val = x.val + 1 := yv
      by_cases e : j = i.val
      · subst e; simp [yv,xv,copies,none_,Input.key,jobs,iv]
      · have : ¬ target.val = j := by omega
        simp [e,copies,none_,Input.key,jobs,this]

theorem copies_cons (e : Input) (file : List Input) : copies (e :: file) = copies [e] ++ copies file := by
  unfold copies; rw [← List.map_append,← List.filter_append]; rfl

/-- Staging keeps the sections that have bytes, in order, and counts them by output section. -/
theorem staged (file : List Input) : ∀ (out : alloc.vec.Vec StagedJob) (c : Table) (n : Nat) (f : Nat → Nat), Holds c n f →
    (∀ e ∈ file, e.target.val < n ∧ e.index.val ≤ Std.U32.max) → out.val.length + file.length ≤ Std.Usize.max →
    (∀ s, f s + jobs (copies file) s ≤ Std.U32.max) →
    ∃ out' c', stage file out c = ok (out',c') ∧
      out'.val.map StagedJob.key = out.val.map StagedJob.key ++ copies file ∧ Holds c' n (fun s => f s + jobs (copies file) s) := by
  induction file with
  | nil => intro out c n f hc _ _ _; exact ⟨out,c,rfl,by simp [copies],hc.congr fun _ _ => by simp [copies,jobs]⟩
  | cons e file ih =>
    intro out c n f hc ok_ space room
    have split s : jobs (copies (e :: file)) s = jobs (copies [e]) s + jobs (copies file) s := by
      rw [copies_cons,jobs,List.countP_append]; rfl
    have one := List.forall_mem_cons.mp ok_
    simp only [List.length_cons] at space
    by_cases none_ : e.size.val = 0
    · have same : stage_copy out c e.index e.target e.offset e.size = ok (out,c) := by
        unfold stage_copy
        refine (Straight.pass (x := none) ?_ _).trans rfl
        simp [core.num.nonzero.NonZero.new,core.num.nonzero.ZeroablePrimitiveU64,none_]
      have empty : copies [e] = [] := by simp [copies,none_]
      rw [copies_cons,empty,List.nil_append] at room ⊢
      obtain ⟨out',c',run,keys,hc'⟩ := ih out c n f hc one.2 (by omega) room
      exact ⟨out',c',(Straight.pass same _).trans run,keys,hc'⟩
    · have hit : jobs (copies [e]) e.target.val = 1 := by simp [copies,none_,Input.key,jobs]
      obtain ⟨o,d,run,keys,hd⟩ := stage_one e out c n f hc one.1.1 one.1.2 (by omega) (by
        have := room e.target.val; rw [split,hit] at this; omega)
      have grown : o.val.length = out.val.length + 1 := by
        have := congrArg List.length keys; simpa [copies,none_] using this
      obtain ⟨out',c',more,keys',hc'⟩ := ih o d n _ hd one.2 (by omega) (fun s => by have := room s; rw [split] at this; omega)
      refine ⟨out',c',(Straight.pass run _).trans more,by rw [keys',keys,copies_cons e file,List.append_assoc],hc'.congr fun s _ => ?_⟩
      rw [split]; omega

/-- Pass each slot and its job on, in order. -/
def deliver {T : Type} (inst : core.ops.function.FnMut T (Std.Usize × StagedJob) Unit) :
    List (Std.Usize × StagedJob) → T → Result T
  | [], emit => ok emit
  | x :: xs, emit => do
    let (_,emit) ← inst.call_mut emit x
    deliver inst xs emit

/-- The slots that a file's jobs take when section `s` starts at `f s`. -/
def slots (f : Nat → Nat) : List StagedJob → List (Nat × (Nat × Nat))
  | [] => []
  | j :: list => (f j.outsec.val,j.key) :: slots (fun s => if s = j.outsec.val then f s + 1 else f s) list

theorem scatter_loop (list : Slice StagedJob) (n : Nat) (rest : List StagedJob) : ∀ (k : Nat) (c : Table) (f : Nat → Nat),
    list.val.drop k = rest → Holds c n f → (∀ j ∈ rest, j.outsec.val < n) →
    (∀ s, f s + rest.countP (·.outsec.val = s) ≤ Std.U32.max) →
    ∃ (given : List (Std.Usize × StagedJob)) (c' : Table), given.map (fun x => (x.1.val,x.2.key)) = slots f rest ∧
      ∀ (T : Type) (inst : core.ops.function.FnMut T (Std.Usize × StagedJob) Unit) (emit : T),
        scatter_file_loop inst ⟨list,k⟩ c emit = (deliver inst given emit >>= fun _ => ok c') := by
  induction rest with
  | nil =>
    intro k c f left _ _ _
    have past : ¬ k < list.val.length := by have := congrArg List.length left; simp at this; omega
    refine ⟨[],c,rfl,fun T inst emit => ?_⟩
    have step : scatter_file_loop.body inst ⟨list,k⟩ c emit = ok (.done c) := by
      unfold scatter_file_loop.body
      refine (Straight.pass (x := (none,⟨list,k⟩)) ?_ _).trans rfl
      simp [core.slice.iter.IteratorSliceIter.next,past]
    unfold scatter_file_loop; rw [loop.eq_def]; simp only [step,bind_ok,deliver]
    symm
    exact Straight.pass (x := emit) rfl _
  | cons j rest ih =>
    intro k c f left hc inside room
    have lt : k < list.val.length := by have := congrArg List.length left; simp at this; omega
    have both : list.val[k] = j ∧ list.val.drop (k + 1) = rest := by
      rw [List.drop_eq_getElem_cons lt] at left; exact List.cons.inj left
    have next : core.slice.iter.IteratorSliceIter.next (⟨list,k⟩ : core.slice.iter.Iter StagedJob) = ok (some j,⟨list,k + 1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]
      exact both.1
    have one := List.forall_mem_cons.mp inside
    obtain ⟨i,ir,iv⟩ := index_id j.outsec
    have here : i.val < c.val.length := by rw [hc.size,iv]; exact one.1
    obtain ⟨⟨x,back⟩,took,xv,put⟩ := Straight.result (Slice.index_mut_usize_spec c i here)
    have xv : x.val = f j.outsec.val := by
      have xv : x = c.val[i.val] := xv
      rw [xv,hc.row i.val here,iv]
    have top := room j.outsec.val
    simp only [List.countP_cons,decide_true,ite_true] at top
    obtain ⟨y,yr,yw,yv⟩ := Straight.plus32 x 1#u32 (by rw [xv]; change _ + 1 ≤ _; omega)
    have yv : y.val = x.val + 1 := yv
    obtain ⟨d,_,dv,hd⟩ := hc.write i (iv ▸ one.1) y
    have put : back y = d := by rw [dv]; exact congrFun put y
    obtain ⟨given,c',are,run⟩ := ih (k + 1) d (fun s => if s = j.outsec.val then f s + 1 else f s) both.2
      (hd.congr fun s _ => by by_cases e : s = i.val <;> simp [e,← iv]; rw [yv,xv,iv])
      one.2 (fun s => by
        have := room s
        rw [List.countP_cons] at this
        by_cases e : s = j.outsec.val
        · subst e; simp at this ⊢; omega
        · simp only [e,ite_false]; omega)
    refine ⟨(UScalar.cast .Usize x,j) :: given,c',?_,fun T inst emit => ?_⟩
    · rw [List.map_cons,are,slots]; simp [xv]
    · have unfolded : scatter_file_loop.body inst ⟨list,k⟩ c emit =
          (inst.call_mut emit (UScalar.cast .Usize x,j) >>= fun r => ok (.cont (⟨list,k + 1⟩,d,r.2))) := by
        unfold scatter_file_loop.body
        refine (Straight.pass next _).trans ((Straight.pass ir _).trans ((Straight.pass took _).trans ((Straight.pass rfl _).trans ?_)))
        refine (Straight.pass (x := y) (by first | exact yr | exact congrArg ok yw) _).trans ?_
        rw [← put]; rfl
      unfold scatter_file_loop at run ⊢
      rw [loop.eq_def]
      simp only [unfolded,deliver]
      refine (Aeneas.Std.bind_assoc _ _ _).trans (Eq.trans ?_ (Aeneas.Std.bind_assoc _ _ _).symm)
      refine congrArg (inst.call_mut emit (UScalar.cast .Usize x,j) >>= ·) (funext fun r => ?_)
      simp only [bind_ok]
      exact run T inst r.2

/-- Each job of a file is given on once, in order, with the next slot of its section. -/
theorem scattered (list : Slice StagedJob) (c : Table) (n : Nat) (f : Nat → Nat) (hc : Holds c n f)
    (inside : ∀ j ∈ list.val, j.outsec.val < n) (room : ∀ s, f s + list.val.countP (·.outsec.val = s) ≤ Std.U32.max) :
    ∃ (given : List (Std.Usize × StagedJob)) (c' : Table), given.map (fun x => (x.1.val,x.2.key)) = slots f list.val ∧
      ∀ (T : Type) (inst : core.ops.function.FnMut T (Std.Usize × StagedJob) Unit) (emit : T),
        scatter_file inst list c emit = (deliver inst given emit >>= fun _ => ok c') := by
  obtain ⟨given,c',are,run⟩ := scatter_loop list n list.val 0 c f rfl hc inside room
  exact ⟨given,c',are,fun T inst emit => (Straight.pass rfl _).trans (run T inst emit)⟩

#print axioms staged
#print axioms scattered
end bald_output_build
