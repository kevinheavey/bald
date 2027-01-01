import EhField

/-! Moving unwind records. Every PC-relative field still names the address that it did, or the move is refused. -/
open Aeneas Aeneas.Std Result bald_elf_replace_eh
namespace EhMove
open EhField RelativeWord

/-- A pointer in the records, and whether it is to a table of exceptions, where zero means none. -/
structure Field where
  at_ : Nat
  encoding : Nat
  table : Bool

/-- Relative to its own address (DW_EH_PE_pcrel). Others stay as they are. -/
def Field.relative (f : Field) : Prop := f.encoding / 16 % 8 = 1
instance (f : Field) : Decidable f.relative := inferInstanceAs (Decidable (_ = _))

/-- The value `now` in a section at `dst` names what `was` names in one at `src`. Unwinders differ on whether zero takes
a base, so zero is only kept where it means the same in both places. -/
def Names (src dst : Nat) (f : Field) (was now : Int) : Prop :=
  if f.table = true ∧ was = 0 then now = 0
  else ((src : Int) + f.at_ + was - (dst + f.at_ + now)) % 2^64 = 0 ∧ (was = 0 ↔ now = 0)

/-- One field moves from `data` to `out`. -/
def Moves (src dst : Nat) (f : Field) (data out : List Std.U8) : Prop :=
  if f.relative then ∃ was now, field data f.at_ f.encoding = some was ∧ Names src dst f was now ∧ Stored data f.at_ f.encoding now out
  else out = data

theorem kind (e : Std.U8) : (e &&& 112#u8 = PCREL) ↔ e.val / 16 % 8 = 1 := by
  have all : ∀ x : BitVec 8, x &&& 112#8 = 16#8 ↔ x.toNat / 16 % 8 = 1 := by decide
  have step : (e &&& 112#u8 = PCREL) ↔ e.bv &&& 112#8 = 16#8 := by
    unfold PCREL; exact UScalar.eq_equiv_bv_eq _ _
  exact step.trans (all e.bv)

theorem fits_wide {n : Nat} {signed : Bool} {v : Int} {e : Nat} (h : form e = some (n,signed)) (fits : Fits n signed v) :
    Fits 8 true v := by
  unfold form at h
  split at h <;> cases h <;> simp [Fits] at fits ⊢ <;> omega

theorem names_one {src dst : Nat} {f : Field} {was a b : Int} (ha : Names src dst f was a) (hb : Names src dst f was b)
    (fa : Fits 8 true a) (fb : Fits 8 true b) : a = b := by
  simp only [Fits,ite_true] at fa fb
  unfold Names at ha hb
  by_cases z : f.table = true ∧ was = 0
  · simp only [z,and_self,ite_true] at ha hb; rw [ha,hb]
  · simp only [z,ite_false] at ha hb; omega

theorem rebased_ok (src dst : Std.U64) (f : Field) (was delta : Std.I64)
    (gap : delta.val = Int.bmod ((src.val : Int) - dst.val) (2^64)) :
    ∃ o, rebased was f.table delta = ok o ∧ match o with
      | some now => Names src.val dst.val f was.val now.val
      | none => ∀ now, Fits 8 true now → ¬Names src.val dst.val f was.val now := by
  have next : (core.num.I64.wrapping_add was delta).val = Int.bmod (was.val + delta.val) (2^64) := BitVec.toInt_add ..
  have same : (Int.bmod (was.val + delta.val) (2^64) - (was.val + (src.val - dst.val))) % 2^64 = 0 := by
    rw [gap,Int.bmod_def,Int.bmod_def]; split <;> split <;> omega
  have zero (x : Std.I64) : x = 0#i64 ↔ x.val = 0 := ⟨fun h => h ▸ rfl,fun h => IScalar.eq_of_val_eq h⟩
  have lo := was.hmin; have hi := was.hmax
  by_cases w : was.val = 0
  · by_cases t : f.table = true
    · exact ⟨some 0#i64,by simp [rebased,lift,(zero was).mpr w,t,core.bool.Bool.then_some],by simp [Names,t,w]⟩
    · by_cases d : delta.val = 0
      · refine ⟨some 0#i64,by simp [rebased,lift,(zero was).mpr w,t,(zero delta).mpr d,core.bool.Bool.then_some],?_⟩
        rw [w,d] at same
        simp [Names,t,w]; simp at same; omega
      · refine ⟨none,by simp [rebased,lift,(zero was).mpr w,t,mt (zero delta).mp d,core.bool.Bool.then_some],fun now _ h => ?_⟩
        simp only [Names,t,false_and,ite_false,Bool.false_eq_true] at h
        obtain ⟨a,b⟩ := h
        have := b.mp w
        rw [Int.bmod_def] at gap
        split at gap <;> omega
  · have plain : ¬(f.table = true ∧ was.val = 0) := fun h => w h.2
    by_cases n : (core.num.I64.wrapping_add was delta).val = 0
    · refine ⟨none,by simp [rebased,lift,mt (zero was).mp w,(zero _).mpr n,core.bool.Bool.then_some],fun now fits h => ?_⟩
      simp only [Names,plain,ite_false] at h
      simp only [Fits,ite_true] at fits
      rw [← next,n] at same
      obtain ⟨a,b⟩ := h
      omega
    · refine ⟨some (core.num.I64.wrapping_add was delta),?_,?_⟩
      · simp only [rebased,lift,bind_ok,mt (zero was).mp w,ite_false,bne_iff_ne.mpr (mt (zero _).mp n),core.bool.Bool.then_some,ite_true]
      · simp only [Names,plain,ite_false]
        rw [← next] at same
        exact ⟨by omega,iff_of_false w n⟩

theorem move_field_ok (src dst : Std.U64) (s : Slice Std.U8) (i : Std.Usize) (e : Std.U8) (table : Bool) (delta : Std.I64)
    (gap : delta.val = Int.bmod ((src.val : Int) - dst.val) (2^64)) :
    ∃ o out, move_field s i e table delta = ok (o,out) ∧
      ((o = .Ok () ∧ out.val.length = s.val.length ∧ Moves src.val dst.val ⟨i.val,e.val,table⟩ s.val out.val) ∨
       ((∃ e, o = .Err e) ∧ ∀ out', ¬Moves src.val dst.val ⟨i.val,e.val,table⟩ s.val out')) := by
  by_cases r : e.val / 16 % 8 = 1
  · have relative : (⟨i.val,e.val,table⟩ : Field).relative := r
    obtain ⟨o,run,is⟩ := read_ok s i e
    cases o with
    | none =>
      refine ⟨.Err .Malformed,s,?_,.inr ⟨⟨_,rfl⟩,fun out' h => ?_⟩⟩
      · simp [move_field,lift,(kind e).mpr r,run,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · simp only [Moves,relative,ite_true] at h
        obtain ⟨was,_,h,_⟩ := h
        rw [← is] at h; simp at h
    | some was =>
      replace is : field s.val i.val e.val = some was.val := is.symm
      obtain ⟨o,run',names⟩ := rebased_ok src dst ⟨i.val,e.val,table⟩ was delta gap
      cases o with
      | none =>
        refine ⟨.Err .Malformed,s,?_,.inr ⟨⟨_,rfl⟩,fun out' h => ?_⟩⟩
        · simp [move_field,lift,(kind e).mpr r,run,run',core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
        · simp only [Moves,relative,ite_true] at h
          obtain ⟨was',now,h,n,k,sg,_,fm,fits,_⟩ := h
          rw [is] at h; cases h
          exact names now (fits_wide fm fits) n
      | some now =>
        obtain ⟨⟨o,out⟩,put,done⟩ := Straight.result (store_ok s i e now)
        refine ⟨o,out,?_,?_⟩
        · simp [move_field,lift,(kind e).mpr r,run,run',core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,put]
        · rcases done with ⟨a,len,b⟩ | ⟨a,_,b⟩
          · refine .inl ⟨a,len,?_⟩
            simp only [Moves,relative,ite_true]
            exact ⟨was.val,now.val,is,names,b⟩
          · refine .inr ⟨a,fun out' h => b ?_⟩
            simp only [Moves,relative,ite_true] at h
            obtain ⟨was',now',h,n,k,sg,_,fm,fits,room,_⟩ := h
            rw [is] at h; cases h
            have same := names_one n names (fits_wide fm fits) (to64 now).1
            exact ⟨k,sg,fm,same ▸ fits,room⟩
  · have fixed : ¬(⟨i.val,e.val,table⟩ : Field).relative := r
    refine ⟨.Ok (),s,?_,.inl ⟨rfl,rfl,by simp [Moves,fixed]⟩⟩
    simp only [move_field,lift,bind_ok,bne_iff_ne.mpr (mt (kind e).mp r),ite_true]

/-- Fields that move one after another. -/
inductive Moved (src dst : Nat) : List Field → List Std.U8 → List Std.U8 → Prop
  | done {data} : Moved src dst [] data data
  | next {f fs data mid out} : Moves src dst f data mid → Moved src dst fs mid out → Moved src dst (f :: fs) data out

theorem moves_one {src dst : Nat} {f : Field} {data a b : List Std.U8} (ha : Moves src dst f data a) (hb : Moves src dst f data b) :
    a = b := by
  unfold Moves at ha hb
  by_cases r : f.relative
  · simp only [r,ite_true] at ha hb
    obtain ⟨was,now,h,n,s⟩ := ha
    obtain ⟨was',now',h',n',s'⟩ := hb
    rw [h] at h'; cases h'
    have fits {v : Int} {o : List Std.U8} (s : Stored data f.at_ f.encoding v o) : Fits 8 true v := by
      obtain ⟨_,_,_,fm,fit,_⟩ := s; exact fits_wide fm fit
    obtain rfl := names_one n n' (fits s) (fits s')
    exact stored_one s s'
  · simp only [r,ite_false] at ha hb; rw [ha,hb]

/-- The pointers of an FDE that can be relative: its function, and its table of exceptions if it has one. -/
def pointers (fde : Fde) : List Field :=
  ⟨fde.begin.val,fde.encoding.val,false⟩ :: (match fde.lsda with | none => [] | some p => [⟨p.1.val,p.2.val,true⟩])

theorem frames_move (src dst : Std.U64) (delta : Std.I64) (gap : delta.val = Int.bmod ((src.val : Int) - dst.val) (2^64))
    (fdes : Slice Fde) (n i : Nat) (left : fdes.val.length - i = n) : ∀ out : alloc.vec.Vec Std.U8,
    ∃ o, move_records_loop0_loop0 ⟨fdes,i⟩ out delta = ok o ∧ match o with
      | some new => Moved src.val dst.val ((fdes.val.drop i).flatMap pointers) out.val new.val
      | none => ∀ new, ¬Moved src.val dst.val ((fdes.val.drop i).flatMap pointers) out.val new := by
  induction n generalizing i with
  | zero =>
    intro out
    have stop : core.slice.iter.IteratorSliceIter.next ⟨fdes,i⟩ = ok (none,⟨fdes,i⟩) :=
      dite_eq_right (show ¬i < fdes.val.length by omega)
    refine ⟨some out,?_,by rw [List.drop_eq_nil_of_le (by omega)]; exact .done⟩
    rw [move_records_loop0_loop0,loop.eq_1]
    simp only [move_records_loop0_loop0.body,uncurry,stop,bind_ok]
  | succ n ih =>
    intro out
    have lt : i < fdes.val.length := by omega
    have adv : core.slice.iter.IteratorSliceIter.next ⟨fdes,i⟩ = ok (some fdes.val[i],⟨fdes,i+1⟩) :=
      dite_eq_left (show i < fdes.val.length from lt)
    rw [List.drop_eq_getElem_cons lt,List.flatMap_cons]
    generalize fdes.val[i] = fde at adv
    obtain ⟨o,mid,run,done⟩ := move_field_ok src dst out.slice fde.begin fde.encoding false delta gap
    rcases done with ⟨rfl,_,first⟩ | ⟨⟨_,rfl⟩,refused⟩
    · cases table : fde.lsda with
      | none =>
        obtain ⟨o,run',is⟩ := ih (i+1) (by omega) ⟨mid⟩
        refine ⟨o,?_,?_⟩
        · have step : move_records_loop0_loop0.body delta ⟨fdes,i⟩ out = ok (.cont (⟨fdes,i+1⟩,⟨mid⟩)) := by
            simp only [move_records_loop0_loop0.body,uncurry,adv,bind_ok,lift,alloc.vec.Vec.deref_mut,run,core.result.Result.ok,core.option.Try.branch,table]
          rw [move_records_loop0_loop0,loop.eq_1]
          simp only [step,bind_ok]
          exact run'
        · simp only [pointers,table,List.cons_append,List.nil_append]
          cases o with
          | some new => exact .next first is
          | none =>
            rintro new (⟨⟩ | ⟨a,b⟩)
            obtain rfl := moves_one a first
            exact is new b
      | some p =>
        obtain ⟨o,mid',run2,done⟩ := move_field_ok src dst mid p.1 p.2 true delta gap
        rcases done with ⟨rfl,_,second⟩ | ⟨⟨_,rfl⟩,refused⟩
        · obtain ⟨o,run',is⟩ := ih (i+1) (by omega) ⟨mid'⟩
          refine ⟨o,?_,?_⟩
          · have step : move_records_loop0_loop0.body delta ⟨fdes,i⟩ out = ok (.cont (⟨fdes,i+1⟩,⟨mid'⟩)) := by
              simp only [move_records_loop0_loop0.body,uncurry,adv,bind_ok,lift,alloc.vec.Vec.deref_mut,run,core.result.Result.ok,core.option.Try.branch,table,run2]
            rw [move_records_loop0_loop0,loop.eq_1]
            simp only [step,bind_ok]
            exact run'
          · simp only [pointers,table,List.cons_append,List.nil_append]
            cases o with
            | some new => exact .next first (.next second is)
            | none =>
              rintro new (⟨⟩ | ⟨a,⟨⟩ | ⟨b,c⟩⟩)
              obtain rfl := moves_one a first
              obtain rfl := moves_one b second
              exact is new c
        · refine ⟨none,?_,?_⟩
          · rw [move_records_loop0_loop0,loop.eq_1]
            simp only [move_records_loop0_loop0.body,uncurry,adv,bind_ok,lift,alloc.vec.Vec.deref_mut,run,core.result.Result.ok,core.option.Try.branch,table,run2,
              core.option.FromResidual.from_residual]
          · simp only [pointers,table,List.cons_append,List.nil_append]
            rintro new (⟨⟩ | ⟨a,⟨⟩ | ⟨b,c⟩⟩)
            obtain rfl := moves_one a first
            exact refused _ b
    · refine ⟨none,?_,?_⟩
      · rw [move_records_loop0_loop0,loop.eq_1]
        simp only [move_records_loop0_loop0.body,uncurry,adv,bind_ok,lift,alloc.vec.Vec.deref_mut,run,core.result.Result.ok,core.option.Try.branch,
          core.option.FromResidual.from_residual]
      · simp only [pointers,List.cons_append]
        rintro new (⟨⟩ | ⟨a,b⟩)
        exact refused _ a

/-- The items that an iterator gives before it ends. -/
inductive Gives {I T : Type} (it : core.iter.traits.iterator.Iterator I T) : I → List T → Prop
  | stop {s t} : it.next s = ok (none,t) → Gives it s []
  | next {s t x xs} : it.next s = ok (some x,t) → Gives it t xs → Gives it s (x :: xs)

/-- The pointers of the CIEs come first, then those of each FDE. -/
def fields (persons : List (Std.Usize × Std.U8)) (fdes : List Fde) : List Field :=
  persons.map (fun p => ⟨p.1.val,p.2.val,false⟩) ++ fdes.flatMap pointers

theorem persons_move {I : Type} (it : core.iter.traits.iterator.Iterator I (Std.Usize × Std.U8)) (src dst : Std.U64) (delta : Std.I64)
    (gap : delta.val = Int.bmod ((src.val : Int) - dst.val) (2^64)) (fdes : Slice Fde) {s : I} {persons : List (Std.Usize × Std.U8)}
    (gives : Gives it s persons) : ∀ out : alloc.vec.Vec Std.U8,
    ∃ o, move_records_loop0 it s fdes out delta = ok o ∧ match o with
      | some new => Moved src.val dst.val (fields persons fdes.val) out.val new.val
      | none => ∀ new, ¬Moved src.val dst.val (fields persons fdes.val) out.val new := by
  induction gives with
  | stop h =>
    intro out
    obtain ⟨o,run,is⟩ := frames_move src dst delta gap fdes _ 0 rfl out
    refine ⟨o,?_,by simpa [fields] using is⟩
    rw [move_records_loop0,loop.eq_1]
    have into : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter fdes = ok ⟨fdes,0⟩ := rfl
    simp only [move_records_loop0.body,uncurry,h,bind_ok,into,run]
  | next h _ ih =>
    intro out
    rename_i s t x xs _
    obtain ⟨o,mid,run,done⟩ := move_field_ok src dst out.slice x.1 x.2 false delta gap
    rcases done with ⟨rfl,_,first⟩ | ⟨⟨_,rfl⟩,refused⟩
    · obtain ⟨o,run',is⟩ := ih ⟨mid⟩
      refine ⟨o,?_,?_⟩
      · have step : move_records_loop0.body it fdes delta s out = ok (.cont (t,⟨mid⟩)) := by
          simp only [move_records_loop0.body,uncurry,h,bind_ok,lift,alloc.vec.Vec.deref_mut,run,core.result.Result.ok,core.option.Try.branch]
        rw [move_records_loop0,loop.eq_1]
        simp only [step,bind_ok]
        exact run'
      · cases o with
        | some new => exact .next first is
        | none =>
          rintro new (⟨⟩ | ⟨a,b⟩)
          obtain rfl := moves_one a first
          exact is new b
    · refine ⟨none,?_,?_⟩
      · rw [move_records_loop0,loop.eq_1]
        simp only [move_records_loop0.body,uncurry,h,bind_ok,lift,alloc.vec.Vec.deref_mut,run,core.result.Result.ok,core.option.Try.branch,
          core.option.FromResidual.from_residual]
      · rintro new (⟨⟩ | ⟨a,b⟩)
        exact refused _ a

/-- Moving the records of a section from `src` to `dst` moves every pointer in turn, and is refused exactly if one of them
cannot move. -/
theorem records_moved {I : Type} (it : core.iter.traits.iterator.Iterator I (Std.Usize × Std.U8)) (data : Slice Std.U8) (s : I)
    (persons : List (Std.Usize × Std.U8)) (gives : Gives it s persons) (fdes : Slice Fde) (src dst : Std.U64) :
    ∃ o, move_records it data s fdes src dst = ok o ∧ match o with
      | some new => Moved src.val dst.val (fields persons fdes.val) data.val new.val
      | none => ∀ new, ¬Moved src.val dst.val (fields persons fdes.val) data.val new := by
  have copied : alloc.slice.Slice.to_vec core.clone.CloneU8 data = ok ⟨data⟩ := by
    obtain ⟨v,run,same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 data (fun _ _ => rfl))
    rw [run,same]
  have gap : (UScalar.hcast .I64 (core.num.U64.wrapping_sub src dst) : Std.I64).val = Int.bmod ((src.val : Int) - dst.val) (2^64) := by
    change ((src.bv - dst.bv).setWidth 64).toInt = _
    rw [BitVec.setWidth_eq,BitVec.toInt_eq_toNat_bmod,BitVec.toNat_sub]
    have a : src.bv.toNat = src.val := rfl
    have b : dst.bv.toNat = dst.val := rfl
    have := src.bv.isLt; have := dst.bv.isLt
    rw [a,b,Int.bmod_def,Int.bmod_def]
    split <;> split <;> omega
  obtain ⟨o,run,is⟩ := persons_move it src dst _ gap fdes gives ⟨data⟩
  exact ⟨o,by simp only [move_records,copied,bind_ok,lift,run],is⟩

/-- The bytes of a field, if its encoding has a fixed width. -/
def Field.covers (f : Field) (j : Nat) : Prop := f.relative ∧ ∃ n s, form f.encoding = some (n,s) ∧ f.at_ ≤ j ∧ j < f.at_ + n

def Apart (f g : Field) : Prop := ∀ j, ¬(f.covers j ∧ g.covers j)

theorem stored_reads {data out : List Std.U8} {i e : Nat} {v : Int} (h : Stored data i e v out) :
    out.length = data.length ∧ field out i e = some v ∧
      ∀ j, (∀ n s, form e = some (n,s) → j < i ∨ i + n ≤ j) → out[j]? = data[j]? := by
  obtain ⟨n,s,l,f,_,room,len,is,rfl⟩ := h
  have a : (data.take i).length = i := by simp; omega
  refine ⟨by simp; omega,?_,fun j away => ?_⟩
  · have fits : i + n ≤ (data.take i ++ l ++ data.drop (i+n)).length := by simp; omega
    simp only [field,f,Option.bind_some,fits,ite_true]
    rw [List.append_assoc,List.drop_append_of_le_length (by omega),List.drop_eq_nil_of_le (by omega),List.nil_append,
      List.take_append_of_le_length (by omega),List.take_of_length_le (by omega),is]
  · rcases away n s f with b | b
    · rw [List.append_assoc,List.getElem?_append_left (by omega),List.getElem?_take_of_lt b]
    · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop]
      congr 1; simp; omega

theorem field_same {data out : List Std.U8} {i e n : Nat} {s : Bool} (f : form e = some (n,s)) (len : out.length = data.length)
    (same : ∀ j, i ≤ j → j < i + n → out[j]? = data[j]?) : field out i e = field data i e := by
  have eq : (out.drop i).take n = (data.drop i).take n := by
    apply List.ext_getElem?
    intro k
    rcases Nat.lt_or_ge k n with lt | ge
    · rw [List.getElem?_take_of_lt lt,List.getElem?_take_of_lt lt,List.getElem?_drop,List.getElem?_drop]
      exact same _ (by omega) (by omega)
    · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]
  simp only [field,f,Option.bind_some,len,eq]

/-- What a move means for a consumer of the records. If no two pointers share a byte, each names in the new place what it
named in the old one, and every other byte is as it was. -/
theorem targets_kept {src dst : Nat} {fs : List Field} {data out : List Std.U8} (h : Moved src dst fs data out)
    (apart : fs.Pairwise Apart) : out.length = data.length ∧
    (∀ f ∈ fs, f.relative → ∃ was now, field data f.at_ f.encoding = some was ∧ field out f.at_ f.encoding = some now ∧
      Names src dst f was now) ∧ ∀ j, (∀ f ∈ fs, ¬f.covers j) → out[j]? = data[j]? := by
  induction h with
  | done => exact ⟨rfl,by simp,fun _ _ => rfl⟩
  | next first _ ih =>
    rename_i f fs data mid out _
    obtain ⟨clear,apart⟩ := List.pairwise_cons.mp apart
    obtain ⟨len,named,same⟩ := ih apart
    by_cases r : f.relative
    · simp only [Moves,r,ite_true] at first
      obtain ⟨was,now,before,names,stored⟩ := first
      obtain ⟨len',after,same'⟩ := stored_reads stored
      obtain ⟨n,s,_,fm,_⟩ := stored
      have away (j : Nat) (h : ¬f.covers j) : mid[j]? = data[j]? := by
        refine same' j fun n' s' fm' => ?_
        by_contra c
        exact h ⟨r,n',s',fm',by omega,by omega⟩
      refine ⟨len.trans len',fun g m rel => ?_,fun j h => ?_⟩
      · rcases List.mem_cons.mp m with rfl | m
        · refine ⟨was,now,before,?_,names⟩
          rw [← after]
          exact field_same fm len fun j a b => same j fun g m c => clear g m j ⟨⟨r,n,s,fm,a,b⟩,c⟩
        · obtain ⟨was',now',before',after',names'⟩ := named g m rel
          refine ⟨was',now',?_,after',names'⟩
          rw [← before']
          cases gm : form g.encoding with
          | none => simp [field,gm]
          | some p =>
            exact (field_same (s := p.2) (n := p.1) gm len' fun j a b => away j fun c => clear g m j ⟨c,rel,p.1,p.2,gm,a,b⟩).symm
      · rw [same j fun g m => h g (List.mem_cons_of_mem _ m)]
        exact away j (h f (by simp))
    · simp only [Moves,r,ite_false] at first
      subst first
      refine ⟨len,fun g m rel => ?_,fun j h => same j fun g m => h g (List.mem_cons_of_mem _ m)⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact absurd rel r
      · exact named g m rel

/-- An emptied FDE has a zero range, which leaves it out of the table, and no other byte changes. -/
theorem range_emptied (data : Slice Std.U8) (fde : Fde) : ∃ r out, empty data fde = ok (r,out) ∧
    ((r = .Ok () ∧ Stored data.val fde.range.val fde.encoding.val 0 out.val ∧ field out.val fde.range.val fde.encoding.val = some 0) ∨
     ((∃ e, r = .Err e) ∧ out = data ∧ field data.val fde.range.val fde.encoding.val = none)) := by
  obtain ⟨⟨r,out⟩,run,is⟩ := Straight.result (store_ok data fde.range fde.encoding 0#i64)
  refine ⟨r,out,run,?_⟩
  rcases is with ⟨a,_,b⟩ | ⟨a,b,c⟩
  · exact .inl ⟨a,b,(stored_reads b).2.1⟩
  · refine .inr ⟨a,b,?_⟩
    cases f : form fde.encoding.val with
    | none => simp [field,f]
    | some p =>
      obtain ⟨n,s⟩ := p
      have : ¬fde.range.val + n ≤ data.val.length := fun h => c ⟨n,s,f,by cases s <;> simp [Fits],h⟩
      simp [field,f,this]

#print axioms range_emptied
#print axioms records_moved
#print axioms targets_kept

end EhMove
