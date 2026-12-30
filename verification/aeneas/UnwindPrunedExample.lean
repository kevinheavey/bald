import UnwindPruned
import UnwindAccepted

/-! An `__eh_frame` with a CIE and the records of two functions, for which the assumptions about pruning hold. The first function goes. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write bald_macho_unwind
open LeFields (word)
open UnwindFinish (step_eq)
open UnwindSpans UnwindPrune UnwindPruned
namespace UnwindPrunedExample

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def cie : List Std.U8 := [16#u8,0#u8,0#u8,0#u8, 0#u8,0#u8,0#u8,0#u8, 1#u8,122#u8,82#u8,0#u8, 1#u8,120#u8,30#u8,1#u8, 16#u8,12#u8,31#u8,0#u8]
/-- A function's record. Its CIE lies `back` bytes before its second word. -/
def fde (back at_ : Std.U8) : List Std.U8 :=
  [28#u8,0#u8,0#u8,0#u8, back,0#u8,0#u8,0#u8, at_,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8, 8#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8, 0#u8,68#u8,14#u8,16#u8,0#u8,0#u8,0#u8,0#u8]

/-- The records at 0, 20 and 52. -/
def d : Slice Std.U8 := .from (cie ++ fde 24#u8 100#u8 ++ fde 56#u8 200#u8) (by simp [cie,fde]; scalar_tac)
theorem bytes : d.val = cie ++ fde 24#u8 100#u8 ++ fde 56#u8 200#u8 := rfl

def rows : List Plain := [(0,20,true),(20,52,false),(52,84,false)]

theorem words : word d.val 0 = 16 ∧ word d.val 4 = 0 ∧ word d.val 20 = 28 ∧ word d.val 24 = 24 ∧ word d.val 52 = 28 ∧ word d.val 56 = 56 := by
  rw [bytes]; decide

theorem tiles : Tiles d.val 0 rows := by
  obtain ⟨a,b,c,e,f,g⟩ := words
  have len : d.val.length = 84 := rfl
  have three : Tiles d.val 52 [(52,84,false)] := by
    have := Tiles.record (d := d.val) (i := 52) (rs := []) (by rw [f]; omega) (by rw [f]; omega) (by rw [f,len]) (.done (by rw [f,len]; omega) fun k low lt => absurd lt (by rw [f] at low; omega))
    simpa [f,g] using this
  have two : Tiles d.val 20 [(20,52,false),(52,84,false)] := by
    have := Tiles.record (d := d.val) (i := 20) (rs := [(52,84,false)]) (by rw [c]; omega) (by rw [c]; omega) (by rw [c,len]; omega) (by rw [c]; exact three)
    simpa [c,e] using this
  have := Tiles.record (d := d.val) (i := 0) (rs := [(20,52,false),(52,84,false)]) (by rw [a]; omega) (by rw [a]; omega) (by rw [a,len]; omega) (by rw [a]; exact two)
  simpa [a,b,rows] using this

/-- Bald finds them. -/
theorem found : ∃ v, prune.spans d = ok (some v) ∧ v.val.map plain = rows := by
  obtain ⟨o,run,is⟩ := spans_run tiles
  cases o with
  | none => cases is
  | some v => exact ⟨v,run,is.1⟩

def v : Slice Span := .from [⟨0#usize,20#usize,true⟩,⟨20#usize,52#usize,false⟩,⟨52#usize,84#usize,false⟩] (by simp; scalar_tac)
def old : Slice Bool := .from [false,false,true] (by simp; scalar_tac)
def keep : Slice Bool := .from [true,false,true] (by simp; scalar_tac)

theorem starts : Starts v.val := by simp [v,Starts]

theorem index {j : Nat} (h : j < 3) (i : Std.Usize) (is : i.val = j) : ∃ x, v.val[j]? = some x ∧ Slice.index_usize v i = ok x := by
  have lt : j < v.val.length := h
  refine ⟨_,List.getElem?_eq_getElem lt,?_⟩
  simp only [Slice.index_usize,Slice.getElem?_Usize_eq,is,List.getElem?_eq_getElem lt]

/-- The CIE of both functions is the first record. -/
theorem cie_is {x : Span} (hx : x = ⟨20#usize,52#usize,false⟩ ∨ x = ⟨52#usize,84#usize,false⟩) : prune.cie_of d v x = ok (some 0#usize) := by
  have starts : Starts v.val := starts
  obtain ⟨_,_,_,e,_,g⟩ := words
  have len : d.val.length = 84 := rfl
  have back : ∃ (p : Std.Usize) (w : Std.U32), x.start + 4#usize = ok p ∧ Std.Usize.wrapping_add x.start 4#usize = p ∧ bald_binary_read.read_u32_le d p = ok (some w) ∧ w.val = p.val := by
    obtain ⟨p,plus,wrap,ps⟩ := Straight.plusSize x.start 4#usize (by rcases hx with rfl | rfl <;> scalar_tac)
    obtain ⟨o,read,is⟩ := UnwindPad.read_run d p
    have ps : p.val = x.start.val+4 := ps
    have small : p.val+4 ≤ d.val.length := by rcases hx with rfl | rfl <;> (rw [ps,len]; decide)
    cases o with
    | none => exact absurd small is
    | some w =>
      refine ⟨p,w,plus,wrap,read,is.2.trans ?_⟩
      rcases hx with rfl | rfl
      · rw [ps]; exact e
      · rw [ps]; exact g
  obtain ⟨p,w,plus,wrap,read,same⟩ := back
  have sub := Usize.checked_sub_bv_spec p (UScalar.cast .Usize w)
  have cast := UnwindFields.wide w
  have zero : Usize.checked_sub p (UScalar.cast .Usize w) = some 0#usize := by
    cases h : Usize.checked_sub p (UScalar.cast .Usize w) with
    | none => rw [h] at sub; have : p.val < (UScalar.cast .Usize w : Std.Usize).val := sub; omega
    | some z => rw [h] at sub; obtain ⟨_,z',_⟩ := sub; exact congrArg some (UScalar.eq_of_val_eq (by rw [z']; have := cast; change p.val-(UScalar.cast .Usize w : Std.Usize).val = 0; omega))
  obtain ⟨o,search,is⟩ := starts_at_is starts 0#usize
  have first : o = some 0#usize := by
    cases o with
    | none => exact absurd rfl (is ⟨0#usize,20#usize,true⟩ (by simp [v]))
    | some j =>
      obtain ⟨y,hy,ys⟩ := is
      refine congrArg some (UScalar.eq_of_val_eq ?_)
      match h : j.val with
      | 0 => rfl
      | 1 => rw [h] at hy; simp [v] at hy; subst hy; simp at ys
      | 2 => rw [h] at hy; simp [v] at hy; subst hy; simp at ys
      | n+3 => rw [h] at hy; simp [v] at hy
  subst first
  obtain ⟨y,hy,at_⟩ := index (j := 0) (by omega) 0#usize rfl
  simp only [v,List.getElem?_cons_zero] at hy
  unfold prune.cie_of
  simp only [plus,wrap,read,zero,search,at_,step_eq,bind_ok,lift,core.option.Try.branch]
  cases hy
  rfl

/-- The next of the numbers 0, 1 and 2. -/
theorem counted (a b : Std.Usize) (h : a.val < 3) (is : b.val = a.val+1) : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a,3#usize⟩ = ok (some a,⟨b,3#usize⟩) := by
  obtain ⟨n,ns,step⟩ := LoopRounds.number a 3#usize h
  obtain rfl : n = b := UScalar.eq_of_val_eq (by omega)
  exact step
theorem ended : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨3#usize,3#usize⟩ = ok (none,⟨3#usize,3#usize⟩) := LoopRounds.noNumber _ _ (by decide)

theorem v0 : Slice.index_usize v 0#usize = ok ⟨0#usize,20#usize,true⟩ := rfl
theorem v1 : Slice.index_usize v 1#usize = ok ⟨20#usize,52#usize,false⟩ := rfl
theorem v2 : Slice.index_usize v 2#usize = ok ⟨52#usize,84#usize,false⟩ := rfl
theorem k0 : Slice.index_usize keep 0#usize = ok true := rfl
theorem k1 : Slice.index_usize keep 1#usize = ok false := rfl
theorem k2 : Slice.index_usize keep 2#usize = ok true := rfl

/-- **The CIE stays with the second function.** -/
theorem cies : prune.keep_cies d v old = ok (true,keep) := by
  have o1 : Slice.index_usize old 1#usize = ok false := rfl
  have o2 : Slice.index_usize old 2#usize = ok true := rfl
  have set_ : Slice.update old 0#usize true = ok keep := rfl
  unfold prune.keep_cies prune.keep_cies_loop
  refine (LoopRounds.more (y := (⟨1#usize,3#usize⟩,old)) ?_).trans ((LoopRounds.more (y := (⟨2#usize,3#usize⟩,old)) ?_).trans ((LoopRounds.more (y := (⟨3#usize,3#usize⟩,keep)) ?_).trans (LoopRounds.last ?_)))
  all_goals unfold prune.keep_cies_loop.body
  · simp only [show Slice.len v = 3#usize from rfl,counted 0#usize 1#usize (by decide) rfl,v0,step_eq,bind_ok,uncurry,ite_true]
  · simp only [counted 1#usize 2#usize (by decide) rfl,v1,o1,step_eq,bind_ok,uncurry,Bool.false_eq_true,ite_false]
  · simp only [counted 2#usize 3#usize (by decide) rfl,v2,o2,cie_is (.inr rfl),set_,step_eq,bind_ok,uncurry,Bool.false_eq_true,ite_false,ite_true]
  · simp only [ended,step_eq,bind_ok,uncurry]

def places : alloc.vec.Vec Std.Usize := ⟨.from [0#usize,20#usize,20#usize] (by simp; scalar_tac)⟩

theorem packs : ∃ out, prune.pack d v keep = ok (out,places) := by
  have one : ∃ o1, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d ⟨0#usize,20#usize⟩ = ok o1 ∧ o1.val.length = 20 := by
    obtain ⟨s,cut,is⟩ := Stub.middle d 0#usize 20#usize (by decide) (by decide)
    exact ⟨s,cut,by rw [is]; rfl⟩
  have two : ∃ o1, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d ⟨52#usize,84#usize⟩ = ok o1 ∧ o1.val.length = 32 := by
    obtain ⟨s,cut,is⟩ := Stub.middle d 52#usize 84#usize (by decide) (by decide)
    exact ⟨s,cut,by rw [is]; rfl⟩
  obtain ⟨a,cuta,la⟩ := one
  obtain ⟨b,cutb,lb⟩ := two
  let none_ : alloc.vec.Vec Std.U8 := alloc.vec.Vec.with_capacity Std.U8 (Slice.len d)
  have top := UnwindPad.big
  obtain ⟨x,ex,xs⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 none_ a (by simp) (by simp [none_,alloc.vec.Vec.with_capacity,la]; omega))
  have lx : x.val.length = 20 := by rw [xs]; simp [none_,alloc.vec.Vec.with_capacity,la]
  obtain ⟨y,ey,ys⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 x b (by simp) (by omega))
  have len20 : alloc.vec.Vec.len x = 20#usize := UScalar.eq_of_val_eq lx
  have len0 : alloc.vec.Vec.len none_ = 0#usize := UScalar.eq_of_val_eq (by simp [none_,alloc.vec.Vec.with_capacity])
  let m0 : alloc.vec.Vec Std.Usize := alloc.vec.Vec.with_capacity Std.Usize (Slice.len v)
  obtain ⟨m1,p1,s1⟩ := Straight.result (alloc.vec.Vec.push_spec m0 0#usize (by simp [m0,alloc.vec.Vec.with_capacity]; omega))
  have s1 : m1.val = [0#usize] := by rw [s1]; simp [m0,alloc.vec.Vec.with_capacity]
  obtain ⟨m2,p2,s2⟩ := Straight.result (alloc.vec.Vec.push_spec m1 20#usize (by rw [s1]; simp; omega))
  rw [s1] at s2
  obtain ⟨m3,p3,s3⟩ := Straight.result (alloc.vec.Vec.push_spec m2 20#usize (by rw [s2]; simp; omega))
  rw [s2] at s3
  have same : m3 = places := by
    apply alloc.vec.Vec.eq_iff _ _ |>.mpr
    rw [s3]; rfl
  subst same
  refine ⟨y,?_⟩
  unfold prune.pack prune.pack_loop
  refine (LoopRounds.more (y := (⟨1#usize,3#usize⟩,x,m1)) ?_).trans ((LoopRounds.more (y := (⟨2#usize,3#usize⟩,x,m2)) ?_).trans ((LoopRounds.more (y := (⟨3#usize,3#usize⟩,y,places)) ?_).trans (LoopRounds.last ?_)))
  all_goals unfold prune.pack_loop.body
  · simp only [show Slice.len v = 3#usize from rfl,counted 0#usize 1#usize (by decide) rfl]
    change (Std.bind _ _) = _
    simp only [step_eq,bind_ok,uncurry]
    refine (Straight.pass (by rw [show alloc.vec.Vec.len (alloc.vec.Vec.with_capacity Std.U8 (Slice.len d)) = 0#usize from len0]; exact p1) _).trans ?_
    simp only [step_eq,bind_ok,uncurry,k0,v0,cuta,ex,ite_true]
    exact (Straight.pass ex _)
  · simp only [counted 1#usize 2#usize (by decide) rfl,step_eq,bind_ok,uncurry,len20,p2,k1,Bool.false_eq_true,ite_false]
  · simp only [counted 2#usize 3#usize (by decide) rfl,step_eq,bind_ok,uncurry,len20,p3,k2,v2,cutb,ey,ite_true]
  · simp only [ended,step_eq,bind_ok,uncurry]

/-- Four bytes at a place that fits. -/
theorem writes (out : alloc.vec.Vec Std.U8) (at_ : Std.Usize) (n : Std.U32) (room : at_.val+4 ≤ out.val.length) : ∃ (e : Std.Usize) (hole : Slice Std.U8) (back : Slice Std.U8 → alloc.vec.Vec Std.U8),
    at_ + 4#usize = ok e ∧ Std.Usize.wrapping_add at_ 4#usize = e ∧ alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out ⟨at_,e⟩ = ok (hole,back) ∧
    core.slice.Slice.copy_from_slice core.marker.CopyU8 hole (Array.to_slice (core.num.U32.to_le_bytes n)) = ok (Array.to_slice (core.num.U32.to_le_bytes n)) ∧
    (back (Array.to_slice (core.num.U32.to_le_bytes n))).val = LeFields.set out.val at_.val n := by
  obtain ⟨e,hole,back,r,plus,wrap,cut,copy,isr,value⟩ := LeFields.put out.slice at_ n room
  refine ⟨e,hole,fun o => ⟨back o⟩,plus,wrap,?_,copy,?_⟩
  · unfold core.slice.index.Slice.index_mut at cut
    unfold alloc.vec.Vec.index_mut
    exact Straight.pass cut _
  · change (back (LeFields.bytes n)).val = _
    rw [isr,value]
    rfl

/-- **Four zeros fill the last record** up to a multiple of 8. -/
theorem grows (out : alloc.vec.Vec Std.U8) (len : out.val.length = 52) (size : word out.val 20 = 28) : ∃ g, prune.grow out 20#usize 8#usize = ok g := by
  have top := UnwindPad.big
  have lens : (alloc.vec.Vec.len out).val = 52 := len
  obtain ⟨a,rem,as_⟩ := Straight.result (UScalar.rem_spec (alloc.vec.Vec.len out) (y := 8#usize) (by decide))
  have as_ : a.val = 4 := by rw [as_,lens]; rfl
  obtain ⟨b,sub,wsub,bs⟩ := Straight.minusSize 8#usize a (by rw [as_]; decide)
  have bs : b.val = 4 := by rw [bs,as_]; rfl
  obtain ⟨p,rem2,ps⟩ := Straight.result (UScalar.rem_spec b (y := 8#usize) (by decide))
  have ps : p.val = 4 := by rw [ps,bs]; rfl
  obtain rfl : p = 4#usize := UScalar.eq_of_val_eq ps
  have view : (alloc.vec.Vec.deref out).val = out.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  obtain ⟨o,read,is⟩ := UnwindPad.read_run (alloc.vec.Vec.deref out) 20#usize
  rw [view] at is
  cases o with
  | none => exact absurd (by rw [len]; decide) is
  | some w =>
  have ws : w.val = 28 := is.2.trans size
  obtain ⟨n,sum,wsum,ns⟩ := Straight.plus32 w (UScalar.cast .U32 4#usize) (by rw [ws]; simp; scalar_tac)
  obtain ⟨e,hole,back,plus,wrap,cut,copy,value⟩ := writes out 20#usize n (by rw [len]; decide)
  have after : (back (Array.to_slice (core.num.U32.to_le_bytes n))).val.length = 52 := by rw [value,LeFields.set_length,len]
  obtain ⟨z,plus2,wrap2,zs⟩ := Straight.plusSize (alloc.vec.Vec.len (back (Array.to_slice (core.num.U32.to_le_bytes n)))) 4#usize (by change (back _).val.length+4 ≤ _; omega)
  obtain ⟨g,resize,-⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 (back (Array.to_slice (core.num.U32.to_le_bytes n))) z 0#u8 rfl)
  refine ⟨g,?_⟩
  unfold prune.grow
  refine (Straight.pass rem _).trans ?_
  first
    | refine (Straight.pass sub _).trans ?_
    | (simp only [lift,step_eq,bind_ok,wsub])
  refine (Straight.pass rem2 _).trans ((ite_eq_left (by decide)).trans ?_)
  refine (Straight.pass read _).trans ?_
  first
    | (refine (Straight.pass plus _).trans ((Straight.pass cut _).trans ?_)
       simp only [uncurry,lift,step_eq,bind_ok,sum,copy,plus2,resize])
    | (simp only [lift,step_eq,bind_ok,wrap,cut,uncurry,wsum,copy,wrap2,resize])

/-- **The kept function leads to its CIE again.** -/
theorem points (mid : Slice Std.U8) (len : mid.val.length = 56) : ∃ new, prune.repoint d v keep places.deref mid = ok new := by
  have p0 : Slice.index_usize places.deref 0#usize = ok 0#usize := rfl
  have p2 : Slice.index_usize places.deref 2#usize = ok 20#usize := rfl
  obtain ⟨f,plus,wrap,fs⟩ := Straight.plusSize 20#usize 4#usize (by have := UnwindPad.big; change 24 ≤ _; omega)
  obtain rfl : f = 24#usize := UScalar.eq_of_val_eq fs
  obtain ⟨z,sub,wsub,zs⟩ := Straight.minusSize 24#usize 0#usize (by decide)
  obtain ⟨e,hole,back,r,plus',wrap',cut,copy,isr,value⟩ := LeFields.put mid 24#usize (UScalar.cast .U32 z) (by rw [len]; decide)
  have copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 hole (Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 z))) = ok (LeFields.bytes (UScalar.cast .U32 z)) := copy
  refine ⟨r,?_⟩
  unfold prune.repoint prune.repoint_loop
  refine (LoopRounds.more (y := (⟨1#usize,3#usize⟩,mid)) ?_).trans ((LoopRounds.more (y := (⟨2#usize,3#usize⟩,mid)) ?_).trans ((LoopRounds.more (y := (⟨3#usize,3#usize⟩,r)) ?_).trans (LoopRounds.last ?_)))
  all_goals unfold prune.repoint_loop.body
  · simp only [show Slice.len v = 3#usize from rfl,counted 0#usize 1#usize (by decide) rfl,v0,step_eq,bind_ok,uncurry,ite_true]
  · simp only [counted 1#usize 2#usize (by decide) rfl,v1,k1,step_eq,bind_ok,uncurry,Bool.false_eq_true,ite_false]
  · simp only [counted 2#usize 3#usize (by decide) rfl,v2,k2,cie_is (.inr rfl),p2,step_eq,bind_ok,uncurry,Bool.false_eq_true,ite_false,ite_true]
    first
      | (refine (Straight.pass plus _).trans ((Straight.pass plus' _).trans ((Straight.pass cut _).trans ((Straight.pass p0 _).trans ((Straight.pass sub _).trans ?_))))
         simp only [lift,step_eq,bind_ok,uncurry,copy,isr])
      | (simp only [lift,step_eq,bind_ok,wrap,wrap',cut,uncurry,p0,wsub,copy,isr])
  · simp only [ended,step_eq,bind_ok,uncurry]

/-- **All that `pruned` assumes holds here**: Bald leaves the first function out, and the second leads to its CIE at the new place. -/
theorem holds : ∃ new : Slice Std.U8, ∃ pad < 8, Tiles new.val 0 (moved pad rows keep.val 0) ∧ word new.val 24 = 24 := by
  have shape : v.val.map plain = rows := rfl
  have t : Tiles d.val 0 (v.val.map plain) := by rw [shape]; exact tiles
  obtain ⟨out,pack⟩ := packs
  obtain ⟨bytes_,-,-⟩ := pack_run (by decide) pack
  have content : out.val = cie ++ fde 56#u8 200#u8 := by rw [bytes_,shape,bytes]; rfl
  obtain ⟨g,grow⟩ := grows out (by rw [content]; rfl) (by rw [content]; decide)
  obtain ⟨pad,grown⟩ := grow_run (by rw [content]; decide) (by rw [content]; decide) (by have := UnwindPad.big; rw [content]; change 60 ≤ _; omega) grow
  have len : g.val.length = 56 := by
    have a := grown.length; have b := grown.few; have c := grown.whole
    have e : out.val.length = 52 := by rw [content]; rfl
    change pad < 8 at b; change g.val.length%8 = 0 at c
    omega
  have view : g.deref.val = g.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  obtain ⟨new,point⟩ := points g.deref (by rw [view]; exact len)
  obtain ⟨n,few,again,-,-,each_⟩ := pruned (last := 2) t (by change 84+8 < _; omega) rfl cies pack rfl (fun k after h => by
      match k, after with
      | k+3, _ => simp [keep] at h) rfl grow (by rw [view]) (by rw [view,len]; omega) (fun i low h => absurd h (by rw [view]; omega)) (fun _ _ _ _ _ _ _ _ _ => by rw [view]) point
  obtain ⟨-,m,c,j,y,hm,hy,isc,-,hc,-,back⟩ := each_ 2 ⟨52#usize,84#usize,false⟩ rfl rfl rfl
  obtain rfl : m = 20#usize := (Option.some.inj hm).symm
  refine ⟨new,n,few,again,?_⟩
  have first : j = 0 := by
    match j with
    | 0 => rfl
    | 1 => simp [v] at hy; subst hy; simp at isc
    | 2 => simp [v] at hy; subst hy; simp at isc
    | n+3 => simp [v] at hy
  subst first
  obtain rfl : c = 0#usize := (Option.some.inj hc).symm
  change 0+word new.val 24 = 24 at back
  omega

/-- An object with this section and the code of both functions behind it. -/
def object : MachoLink.ObjectFile := { (default : MachoLink.ObjectFile) with
  sections := #[{ (default : MachoLink.Section) with segment := "__TEXT", «name» := "__eh_frame", address := 0, size := 84, data := LinkBytes.bytes d.val },
    { (default : MachoLink.Section) with segment := "__TEXT", «name» := "__text", address := 128, size := 160 }] }


open MachoLink.Frames (State Common)
open MachoLink.Runtime.Frames (value leb)

def b : ByteArray := (object.sections[0]!).data
def empty : Std.HashMap Nat MachoLink.Fixup := {}
def unwrap {α : Type} [Inhabited α] (r : Except String α) : α := match r with | .ok x => x | .error _ => default
theorem got {α : Type} [Inhabited α] {r : Except String α} (h : r.toBool = true) : r = .ok (unwrap r) := by
  cases r <;> simp_all [unwrap,Except.toBool]

def contents : MachoLink.Runtime.Frames.Common := unwrap (MachoLink.Runtime.Frames.common b ⟨0,0,84⟩ 8 20)
theorem contents_ : MachoLink.Runtime.Frames.common b ⟨0,0,84⟩ 8 20 = .ok contents := got (by decide +kernel)

/-- After the CIE. -/
def one : State := { symbols := #[MachoLink.Frames.mark 0 0], commons := ({} : Std.HashMap Nat Common).insert 0 ⟨0,none,contents⟩ }

theorem common_ : State.common { symbols := #[] } object 0 0 20 = .ok one := by
  have plain_ : contents.personality = none := by decide +kernel
  unfold State.common
  change (Except.bind (MachoLink.Runtime.Frames.common b ⟨0,0,84⟩ 8 20) _) = _
  rw [contents_]
  simp only [Except.bind,plain_]
  with_unfolding_all rfl

theorem nothing (k : Nat) : empty[k]? = none := by simp [empty]
theorem nothing' (k : Nat) : empty.contains k = false := by simp [empty]

theorem distance_ (p w : Nat) : MachoLink.Frames.distance object (object.sections[0]!) empty p w = (do return MachoLink.Reloc.implicit object.arch 0 (.number w) (← CoreLink.field b p w)) := by
  unfold MachoLink.Frames.distance
  simp only [nothing]
  rfl

/-- What a pointer at `p` to `target` adds. -/
def pointed (x : State) (p target : Nat) : State :=
  { x with symbols := (x.symbols.push (MachoLink.Frames.mark 1 target)).push (MachoLink.Frames.mark 0 p), added := x.added.push ⟨p,⟨0,8,false,some (MachoLink.Target.symbol (x.symbols.push (MachoLink.Frames.mark 1 target)).size)⟩,MachoLink.Target.symbol (x.symbols.size),0⟩ }

theorem find_ (x : State) (t : Nat) (h : t = 128 ∨ t = 260) : x.find object (t : Int) = .ok (x.name 1 t) := by
  rcases h with rfl | rfl <;> with_unfolding_all rfl

theorem ok_ {α β : Type} {x : Except String α} {f : α → Except String β} {b : β} : (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := CoreLink.bind_ok

theorem go {α β : Type} {x : Except String α} {a : α} (h : x = .ok a) (f : α → Except String β) : (x >>= f) = f a := by rw [h]; rfl

def held (r : Except String Int) (n : Int) : Bool := match r with | .ok m => m == n | .error _ => false
theorem held_ {r : Except String Int} {n : Int} (h : held r n = true) : r = .ok n := by
  unfold held at h; split at h
  · next m => rw [eq_of_beq h]
  · cases h
theorem stored (p : Nat) (n : Int) (h : (p,n) = (28,100) ∨ (p,n) = (60,200)) : MachoLink.Frames.distance object (object.sections[0]!) empty p 8 = .ok n := by
  rw [distance_]
  rcases h with h | h <;> cases h <;> exact held_ (by decide +kernel)

theorem point_ (x : State) (p t : Nat) (hp : (p,t) = (28,128) ∨ (p,t) = (60,260)) : x.point object 0 empty p 16 = .ok (pointed x p t,x.symbols.size) := by
  unfold State.point
  have width_ : MachoLink.Runtime.Frames.width (16%16) = .ok 8 := rfl
  rcases hp with h | h <;> cases h
  · have at_ : x.find object (((object.sections[0]!).address : Int)+(28 : Nat)+100) = .ok (x.name 1 128) := find_ x 128 (.inl rfl)
    exact ok_.mpr ⟨8,width_,ok_.mpr ⟨(),rfl,ok_.mpr ⟨100,stored 28 100 (.inl rfl),ok_.mpr ⟨_,at_,rfl⟩⟩⟩⟩
  · have at_ : x.find object (((object.sections[0]!).address : Int)+(60 : Nat)+200) = .ok (x.name 1 260) := find_ x 260 (.inr rfl)
    exact ok_.mpr ⟨8,width_,ok_.mpr ⟨(),rfl,ok_.mpr ⟨200,stored 60 200 (.inr rfl),ok_.mpr ⟨_,at_,rfl⟩⟩⟩⟩

def heldNat (r : Except String Nat) (n : Nat) : Bool := match r with | .ok m => m == n | .error _ => false
theorem heldNat_ {r : Except String Nat} {n : Nat} (h : heldNat r n = true) : r = .ok n := by
  unfold heldNat at h; split at h
  · next m => rw [eq_of_beq h]
  · cases h
def heldPair (r : Except String (Nat × Nat)) (n : Nat × Nat) : Bool := match r with | .ok m => m == n | .error _ => false
theorem heldPair_ {r : Except String (Nat × Nat)} {n : Nat × Nat} (h : heldPair r n = true) : r = .ok n := by
  unfold heldPair at h; split at h
  · next m => rw [eq_of_beq h]
  · cases h

theorem frame_ (x : State) (known : x.commons[0]? = some ⟨0,none,contents⟩) (p t : Nat) (hp : (p,t) = (20,128) ∨ (p,t) = (52,260)) :
    ∃ y, x.frame object 0 empty p (p+32) = .ok y ∧ y.commons = x.commons ∧ y.records.size = x.records.size+1 := by
  have enc : contents.pointer = 16 ∧ contents.augmented = true ∧ contents.lsda = 255 := by decide +kernel
  obtain ⟨e1,e2,e3⟩ := enc
  have width_ : MachoLink.Runtime.Frames.width (contents.pointer%16) = .ok 8 := by rw [e1]; rfl
  have back : MachoLink.Frames.distance object (object.sections[0]!) empty (p+4) 4 = .ok (p+4 : Nat) := by
    rw [distance_]; rcases hp with h | h <;> cases h <;> exact held_ (by decide +kernel)
  have size_ : CoreLink.field (object.sections[0]!).data (p+8+8) 8 = .ok 8 := by rcases hp with h | h <;> cases h <;> exact heldNat_ (by decide +kernel)
  have letters : MachoLink.Runtime.Frames.leb (object.sections[0]!).data (p+32) (p+8+8+8) = .ok (0,p+25) := by rcases hp with h | h <;> cases h <;> exact heldPair_ (by decide +kernel)
  unfold State.frame
  have zero : (if ((p : Int)+4-((p+4 : Nat) : Int)) < 0 then none else x.commons[((p : Int)+4-((p+4 : Nat) : Int)).toNat]?) = some ⟨0,none,contents⟩ := by
    rw [show (p : Int)+4-((p+4 : Nat) : Int) = 0 by omega]; exact known
  have inside : ∀ s, (CoreLink.require true s : Except String Unit) = .ok () := fun _ => rfl
  have led : ∀ y : State, y.point object 0 empty (p+8) contents.pointer = .ok (pointed y (p+8) t,y.symbols.size) := fun y => by
    rw [e1]; exact point_ y (p+8) t (by rcases hp with h | h <;> cases h <;> simp)
  have short : (decide (p+8+8+8 ≤ p+32) && decide (p+25+0 ≤ p+32)) = true := by simp
  simp only [go back,zero,go width_,go (led _),nothing',Bool.not_false,go (inside _),go size_,e2,go letters,e3,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true,short]
  exact ⟨_,rfl,rfl,by simp [pointed,State.relate,State.name]⟩

def start : State := { symbols := #[] }
theorem looks : one.commons[0]? = some ⟨0,none,contents⟩ := by simp [one]

/-- **The Lean linker reads a CIE and two functions there.** -/
theorem read_both : ∃ y s, MachoLink.Frames.section_ object 0 start = .ok (y,s) ∧ y.records.size = 2 := by
  obtain ⟨y,ran1,same1,size1⟩ := frame_ one looks 20 128 (.inl rfl)
  obtain ⟨z,ran2,-,size2⟩ := frame_ y (by rw [same1]; exact looks) 52 260 (.inr rfl)
  have cuts : MachoLink.Read.frameCuts (object.sections[0]!).data = .ok [0,20,52] := by
    have h : (match MachoLink.Read.frameCuts (object.sections[0]!).data with | .ok l => l == [0,20,52] | _ => false) = true := by decide +kernel
    split at h
    · next l e => rw [e,eq_of_beq h]
    · cases h
  have f0 : CoreLink.field (object.sections[0]!).data 0 4 = .ok 16 := heldNat_ (by decide +kernel)
  have f4 : CoreLink.field (object.sections[0]!).data (0+4) 4 = .ok 0 := heldNat_ (by decide +kernel)
  have f20 : CoreLink.field (object.sections[0]!).data 20 4 = .ok 28 := heldNat_ (by decide +kernel)
  have f24 : CoreLink.field (object.sections[0]!).data (20+4) 4 = .ok 24 := heldNat_ (by decide +kernel)
  have f52 : CoreLink.field (object.sections[0]!).data 52 4 = .ok 28 := heldNat_ (by decide +kernel)
  have f56 : CoreLink.field (object.sections[0]!).data (52+4) 4 = .ok 56 := heldNat_ (by decide +kernel)
  have inside : ∀ s, (CoreLink.require true s : Except String Unit) = .ok () := fun _ => rfl
  have none_ : (Array.foldl (fun (m : Std.HashMap Nat MachoLink.Fixup) q => m.insert q.offset q) {} (object.sections[0]!).fixups) = empty := rfl
  have loop : (forIn [0,20,52] ({ start with commons := {}, added := #[] } : State) fun p s => do
      let size ← CoreLink.field (object.sections[0]!).data p 4
      if (size == 0) = true then pure (ForInStep.yield s) else do
        CoreLink.require (decide (4 < size) && decide (size < 4294967280)) (toString "unsupported size of the unwind record at " ++ toString p)
        let mark ← CoreLink.field (object.sections[0]!).data (p+4) 4
        if (!empty.contains (p+4) && mark == 0) = true then do
          let x ← s.common object 0 p (p+4+size)
          pure (ForInStep.yield x)
        else do
          let x ← s.frame object 0 empty p (p+4+size)
          pure (ForInStep.yield x)) = (.ok z : Except String State) := by
    have first : State.common { start with commons := {}, added := #[] } object 0 0 (0+4+16) = .ok one := common_
    have second : one.frame object 0 empty 20 (20+4+28) = .ok y := ran1
    have third : y.frame object 0 empty 52 (52+4+28) = .ok z := ran2
    simp only [nothing',List.forIn_cons]
    refine ok_.mpr ⟨.yield one,ok_.mpr ⟨16,f0,ok_.mpr ⟨(),rfl,ok_.mpr ⟨0,f4,ok_.mpr ⟨one,first,rfl⟩⟩⟩⟩,?_⟩
    refine ok_.mpr ⟨.yield y,ok_.mpr ⟨28,f20,ok_.mpr ⟨(),rfl,ok_.mpr ⟨24,f24,ok_.mpr ⟨y,second,rfl⟩⟩⟩⟩,?_⟩
    refine ok_.mpr ⟨.yield z,ok_.mpr ⟨28,f52,ok_.mpr ⟨(),rfl,ok_.mpr ⟨56,f56,ok_.mpr ⟨z,third,rfl⟩⟩⟩⟩,rfl⟩
  have size3 : z.records.size = 2 := by rw [size2,size1]; rfl
  unfold MachoLink.Frames.section_
  simp only [none_]
  refine ⟨z,_,ok_.mpr ⟨_,cuts,ok_.mpr ⟨z,loop,rfl⟩⟩,size3⟩

/-- **Bald finds the same records** as the Lean linker. -/
theorem read_alike : ∃ (y : State) (fixups : Std.HashMap Nat MachoLink.Fixup), y.records.size = 2 ∧ MachoLink.Frames.Records object 0 fixups 0 start [(0,20),(20,52),(52,84)] y := by
  obtain ⟨y,s,run,two⟩ := read_both
  obtain ⟨fixups,ps,read,rs,t,same,o,found_,is⟩ := UnwindAccepted.spans_read (d := d) run rfl
  obtain ⟨v',run',rows_⟩ := found
  rw [run'] at found_
  cases ParFold.same found_
  simp only at is
  have : ps = [(0,20),(20,52),(52,84)] := by rw [← same,← is,rows_]; rfl
  exact ⟨y,fixups,two,this ▸ read⟩

#print axioms holds
#print axioms read_alike
end UnwindPrunedExample
