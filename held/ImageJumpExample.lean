import ImageJumps
import ImageJumpCases

/-! An i386 image at 0x400000 with jumps for two imports. Its code is at address 0x1000 and at byte 1 of the file, and the jumps start four bytes later. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_image
open PeBytes (raw)
open RangeStores ImageJumps ImageJumpCases
namespace ImageJumpExample
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A value whose content doesn't matter. -/
syntax "blank" : tactic
macro_rules | `(tactic| blank) => `(tactic| first
  | exact none | exact "" | exact false | exact () | exact 0#u8 | exact 0#u16 | exact 0#u32 | exact 0#u64 | exact 0#usize | exact alloc.vec.Vec.new _
  | exact Slice.from [] (by simp) | exact ⟨[]⟩ | exact (0 : Nat) | (constructor! <;> blank))

def names : alloc.vec.Vec bstr.bstring.BString := ⟨.from [(7 : Nat),(9 : Nat)] (by simp; scalar_tac)⟩

def prepared : bald_pe_write_prepare.Prepared :=
  let p : bald_pe_write_prepare.Prepared := by blank
  {p with thunk_syms := names, thunk_base := 4#u64, thunk_size := 8#u64}

def text : bald_pe_write_plan.OutSec := ⟨none,alloc.vec.Vec.new _,0#u32,16#u64,18#u64,0x1000#u64,1#u64,true,none⟩
def addresses : bald_pe_image_layout.symbols.ImportAddresses := ⟨0x3000#u64,⟨[((9 : Nat),0x300c#u64),((7 : Nat),0x3008#u64)]⟩,⟨[]⟩,⟨[]⟩,alloc.vec.Vec.new _⟩
def file : Slice Std.U8 := .from (List.replicate 20 0xcc#u8) (by simp; scalar_tac)
def machine : jumps.Machine := .I386 0x400000#u64

theorem range_runs {len w : Std.Usize} {at_ : Std.U64} (what : Str) (room : at_.val+w.val ≤ len.val) :
    ∃ r, bald_pe_write_plan.output_range len at_ w what = ok (.Ok r) := by
  have cap : len.val ≤ Std.Usize.max := by scalar_tac
  obtain ⟨x,narrow,yes,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec at_)
  obtain ⟨k,rfl,isk⟩ := yes (by omega)
  have spec := Std.Usize.checked_add_bv_spec k w
  cases sum : Std.Usize.checked_add k w with
  | none => rw [sum] at spec; exact absurd spec (by scalar_tac)
  | some e =>
    rw [sum] at spec
    have ise : e.val = k.val+w.val := spec.2.1
    refine ⟨⟨k,e⟩,?_⟩
    unfold bald_pe_write_plan.output_range
    simp [narrow,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,sum,core.option.Option.Insts.AnyhowContextTNever.with_context]
    exact fun h => absurd h (by omega)

private theorem sum_runs {a b : Std.U64} (room : a.val+b.val < 2^64) : ∃ c, Std.U64.checked_add a b = some c ∧ c.val = a.val+b.val := by
  have spec := Std.U64.checked_add_bv_spec a b
  cases h : Std.U64.checked_add a b with
  | none => rw [h] at spec; exact absurd spec (by scalar_tac)
  | some c => rw [h] at spec; exact ⟨c,rfl,spec.2.1⟩

/-- An import finds its place if it has a slot. -/
theorem place_runs {n : Std.Usize} {who : Nat} {slot : Std.U64} (few : n.val < 2)
    (found : std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bstr.bstring.BString) bstr.bstring.BString.Insts.CoreCmpEq addresses.slots who = ok (some slot)) :
    ∃ j : Jump, jumps.place 20#usize machine n who prepared text addresses = ok (.Ok j) ∧ j.2.2 = slot := by
  have empty : prepared.thunk_offsets = alloc.vec.Vec.new _ := rfl
  obtain ⟨v,first,isv⟩ : ∃ v, bald_pe_write_prepare.Prepared.thunk_offset prepared n = ok (some v) ∧ v.val = n.val*8 := by
    unfold bald_pe_write_prepare.Prepared.thunk_offset
    have wide := PeParts.widen n
    have spec := Std.U64.checked_mul_bv_spec (UScalar.cast .U64 n) 8#u64
    cases h : Std.U64.checked_mul (UScalar.cast .U64 n) 8#u64 with
    | none => rw [h] at spec; exact absurd spec (by rw [wide]; scalar_tac)
    | some v =>
      rw [h] at spec
      refine ⟨v,?_,by rw [spec.2.1,wide]; rfl⟩
      have eight : prepared.thunk_size = 8#u64 := rfl
      simp [empty,core.slice.Slice.get,alloc.vec.Vec.deref,core.option.Option.copied,core.option.Option.or_else,
        bald_pe_write_prepare.Prepared.thunk_offset.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU64,
        bald_pe_write_prepare.Prepared.thunk_offset.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once,lift,eight,h]
  have b4 : prepared.thunk_base = 4#u64 := rfl
  obtain ⟨o,sum1,iso⟩ := sum_runs (a := 4#u64) (b := v) (by rw [isv]; change 4+_ < _; omega)
  obtain ⟨at_,sum2,isa⟩ := sum_runs (a := text.file_off) (b := o) (by rw [iso,isv]; change 1+(4+_) < _; omega)
  obtain ⟨e,sum3,ise⟩ := sum_runs (a := o) (b := core.convert.num.FromU64U8.from 6#u8) (by rw [iso,isv]; change 4+_+6 < _; omega)
  obtain ⟨r,ranged⟩ := range_runs (len := 20#usize) (w := core.convert.num.FromUsizeU8.from 6#u8) (at_ := at_)
    (toStr "import thunk") (by
      have six : (core.convert.num.FromUsizeU8.from 6#u8).val = 6 := by simp
      have all : (20#usize : Std.Usize).val = 20 := by simp
      rw [isa,iso,isv,six,all]; change 1+(4+n.val*8)+6 ≤ 20; omega)
  obtain ⟨place,sum4,isp⟩ := sum_runs (a := text.rva) (b := o) (by rw [iso,isv]; change 0x1000+(4+_) < _; omega)
  have inside : e ≤ text.size := by change e.val ≤ 18; rw [ise,iso,isv]; change 4+_+6 ≤ 18; omega
  refine ⟨(r,place,slot),?_,rfl⟩
  unfold jumps.place
  simp [first,core.option.Option.and_then,jumps.place.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64,
    jumps.place.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,b4,sum1,sum2,sum3,sum4,lift,machine,
    core.option.Option.Insts.AnyhowContextTNever.context,core.option.Option.Insts.AnyhowContextTNever.with_context,core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.is_some_and,jumps.place.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64Bool,jumps.place.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
    anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,ranged,found]
  exact fun no => absurd no (Nat.not_lt.mpr inside)

theorem put_runs {c : Slice Std.U8} {place slot : Std.U64} (room : 6 ≤ c.val.length) (small : 0x400000+slot.val < 2^32) :
    ∃ out, jumps.put c machine place slot = ok (.Ok true,out) := by
  obtain ⟨sum,added,wrap,is⟩ := Straight.plus64 0x400000#u64 slot (by change 0x400000+slot.val ≤ _; scalar_tac)
  have is : sum.val = 0x400000+slot.val := is
  obtain ⟨r,narrow,fits,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec sum)
  obtain ⟨v,rfl,_⟩ := fits (by scalar_tac)
  obtain ⟨c1,p1,a1⟩ := FastStore.put16 c 0#usize 9727#u16 (by change 0+2 ≤ _; omega)
  have len : c1.val.length = c.val.length := by
    have := congrArg List.length a1
    rwa [PeBytes.raw_length,PeStore.store_length (by rw [PeBytes.raw_length,PeLink.Tables.leBytes_length]; change 0+2 ≤ _; omega),PeBytes.raw_length] at this
  obtain ⟨c2,p2,_⟩ := FastStore.put32 c1 2#usize v (by change 2+4 ≤ _; omega)
  have wrote : bald_pe_write_image.bald_pe_fast_reloc.thunk.write_i386 c v = ok (.Ok (),c2) := by
    unfold bald_pe_write_image.bald_pe_fast_reloc.thunk.write_i386
    have enough : ¬ c.len < 6#usize := by change ¬ c.val.length < 6; omega
    simp only [enough,ite_false,putU16,putU32,p1,p2,bind_ok]
  refine ⟨c2,?_⟩
  unfold jumps.put
  simp [machine,added,wrap,lift,narrow,wrote,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]

def runs := jumps.write.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared5BStringResultTupleRangeUsizeU64U64Error
def closure : jumps.write.closure := (20#usize,machine,prepared,text,addresses)

theorem loop_runs (xs : List (bstr.bstring.BString × Nat)) : ∀ (i) (file : Slice Std.U8) (moves : alloc.vec.Vec (Std.U64 × Std.U16)), file.val.length = 20 →
    (i.f = closure ∧ ∃ k, i.iter.iter = ⟨names.deref,k⟩ ∧ i.iter.count.val = k ∧ xs = names.deref.val.zipIdx.drop k) →
    (∀ x ∈ xs, x.2 < 2 ∧ ∃ slot : Std.U64, 0x400000+slot.val < 2^32 ∧ std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bstr.bstring.BString)
      bstr.bstring.BString.Insts.CoreCmpEq addresses.slots x.1 = ok (some slot)) →
    moves.val.length+xs.length ≤ Std.Usize.max →
      ∃ new out, jumps.write_all_loop (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorEnumerate
        (core.iter.traits.iterator.IteratorSliceIter bstr.bstring.BString)) runs) i file machine moves = ok (.Ok new,out) := by
  induction xs with
  | nil =>
    intro i file moves _ ahead _ _
    obtain ⟨j,next⟩ := numbered_runs runs closure _ ahead
    dsimp only at next
    exact ⟨moves,file,loop_done (by unfold jumps.write_all_loop.body; dsimp only; rw [next,bind_ok]; rfl)⟩
  | cons x xs ih =>
    intro i file moves len ahead has room
    simp only [List.length_cons] at room
    obtain ⟨few,slot,low,found⟩ := has x (.head _)
    have cap : file.val.length ≤ Std.Usize.max := file.property
    obtain ⟨n0,isn⟩ : ∃ n : Std.Usize, n.val = x.2 := ⟨Std.Usize.ofNat x.2 (by scalar_tac),by simp⟩
    obtain ⟨j,placed,is⟩ := place_runs (n := n0) (who := x.1) (by omega) found
    obtain ⟨j',next,left_⟩ := numbered_runs runs closure _ ahead (.Ok j) (by
      intro n h
      obtain rfl : n = n0 := UScalar.eq_of_val_eq (h.trans isn.symm)
      change Std.bind (jumps.place 20#usize machine n x.1 prepared text addresses) (fun r => ok (r,closure)) = _
      rw [placed]; exact bind_ok _ _)
    dsimp only at next
    have at_ := place_ok placed
    obtain ⟨range,place,slot'⟩ := j
    have start : range.start.val = 5+8*x.2 := by
      have := at_.start; rw [isn] at this; simp only [offset] at this; rw [this]; change 1+(4+x.2*8) = _; omega
    have last : range.end.val = range.start.val+6 := at_.end_
    have where_ : place.val = 0x1004+8*x.2 := by
      have := at_.place; rw [isn] at this; simp only [offset] at this; rw [this]; change 0x1000+(4+x.2*8) = _; omega
    obtain rfl : slot' = slot := is
    obtain ⟨⟨a,back⟩,cut,_,wide,put⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec range file
      (by change range.start.val ≤ range.end.val; omega) (by change range.end.val ≤ file.val.length; omega))
    have wide : a.val.length = 6 := by have w : a.val.length = range.end.val-range.start.val := wide; omega
    obtain ⟨c,wrote⟩ := put_runs (c := a) (place := place) (slot := slot') (by omega) low
    obtain ⟨site,sum,wrap,_⟩ := Straight.plus64 place 2#u64 (by change place.val+2 ≤ _; scalar_tac)
    obtain ⟨grown,push,are⟩ := push_runs moves (site,bald_pe_write_plan.IMAGE_REL_BASED_HIGHLOW) (by omega)
    have step : jumps.write_all_loop.body (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorEnumerate
        (core.iter.traits.iterator.IteratorSliceIter bstr.bstring.BString)) runs) machine i file moves = ok (.cont (j',back c,grown)) := by
      unfold jumps.write_all_loop.body
      dsimp only
      rw [next]
      simp [core.result.Result.Insts.CoreOpsTry.branch,cut,wrote,sum,wrap,lift,push]
    obtain ⟨new,out,rest⟩ := ih j' (back c) grown (by rw [put]; simp [len]) left_ (fun y mem => has y (.tail _ mem)) (by rw [are]; simp; omega)
    exact ⟨new,out,(loop_cont step).trans rest⟩

/-- **Both jumps are written, through the slots of their names,** and both have a base relocation. -/
theorem both_written : ∃ new out, jumps.write file machine prepared text addresses = ok (.Ok new,out) ∧ sites new = [(0x1006,3),(0x100e,3)] ∧
    PeStore.part (raw out.val) 5 6 = FastThunks.jump ++ PeLink.Tables.leBytes 4 0x403008 ∧
    PeStore.part (raw out.val) 13 6 = FastThunks.jump ++ PeLink.Tables.leBytes 4 0x40300c := by
  have seven : std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bstr.bstring.BString) bstr.bstring.BString.Insts.CoreCmpEq addresses.slots
      (7 : Nat) = ok (some 0x3008#u64) := by
    simp only [addresses,std.collections.hash.map.HashMap.get,std.collections.hash.map.search]
    refine (bind_ok (9 : Nat) _).trans ((bind_ok ((7 : Nat) == 9) _).trans ?_)
    exact (bind_ok (7 : Nat) _).trans (bind_ok ((7 : Nat) == 7) _)
  have nine : std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bstr.bstring.BString) bstr.bstring.BString.Insts.CoreCmpEq addresses.slots
      (9 : Nat) = ok (some 0x300c#u64) := by
    simp only [addresses,std.collections.hash.map.HashMap.get,std.collections.hash.map.search]
    exact (bind_ok (9 : Nat) _).trans (bind_ok ((9 : Nat) == 9) _)
  have listed : names.deref.val.zipIdx = [((7 : Nat),0),((9 : Nat),1)] := by rw [PeBytes.viewed]; rfl
  have has : ∀ x ∈ names.deref.val.zipIdx, x.2 < 2 ∧ ∃ slot : Std.U64, 0x400000+slot.val < 2^32 ∧ std.collections.hash.map.HashMap.get
      (core.borrow.Borrow.Blanket bstr.bstring.BString) bstr.bstring.BString.Insts.CoreCmpEq addresses.slots x.1 = ok (some slot) := by
    rw [listed]
    intro x mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨by decide,_,by decide,seven⟩
    · exact ⟨by decide,_,by decide,nine⟩
  obtain ⟨new,out,run⟩ := loop_runs names.deref.val.zipIdx ⟨⟨⟨names.deref,0⟩,0#usize⟩,closure⟩ file (alloc.vec.Vec.new _) (by simp [file])
    ⟨rfl,0,rfl,rfl,rfl⟩ has (by rw [listed]; simp; scalar_tac)
  have long : Slice.len file = 20#usize := by apply UScalar.eq_of_val_eq; simp [file]
  have run : jumps.write file machine prepared text addresses = ok (.Ok new,out) := by
    unfold jumps.write
    rw [long]
    simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,
      core.iter.traits.iterator.Iterator.map.default,bind_ok]
    exact run
  obtain ⟨js,are,moved,wrote⟩ := jumps_written (by decide) (by
    intro base who slot is mem found
    cases is
    have mem : who = (7 : Nat) ∨ who = (9 : Nat) := by
      have : prepared.thunk_syms.val = [(7 : Nat),(9 : Nat)] := rfl
      rw [this] at mem; simpa using mem
    rcases mem with rfl | rfl
    · cases ok_inj (found.symm.trans seven); decide
    · cases ok_inj (found.symm.trans nine); decide) run
  have both : prepared.thunk_syms.val.zipIdx = [((7 : Nat),0),((9 : Nat),1)] := rfl
  rw [both] at are
  match js, are with
  | [a,b], .cons one (.cons two .nil) =>
  have pa : a.2.1.val = 0x1004 := one.place
  have pb : b.2.1.val = 0x100c := two.place
  have sa : a.1.start.val = 5 := one.start
  have sb : b.1.start.val = 13 := two.start
  have la : a.2.2 = 0x3008#u64 := (Option.some.inj (ok_inj (one.slot.symm.trans seven)))
  have lb : b.2.2 = 0x300c#u64 := (Option.some.inj (ok_inj (two.slot.symm.trans nine)))
  refine ⟨new,out,run,by rw [moved]; simp [moves,machine,pa,pb],?_,?_⟩ <;> rw [wrote.bytes] <;>
    simp only [List.map_cons,List.map_nil,part,sa,sb,pa,pb,la,lb] <;> decide

#print axioms both_written
end ImageJumpExample
