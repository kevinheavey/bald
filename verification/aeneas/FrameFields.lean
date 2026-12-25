import FrameRelocated
import FrameWriter

/-! What a record of `.eh_frame` holds when Bald has written it, for any number of relocations and all their types that x86-64 has there: the code address, and
for C++ the personality routine and the exception table. This holds for every kind of output. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
open LinkLayout FrameField
open FrameRender (Linked got put put_got outcome rows index_)
namespace FrameFields
variable {σ : Type} [Foreign σ] [Calls σ]
local notation "Kind" => _root_.bald_output_eh_reloc.EhReloc

/-- The effect of a relocation type of x86-64. -/
def kinds : Nat → Option Kind
  | 1 => some .Abs64
  | 2 | 4 => some .Pc32
  | 10 => some .Unsigned32
  | 11 => some .Abs32S
  | 12 => some .Abs16
  | 24 => some .Pc64
  | _ => none

/-- A kind as `bald-output-eh-record` has it. -/
def up : Kind → bald_output_eh_record.bald_output_eh_reloc.EhReloc
  | .Abs64 => .Abs64
  | .Pc64 => .Pc64
  | .Pc32 => .Pc32
  | .Unsigned32 => .Unsigned32
  | .Abs32S => .Abs32S
  | .Abs16 => .Abs16
  | _ => .Pc16

/-- `bald-output-eh-reloc` is translated on its own and for its callers. -/
structure Stored (σ : Type) [Foreign σ] [Calls σ] : Prop extends Linked σ where
  stored : ∀ t k, kinds t = some k → ∀ at_ s a p, bald_output_eh_record.bald_output_eh_reloc.EhReloc.store (σ := σ) (up k) at_ s a p false = do
    let r ← k.store at_ s a p false; ok (r.map got)

theorem kind_exact {t : Std.U32} {k : Kind} (known : kinds t.val = some k) (lld : Bool) :
    bald_output_eh_record.bald_output_eh_reloc.kind false .X86_64 t lld = ok (some (.Value (up k))) := by
  have is (c : Std.U32) (h : t.val = c.val) : t = c := UScalar.eq_of_val_eq h
  unfold kinds at known
  split at known <;> cases known <;> rename_i h
  · rw [is 1#u32 h]; rfl
  · rw [is 2#u32 h]; rfl
  · rw [is 4#u32 h]; rfl
  · rw [is 10#u32 h]; rfl
  · rw [is 11#u32 h]; rfl
  · rw [is 12#u32 h]; rfl
  · rw [is 24#u32 h]; rfl

/-- How many bytes a field has. -/
def width : Kind → Std.Usize
  | .Abs64 | .Pc64 => 8#usize
  | .Abs16 => 2#usize
  | _ => 4#usize

theorem formed {t : Nat} {k : Kind} (known : kinds t = some k) : ∃ g rel, form k = some (g,rel) ∧ FrameFieldStore.bytes g = (width k).val ∧
    bald_output_eh_record.bald_output_eh_reloc.EhReloc.width (up k) = ok (width k) := by
  unfold kinds at known
  split at known <;> cases known <;> exact ⟨_,_,rfl,rfl,rfl⟩

/-- The relocation `r` stores `symbol + addend` at `at_` in its record, as its type says. In position-independent output it is relative.
A symbol of a library has an address in the output, such as that of a PLT entry. -/
structure Names (f : Fields (σ := σ) false false) (r : bald_elf_abi.Rela) (k : Kind) (at_ : Std.Usize) (symbol : Std.U64) (addend : Std.I64) : Prop where
  kind : ∃ t, r.rtype = ok t ∧ kinds t.val = some k
  relative : f.context.layout.pic = true → k = .Pc32 ∨ k = .Pc64
  inside : r.r_offset.val = f.frag.in_off.val+at_.val ∧ at_.val+(width k).val ≤ f.len.val
  known : ∃ (n : Std.U32) (v : Std.U64) (flags : Std.U8) (file : bald_input_types.FileId), r.sym = ok n ∧
    bald_input_types.InputSectionId.impl.file f.frag.section = ok file ∧
    f.values.val[n.val]? = some v ∧ f.symbol_flags.val[n.val]? = some flags ∧ bald_input_types.SymbolValue.get v flags = ok (some v) ∧
    (v = 0#u64 → EhLayout.imported (σ := σ) f.context.layout f.obj ⟨file,n⟩ = ok false) ∧
    EhLayout.section_target (σ := σ) f.context.layout f.obj ⟨file,n⟩ v r.r_addend = ok (.Ok (symbol,addend))

/-- GNU ld leaves no relative field to the loader. -/
theorem settled {l : EhLayout (σ := σ)} {o : bald_input_types.ObjectFile} (machine : o.e_machine = 62#u16) (y : bald_input_types.InputSymbolId) (v : Std.U64)
    {r : bald_elf_abi.Rela} {t : Std.U32} (kind : r.rtype = ok t) (not : t ≠ 1#u32) : dynamic l o y v r = ok false := by
  have no : bald_eh_frame_policy.absolute_cfi 62#u16 t = ok false := by
    have : bald_eh_frame_policy.absolute_cfi 62#u16 t = ok (decide (t = 1#u32)) := by with_unfolding_all rfl
    rw [this,decide_eq_false not]
  unfold dynamic
  simp only [kind,bind_ok,machine,no,Bool.false_eq_true,ite_false]

/-- The address of a field. -/
def spot (f : Fields (σ := σ) false false) (at_ : Std.Usize) : Std.U64 := core.num.U64.wrapping_add f.frag_addr (UScalar.cast .U64 at_)

/-- What `Fields.value` does with a field. -/
theorem value_exact {f : Fields (σ := σ) false false} (plain : FrameRender.Plain f) {r : bald_elf_abi.Rela} {k : Kind} {t n : Std.U32}
    {v symbol : Std.U64} {flags : Std.U8} {file : bald_input_types.FileId} {addend : Std.I64} (at_ : Std.Usize) (out : Slice Std.U8)
    (kind : r.rtype = ok t) (known : kinds t.val = some k) (relative : f.context.layout.pic = true → k = .Pc32 ∨ k = .Pc64)
    (val : f.values.val[n.val]? = some v) (flag : f.symbol_flags.val[n.val]? = some flags) (get : bald_input_types.SymbolValue.get v flags = ok (some v))
    (import_ : v = 0#u64 → EhLayout.imported (σ := σ) f.context.layout f.obj ⟨file,n⟩ = ok false)
    (target : EhLayout.section_target (σ := σ) f.context.layout f.obj ⟨file,n⟩ v r.r_addend = ok (.Ok (symbol,addend))) :
    f.value (up k) at_ ⟨file,n⟩ r out =
      (bald_output_eh_record.bald_output_eh_reloc.EhReloc.store (σ := σ) (up k) at_ symbol addend (spot f at_) false >>=
        fun s => match s with
          | some s => ok (.Ok s)
          | none => bald_eh_frame_policy.errors.range_error (σ := σ) f.context.layout.arch f.obj r >>= fun e => ok (.Err (.Failed e))) := by
  have cast : (UScalar.cast .Usize n : Std.Usize).val = n.val := UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)
  cases pic : f.context.layout.pic with
  | true =>
    have no : dynamic (σ := σ) f.context.layout f.obj ⟨file,n⟩ v r = ok false := settled plain.machine _ _ kind (by
      rintro rfl
      cases known
      rcases relative pic with h | h <;> cases h)
    unfold Fields.value spot
    rcases relative pic with rfl | rfl <;>
      simp only [up,Fields.converted,Fields.moved,plain.copied,no,pic,plain.arch,bald_input_types.SymbolId.index,bind_ok,index_ val cast,index_ flag cast,get,target,
        core.option.Option.is_none,bald_output_eh_reloc.EhReloc.absolute,core.result.Result.Insts.CoreOpsTry.branch,lift,ite_false,ite_true,Bool.false_eq_true,uncurry_apply_pair] <;>
      cases f.context.layout.lld <;> by_cases zero : v = 0#u64 <;>
      first
      | simp only [zero,import_ zero,ite_true,ite_false,Bool.false_eq_true,Option.isNone_none,bind_ok]
      | simp only [zero,ite_true,ite_false,Bool.false_eq_true,Option.isNone_none]
    all_goals
      (refine congrArg (Std.bind _) (funext fun o => ?_)
       cases o with
       | none => simp only [core.convert.IntoFrom.into,Halt.Insts.CoreConvertFromError.from,bind_ok]; rfl
       | some s => rfl)
  | false =>
    unfold Fields.value spot
    unfold kinds at known
    split at known <;> cases known <;>
      simp only [up,Fields.converted,Fields.moved,plain.copied,pic,plain.arch,bald_input_types.SymbolId.index,bind_ok,index_ val cast,index_ flag cast,get,target,
        core.option.Option.is_none,core.result.Result.Insts.CoreOpsTry.branch,lift,ite_false,Bool.false_eq_true,uncurry_apply_pair] <;>
      cases f.context.layout.lld <;> by_cases zero : v = 0#u64 <;>
      first
      | simp only [zero,import_ zero,ite_true,ite_false,Bool.false_eq_true,Option.isNone_none,bind_ok]
      | simp only [zero,ite_true,ite_false,Bool.false_eq_true,Option.isNone_none]
    all_goals
      (refine congrArg (Std.bind _) (funext fun o => ?_)
       cases o with
       | none => simp only [core.convert.IntoFrom.into,Halt.Insts.CoreConvertFromError.from,bind_ok]; rfl
       | some s => rfl)

/-- One relocation stores the bits of its field, at its place. -/
theorem field_exact {k : Kind} {g : Form} {rel : Bool} (known : form k = some (g,rel)) (at_ : Std.Usize) (symbol : Std.U64) (addend : Std.I64) (place : Std.U64) :
    ∃ r, k.store at_ symbol addend place false = ok r ∧ ∀ s, r = some s → g.admit (expression rel symbol addend place) ∧
      (∀ n, at_.val+FrameFieldStore.bytes g ≤ n → FrameStores.Inside n (FrameFieldStore.same s)) ∧ FrameRelocated.Plain (FrameFieldStore.same s) ∧
      ∃ v : List Std.U8, FrameRelocated.field false (FrameFieldStore.same s) = some (at_.val,v) ∧ v.length = FrameFieldStore.bytes g ∧
        Stub.unsigned v = g.bits (expression rel symbol addend place) := by
  obtain ⟨r,run,none_,some_⟩ := FrameFieldStore.store_exact k g rel known at_ symbol addend place
  refine ⟨r,run,?_⟩
  rintro s rfl
  have good : g.admit (expression rel symbol addend place) := by
    by_contra no
    cases none_.mpr fun h => no h.1
  obtain ⟨inside,v,len,value,puts⟩ := some_ s rfl
  refine ⟨good,inside,?_⟩
  -- The bytes that a store writes into zeros of the right length are those of its field.
  have own : FrameRelocated.Plain (FrameFieldStore.same s) ∧ ∃ w : List Std.U8, FrameRelocated.field false (FrameFieldStore.same s) = some (at_.val,w) ∧
      w.length = FrameFieldStore.bytes g := by
    obtain ⟨o,ran,_⟩ := agrees k g rel known symbol addend place
    cases k <;> simp only [form,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at known <;> obtain ⟨rfl,rfl⟩ := known <;>
      simp only [_root_.bald_output_eh_reloc.EhReloc.store,ran,bind_ok] at run <;>
      cases o <;> simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,lift,ok.injEq,Option.some.injEq,reduceCtorEq] at run <;>
      subst run <;>
      exact ⟨trivial,_,rfl,by simp [FrameStores.half,FrameStores.word,FrameStores.long,FrameFieldStore.bytes]⟩
  obtain ⟨plain,w,field,size⟩ := own
  refine ⟨plain,w,field,size,?_⟩
  have room : at_.val+FrameFieldStore.bytes g ≤ (List.replicate (at_.val+FrameFieldStore.bytes g) (0#u8 : Std.U8)).length := by simp
  have same : w = v := by
    refine List.ext_getElem? fun i => ?_
    by_cases lt : i < w.length
    · have a := FrameRelocated.put_own (be := false) plain (inside _ room) field lt
      rw [puts] at a
      rw [← a]
      simp only [List.setSlice!,List.getElem?_append,List.getElem?_take,List.getElem?_drop,List.length_append,List.length_take]
      grind
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  rw [same]; exact value

/-- What the rows of a record store: nothing, or a value at a place. -/
abbrev Plan := Nat → Option (Kind × Std.Usize × Std.U64 × Std.I64)

open Classical in
noncomputable def made (f : Fields (σ := σ) false false) (what : Plan) (i : Nat) : _root_.bald_eh_frame_runs.stores.Store :=
  match what i with
  | none => .Nothing
  | some (k,at_,s,a) => if h : ∃ x, k.store at_ s a (spot f at_) false = ok (some x) then FrameFieldStore.same h.choose else .Nothing

/-- The rows up to `last` do what the plan says. -/
def Follows (f : Fields (σ := σ) false false) (last : Nat) (what : Plan) : Prop :=
  ∀ i : Std.Usize, i.val < last → ∃ r, f.relas.at i = ok r ∧ match what i.val with
    | none => r.rtype = ok 0#u32
    | some (k,at_,s,a) => Names f r k at_ s a

abbrev Rows := FrameRender.rows (Stores.Insts.Bald_eh_frame_runsStoresRelocateHalt (σ := σ) false false)

/-- The first `n` rows have a value that fits. -/
def Fits (f : Fields (σ := σ) false false) (what : Plan) (n : Nat) : Prop :=
  ∀ j < n, ∀ k at_ s a, what j = some (k,at_,s,a) → ∃ x, k.store at_ s a (spot f at_) false = ok (some x)

omit [Calls σ] in
theorem Fits.next {f : Fields (σ := σ) false false} {what : Plan} {n : Nat} (h : Fits f what n)
    (more : ∀ k at_ s a, what n = some (k,at_,s,a) → ∃ x, k.store at_ s a (spot f at_) false = ok (some x)) : Fits f what (n+1) := by
  intro j lt k at_ s a is
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
  · exact h j lt k at_ s a is
  · exact more k at_ s a is

theorem gives (linked : Stored σ) {f : Fields (σ := σ) false false} (plain : FrameRender.Plain f) {last : Nat} {what : Plan} (follows : Follows f last what)
    (room : f.len.val+8 < 2^64) :
    FrameStores.Gives (Rows (σ := σ)) (fun i w => FrameRender.Cached f w ∧ Fits f what i) (fun i _ => made f what i) last f.len.val (fun e => ∃ x, e = .Failed x) := by
  intro i w out lt cached len
  obtain ⟨r,at_,is⟩ := follows i lt
  obtain ⟨f',c,o⟩ := w
  obtain ⟨⟨same,cache⟩,fit⟩ := cached
  have same : f' = f := same
  subst f'
  cases plan : what i.val with
  | none =>
    simp only [plan] at is
    refine ⟨.Ok .Nothing,⟨f,c,o⟩,?_,(fun _ h => by cases h),fun s h => ?_⟩
    · simp only [Rows,rows,Stores.Insts.Bald_eh_frame_runsStoresRelocateHalt.store,at_,is,bind_ok,ite_true,outcome,put,uncurry_apply_pair]
    · cases h; exact ⟨by simp only [made,plan],trivial,⟨rfl,cache⟩,fit.next fun k p s a h => by rw [plan] at h; cases h⟩
  | some row =>
    obtain ⟨k,p,symbol,addend⟩ := row
    simp only [plan] at is
    obtain ⟨⟨t,kind,known⟩,relative,⟨offset,fits⟩,n,v,flags,file,sym,fileIs,val,flag,get,import_,target⟩ := is
    obtain ⟨g,rel,isForm,size,wide⟩ := formed known
    have zero : t ≠ 0#u32 := by rintro rfl; cases known
    have start : (core.convert.num.FromU64U32.from f.frag.in_off).val = f.frag.in_off.val := by simp
    have small : (width k).val ≤ 8 := by unfold width; split <;> decide
    have big : 0 < (width k).val := by unfold width; split <;> decide
    obtain ⟨o',found,all⟩ := FrameFieldStore.position_exact r.r_offset (core.convert.num.FromU64U32.from f.frag.in_off) (width k) f.len
      (by rw [offset,start]; omega) (by omega)
    obtain rfl : o' = some p := (all p).mpr ⟨by rw [offset,start],fits⟩
    have cast : (UScalar.cast .Usize n : Std.Usize).val = n.val := UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)
    have low : ¬(UScalar.cast .Usize n : Std.Usize) ≥ Slice.len f.values := by
      have := (List.getElem?_eq_some_iff.mp val).1
      have len : (Slice.len f.values).val = f.values.val.length := by simp
      simp only [ge_iff_le,UScalar.le_equiv,cast,len]; omega
    have value := value_exact plain (r := r) p out kind known relative val flag get import_ target
    have step : (if (c != t) = true then (do let o1 ← bald_output_eh_record.bald_output_eh_reloc.kind false .X86_64 t f.context.layout.lld; ok (t,o1)) else ok (c,o)) =
        ok (t,some (.Value (up k))) := by
      by_cases same : c = t
      · subst same
        rcases cache with zero' | cache
        · exact absurd zero' zero
        · simp only [kind_exact known,ok.injEq] at cache
          subst cache
          simp
      · simp only [bne_iff_ne,ne_eq,same,not_false_eq_true,ite_true,kind_exact known,bind_ok]
    obtain ⟨res,stores,holds⟩ := field_exact isForm p symbol addend (spot f p)
    have run : Stores.Insts.Bald_eh_frame_runsStoresRelocateHalt.store ⟨f,c,o⟩ i out =
        (match res with
          | some s => ok (.Ok (got s),⟨f,t,some (.Value (up k))⟩)
          | none => bald_eh_frame_policy.errors.range_error (σ := σ) f.context.layout.arch f.obj r >>= fun e => ok (.Err (.Failed e),⟨f,t,some (.Value (up k))⟩)) := by
      unfold Stores.Insts.Bald_eh_frame_runsStoresRelocateHalt.store
      simp only [at_,kind,bind_ok,plain.arch,lift,zero,ite_false]
      simp only [step,bind_ok,uncurry_apply_pair,bald_output_eh_reloc.Field.width,wide,linked.position,found,sym,fileIs,
        bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,bald_input_types.SymbolId.index,low,ite_false,value,linked.stored _ _ known,stores]
      cases res with
      | none =>
        simp only [Option.map_none,bind_tc_ok,plain.arch]
        exact (bind_assoc_eq _ _ _).trans (congrArg (Std.bind _) (funext fun _ => bind_ok _ _))
      | some s =>
        simp only [Option.map_some,bind_tc_ok]
        exact bind_ok _ _
    have again : FrameRender.Cached f ⟨f,t,some (.Value (up k))⟩ := ⟨rfl,.inr (by simpa only using kind_exact known _)⟩
    cases res with
    | none =>
      obtain ⟨e,far⟩ := linked.far f.context.layout.arch f.obj r
      refine ⟨.Err (.Failed e),⟨f,t,some (.Value (up k))⟩,?_,fun x h => ⟨e,by cases h; rfl⟩,fun s h => by cases h⟩
      simp only [far,bind_tc_ok] at run
      simp only [Rows,rows,run,bind_ok,outcome,uncurry_apply_pair]
    | some s =>
      refine ⟨.Ok (put (got s)),⟨f,t,some (.Value (up k))⟩,?_,(fun _ h => by cases h),fun s' h => ?_⟩
      · simp only [Rows,rows,run,bind_ok,outcome,uncurry_apply_pair]
      · cases h
        have there : ∃ x, k.store p symbol addend (spot f p) false = ok (some x) := ⟨s,stores⟩
        have same : there.choose = s := by
          have := stores.symm.trans there.choose_spec
          simpa using this.symm
        refine ⟨?_,?_,again,fit.next fun k' p' s' a' h => by rw [plan] at h; cases h; exact there⟩
        · simp only [made,plan]
          rw [dite_eq_left there,same,put_got]
        · rw [put_got]
          exact (holds s rfl).2.1 _ (by rw [size]; exact fits)

/-- The record `out`, which came from `raw` and lies where `f` says, holds what the plan says: each field its value, and everything else is as in `raw`. -/
structure Holds (f : Fields (σ := σ) false false) (last : Nat) (what : Plan) (raw out : List Std.U8) : Prop where
  length : out.length = raw.length
  field : ∀ i < last, ∀ k at_ s a, what i = some (k,at_,s,a) → ∃ g rel, form k = some (g,rel) ∧ g.admit (expression rel s a (spot f at_)) ∧
    Stub.unsigned ((out.drop at_.val).take (width k).val) = g.bits (expression rel s a (spot f at_))
  other : ∀ q, (∀ i < last, ∀ k at_ s a, what i = some (k,at_,s,a) → ¬(at_.val ≤ q ∧ q < at_.val+(width k).val)) → out[q]? = raw[q]?

/-- No two rows store at the same place. -/
def Apart (last : Nat) (what : Plan) : Prop :=
  ∀ i j, i < j → j < last → ∀ k at_ s a k' at' s' a', what i = some (k,at_,s,a) → what j = some (k',at',s',a') →
    at_.val+(width k).val ≤ at'.val ∨ at'.val+(width k').val ≤ at_.val

/-- **A record holds its input's bytes, with the value of each relocation in its field.** -/
theorem relocated (linked : Stored σ) {f : Fields (σ := σ) false false} (plain : FrameRender.Plain f) {last : Std.Usize} {what : Plan}
    (follows : Follows f last.val what) (apart : Apart last.val what) {raw : Slice Std.U8} (size : raw.val.length = f.len.val) (room : f.len.val+8 < 2^64)
    (w : Stores (σ := σ) false false) (cached : FrameRender.Cached f w) (out : Slice Std.U8) (len : out.val.length = raw.val.length) :
    ∃ q w' out', _root_.bald_eh_frame_runs.stores.relocate false (Rows (σ := σ)) w 0#usize last raw none out = ok (q,w',out') ∧
      out'.val.length = raw.val.length ∧ (∀ e, q = .Err e → ∃ x, e = .Failed x) ∧
      (q = .Ok () → FrameRender.Cached f w' ∧ Holds f last.val what raw.val out'.val) := by
  have gives := gives linked plain follows room
  rw [← size] at gives
  obtain ⟨q,w',out',run,len',bad,good⟩ := FrameStores.relocate_exact false 0#usize last raw out none len (fun _ h => by cases h) (Nat.zero_le _) gives w ⟨cached,fun j lt => absurd lt (Nat.not_lt_zero _)⟩
  refine ⟨q,w',out',run,len',bad,fun h => ?_⟩
  obtain ⟨⟨cached',fit⟩,is⟩ := good h
  simp only [FrameStores.start,show (0#usize : Std.Usize).val = 0 from rfl,Nat.sub_zero] at is
  -- What each row stored.
  have each : ∀ i < last.val, ∀ k at_ s a, what i = some (k,at_,s,a) → ∃ g rel, form k = some (g,rel) ∧ g.admit (expression rel s a (spot f at_)) ∧
      FrameStores.Inside raw.val.length (made f what i) ∧ FrameRelocated.Plain (made f what i) ∧ ∃ v : List Std.U8,
        FrameRelocated.field false (made f what i) = some (at_.val,v) ∧ v.length = (width k).val ∧ Stub.unsigned v = g.bits (expression rel s a (spot f at_)) ∧
        at_.val+(width k).val ≤ raw.val.length := by
    intro i lt k at_ s a plan
    obtain ⟨x,stored⟩ := fit i lt k at_ s a plan
    have there : ∃ x, k.store at_ s a (spot f at_) false = ok (some x) := ⟨x,stored⟩
    have isMade : made f what i = FrameFieldStore.same x := by
      simp only [made,plan]
      rw [dite_eq_left there]
      have := stored.symm.trans there.choose_spec
      exact congrArg _ (by simpa using this.symm)
    obtain ⟨r,_,names⟩ := follows ⟨BitVec.ofNat _ i⟩ (by
      change i % _ < _
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) lt)
    have same : (⟨BitVec.ofNat _ i⟩ : Std.Usize).val = i := Nat.mod_eq_of_lt (Nat.lt_trans lt last.hBounds)
    rw [same,plan] at names
    obtain ⟨⟨t,_,known⟩,_,⟨_,fits⟩,_⟩ := names
    obtain ⟨g,rel,isForm,wide,_⟩ := formed known
    obtain ⟨res,ran,holds⟩ := field_exact isForm at_ s a (spot f at_)
    obtain rfl : res = some x := by rw [stored] at ran; simpa using ran.symm
    obtain ⟨admits,inside,plain_,v,field,len_,value⟩ := holds x rfl
    rw [isMade]
    exact ⟨g,rel,isForm,admits,inside _ (by rw [wide,size]; exact fits),plain_,v,field,by rw [len_,wide],value,by rw [size]; exact fits⟩
  have quiet : ∀ i, what i = none → made f what i = .Nothing := fun i h => by simp only [made,h]
  have plains : ∀ i < last.val, FrameRelocated.Plain (made f what i) ∧ FrameStores.Inside raw.val.length (made f what i) := by
    intro i lt
    cases plan : what i with
    | none => rw [quiet i plan]; exact ⟨trivial,trivial⟩
    | some row =>
      obtain ⟨g,rel,_,_,inside,plain_,_⟩ := each i lt _ _ _ _ plan
      exact ⟨plain_,inside⟩
  have covers : ∀ i < last.val, ∀ q, FrameRelocated.Covers false (made f what i) q → ∃ k at_ s a, what i = some (k,at_,s,a) ∧ at_.val ≤ q ∧ q < at_.val+(width k).val := by
    intro i lt q c
    cases plan : what i with
    | none => rw [quiet i plan] at c; obtain ⟨_,h,_⟩ := c; cases h
    | some row =>
      obtain ⟨g,rel,_,_,_,_,v,field,len_,_⟩ := each i lt _ _ _ _ plan
      obtain ⟨_,h,low,high⟩ := c
      rw [field] at h
      cases h
      exact ⟨_,_,_,_,rfl,low,by rw [← len_]; exact high⟩
  refine ⟨cached',len',fun i lt k at_ s a plan => ?_,fun q free => ?_⟩
  · obtain ⟨g,rel,isForm,admits,inside,plain_,v,field,len_,value,end_⟩ := each i lt k at_ s a plan
    refine ⟨g,rel,isForm,admits,?_⟩
    have holds := FrameRelocated.fields (be := false) (store := fun i _ => made f what i) (s := made f what) last.val 0 raw.val
      (fun j o _ b => ⟨rfl,plains j (by omega)⟩) (fun j l q _ lt' b c c' => by
        obtain ⟨k1,a1,s1,d1,p1,l1,h1⟩ := covers j (by omega) q c
        obtain ⟨k2,a2,s2,d2,p2,l2,h2⟩ := covers l (by omega) q c'
        have := apart j l lt' (by omega) _ _ _ _ _ _ _ _ p1 p2
        omega) i (Nat.zero_le _) (by omega) _ field
    rw [← is] at holds
    rw [show (out'.val.drop at_.val).take (width k).val = v from ?_]
    · exact value
    · refine List.ext_getElem? fun n => ?_
      by_cases lt' : n < v.length
      · rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop]
        exact holds n lt'
      · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
  · rw [is]
    exact FrameRelocated.others (be := false) (store := fun i _ => made f what i) (s := made f what) last.val 0 raw.val
      (fun j o _ b => ⟨rfl,(plains j (by omega)).1⟩) q fun j _ b c => by
        obtain ⟨k,at_,s,a,plan,low,high⟩ := covers j (by omega) q c
        exact free j (by omega) k at_ s a plan ⟨low,high⟩

#print axioms value_exact
#print axioms gives
#print axioms relocated
end FrameFields
