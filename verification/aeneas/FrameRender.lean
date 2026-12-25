import OutputEhRecord
import FrameFieldStore
import FrameFill
import FrameCursor
import FramePc

/-! The renderer of `.eh_frame` records in `bald-output-eh-record`: which bytes a run of records gets in an x86-64 link. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
namespace FrameRender
variable {σ : Type} [Foreign σ] [Calls σ]

/-- `bald-eh-frame-runs` is translated on its own and for its callers. -/
def put : bald_output_eh_record.bald_eh_frame_runs.stores.Store → _root_.bald_eh_frame_runs.stores.Store
  | .Nothing => .Nothing
  | .Byte a v => .Byte a v
  | .Half a v => .Half a v
  | .Word a v => .Word a v
  | .Long a v => .Long a v
  | .Pointer e v => .Pointer e v

def got : _root_.bald_output_eh_reloc.bald_eh_frame_runs.stores.Store → bald_output_eh_record.bald_eh_frame_runs.stores.Store
  | .Nothing => .Nothing
  | .Byte a v => .Byte a v
  | .Half a v => .Half a v
  | .Word a v => .Word a v
  | .Long a v => .Long a v
  | .Pointer e v => .Pointer e v

theorem put_got (s : _root_.bald_output_eh_reloc.bald_eh_frame_runs.stores.Store) : put (got s) = FrameFieldStore.same s := by cases s <;> rfl

def outcome {A B E : Type} (f : A → B) : core.result.Result A E → core.result.Result B E
  | .Ok a => .Ok (f a)
  | .Err e => .Err e

def rows {R E : Type} (i : bald_output_eh_record.bald_eh_frame_runs.stores.Relocate R E) : _root_.bald_eh_frame_runs.stores.Relocate R E :=
  ⟨fun w k out => do let (r,w') ← i.store w k out; ok (outcome put r,w')⟩

/-- The same table of offsets for the two translations. -/
def table {O : Type} (i : bald_output_eh_record.bald_eh_frame_runs.relocs.Offsets O) : _root_.bald_eh_frame_runs.relocs.Offsets O := ⟨i.count,i.offset⟩

def fault {E : Type} : core.result.Result Unit (_root_.bald_eh_frame_runs.Fault E) → core.result.Result Unit (bald_output_eh_record.bald_eh_frame_runs.Fault E)
  | .Ok a => .Ok a
  | .Err .Before => .Err .Before
  | .Err .Beyond => .Err .Beyond
  | .Err (.Render e) => .Err (.Render e)

/-- The functions of other crates that store a field are the shipped ones, and those that make an error message return. -/
structure Linked (σ : Type) [Foreign σ] [Calls σ] : Prop where
  relocate : ∀ {R E : Type} (be : Bool) (i : bald_output_eh_record.bald_eh_frame_runs.stores.Relocate R E) (w : R) first last input encoding out,
    bald_output_eh_record.bald_eh_frame_runs.stores.relocate (σ := σ) be i w first last input encoding out =
      _root_.bald_eh_frame_runs.stores.relocate be (rows i) w first last input encoding out
  link : ∀ be out back, bald_output_eh_record.bald_eh_frame_runs.stores.link (σ := σ) be out back = _root_.bald_eh_frame_runs.stores.link be out back
  take : ∀ {O : Type} (i : bald_output_eh_record.bald_eh_frame_runs.relocs.Offsets O) c rows start stop,
    bald_output_eh_record.bald_eh_frame_runs.relocs.Cursor.take (σ := σ) i c rows start stop = do
      let (p,c') ← _root_.bald_eh_frame_runs.relocs.Cursor.take (table i) ⟨c.next,c.end⟩ rows start stop; ok (p,⟨c'.next,c'.end⟩)
  position : ∀ a b c d, bald_output_eh_record.bald_output_eh_reloc.position (σ := σ) a b c d = _root_.bald_output_eh_reloc.position a b c d
  store : ∀ at_ s a p, bald_output_eh_record.bald_output_eh_reloc.EhReloc.store (σ := σ) .Pc32 at_ s a p false = do
    let r ← _root_.bald_output_eh_reloc.EhReloc.Pc32.store at_ s a p false; ok (r.map got)
  cie_pointer : ∀ a b, bald_output_eh_record.bald_output_eh_reloc.cie_pointer (σ := σ) a b = _root_.bald_output_eh_reloc.cie_pointer a b
  decode : ∀ s e a w b, bald_output_eh_record.bald_eh_frame_pc_begin.decode_pc_begin_in (σ := σ) s e a w b =
    _root_.bald_eh_frame_pc_begin.decode_pc_begin_in s e a w b
  fill : ∀ {R W E : Type} clear (r : bald_output_eh_record.bald_eh_frame_runs.Records R) (i : bald_output_eh_record.bald_eh_frame_runs.Render W E) records w
    first last base out, bald_output_eh_record.bald_eh_frame_runs.fill (σ := σ) clear r i records w first last base out = do
      let (q,w',out') ← _root_.bald_eh_frame_runs.fill clear ⟨r.count,r.span⟩ ⟨i.render,i.clear⟩ records w first last base out; ok (fault q,w',out')
  arc : ∀ {T : Type} (A : Type) (x : bald_output_eh_record.alloc.rcs.arc.Arc T),
    bald_output_eh_record.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref (σ := σ) A x = ok x
  far : ∀ a o r, ∃ e, bald_eh_frame_policy.errors.range_error (σ := σ) a o r = ok e

/-- A field of an x86-64 link: no record with other bytes than its input. -/
structure Plain {BE E : Bool} (f : Fields (σ := σ) BE E) : Prop where
  arch : f.context.layout.arch = .X86_64
  machine : f.obj.e_machine = 62#u16
  copied : f.rewrite = none

/-- The one relocation of an FDE that stores something, `R_X86_64_PC32` at its code address, names a symbol whose value with the addend is
`symbol + addend`. -/
structure Names {BE E : Bool} (f : Fields (σ := σ) BE E) (r : bald_elf_abi.Rela) (symbol : Std.U64) (addend : Std.I64) : Prop where
  kind : r.rtype = ok 2#u32
  at_ : r.r_offset.val = f.frag.in_off.val+8
  known : ∃ (n : Std.U32) (v : Std.U64) (flags : Std.U8) (file : bald_input_types.FileId), r.sym = ok n ∧
    bald_input_types.InputSectionId.impl.file f.frag.section = ok file ∧
    f.values.val[n.val]? = some v ∧ f.symbol_flags.val[n.val]? = some flags ∧ bald_input_types.SymbolValue.get v flags = ok (some v) ∧
    EhLayout.imported (σ := σ) f.context.layout f.obj ⟨file,n⟩ = ok false ∧
    EhLayout.section_target (σ := σ) f.context.layout f.obj ⟨file,n⟩ v r.r_addend = ok (.Ok (symbol,addend))

theorem index_ {T : Type} {s : Slice T} {i : Std.Usize} {n : Nat} {x : T} (h : s.val[n]? = some x) (is : i.val = n) : Slice.index_usize s i = ok x := by
  subst is
  simp only [Slice.index_usize]
  rw [show s[i]? = some x from h]

/-- GNU ld leaves no PC-relative field of 32 bits to the loader. -/
theorem settled {l : EhLayout (σ := σ)} {o : bald_input_types.ObjectFile} (machine : o.e_machine = 62#u16) (y : bald_input_types.InputSymbolId) (v : Std.U64)
    {r : bald_elf_abi.Rela} (kind : r.rtype = ok 2#u32) : dynamic l o y v r = ok false := by
  have no : bald_eh_frame_policy.absolute_cfi 62#u16 2#u32 = ok false := by
    with_unfolding_all rfl
  unfold dynamic
  simp only [kind,bind_ok,machine,no,Bool.false_eq_true,ite_false]

/-- What `Fields.value` does with a PC-relative field of 32 bits. -/
theorem value_exact {BE E : Bool} {f : Fields (σ := σ) BE E} (plain : Plain f) {r : bald_elf_abi.Rela} {n : Std.U32} {v symbol : Std.U64}
    {flags : Std.U8} {file : bald_input_types.FileId} {addend : Std.I64} (at_ : Std.Usize) (out : Slice Std.U8) (kind : r.rtype = ok 2#u32)
    (val : f.values.val[n.val]? = some v) (flag : f.symbol_flags.val[n.val]? = some flags) (get : bald_input_types.SymbolValue.get v flags = ok (some v))
    (import_ : EhLayout.imported (σ := σ) f.context.layout f.obj ⟨file,n⟩ = ok false)
    (target : EhLayout.section_target (σ := σ) f.context.layout f.obj ⟨file,n⟩ v r.r_addend = ok (.Ok (symbol,addend))) :
    f.value .Pc32 at_ ⟨file,n⟩ r out =
      (bald_output_eh_record.bald_output_eh_reloc.EhReloc.store (σ := σ) .Pc32 at_ symbol addend (core.num.U64.wrapping_add f.frag_addr (UScalar.cast .U64 at_)) false >>=
        fun s => match s with
          | some s => ok (.Ok s)
          | none => bald_eh_frame_policy.errors.range_error (σ := σ) f.context.layout.arch f.obj r >>= fun e => ok (.Err (.Failed e))) := by
  have cast : (UScalar.cast .Usize n : Std.Usize).val = n.val := UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)
  unfold Fields.value
  simp only [Fields.converted,Fields.moved,plain.copied,settled plain.machine _ _ kind,plain.arch,bald_input_types.SymbolId.index,bind_ok,index_ val cast,index_ flag cast,get,import_,target,
    core.option.Option.is_none,bald_output_eh_reloc.EhReloc.absolute,core.result.Result.Insts.CoreOpsTry.branch,lift,unsigned_start,ite_false,Bool.false_eq_true]
  simp only [uncurry_apply_pair]
  cases f.context.layout.lld <;> cases f.context.layout.pic <;> by_cases zero : v = 0#u64 <;> cases E <;>
    simp only [zero,ite_true,ite_false,Bool.false_eq_true,Option.isNone_none,bind_ok] <;>
    (refine congrArg (Std.bind _) (funext fun o => ?_)
     cases o with
     | none => simp only [core.convert.IntoFrom.into,Halt.Insts.CoreConvertFromError.from,bind_ok]; rfl
     | some s => rfl)

theorem kind_exact (E lld : Bool) : bald_output_eh_record.bald_output_eh_reloc.kind E .X86_64 2#u32 lld = ok (some (.Value .Pc32)) := rfl

/-- The cache of `Stores` holds what `kind` says. -/
def Cached {BE E : Bool} (f : Fields (σ := σ) BE E) (s : Stores (σ := σ) BE E) : Prop :=
  s.fields = f ∧ (s.last_kind.1 = 0#u32 ∨ bald_output_eh_record.bald_output_eh_reloc.kind E .X86_64 s.last_kind.1 f.context.layout.lld = ok s.last_kind.2)

theorem store_exact {BE E : Bool} {f : Fields (σ := σ) BE E} (plain : Plain f) {r : bald_elf_abi.Rela} {symbol : Std.U64} {addend : Std.I64}
    (names : Names f r symbol addend) {i at_ : Std.Usize} (is : f.relas.at i = ok r)
    (here : bald_output_eh_record.bald_output_eh_reloc.position (σ := σ) r.r_offset (core.convert.num.FromU64U32.from f.frag.in_off) 4#usize f.len = ok (some at_))
    (w : Stores (σ := σ) BE E) (cached : Cached f w) (out : Slice Std.U8) :
    ∃ w', Cached f w' ∧ Stores.Insts.Bald_eh_frame_runsStoresRelocateHalt.store w i out =
      (bald_output_eh_record.bald_output_eh_reloc.EhReloc.store (σ := σ) .Pc32 at_ symbol addend (core.num.U64.wrapping_add f.frag_addr (UScalar.cast .U64 at_)) false >>=
        fun s => match s with
          | some s => ok (.Ok s,w')
          | none => bald_eh_frame_policy.errors.range_error (σ := σ) f.context.layout.arch f.obj r >>= fun e => ok (.Err (.Failed e),w')) := by
  obtain ⟨kind,offset,n,v,flags,file,sym,fileIs,val,flag,get,import_,target⟩ := names
  obtain ⟨f',c,k⟩ := w
  obtain ⟨same,cache⟩ := cached
  have same : f' = f := same
  subst f'
  have cast : (UScalar.cast .Usize n : Std.Usize).val = n.val := UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)
  have low : ¬(UScalar.cast .Usize n : Std.Usize) ≥ Slice.len f.values := by
    have := (List.getElem?_eq_some_iff.mp val).1
    have len : (Slice.len f.values).val = f.values.val.length := by simp
    simp only [ge_iff_le,UScalar.le_equiv,cast,len]; omega
  have value := value_exact plain (r := r) at_ out kind val flag get import_ target
  have step : (if (c != 2#u32) = true then (do let o1 ← bald_output_eh_record.bald_output_eh_reloc.kind E .X86_64 2#u32 f.context.layout.lld; ok (2#u32,o1)) else ok (c,k)) =
      ok (2#u32,some (.Value .Pc32)) := by
    by_cases same : c = 2#u32
    · subst same
      rcases cache with zero | cache
      · cases zero
      · simp only [kind_exact,ok.injEq] at cache
        subst cache
        rfl
    · simp only [bne_iff_ne,ne_eq,same,not_false_eq_true,ite_true,kind_exact,bind_ok]
  refine ⟨⟨f,(2#u32,some (.Value .Pc32))⟩,⟨rfl,.inr (kind_exact _ _)⟩,?_⟩
  unfold Stores.Insts.Bald_eh_frame_runsStoresRelocateHalt.store
  simp only [is,kind,bind_ok,plain.arch,lift]
  rw [ite_eq_right (by decide)]
  simp only [step,bind_ok,uncurry_apply_pair,bald_output_eh_reloc.Field.width,bald_output_eh_reloc.EhReloc.width,here,sym,fileIs,
    bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,bald_input_types.SymbolId.index,low,ite_false,value]
  refine (bind_assoc_eq _ _ _).trans (congrArg (Std.bind _) (funext fun o => ?_))
  cases o with
  | none => simp only [bind_assoc_eq,bind_tc_ok,plain.arch]
  | some s => simp only [bind_tc_ok]

/-- **The lookups of a record give the relocation of an FDE its symbol's address**, and its other relocations store nothing. -/
theorem stores (linked : Linked σ) {E : Bool} {f : Fields (σ := σ) false E} (plain : Plain f) {first last one : Nat} {symbol : Std.U64}
    {addend : Std.I64} (table : ∀ i : Std.Usize, first ≤ i.val → i.val < last → ∃ r, f.relas.at i = ok r ∧
      if i.val = one then Names f r symbol addend else r.rtype = ok 0#u32)
    (long_ : 12 ≤ f.len.val) (room : f.len.val+4 < 2^64) (high : f.frag_addr.val+8 < 2^64)
    {Bad : Halt → Prop} (refused : first ≤ one → one < last → ∀ place : Std.U64, place.val = f.frag_addr.val+8 →
      _root_.bald_output_eh_reloc.EhReloc.store .Pc32 8#usize symbol addend place false = ok none → ∀ e, Bad (.Failed e)) :
    FrameFieldStore.Code (rows (Stores.Insts.Bald_eh_frame_runsStoresRelocateHalt (σ := σ) false E)) (Cached f) first last one
      (core.convert.num.FromU64U32.from f.frag.in_off) f.len symbol f.frag_addr addend Bad := by
  intro i w out low from_ cached
  obtain ⟨r,at_,is⟩ := table i from_ low
  by_cases here : i.val = one
  swap
  · rw [ite_eq_right here] at is
    obtain ⟨rfl,cache⟩ := cached
    refine ⟨.Ok .Nothing,w,?_,(fun _ h => by cases h),fun s h => ?_⟩
    · simp only [rows,Stores.Insts.Bald_eh_frame_runsStoresRelocateHalt.store,at_,is,bind_ok,ite_true,outcome,put,uncurry_apply_pair]
    · cases h; exact ⟨⟨rfl,cache⟩,by rw [ite_eq_right here]⟩
  · rw [ite_eq_left here] at is
    have same : (core.convert.num.FromU64U32.from f.frag.in_off).val = f.frag.in_off.val := by simp
    obtain ⟨o,found,all⟩ := FrameFieldStore.position_exact r.r_offset (core.convert.num.FromU64U32.from f.frag.in_off) 4#usize f.len
      (by rw [is.at_,same]; omega) (by simpa using room)
    obtain rfl : o = some 8#usize := (all 8#usize).mpr ⟨by rw [is.at_,same]; rfl,by simpa using long_⟩
    obtain ⟨w',cached',run⟩ := store_exact plain is at_ (by rw [linked.position]; exact found) w cached out
    obtain ⟨o,stored,_⟩ := FrameFieldStore.store_exact .Pc32 .signed true rfl 8#usize symbol addend
      (core.num.U64.wrapping_add f.frag_addr (UScalar.cast .U64 8#usize))
    rw [linked.store,stored] at run
    have eight : (UScalar.cast .U64 8#usize : Std.U64).val = 8 := by simp
    have isPlace : (core.num.U64.wrapping_add f.frag_addr (UScalar.cast .U64 8#usize)).val = f.frag_addr.val+8 := by
      rw [core.num.U64.wrapping_add_val_eq,eight]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    cases o with
    | none =>
      obtain ⟨e,far⟩ := linked.far f.context.layout.arch f.obj r
      refine ⟨.Err (.Failed e),w',?_,fun x h => by cases h; exact refused (here ▸ from_) (here ▸ low) _ isPlace stored e,fun s h => by cases h⟩
      simp only [bind_ok,bind_tc_ok,Option.map_none,far] at run
      simp only [rows,run,bind_ok,outcome,uncurry_apply_pair]
    | some s' =>
      refine ⟨.Ok (put (got s')),w',?_,(fun _ h => by cases h),fun s h => ?_⟩
      · simp only [bind_ok,bind_tc_ok,Option.map_some] at run
        simp only [rows,run,bind_ok,outcome,uncurry_apply_pair]
      · cases h
        refine ⟨cached',?_⟩
        rw [ite_eq_left here,put_got]
        refine ⟨r.r_offset,_,8#usize,s',by rw [is.at_,same],found,isPlace,stored,rfl⟩

#print axioms stores
end FrameRender
