import LayoutBinSerial
import Straight

/-! GNU mode's choice of an output section. An input goes into the first section with its name and its class, or adds one
at the end. The class says if the section is allocated, if it is excluded, and if it is a note or has no bytes in the file.
In the sections that GNU ld's own script writes, the class does not matter. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
namespace OutputLookup
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem same_ok {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

/-- The section that a name is bound to. -/
def bound (out : OutSecs) (n : Slice Std.U8) : Option OutputSectionId := (out.by_name.find? (·.1 = n)).map (·.2)

theorem script_total (s : OutputSection) : ∃ o, OutputSection.script_index s = ok o := by
  have host : ∃ h, bald_layout_merge_types.SectionOrigin.HOST = ok h := by
    unfold bald_layout_merge_types.SectionOrigin.HOST
    exact ⟨_,Straight.shl _ _ (by decide)⟩
  obtain ⟨h,isH⟩ := host
  unfold OutputSection.script_index OutputSection.script_id
  cases s.script_command with
  | none => exact ⟨none,by simp [core.option.Option.filter,core.option.Option.map]⟩
  | some c =>
    have pos : c.inner.val.val ≠ 0 := c.inner.property
    obtain ⟨d,sub1,sub2,_⟩ := Straight.minus32 c.inner.val 1#u32 (by simp; omega)
    simp only [core.option.Option.filter,
      bald_layout_merge_types.OutputSection.script_id.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SectionOriginBool.call_once,
      core.num.nonzero.NonZero.get,core.num.nonzero.ZeroablePrimitiveU32,isH,lift,bind_ok]
    by_cases b : c.inner.val &&& h = 0#u32
    · simp [b,core.option.Option.map,
        bald_layout_merge_types.OutputSection.script_id.closure_1.Insts.CoreOpsFunctionFnOnceTupleSectionOriginScriptCommandId.call_once,
        bald_layout_merge_types.OutputSection.script_index.closure.Insts.CoreOpsFunctionFnOnceTupleScriptCommandIdUsize.call_once,
        core.num.nonzero.NonZero.get,sub1,sub2,lift]
    · simp [b,core.option.Option.map]

/-! # The class of a section -/

/-- The flags that keep inputs of one name apart: SHF_ALLOC, SHF_EXCLUDE and SHF_GNU_MBIND. -/
def apart : Std.U64 := 2164260866#u64

structure Class where
  flags : Std.U64
  note : Bool
  empty : Bool
deriving DecidableEq

def cls (flags : Std.U64) (ty : Std.U32) : Class := ⟨flags &&& apart,decide (ty.val = 7),decide (ty.val = 8)⟩

private theorem alloc_flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
  unfold bald_elf_types.SHF_ALLOC
  rw [Straight.shl _ _ (by decide)]; rfl

private theorem excluded_flag : bald_elf_types.SHF_EXCLUDE = 2147483648#u64 := by simp [global_simps]

private theorem mask_bits (x y : BitVec 64) :
    (x ^^^ y) &&& ((2#64 ||| 2147483648#64) ||| 16777216#64) = 0#64 ↔ x &&& 2164260866#64 = y &&& 2164260866#64 := by
  have split_ : (x ^^^ y) &&& 2164260866#64 = (x &&& 2164260866#64) ^^^ (y &&& 2164260866#64) := by
    ext i h; simp only [BitVec.getElem_and,BitVec.getElem_xor,Bool.and_xor_distrib_right]
  rw [show ((2#64 ||| 2147483648#64) ||| 16777216#64) = 2164260866#64 by decide,split_]
  exact BitVec.xor_eq_zero_iff

private theorem masks (a b : Std.U64) :
    ((a ^^^ b) &&& ((2#u64 ||| bald_elf_types.SHF_EXCLUDE) ||| 16777216#u64) = 0#u64) ↔ a &&& apart = b &&& apart := by
  rw [excluded_flag,UScalar.eq_equiv_bv_eq,UScalar.eq_equiv_bv_eq]
  exact mask_bits a.bv b.bv

private theorem kinds (a b : Std.U32) : (decide (a.val = 7) = decide (b.val = 7) ∧ decide (a.val = 8) = decide (b.val = 8)) ↔
    ((a = bald_elf_types.SHT_NOTE) = (b = bald_elf_types.SHT_NOTE) ∧ (a = bald_elf_types.SHT_NOBITS) = (b = bald_elf_types.SHT_NOBITS)) := by
  simp only [global_simps,UScalar.eq_equiv,eq_iff_iff,decide_eq_decide]
  rfl

theorem compatible_exact (a : Std.U64) (s : Std.U32) (b : Std.U64) (t : Std.U32) :
    bald_layout_section_init.compatible a s b t = ok (decide (cls a s = cls b t)) := by
  unfold bald_layout_section_init.compatible
  simp only [alloc_flag,lift,bind_ok,masks]
  have k := kinds s t
  by_cases f : a &&& apart = b &&& apart
  · simp only [f,↓reduceIte,cls,Class.mk.injEq,true_and]
    by_cases e : s = t
    · simp [e]
    · simp only [e,↓reduceIte]
      split
      · rename_i h
        rw [ok.injEq,decide_eq_decide]
        exact ⟨fun x => k.mpr ⟨h,x⟩,fun x => (k.mp x).2⟩
      · rename_i h
        rw [ok.injEq,eq_comm,decide_eq_false_iff_not]
        exact fun x => h (k.mp x).1
  · simp [f,cls]

theorem same_class_exact (a : Std.U64) (s : Std.U32) (b : Std.U64) (t : Std.U32) :
    bald_layout_section_init.same_class a s b t false = ok (decide (cls a s = cls b t)) := by
  rw [← compatible_exact]
  unfold bald_layout_section_init.same_class bald_layout_section_init.compatible bald_layout_section_init.same_payload_class
  simp only [alloc_flag,lift,bind_ok,Bool.false_eq_true,↓reduceIte]
  by_cases h : (a ^^^ b) &&& ((2#u64 ||| bald_elf_types.SHF_EXCLUDE) ||| 16777216#u64) = 0#u64 <;> simp [h]

/-! # Names with rules of their own -/

private theorem compared {β : Type} (key : Slice Std.U8) {n : Std.Usize} (x : Array Std.U8 n) (m : Std.Usize)
    (f : Std.I32 → Result β) (r : Result β) (a : Slice.len key = m) (b : n.val = m.val)
    (yes : key.val = x.val → f 0#i32 = r) (no : ∀ i, i ≠ 0#i32 → key.val ≠ x.val → f i = r) :
    (do let s ← lift (Array.to_slice x); let i ← core.intrinsics.slice_prefix_mismatch key s m; f i) = r := by
  have a' : key.length = m.val := by rw [← a]; simp
  have x' : (Array.to_slice x).length = m.val := by simp [b]
  obtain ⟨i,run,is⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec key (Array.to_slice x) m (by omega) (by omega))
  rw [lift,bind_ok,run,bind_ok]
  have whole : key.val.take m.val = (Array.to_slice x).val.take m.val ↔ key.val = x.val := by
    rw [List.take_of_length_le (Nat.le_of_eq a'),List.take_of_length_le (Nat.le_of_eq x')]
    simp [Array.to_slice]
  rw [whole] at is
  by_cases h : i = 0#i32
  · subst h; exact yes (is.mp rfl)
  · exact no i h fun e => h (is.mpr e)

def word (s : String) : List Std.U8 := s.toList.map fun c => ⟨BitVec.ofNat _ c.toNat⟩

private theorem sized {n : Slice Std.U8} {w : List Std.U8} (h : n.val = w) : (Slice.len n).val = w.length := by simp [← h]

/-- The sections that GNU ld's own script writes, whatever the class of their inputs is. -/
def statements : List (List Std.U8) := [".text",".data",".data1",".data.rel.ro",".rodata",".rodata1",".tdata",".tbss",".bss",".srodata",".ldata",".lrodata",".lbss",".init_array",".fini_array",".preinit_array",".gcc_except_table"].map word

private theorem spelt : statements = [[46#u8,116#u8,101#u8,120#u8,116#u8],
  [46#u8,100#u8,97#u8,116#u8,97#u8],
  [46#u8,100#u8,97#u8,116#u8,97#u8,49#u8],
  [46#u8,100#u8,97#u8,116#u8,97#u8,46#u8,114#u8,101#u8,108#u8,46#u8,114#u8,111#u8],
  [46#u8,114#u8,111#u8,100#u8,97#u8,116#u8,97#u8],
  [46#u8,114#u8,111#u8,100#u8,97#u8,116#u8,97#u8,49#u8],
  [46#u8,116#u8,100#u8,97#u8,116#u8,97#u8],
  [46#u8,116#u8,98#u8,115#u8,115#u8],
  [46#u8,98#u8,115#u8,115#u8],
  [46#u8,115#u8,114#u8,111#u8,100#u8,97#u8,116#u8,97#u8],
  [46#u8,108#u8,100#u8,97#u8,116#u8,97#u8],
  [46#u8,108#u8,114#u8,111#u8,100#u8,97#u8,116#u8,97#u8],
  [46#u8,108#u8,98#u8,115#u8,115#u8],
  [46#u8,105#u8,110#u8,105#u8,116#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8],
  [46#u8,102#u8,105#u8,110#u8,105#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8],
  [46#u8,112#u8,114#u8,101#u8,105#u8,110#u8,105#u8,116#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8],
  [46#u8,103#u8,99#u8,99#u8,95#u8,101#u8,120#u8,99#u8,101#u8,112#u8,116#u8,95#u8,116#u8,97#u8,98#u8,108#u8,101#u8]] := by decide

def statement (n : Slice Std.U8) : Bool := decide (n.val ∈ statements)

set_option maxHeartbeats 2000000 in
theorem statement_run (n : Slice Std.U8) : bald_layout_section_init.default_statement n = ok (statement n) := by
  have hit : ∀ w ∈ statements, n.val = w → ok true = ok (statement n) := fun w m e => by
    simp only [statement,e,m,decide_true]
  rw [spelt] at hit
  have miss : (∀ w ∈ statements, n.val ≠ w) → ok false = ok (statement n) := fun h => by
    have : n.val ∉ statements := fun m => h _ m rfl
    simp only [statement,this,decide_false]
  rw [spelt] at miss
  unfold bald_layout_section_init.default_statement
  repeat' first
    | refine compared n _ _ _ _ (by assumption) rfl (fun e => hit _ (by decide) e) (fun i ne other => ?_)
    | (split <;> first | contradiction | skip)
  all_goals
    apply miss
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first
      | assumption
      | (intro h; replace h := sized h; have := congrArg UScalar.val ‹Slice.len n = _›; rw [this] at h; exact absurd h (by decide))
      | (intro h; replace h := sized h; simp only [List.length_cons,List.length_nil] at h; scalar_tac)

/-- The type of a section: arrays of constructors have one of their own. -/
def typed (n : Slice Std.U8) (t : Std.U32) : Std.U32 :=
  if n.val = word ".init_array" then 14#u32 else if n.val = word ".fini_array" then 15#u32 else
  if n.val = word ".preinit_array" then 16#u32 else t

theorem typed_run (n : Slice Std.U8) (t : Std.U32) : bald_gnu_section_policy.array_type n t = ok (typed n t) := by
  have out : ∀ {w : List Std.U8} {k : Std.Usize}, ¬ Slice.len n = k → k.val = w.length → n.val ≠ w :=
    fun h e same => h (UScalar.eq_of_val_eq ((sized same).trans e.symm))
  have away : ∀ {w x : List Std.U8}, n.val ≠ x → x = w → n.val ≠ w := fun h e => e ▸ h
  unfold bald_gnu_section_policy.array_type typed
  split
  · rename_i len
    refine compared n _ _ _ _ len rfl (fun e => ?_) (fun i ne first_ => ?_)
    · rw [ite_eq_left (e.trans (by decide))]; simp only [global_simps]; rfl
    split
    · contradiction
    refine compared n _ _ _ _ len rfl (fun e => ?_) (fun i ne second => ?_)
    · rw [ite_eq_right (away first_ (by decide)),ite_eq_left (e.trans (by decide))]; simp only [global_simps]; rfl
    split
    · contradiction
    rw [ite_eq_right (away first_ (by decide)),ite_eq_right (away second (by decide)),
      ite_eq_right (fun h => by have := sized h; rw [len] at this; exact absurd this (by decide))]
  · rename_i other
    rw [ite_eq_right (out other (by decide)),ite_eq_right (out other (by decide))]
    split
    · rename_i len
      refine compared n _ _ _ _ len rfl (fun e => ?_) (fun i ne third => ?_)
      · rw [ite_eq_left (e.trans (by decide))]; simp only [global_simps]; rfl
      split
      · contradiction
      rw [ite_eq_right (away third (by decide))]
    · rename_i last
      rw [ite_eq_right (out last (by decide))]

theorem slice_eq (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  obtain ⟨r,run,is⟩ := Straight.result (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
    (fun x y => by simp [core.cmp.PartialEqU8]))
  rw [run]
  congr 1
  rw [Bool.eq_iff_iff,is,decide_eq_true_eq]

/-! # The table of sections -/

def named (n : Slice Std.U8) (s : OutputSection) : Bool := decide (s.name = n)

/-- The section takes inputs of this name and class. `own` is for the sections that GNU ld's script writes. -/
def takes (own : Bool) (n : Slice Std.U8) (c : Class) (s : OutputSection) : Bool :=
  named n s && (own && statement n || decide (cls s.flags s.sh_type = c))

/-- No linker script describes the section. -/
def Plain (s : OutputSection) : Prop := s.script_command = none

/-- A name is bound to the first section that has it. -/
structure Table (out : OutSecs) : Prop where
  first : ∀ n, (bound out n).map (·.val) = out.secs.val.findIdx? (named n)
  plain : ∀ s ∈ out.secs.val, Plain s

theorem plain_index {s : OutputSection} (h : Plain s) : s.script_index = ok none := by
  unfold OutputSection.script_index OutputSection.script_id
  rw [show s.script_command = none from h]
  simp [core.option.Option.filter,core.option.Option.map]

/-- What a new section has. -/
structure Fresh (s : OutputSection) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) : Prop where
  called : s.name = n
  kind : s.sh_type = ty
  plain : Plain s
  size : s.size = 0#u64
  align : s.align = 1#u64
  flags : s.flags.val = flags.val &&& 0x90000407 ∨ s.flags.val = flags.val &&& 0x90000607

private theorem named_flags : bald_layout_script_types.NAMED_FLAGS = ok 2415920135#u64 := by
  unfold bald_layout_script_types.NAMED_FLAGS bald_elf_types.SHF_ALLOC bald_elf_types.SHF_WRITE bald_elf_types.SHF_EXECINSTR bald_elf_types.SHF_TLS
  rw [Straight.shl _ 0#i32 (by decide),Straight.shl _ 1#i32 (by decide),Straight.shl _ 2#i32 (by decide),Straight.shl _ 10#i32 (by decide)]
  simp only [lift,bind_ok,excluded_flag]
  rfl

private theorem group_flag : bald_elf_types.SHF_GROUP = ok 512#u64 := by
  unfold bald_elf_types.SHF_GROUP
  rw [Straight.shl _ _ (by decide)]; rfl

private theorem empty_exact (n : Slice Std.U8) (f : Std.U64) (t : Std.U32) : ∃ s, bald_layout_section_init.empty_section n f t = ok s ∧
    s.name = n ∧ s.sh_type = t ∧ Plain s ∧ s.size = 0#u64 ∧ s.align = 1#u64 ∧ s.flags = f := by
  unfold bald_layout_section_init.empty_section bald_layout_section_init.empty_section_owned
  simp only [core.convert.IntoFrom.into,BoxSlice.Insts.CoreConvertFromShared0Slice.from,bald_address_domains.Lma.new,
    bald_address_domains.FileOffset.new,bind_ok]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem next_id (v : alloc.vec.Vec OutputSection) (h : v.val.length < 2^32) :
    ∃ i, OutputSectionId.from_usize_unchecked (alloc.vec.Vec.len v) = ok i ∧ i.val = v.val.length := by
  have len : (alloc.vec.Vec.len v).val = v.val.length := by simp
  have val : (UScalar.cast .U32 (alloc.vec.Vec.len v) : Std.U32).val = v.val.length := by
    rw [UScalar.cast_val_eq,len]; exact Nat.mod_eq_of_lt h
  refine ⟨_,?_,val⟩
  unfold OutputSectionId.from_usize_unchecked
  have top : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by
    rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by rcases System.Platform.numBits_eq with h | h <;> simp [h])]; decide
  simp only [lift,bind_ok]
  try exact Straight.pass (Straight.holds _ (by rw [UScalar.le_equiv,top,len]; omega)) _

private theorem id_of (k : Std.Usize) (h : k.val < 2^32) : ∃ i, OutputSectionId.from_usize_unchecked k = ok i ∧ i.val = k.val := by
  have val : (UScalar.cast .U32 k : Std.U32).val = k.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
  refine ⟨_,?_,val⟩
  unfold OutputSectionId.from_usize_unchecked
  have top : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by
    rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by rcases System.Platform.numBits_eq with h | h <;> simp [h])]; decide
  simp only [lift,bind_ok]
  try exact Straight.pass (Straight.holds _ (by rw [UScalar.le_equiv,top]; omega)) _

theorem at_index (v : alloc.vec.Vec OutputSection) (i : OutputSectionId) (h : i.val < v.val.length) :
    ∃ j : Std.Usize, OutputSectionId.index i = ok j ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice OutputSection) v j = ok v.val[i.val] := by
  have val : (UScalar.cast .Usize i : Std.Usize).val = i.val := by simp
  refine ⟨UScalar.cast .Usize i,rfl,?_⟩
  have h' : (UScalar.cast .Usize i : Std.Usize).val < v.val.length := by rw [val]; exact h
  obtain ⟨o,run,is⟩ := Straight.result (alloc.vec.Vec.index_usize_spec v (UScalar.cast .Usize i) h')
  rw [alloc.vec.Vec.index_slice_index,run,is]
  simp [val]

/-- A new section at the end. -/
structure Added (out out' : OutSecs) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) (i : OutputSectionId) : Prop where
  here : i.val = out.secs.val.length
  mode : out'.append_descriptions = out.append_descriptions
  secs : ∃ s, out'.secs.val = out.secs.val ++ [s] ∧ Fresh s n flags ty
  table : Table out'

private theorem extended {out out' : OutSecs} (t : Table out) (s : OutputSection) (secs : out'.secs.val = out.secs.val ++ [s]) (p : Plain s)
    (names : ∀ m, (bound out' m).map (·.val) =
      ((bound out m).map (·.val)).or (if s.name = m then some out.secs.val.length else none)) : Table out' := by
  constructor
  · intro m
    rw [names,t.first,secs,List.findIdx?_append]
    congr 1
    by_cases h : s.name = m <;> simp [List.findIdx?_cons,named,h]
  · intro x h
    rw [secs,List.mem_append,List.mem_singleton] at h
    rcases h with h | rfl
    · exact t.plain x h
    · exact p

theorem bound_low {out : OutSecs} (t : Table out) {n : Slice Std.U8} {j : OutputSectionId} (h : bound out n = some j) :
    ∃ low : j.val < out.secs.val.length, named n out.secs.val[j.val] = true ∧ ∀ k (l : k < j.val), named n out.secs.val[k] = false := by
  have f := t.first n
  rw [h,Option.map_some,eq_comm,List.findIdx?_eq_some_iff_getElem] at f
  obtain ⟨low,a,b⟩ := f
  exact ⟨low,a,fun k l => by simpa using b k l⟩

theorem bound_new (out : OutSecs) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) (t : Table out)
    (room : out.secs.val.length + 1 < 2^32) (free : bound out n = none) :
    ∃ i out', out.bound_or_added n flags ty = ok ((i,true),out') ∧ Added out out' n flags ty i := by
  obtain ⟨a,isA,av⟩ := next_id out.secs (by omega)
  have f : out.by_name.find? (·.1 = n) = none := by simpa [bound] using free
  obtain ⟨s,isS,sn,st,sp,sz,sa,sf⟩ := empty_exact n (flags &&& 2415920135#u64) ty
  obtain ⟨v,isV,vv⟩ := Straight.result (alloc.vec.Vec.push_spec out.secs s (by scalar_tac))
  refine ⟨a,{ out with secs := v, by_name := (n,a) :: out.by_name },?_,av,rfl,⟨s,vv,sn,st,sp,sz,sa,Or.inl ?_⟩,extended t s vv sp fun m => ?_⟩
  · unfold OutSecs.bound_or_added
    simp only [isA,bind_ok,bald_layout_script_types.bound_or,OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq,f]
    simp [named_flags,isS,isV,lift]
  · rw [sf]; simp
  · by_cases h : n = m
    · subst h; simp [bound,sn,av,f]
    · simp [bound,sn,h]

theorem bound_old (out : OutSecs) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) (t : Table out)
    (room : out.secs.val.length + 1 < 2^32) (j : OutputSectionId) (h : bound out n = some j) :
    out.bound_or_added n flags ty = ok ((j,false),out) := by
  obtain ⟨a,isA,av⟩ := next_id out.secs (by omega)
  obtain ⟨low,_⟩ := bound_low t h
  have other : ¬ j = a := by rintro rfl; omega
  obtain ⟨e,f,rfl⟩ : ∃ e, out.by_name.find? (·.1 = n) = some e ∧ e.2 = j := by simpa [bound] using h
  unfold OutSecs.bound_or_added
  simp only [isA,bind_ok,bald_layout_script_types.bound_or,OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq,f]
  simp [other]

theorem unique_exact (out : OutSecs) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) (t : Table out)
    (room : out.secs.val.length + 1 < 2^32) (old : bound out n ≠ none) :
    ∃ i out', out.add_unique n flags ty = ok (i,out') ∧ Added out out' n flags ty i := by
  obtain ⟨a,isA,av⟩ := next_id out.secs (by omega)
  obtain ⟨s,isS,sn,st,sp,sz,sa,sf⟩ := empty_exact n (flags &&& (2415920135#u64 ||| 512#u64)) ty
  let s' : OutputSection := { s with inputs := s.inputs ||| 64#u8 }
  obtain ⟨v,isV,vv⟩ := Straight.result (alloc.vec.Vec.push_spec out.secs s' (by scalar_tac))
  refine ⟨a,{ out with secs := v },?_,av,rfl,⟨s',vv,sn,st,sp,sz,sa,Or.inr ?_⟩,extended t s' vv sp fun m => ?_⟩
  · unfold OutSecs.add_unique
    simp only [isA,bind_ok,named_flags,group_flag,lift,isS,bald_output_section_bits.HostedInputs.set_unique]
    rw [show ({ s with inputs := s.inputs ||| 64#u8 } : OutputSection) = s' from rfl,isV]
    simp
  · show s.flags.val = _
    rw [sf]; simp
  · show (bound out m).map _ = _
    by_cases h : s'.name = m
    · subst h
      obtain ⟨j,is⟩ := Option.ne_none_iff_exists'.mp (show bound out s'.name ≠ none by rw [show s'.name = n from sn]; exact old)
      simp [is]
    · simp [h]

/-! # The lookup -/

/-- The section that takes the input, if there is one, or a new section. -/
def Picks (own : Bool) (out : OutSecs) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) (r : Result (OutputSectionId × OutSecs)) : Prop :=
  match out.secs.val.findIdx? (takes own n (cls flags ty)) with
  | some k => ∃ i, r = ok (i,out) ∧ i.val = k
  | none => ∃ i out', r = ok (i,out') ∧ Added out out' n flags ty i

private noncomputable def free (s : OutputSection) : Bool := (script_total s).choose.isNone

private noncomputable def sought (n : Slice Std.U8) (c : Class) (s : OutputSection) : Bool :=
  named n s && (decide (cls s.flags s.sh_type = c) && free s)

private theorem sought_run (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) (s : OutputSection) :
    OutSecs.orphan_class.closure.Insts.CoreOpsFunctionFnMutTupleShared2OutputSectionBool.call_mut (n,flags,ty) s =
      ok (sought n (cls flags ty) s,(n,flags,ty)) := by
  obtain ⟨o,run⟩ : ∃ o, o = (script_total s).choose := ⟨_,rfl⟩
  have call := (script_total s).choose_spec
  change (do
    let word ← alloc.boxed.AsRefBox.as_ref s.name
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 word n
    if b then do
      let b ← bald_layout_section_init.same_class s.flags s.sh_type flags ty false
      if b then do
        let o ← s.script_index
        ok (core.option.Option.is_none o,(n,flags,ty))
      else ok (false,(n,flags,ty))
    else ok (false,(n,flags,ty))) = _
  unfold sought free named
  rw [← run] at call ⊢
  simp only [alloc.boxed.AsRefBox.as_ref,bind_ok,slice_eq,same_class_exact,call,decide_eq_true_eq,core.option.Option.is_none]
  by_cases a : s.name = n <;> by_cases b : cls s.flags s.sh_type = cls flags ty <;> simp only [a,b,↓reduceIte,decide_true,decide_false,Bool.true_and,Bool.false_and] <;> simp [a]

private theorem findIdx?_same {α : Type} {p q : α → Bool} : ∀ xs : List α, (∀ x ∈ xs, p x = q x) → xs.findIdx? p = xs.findIdx? q
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.findIdx?_cons,List.findIdx?_cons,h x List.mem_cons_self,findIdx?_same xs fun y m => h y (List.mem_cons_of_mem _ m)]

private theorem orphan_exact (own : Bool) (out : OutSecs) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) (t : Table out)
    (room : out.secs.val.length + 1 < 2^32) (old : bound out n ≠ none) (other : (own && statement n) = false) :
    Picks own out n flags ty (out.orphan_class n flags ty) := by
  have same : out.secs.val.findIdx? (takes own n (cls flags ty)) = out.secs.val.findIdx? (sought n (cls flags ty)) := by
    apply findIdx?_same
    intro s h
    have f : free s = true := by
      have call := same_ok ((plain_index (t.plain s h)).symm.trans (script_total s).choose_spec)
      unfold free; rw [← call]; rfl
    simp only [takes,sought,other,f,Bool.false_or,Bool.and_true]
  have find := core.slice.iter.IteratorSliceIter.position_eq
    OutSecs.orphan_class.closure.Insts.CoreOpsFunctionFnMutTupleShared2OutputSectionBool (n,flags,ty) (sought n (cls flags ty))
    (sought_run n flags ty) (alloc.vec.Vec.deref out.secs)
  have sec : (alloc.vec.Vec.deref out.secs).val = out.secs.val := by simp [alloc.vec.Vec.deref]
  simp only [sec] at find
  unfold Picks OutSecs.orphan_class
  rw [same,List.findIdx?_eq_guard_findIdx_lt]
  simp only [core.slice.Slice.iter,bind_ok]
  by_cases h : out.secs.val.findIdx (sought n (cls flags ty)) < out.secs.val.length
  · obtain ⟨i,isI,iv⟩ := id_of (Usize.ofNatCore (out.secs.val.findIdx (sought n (cls flags ty))) (by have := out.secs.property; scalar_tac))
      (by simp; omega)
    rw [dite_eq_left h] at find
    simp only [h,Option.guard,decide_true,↓reduceIte]
    refine ⟨i,?_,by simpa using iv⟩
    erw [find]
    simp [isI]
  · rw [dite_eq_right h] at find
    obtain ⟨i,out',call,added⟩ := unique_exact out n flags ty t room old
    simp only [h,Option.guard,decide_false,Bool.false_eq_true,↓reduceIte]
    refine ⟨i,out',?_,added⟩
    erw [find]
    simp [call]

/-- An input joins the first section with its name and class, or adds one at the end. -/
theorem get_exact (own : Bool) (out : OutSecs) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) (t : Table out)
    (room : out.secs.val.length + 1 < 2^32) : Picks own out n flags (typed n ty) (out.get_or_add own n flags ty) := by
  unfold OutSecs.get_or_add
  simp only [typed_run,statement_run,bind_ok,hashbrown_1.map.HashMap.len,OutSecs.primary_section]
  have look : (out.by_name.find? (·.1 = n)).map (·.2) = bound out n := rfl
  simp only [look]
  cases b : bound out n with
  | none =>
    obtain ⟨i,out',call,added⟩ := bound_new out n flags (typed n ty) t room b
    have missing : out.secs.val.findIdx? (takes own n (cls flags (typed n ty))) = none := by
      have f := t.first n
      rw [b,Option.map_none,eq_comm,List.findIdx?_eq_none_iff] at f
      rw [List.findIdx?_eq_none_iff]
      intro s h; simp [takes,f s h]
    unfold Picks
    rw [missing]
    simp only [bind_ok,call,↓reduceIte,ite_self]
    exact ⟨i,out',rfl,added⟩
  | some j =>
    obtain ⟨low,here,before⟩ := bound_low t b
    obtain ⟨q,isQ,at_⟩ := at_index out.secs j low
    have at' : alloc.vec.Vec.index_usize out.secs q = ok out.secs.val[j.val] := by rw [← alloc.vec.Vec.index_slice_index]; exact at_
    have plain := plain_index (t.plain _ (List.getElem_mem low))
    have call := bound_old out n flags (typed n ty) t room j b
    have orphan := orphan_exact own out n flags (typed n ty) t room (by rw [b]; simp)
    have hit : (own && statement n || decide (cls out.secs.val[j.val].flags out.secs.val[j.val].sh_type = cls flags (typed n ty))) = true →
        Picks own out n flags (typed n ty) (ok (j,out)) := by
      intro h
      have found : out.secs.val.findIdx? (takes own n (cls flags (typed n ty))) = some j.val := by
        rw [List.findIdx?_eq_some_iff_getElem]
        exact ⟨low,by simp only [takes,here,h,Bool.true_and],fun k l => by simp [takes,before k l]⟩
      unfold Picks; rw [found]; exact ⟨j,rfl,rfl⟩
    have notes : cls out.secs.val[j.val].flags out.secs.val[j.val].sh_type = cls flags (typed n ty) →
        (out.secs.val[j.val].sh_type = bald_elf_types.SHT_NOTE ↔ typed n ty = bald_elf_types.SHT_NOTE) := by
      intro h
      have := congrArg Class.note h
      simp only [cls,decide_eq_decide] at this
      simp only [global_simps,UScalar.eq_equiv]
      exact this
    by_cases c : cls out.secs.val[j.val].flags out.secs.val[j.val].sh_type = cls flags (typed n ty)
    · have r := hit (by simp [c])
      have same := notes c
      cases own <;> cases w : statement n <;>
        simp [isQ,at',plain,compatible_exact,call,c,same,w,core.option.Option.is_some,core.option.Option.is_none] <;> exact r
    · cases own <;> cases w : statement n <;>
        simp [isQ,at',plain,compatible_exact,call,c,w,core.option.Option.is_some,core.option.Option.is_none] <;>
        first
          | exact orphan (by simp [w])
          | exact hit (by simp [w])

/-! # All inputs of a link -/

/-- What decides which inputs share a section. -/
def key (own : Bool) (n : Slice Std.U8) (c : Class) : Slice Std.U8 × Option Class := (n,if own && statement n then none else some c)

def keyOf (own : Bool) (s : OutputSection) : Slice Std.U8 × Option Class := key own s.name (cls s.flags s.sh_type)

def keys (own : Bool) (out : OutSecs) : List (Slice Std.U8 × Option Class) := out.secs.val.map (keyOf own)

theorem takes_iff (own : Bool) (n : Slice Std.U8) (c : Class) (s : OutputSection) : takes own n c s = true ↔ keyOf own s = key own n c := by
  unfold takes keyOf key named
  by_cases a : s.name = n
  · subst a; cases own <;> cases h : statement s.name <;> simp [h]
  · simp [a]

/-- An input section: its name in the output, its flags and its type. No GNU_MBIND section gets here. -/
structure Input where
  called : Slice Std.U8
  flags : Std.U64
  kind : Std.U32
  ordinary : flags.val &&& 16777216 = 0

def Input.key (own : Bool) (x : Input) : Slice Std.U8 × Option Class :=
  OutputLookup.key own x.called (cls x.flags (typed x.called x.kind))

private theorem fresh_bits (f : BitVec 64) (h : f &&& 16777216#64 = 0#64) :
    (f &&& 0x90000407#64) &&& 2164260866#64 = f &&& 2164260866#64 ∧ (f &&& 0x90000607#64) &&& 2164260866#64 = f &&& 2164260866#64 := by
  have parts : f &&& 2164260866#64 = f &&& 2147483650#64 := by
    rw [show 2164260866#64 = 2147483650#64 ||| 16777216#64 by decide,BitVec.and_or_distrib_left,h,BitVec.or_zero]
  rw [parts,BitVec.and_assoc,BitVec.and_assoc]
  exact ⟨congrArg (f &&& ·) (by decide),congrArg (f &&& ·) (by decide)⟩

theorem fresh_class {s : OutputSection} {n : Slice Std.U8} {flags : Std.U64} {ty : Std.U32} (h : Fresh s n flags ty)
    (o : flags.val &&& 16777216 = 0) : cls s.flags s.sh_type = cls flags ty := by
  have bits := fresh_bits flags.bv (by apply BitVec.eq_of_toNat_eq; simpa using o)
  have flags_ : s.flags &&& apart = flags &&& apart := by
    rw [UScalar.eq_equiv_bv_eq]
    rcases h.flags with f | f
    · have : s.flags.bv = flags.bv &&& 0x90000407#64 := by apply BitVec.eq_of_toNat_eq; simpa using f
      show s.flags.bv &&& _ = _; rw [this]; exact bits.1
    · have : s.flags.bv = flags.bv &&& 0x90000607#64 := by apply BitVec.eq_of_toNat_eq; simpa using f
      show s.flags.bv &&& _ = _; rw [this]; exact bits.2
  simp only [cls,flags_,h.kind]

/-- What a link does to a section when it stores an input there: more room, a stricter alignment, other permissions. The key stays. -/
structure Keeps (own : Bool) (out out' : OutSecs) : Prop where
  names : out'.by_name = out.by_name
  mode : out'.append_descriptions = out.append_descriptions
  called : out'.secs.val.map (·.name) = out.secs.val.map (·.name)
  keys : keys own out' = keys own out
  plain : ∀ s ∈ out'.secs.val, Plain s

/-- The inputs of a link in order, with the section that each one gets. -/
inductive Binned (own : Bool) : OutSecs → List Input → List OutputSectionId → OutSecs → Prop
  | nil (out) : Binned own out [] [] out
  | cons {out mid next last x xs i is} : out.get_or_add own x.called x.flags x.kind = ok (i,mid) → Keeps own mid next →
      Binned own next xs is last → Binned own out (x :: xs) (i :: is) last

private theorem named_map (n : Slice Std.U8) (xs : List OutputSection) : xs.findIdx? (named n) = (xs.map (·.name)).findIdx? (fun m => decide (m = n)) := by
  rw [List.findIdx?_map]; rfl

theorem Keeps.table {own : Bool} {out out' : OutSecs} (h : Keeps own out out') (t : Table out) : Table out' := by
  refine ⟨fun n => ?_,h.plain⟩
  rw [named_map,h.called,← named_map,← t.first]
  simp only [bound,h.names]

/-- The keys with one more, unless it is there already. -/
def insert' {α : Type} [DecidableEq α] (ks : List α) (k : α) : List α := if k ∈ ks then ks else ks ++ [k]

theorem step (own : Bool) (out : OutSecs) (x : Input) (t : Table out) (room : out.secs.val.length + 1 < 2^32) :
    ∃ i out', out.get_or_add own x.called x.flags x.kind = ok (i,out') ∧ Table out' ∧ keys own out' = insert' (keys own out) (x.key own) ∧
      (keys own out')[i.val]? = some (x.key own) ∧ out'.secs.val.length ≤ out.secs.val.length + 1 := by
  have pick := get_exact own out x.called x.flags x.kind t room
  unfold Picks at pick
  split at pick
  · rename_i k found
    obtain ⟨i,call,rfl⟩ := pick
    obtain ⟨low,hit,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    have here : (keys own out)[i.val]? = some (x.key own) := by
      rw [keys,List.getElem?_map,List.getElem?_eq_getElem low,Option.map_some]
      exact congrArg some ((takes_iff _ _ _ _).mp hit)
    exact ⟨i,out,call,t,(ite_eq_left (List.mem_of_getElem? here)).symm,here,Nat.le_succ _⟩
  · rename_i none_
    obtain ⟨i,out',call,here,_,⟨s,secs,fresh⟩,table⟩ := pick
    have new : keyOf own s = x.key own := by
      unfold keyOf Input.key; rw [fresh.called,fresh_class fresh x.ordinary]
    have more : keys own out' = keys own out ++ [x.key own] := by simp [keys,secs,new]
    have missing : x.key own ∉ keys own out := by
      intro m
      obtain ⟨s,a,b⟩ := List.mem_map.mp m
      have := List.findIdx?_eq_none_iff.mp none_ s a
      rw [(takes_iff _ _ _ _).mpr b] at this; cases this
    refine ⟨i,out',call,table,more.trans (ite_eq_right missing).symm,?_,by simp [secs]⟩
    rw [more,here,show out.secs.val.length = (keys own out).length by simp [keys]]; simp

private theorem insert_grows {α : Type} [DecidableEq α] (ks : List α) (k : α) : ks <+: insert' ks k := by
  unfold insert'; split
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

private theorem inserts_grow {α : Type} [DecidableEq α] (xs : List α) (ks : List α) : ks <+: xs.foldl insert' ks := by
  induction xs generalizing ks with
  | nil => exact List.prefix_refl _
  | cons x xs ih => exact (insert_grows ks x).trans (ih _)

theorem binned_exact (own : Bool) {out last : OutSecs} {xs : List Input} {is : List OutputSectionId} (b : Binned own out xs is last)
    (t : Table out) (room : out.secs.val.length + xs.length < 2^32) :
    Table last ∧ keys own last = (xs.map (·.key own)).foldl insert' (keys own out) ∧
      is.map (fun i => (keys own last)[i.val]?) = xs.map (fun x => some (x.key own)) := by
  induction b with
  | nil => exact ⟨t,rfl,rfl⟩
  | @cons out mid next last x xs i is call keeps _ ih =>
    simp only [List.length_cons] at room
    obtain ⟨i',mid',call',table,ks,here,size⟩ := step own out x t (by omega)
    rw [call] at call'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same_ok call')
    have len : next.secs.val.length = mid.secs.val.length := by simpa using congrArg List.length keeps.called
    obtain ⟨a,b,c⟩ := ih (keeps.table table) (by omega)
    rw [keeps.keys] at b
    refine ⟨a,by rw [b,ks]; rfl,?_⟩
    obtain ⟨more,is_⟩ := inserts_grow (xs.map (·.key own)) (keys own mid)
    rw [List.map_cons,List.map_cons,c]
    congr 1
    rw [b,← is_]
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1]; exact here

theorem inserts_dups {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (xs : List α) : xs.foldl insert' [] = xs.eraseDups := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,ih,List.eraseDups_append]
    unfold insert'
    by_cases h : x ∈ xs <;> simp [h,List.mem_eraseDups,List.removeAll,List.eraseDups_cons]

/-- Every link that starts without sections gets one section for each key, in the order in which the inputs bring the keys, and each
input is in the section of its key. -/
theorem order_exact (own : Bool) {out last : OutSecs} {xs : List Input} {is : List OutputSectionId} (b : Binned own out xs is last)
    (none_ : out.secs.val = []) (names : out.by_name = []) (room : xs.length < 2^32) :
    keys own last = (xs.map (·.key own)).eraseDups ∧ is.map (fun i => (keys own last)[i.val]?) = xs.map (fun x => some (x.key own)) := by
  have t : Table out := ⟨fun n => by simp [bound,names,none_],by simp [none_]⟩
  obtain ⟨_,a,c⟩ := binned_exact own b t (by simpa [none_] using room)
  rw [show keys own out = [] by simp [keys,none_],inserts_dups] at a
  exact ⟨a,c⟩

/-- No input makes the lookup fail. -/
theorem binned_total (own : Bool) (out : OutSecs) (x : Input) (t : Table out) (room : out.secs.val.length + 1 < 2^32) :
    ∃ i mid, out.get_or_add own x.called x.flags x.kind = ok (i,mid) ∧ Table mid := by
  obtain ⟨i,mid,call,table,_⟩ := step own out x t room
  exact ⟨i,mid,call,table⟩

#print axioms compatible_exact
#print axioms same_class_exact
#print axioms get_exact
#print axioms binned_exact
#print axioms order_exact
#print axioms binned_total
end OutputLookup
