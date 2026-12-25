import FrameDead

/-! What the scan of relocations learns from `FrameDead`: for a section of an object file, the records that `dead_ranges` and `dead_fde_ranges` return, and
that `all_records_dead` only says yes if no record of the section is live. -/
open Aeneas Aeneas.Std Result ControlFlow bald_eh_frame_live
open SystemLink.Frames (Record Split)
open FrameDead
namespace FrameDeadUses
variable {σ : Type} [Foreign σ] [Calls σ]

theorem sym_exact (r : bald_elf_abi.Rela) : ∃ s, bald_elf_abi.Rela.sym r = ok s ∧ s.val = r.r_info.val/2^32 := by
  have wide : r.r_info.val < 2^64 := r.r_info.hBounds
  have high : (⟨r.r_info.bv >>> (32#i32 : Std.I32).toNat⟩ : Std.U64).val = r.r_info.val / 2^32 := by
    change (r.r_info.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  obtain ⟨run,is⟩ := FrameParse.thin64 (v := ⟨r.r_info.bv >>> (32#i32 : Std.I32).toNat⟩) (by rw [high]; omega)
  refine ⟨_,?_,is.trans high⟩
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro
    (Straight.shr r.r_info _ (show 0 ≤ (32#i32 : Std.I32).val ∧ (32#i32 : Std.I32).toNat < UScalarTy.U64.numBits by decide))
    (Straight.shrU64 r.r_info _ (show 0 ≤ (32#i32 : Std.I32).val ∧ (32#i32 : Std.I32).toNat < 64 by decide))) @pure_
  simp only [bald_elf_abi.Rela.sym,both,bind_ok,run,core.result.Result.expect]

theorem kind_exact (r : bald_elf_abi.Rela) : ∃ k, bald_elf_abi.Rela.rtype r = ok k ∧ k.val = r.r_info.val%2^32 := by
  have low : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = r.r_info.val % 2^32 := by
    change r.r_info.val &&& (2^32-1) = _
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  obtain ⟨run,is⟩ := FrameParse.thin64 (v := r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX) (by rw [low]; omega)
  refine ⟨_,?_,is.trans low⟩
  simp only [bald_elf_abi.Rela.rtype,lift,bind_ok,run,core.result.Result.expect]

/-- The relocation of a code address names dropped code: `drop` says so of its symbol. With `neutral`, one of type 0 whose symbol has no section does too (which
is how `ld -r` leaves the FDE of a dropped function). -/
def names (neutral : Bool) (syms : List bald_elf_abi.Sym) (drop : Nat → Bool) (y : bald_elf_abi.Rela) : Bool :=
  match syms[y.r_info.val/2^32]? with
  | some s => neutral && decide (y.r_info.val%2^32 = 0) && decide (s.st_shndx.val = 0) || drop (y.r_info.val/2^32)
  | none => false

abbrev bad := names true

/-- `object` has this section in little-endian order, and the caller drops the symbols that `drop` names. -/
structure Given {D : Type} (inst : core.ops.function.Fn D Std.Usize Bool) (d : D) (drop : Nat → Bool) (object : bald_input_types.ObjectFile (σ := σ))
    (section_ : Std.Usize) (data : Slice Std.U8) : Prop where
  bytes : bald_input_types.ObjectFile.section_bytes object section_ = ok (.Ok data)
  little : object.big_endian = false
  drops : ∀ n : Std.Usize, inst.call d n = ok (drop n.val)

theorem target_exact (neutral : Bool) (reader : Reader σ) {D : Type} {inst : core.ops.function.Fn D Std.Usize Bool} {d : D} {drop : Nat → Bool} {object : bald_input_types.ObjectFile (σ := σ)}
    {section_ : Std.Usize} {data : Slice Std.U8} (given : Given inst d drop object section_ data) {t : bald_reloc_records.Relocations} {rs : List bald_elf_abi.Rela}
    (table : Table t rs) (sorted : rs.Pairwise (·.r_offset.val ≤ ·.r_offset.val)) {c : SystemLink.Contribution} (is : c.data = LinkBytes.bytes data.val)
    (small : data.val.length < 2^32-16) {all : _root_.Array Record} (read : SystemLink.Frames.records c = .ok all)
    (long : ∀ r ∈ all, r.cie.isSome = true → 12 ≤ r.size) :
    ∃ v, target_ranges neutral inst object section_ t d = ok v ∧ List.Forall₂ isPair v.val (answer (gone rs (names neutral object.symbols.val drop)) all.toList) := by
  have undef (z : bald_elf_abi.Sym) : decide (z.st_shndx = bald_elf_abi.SHN_UNDEF) = decide (z.st_shndx.val = 0) := by
    have : bald_elf_abi.SHN_UNDEF.val = 0 := by simp [bald_elf_abi.SHN_UNDEF]
    exact decide_eq_decide.mpr ⟨fun h => by rw [h]; exact this,fun h => UScalar.eq_of_val_eq (h.trans this.symm)⟩
  have call (n : Std.Usize) (z : Bool) : target_ranges.closure.Insts.CoreOpsFunctionFnPairUsizeBoolBool.call neutral inst (object.symbols,d) (n,z) =
      ok (match object.symbols.val[n.val]? with | some s => neutral && z && decide (s.st_shndx.val = 0) || drop n.val | none => false) := by
    have found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Sym) object.symbols n = ok object.symbols.val[n.val]? := by
      simp [core.slice.Slice.get,core.slice.index.Usize.get]
    change (core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Sym) object.symbols n >>= fun o =>
      core.option.Option.is_some_and (target_ranges.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared6SymBool neutral inst) o
        ((z,d,n) : target_ranges.closure.closure D neutral)) = _
    rw [found]
    refine (bind_tc_ok _ _).trans ?_
    cases object.symbols.val[n.val]? with
    | none => rfl
    | some s =>
      simp only [core.option.Option.is_some_and,target_ranges.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared6SymBool.call_once,bald_elf_abi.Sym.is_undef,
        bind_ok,undef]
      cases neutral <;> cases z <;> cases decide (s.st_shndx.val = 0) <;> first | rfl | exact given.drops n
  have asks : ∀ y ∈ rs, ranges.closure.Insts.CoreOpsFunctionFnOnceTupleRelaBool.call_once
      (target_ranges.closure.Insts.CoreOpsFunctionFnPairUsizeBoolBool neutral inst) (object.symbols,d) y = ok (names neutral object.symbols.val drop y) := by
    intro y _
    obtain ⟨s,ran,isS⟩ := sym_exact y
    obtain ⟨k,ran',isK⟩ := kind_exact y
    have cast : (UScalar.cast .Usize s : Std.Usize).val = y.r_info.val/2^32 := by
      rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp),isS]
    have zero : decide (k = 0#u32) = decide (y.r_info.val%2^32 = 0) := by
      rw [← isK]; exact decide_eq_decide.mpr ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    unfold ranges.closure.Insts.CoreOpsFunctionFnOnceTupleRelaBool.call_once names
    simp only [ran,ran',bind_ok,lift,call,cast,zero]
  obtain ⟨v,run,held⟩ := ranges_exact reader table sorted asks is small read long
  refine ⟨v,?_,held⟩
  simp only [target_ranges,given.bytes,given.little,bind_ok,run]

/-- **`dead_ranges` returns the records that only belong to dropped code**, in the order of the section. -/
theorem dead_exact (reader : Reader σ) {D : Type} {inst : core.ops.function.Fn D Std.Usize Bool} {d : D} {drop : Nat → Bool} {object : bald_input_types.ObjectFile (σ := σ)}
    {section_ : Std.Usize} {data : Slice Std.U8} (given : Given inst d drop object section_ data) {t : bald_reloc_records.Relocations} {rs : List bald_elf_abi.Rela}
    (table : Table t rs) (sorted : rs.Pairwise (·.r_offset.val ≤ ·.r_offset.val)) {c : SystemLink.Contribution} (is : c.data = LinkBytes.bytes data.val)
    (small : data.val.length < 2^32-16) {all : _root_.Array Record} (read : SystemLink.Frames.records c = .ok all)
    (long : ∀ r ∈ all, r.cie.isSome = true → 12 ≤ r.size) :
    ∃ v, dead_ranges inst object section_ t d = ok v ∧ List.Forall₂ isPair v.val (answer (gone rs (bad object.symbols.val drop)) all.toList) :=
  target_exact true reader given table sorted is small read long

/-- `collected_ranges` does the same, but does not count a relocation of type 0. -/
theorem collected_exact (reader : Reader σ) {D : Type} {inst : core.ops.function.Fn D Std.Usize Bool} {d : D} {drop : Nat → Bool} {object : bald_input_types.ObjectFile (σ := σ)}
    {section_ : Std.Usize} {data : Slice Std.U8} (given : Given inst d drop object section_ data) {t : bald_reloc_records.Relocations} {rs : List bald_elf_abi.Rela}
    (table : Table t rs) (sorted : rs.Pairwise (·.r_offset.val ≤ ·.r_offset.val)) {c : SystemLink.Contribution} (is : c.data = LinkBytes.bytes data.val)
    (small : data.val.length < 2^32-16) {all : _root_.Array Record} (read : SystemLink.Frames.records c = .ok all)
    (long : ∀ r ∈ all, r.cie.isSome = true → 12 ≤ r.size) :
    ∃ v, collected_ranges inst object section_ t d = ok v ∧ List.Forall₂ isPair v.val (answer (gone rs (names false object.symbols.val drop)) all.toList) :=
  target_exact false reader given table sorted is small read long

/-- What the reader found of one record. -/
theorem framed {c : SystemLink.Contribution} : ∀ {pos next : Nat} {rs : List Record}, Split c .x86 pos next rs → ∀ r ∈ rs, ∃ n id : Nat,
    Relr.Elf.number c.data r.start 4 = n ∧ Relr.Elf.number c.data (r.start+4) 4 = id ∧ 4 ≤ n ∧ n < 2^32-16 ∧ r.size = 4+n ∧ r.start+r.size ≤ c.data.size ∧
      (id = 0 ↔ r.cie = none) := by
  intro pos next rs s
  induction s with
  | done => simp
  | @more p next after relocs rs n id length ident long short inside back rows rest ih =>
    intro r m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨n,id,length,ident,long,by omega,rfl,by simp only; omega,by by_cases h : id = 0 <;> simp [h]⟩
    · exact ih r m

theorem retained {T F : Type} (pred : core.ops.function.FnMut F T Bool) (f : F) (p : T → Bool) : ∀ (xs : List T), (∀ x ∈ xs, pred.call_mut f x = ok (p x,f)) →
    alloc.vec.retainList pred f xs = ok (xs.filter p)
  | [], _ => rfl
  | x :: xs, h => by
    rw [alloc.vec.retainList,h x List.mem_cons_self]
    have := retained pred f p xs fun y m => h y (List.mem_cons_of_mem _ m)
    cases e : p x <;> simp [this,e]

theorem number_part (data : List Std.U8) (a b k : Nat) (fits : k+4 ≤ b-a) (within : b ≤ data.length) :
    Relr.Elf.number (LinkBytes.bytes ((data.take b).drop a)) k 4 = Relr.Elf.number (LinkBytes.bytes data) (a+k) 4 := by
  rw [LinkFields.number_unsigned _ _ _ (by simp; omega),LinkFields.number_unsigned _ _ _ (by omega)]
  refine congrArg Stub.unsigned (List.ext_getElem? fun i => ?_)
  simp only [Stub.field,List.getElem?_take,List.getElem?_drop,Nat.add_assoc]
  split
  · rw [ite_eq_left (by omega)]
  · rfl

theorem filtered {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
    (∀ x y, x ∈ xs → y ∈ ys → R x y → p x = q y) → List.Forall₂ R (xs.filter p) (ys.filter q)
  | _, _, .nil, _ => .nil
  | _, _, .cons (a := x) (b := y) one more, h => by
    have ih := filtered more fun a b ma mb => h a b (List.mem_cons_of_mem _ ma) (List.mem_cons_of_mem _ mb)
    have := h x y List.mem_cons_self List.mem_cons_self one
    cases e : q y with
    | true => rw [e] at this; rw [List.filter_cons_of_pos this,List.filter_cons_of_pos e]; exact .cons one ih
    | false => rw [e] at this; rw [List.filter_cons_of_neg (by simp [this]),List.filter_cons_of_neg (by simp [e])]; exact ih

theorem partner {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | _, _, .cons (a := x) (b := y) one more, z, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨y,List.mem_cons_self,one⟩
    · obtain ⟨y,a,b⟩ := partner more z m; exact ⟨y,List.mem_cons_of_mem _ a,b⟩

/-- **`dead_fde_ranges` returns only the FDEs of dropped code**: LLD keeps their CIEs. -/
theorem fde_ranges_exact (reader : Reader σ) {D : Type} {inst : core.ops.function.Fn D Std.Usize Bool} {d : D} {drop : Nat → Bool} {object : bald_input_types.ObjectFile (σ := σ)}
    {section_ : Std.Usize} {data : Slice Std.U8} (given : Given inst d drop object section_ data) {t : bald_reloc_records.Relocations} {rs : List bald_elf_abi.Rela}
    (table : Table t rs) (sorted : rs.Pairwise (·.r_offset.val ≤ ·.r_offset.val)) {c : SystemLink.Contribution} (is : c.data = LinkBytes.bytes data.val)
    (small : data.val.length < 2^32-16) {all : _root_.Array Record} (read : SystemLink.Frames.records c = .ok all)
    (long : ∀ r ∈ all, r.cie.isSome = true → 12 ≤ r.size) :
    ∃ v, dead_fde_ranges inst object section_ t d = ok v ∧
      List.Forall₂ isPair v.val ((all.toList.filter (gone rs (bad object.symbols.val drop))).map pair) := by
  obtain ⟨v,run,held⟩ := dead_exact reader given table sorted is small read long
  generalize gd : gone rs (bad object.symbols.val drop) = g at held ⊢
  have fdes : ∀ r, g r = true → r.cie.isSome = true := fun r h => by
    rw [← gd] at h; unfold gone at h; rw [Bool.and_eq_true] at h; exact h.1
  obtain ⟨s,_⟩ := SystemLink.Frames.split read
  -- The records behind the ranges.
  let found : List Record := if all.toList.any g then all.toList.filter (dead g all.toList) else []
  have isFound : List.Forall₂ (fun x r => isPair x (pair r)) v.val found := by
    have : answer g all.toList = found.map pair := by unfold answer; simp only [found]; split <;> rfl
    rw [this] at held
    exact List.forall₂_map_right_iff.mp held
  have among : ∀ r ∈ found, r ∈ all.toList := by
    intro r m
    simp only [found] at m
    split at m
    · exact List.mem_of_mem_filter m
    · simp at m
  have once : (all.toList.map (·.start)).Nodup := List.pairwise_map.mpr ((increasing s).imp fun h => Nat.ne_of_lt h)
  classical
  -- Whether the record at a range is an FDE.
  let p : core.ops.range.Range Std.U64 → Bool := fun x => decide (∃ r ∈ all.toList, r.start = x.start.val ∧ r.cie.isSome = true)
  have isP : ∀ x r, r ∈ all.toList → isPair x (pair r) → p x = r.cie.isSome := by
    intro x r m h
    have start : x.start.val = r.start := h.1
    cases e : r.cie.isSome with
    | true => exact decide_eq_true ⟨r,m,start.symm,e⟩
    | false =>
      refine decide_eq_false ?_
      rintro ⟨q,mq,a,b⟩
      have : q = r := List.inj_on_of_nodup_map once mq m (a.trans start)
      rw [this,e] at b; cases b
  have asks : ∀ x ∈ v.val, (dead_fde_ranges.closure.Insts.CoreOpsFunctionFnMutTupleShared7RangeU64Bool inst).call_mut (data,object) x = ok (p x,(data,object)) := by
    intro x m
    obtain ⟨r,mr,h⟩ := partner isFound x m
    rw [isP x r (among r mr) h]
    obtain ⟨n,id,len,ident,long_,short,size,within,which⟩ := framed s r (among r mr)
    rw [is] at len ident within
    have within : r.start+r.size ≤ data.val.length := by simpa using within
    have a : x.start.val = r.start := h.1
    have b : x.end.val = r.start+r.size := h.2
    have narrow (k : Std.U64) (small : k.val < 2^32) : (UScalar.cast .Usize k : Std.Usize).val = k.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega) (by rcases System.Platform.numBits_eq with e | e <;> simp [e])))
    have a' := (narrow x.start (by omega)).trans a
    have b' := (narrow x.end (by omega)).trans b
    obtain ⟨part,cut,isPart,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨UScalar.cast .Usize x.start,UScalar.cast .Usize x.end⟩ data
      (by change (UScalar.cast .Usize x.start : Std.Usize).val ≤ (UScalar.cast .Usize x.end : Std.Usize).val; omega)
      (by change (UScalar.cast .Usize x.end : Std.Usize).val ≤ data.val.length; omega))
    have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨UScalar.cast .Usize x.start,UScalar.cast .Usize x.end⟩ = ok part := cut
    have isPart : part.val = (data.val.take (r.start+r.size)).drop r.start := by
      rw [isPart]
      change data.val.slice (UScalar.cast .Usize x.start : Std.Usize).val (UScalar.cast .Usize x.end : Std.Usize).val = _
      rw [a',b',List.slice,List.drop_take]
    have partLen : part.val.length = 4+n := by rw [isPart]; simp; omega
    obtain ⟨y,to_,next,_,_,isId,_⟩ := one (data := part) 0#usize n id
      (by rw [isPart,show (0#usize : Std.Usize).val = 0 from rfl,number_part _ _ _ _ (by omega) within]; exact len)
      (by rw [isPart,show (0#usize : Std.Usize).val = 0 from rfl,number_part _ _ _ _ (by omega) within]; exact ident)
      long_ (by omega) (by rw [partLen]; simp)
    have fde : decide (y.id.val ≠ 0) = r.cie.isSome := by
      rw [isId]
      cases e : r.cie with
      | none => simp [which.mpr e]
      | some o => simpa using fun h => by have := which.mp h; rw [e] at this; cases this
    change dead_fde_ranges.closure.Insts.CoreOpsFunctionFnMutTupleShared7RangeU64Bool.call_mut inst (data,object) x = _
    unfold dead_fde_ranges.closure.Insts.CoreOpsFunctionFnMutTupleShared7RangeU64Bool.call_mut
    simp only [lift,bind_ok,cut,given.little,Bool.false_eq_true,ite_false,reader.records,_root_.bald_eh_frame_read.records,reader.next,next,uncurry_apply_pair,Option.map,
      core.option.Option.is_some_and,dead_fde_ranges.closure.closure.Insts.CoreOpsFunctionFnOnceTupleResultEntryErrorBool.call_once,reader.is_fde,fde]
    cases r.cie.isSome <;> exact bind_tc_ok _ _
  have kept : (alloc.vec.Vec.from (v.val.filter p) ((List.length_filter_le _ _).trans v.property)).val = v.val.filter p := by simp
  refine ⟨.from (v.val.filter p) ((List.length_filter_le _ _).trans v.property),?_,?_⟩
  · have retains : alloc.vec.Vec.retain (dead_fde_ranges.closure.Insts.CoreOpsFunctionFnMutTupleShared7RangeU64Bool inst) v (data,object) =
        ok (.from (v.val.filter p) ((List.length_filter_le _ _).trans v.property)) := by
      unfold alloc.vec.Vec.retain
      rw [retained _ _ p v.val asks]
      simp [(List.length_filter_le p v.val).trans v.property]
    simp only [dead_fde_ranges,run,given.bytes,bind_ok]
    exact retains
  · rw [kept,List.forall₂_map_right_iff]
    have same : all.toList.filter g = found.filter (·.cie.isSome) := by
      simp only [found]
      split
      · rw [List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        unfold dead
        cases e : x.cie.isSome with
        | true => simp
        | false =>
          have : g x = false := by
            by_contra h
            have := fdes x (by simpa using h)
            rw [e] at this; cases this
          simp [this]
      · rename_i none_
        exact List.filter_eq_nil_iff.mpr fun x m h => none_ (List.any_eq_true.mpr ⟨x,m,h⟩)
    rw [same]
    exact filtered isFound fun x r _ mr h => isP x r (among r mr) h

#print axioms fde_ranges_exact
/-- Where ranges that follow each other without gaps end. -/
def follow : Nat → List (Nat × Nat) → Option Nat
  | at_, [] => some at_
  | at_, p :: ps => if p.1 = at_ then follow p.2 ps else none

theorem whole_loop (bytes : Slice Std.U8) (dead : Slice (core.ops.range.Range Std.U64)) : ∀ (l : List (core.ops.range.Range Std.U64)) (i : Nat) (at_ : Std.U64),
    dead.val.drop i = l → ∃ b, all_records_dead_loop ⟨dead,i⟩ bytes dead at_ = ok b ∧
      (b = true ↔ dead.val ≠ [] ∧ ∃ e, follow at_.val (l.map spans) = some e ∧ e ≤ bytes.val.length ∧ ∀ x ∈ bytes.val.drop e, x = 0#u8)
  | [], i, at_, rest => by
    have next := LoopRounds.noItem dead i rest
    by_cases empty : dead.val = []
    · have nothing : core.slice.Slice.is_empty dead = ok true := by simp [core.slice.Slice.is_empty,Slice.length,empty]
      refine ⟨false,LoopRounds.last ?_,by simp [empty]⟩
      simp only [all_records_dead_loop.body,next,bind_ok,uncurry_apply_pair,nothing,ite_true]
    · have something : core.slice.Slice.is_empty dead = ok false := by simp [core.slice.Slice.is_empty,Slice.length,empty]
      have tail (s : Slice Std.U8) : all_records_dead.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU8Bool.call_once () s = ok (s.val.all fun x => decide (x = 0#u8)) := by
        have all_ := core.slice.iter.IteratorSliceIter.all_eq all_records_dead.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared3U8Bool ()
          (fun x => decide (x = 0#u8)) (fun x => rfl) s 0
        simp only [all_records_dead.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU8Bool.call_once,core.slice.Slice.iter,bind_ok,all_,uncurry_apply_pair,List.drop_zero]
      obtain ⟨o,try_,low,high⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec at_)
      have size := bytes.property
      by_cases fits : at_.val ≤ bytes.val.length
      · obtain ⟨n,rfl,isN⟩ := low (by omega)
        have got : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes { start := n } = ok (some (bytes.drop n)) := by
          simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get]
          rw [ite_eq_left (by simp only [Slice.length]; omega)]
        refine ⟨_,LoopRounds.last (y := (bytes.drop n).val.all fun x => decide (x = 0#u8)) ?_,?_⟩
        · simp only [all_records_dead_loop.body,next,bind_ok,uncurry_apply_pair,something,Bool.false_eq_true,ite_false,try_,core.result.Result.ok,core.option.Option.and_then,
            all_records_dead.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared2SliceU8.call_once,got,core.option.Option.is_some_and,tail]
        · simp [empty,follow,fits,isN]
      · refine ⟨false,LoopRounds.last ?_,by simp [empty,follow,fits]⟩
        by_cases wide : at_.val ≤ Std.Usize.max
        · obtain ⟨n,rfl,isN⟩ := low wide
          have got : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes { start := n } = ok none := by
            simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get]
            rw [ite_eq_right (by simp only [Slice.length]; omega)]
          simp only [all_records_dead_loop.body,next,bind_ok,uncurry_apply_pair,something,Bool.false_eq_true,ite_false,try_,core.result.Result.ok,core.option.Option.and_then,
            all_records_dead.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared2SliceU8.call_once,got,core.option.Option.is_some_and]
        · obtain rfl := high (by omega)
          simp only [all_records_dead_loop.body,next,bind_ok,uncurry_apply_pair,something,Bool.false_eq_true,ite_false,try_,core.result.Result.ok,core.option.Option.and_then,
            core.option.Option.is_some_and]
  | x :: l, i, at_, rest => by
    obtain ⟨next,rest',_⟩ := LoopRounds.item dead i x l rest
    by_cases same : x.start = at_
    · obtain ⟨b,run,is⟩ := whole_loop bytes dead l (i+1) x.end rest'
      refine ⟨b,(LoopRounds.more (y := ((⟨dead,i+1⟩ : core.slice.iter.Iter _),x.end)) ?_).trans run,?_⟩
      · simp only [all_records_dead_loop.body,next,bind_ok,uncurry_apply_pair,same]
        simp
      · rw [is]; simp [follow,spans,same]
    · refine ⟨false,LoopRounds.last ?_,?_⟩
      · simp only [all_records_dead_loop.body,next,bind_ok,uncurry_apply_pair]
        simp [same]
      · have : ¬ x.start.val = at_.val := fun h => same (UScalar.eq_of_val_eq h)
        simp [follow,spans,this]

theorem zeros : ∀ l : List Std.U8, (∀ x ∈ l, x = 0#u8) → Stub.unsigned l = 0
  | [], _ => rfl
  | x :: l, h => by
    rw [h x List.mem_cons_self]
    simp only [Stub.unsigned,zeros l fun y m => h y (List.mem_cons_of_mem _ m)]
    rfl

/-- Ranges of records that follow each other up to the zeros at the end leave out no record. -/
theorem none_left {c : SystemLink.Contribution} {data : List Std.U8} (is : c.data = LinkBytes.bytes data) (d : Record → Bool) {e : Nat} (rest : ∀ x ∈ data.drop e, x = 0#u8) :
    ∀ {pos next : Nat} {rs : List Record}, Split c .x86 pos next rs → follow pos ((rs.filter d).map pair) = some e → ∀ r ∈ rs, d r = true := by
  intro pos next rs s
  induction s with
  | done => simp
  | @more p next after relocs rs n id length ident long short inside back rows more ih =>
    intro run
    cases kept : d ⟨p,4+n,if (id == 0) = true then none else some (p+4-id),relocs⟩ with
    | true =>
      simp only [List.filter_cons,kept,ite_true,List.map_cons,follow,pair,← Nat.add_assoc] at run
      intro r m
      rcases List.mem_cons.mp m with rfl | m
      · exact kept
      · exact ih run r m
    | false =>
      simp only [List.filter_cons,kept,Bool.false_eq_true,ite_false] at run
      exfalso
      cases f : rs.filter d with
      | nil =>
        rw [f] at run
        obtain rfl : p = e := by simpa [follow] using run
        rw [is] at length inside
        have inside : p+4+n ≤ data.length := by simpa using inside
        have : n = 0 := by
          rw [← length]
          change Relr.Elf.number (LinkBytes.bytes data) p 4 = 0
          rw [LinkFields.number_unsigned _ _ _ (by omega)]
          exact zeros _ fun x m => rest x (List.mem_of_mem_take m)
        omega
      | cons x xs =>
        rw [f] at run
        have mine : x ∈ rs := List.mem_of_mem_filter (f ▸ List.mem_cons_self : x ∈ rs.filter d)
        have := FrameFile.starts more x mine
        have apart : ¬ x.start = p := by omega
        simp [follow,pair,apart] at run

/-- **`all_records_dead` only says yes if every record of the section belongs to dropped code.** `dead_` is what `dead_ranges` returned. It answers no if there
is something behind the end mark of the section. -/
theorem all_dead {c : SystemLink.Contribution} {data : Slice Std.U8} (is : c.data = LinkBytes.bytes data.val) {all : _root_.Array Record}
    (read : SystemLink.Frames.records c = .ok all) {g : Record → Bool} {dead_ : Slice (core.ops.range.Range Std.U64)}
    (held : List.Forall₂ isPair dead_.val (answer g all.toList)) :
    ∃ b, all_records_dead data dead_ = ok b ∧ (b = true → ∀ r ∈ all, dead g all.toList r = true) := by
  obtain ⟨s,_⟩ := SystemLink.Frames.split read
  obtain ⟨b,run,means⟩ := whole_loop data dead_ dead_.val 0 0#u64 rfl
  refine ⟨b,?_,fun yes r m => ?_⟩
  · unfold all_records_dead
    exact (bind_tc_ok _ _).trans run
  · obtain ⟨some_,e,ends,_,rest⟩ := means.mp yes
    rw [as_map.mp held] at ends
    unfold answer at ends held
    split at ends
    · exact none_left is _ rest s ends r (by simpa using m)
    · rename_i none_
      rw [ite_eq_right none_] at held
      exact absurd (by simpa using held) some_

#print axioms all_dead
#print axioms dead_exact
#print axioms collected_exact
end FrameDeadUses
