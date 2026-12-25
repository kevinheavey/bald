import PartialLoop
import PlanLoop

/-! **The symbol sizes that a plan writes** (`size_writes`, a loop of `build_patch_file`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_input_cache_patch_plan bald_input_cache_patch
open PlanParts (Record Id Fresh got)
namespace PlanSizes
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem size64 : UScalar.size .U64 = 2^64 := by rw [UScalar.size]; rfl

omit [Foreign σ] [Calls σ] in
/-- A sum of 64-bit offsets that returned, with and without overflow checks. -/
theorem sum {a b x : Std.U64} {r : Result Std.U64} (h : r = ok x) (added : r = a + b ∨ r = lift (a.wrapping_add b)) : x.val = (a.val + b.val) % 2^64 := by
  rcases added with rfl | rfl
  · have := UScalar.add_equiv a b
    rw [h] at this
    rw [← this.2.1]
    exact (Nat.mod_eq_of_lt x.hBounds).symm
  · obtain rfl := ok_injective h
    rw [← size64]
    exact Std.U64.wrapping_add_val_eq a b

omit [Foreign σ] [Calls σ] in
theorem product {a b x : Std.U64} {r : Result Std.U64} (h : r = ok x) (times : r = a * b ∨ r = lift (a.wrapping_mul b)) : x.val = (a.val * b.val) % 2^64 := by
  rcases times with rfl | rfl
  · have := UScalar.mul_equiv a b
    change UScalar.mul a b = ok x at h
    rw [h] at this
    rw [← this.2.1]
    exact (Nat.mod_eq_of_lt x.hBounds).symm
  · obtain rfl := ok_injective h
    rw [← size64]
    exact Std.U64.wrapping_mul_val_eq a b

omit [Foreign σ] [Calls σ] in
theorem offset {a b x : Std.Usize} {r : Result Std.Usize} (h : r = ok x) (times : r = a * b ∨ r = lift (a.wrapping_mul b)) :
    x.val = (a.val * b.val) % UScalar.size .Usize := by
  rcases times with rfl | rfl
  · have := UScalar.mul_equiv a b
    change UScalar.mul a b = ok x at h
    rw [h] at this
    rw [← this.2.1]
    exact (Nat.mod_eq_of_lt (by rw [UScalar.size]; exact x.hBounds)).symm
  · obtain rfl := ok_injective h
    exact Std.Usize.wrapping_mul_val_eq a b

/-- The symbol entry of 24 bytes at `entry` of the old output. -/
def Row (output : Slice Std.U8) (entry : Std.U64) (row : Std.Array Std.U8 24#usize) : Prop :=
  ∃ (at_ : Std.Usize) (rest : Slice Std.U8), at_.val = entry.val ∧
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) output ⟨at_⟩ = ok (some rest) ∧
    core.slice.Slice.first_chunk 24#usize rest = ok (some row)

/-- An indirect function's symbol, with the type `info` in the input, whose entry in the output names its stub: that is a plain function. -/
def Stub (info : Std.U8) (row : Std.Array Std.U8 24#usize) : Prop :=
  info &&& 15#u8 = bald_elf_types.STT_GNU_IFUNC ∧ ∃ b, Std.Array.index_usize row 4#usize = ok b ∧ b &&& 15#u8 = bald_elf_types.STT_FUNC

/-- Where the output has the size of a symbol whose entry is at `entry`, if it is to be written. The entry has the size `old`. One that names a stub has
the size zero, which stays. -/
def Place (output : Slice Std.U8) (info : Std.U8) (entry old : Std.U64) (f : Option Std.U64) : Prop :=
  ∃ row size, Row output entry row ∧ bald_binary_read.read_u64_le row.to_slice 16#usize = ok (some size) ∧
    ((f = none ∧ size = 0#u64 ∧ old ≠ 0#u64 ∧ Stub info row) ∨ ∃ at_, f = some at_ ∧ size = old ∧ at_.val = (entry.val + 16) % 2^64)

theorem size_field_sound {output : Slice Std.U8} {entry old : Std.U64} {info : Std.U8} {f} (run : size_field output entry info old = ok (some f)) :
    Place output info entry old f := by
  unfold size_field at run
  step_ run as r er
  step_ run as o eo
  rcases o with _ | at_ <;> (step_ run as c ec; have ec := ok_injective ec; subst ec; dsimp only at run)
  · simp [core.option.FromResidual.from_residual] at run
  have at_val : at_.val = entry.val := by
    obtain ⟨r',er',fits⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec entry)
    obtain rfl := ok_injective (er.symm.trans er')
    cases r with
    | Err _ => simp [core.result.Result.ok] at eo
    | Ok v =>
      simp [core.result.Result.ok] at eo
      subst eo
      by_cases top : entry.val ≤ Std.Usize.max
      · obtain ⟨x,e,v⟩ := fits.1 top
        cases e; exact v
      · cases fits.2 (by omega)
  asked run as rest e1
  asked run as row e2
  step_ run as low el
  obtain rfl := ok_injective el
  step_ run as stub eb
  have stub_ (h : stub = true) : Stub info row := by
    subst h
    split at eb
    · rename_i is
      step_ eb as b e4
      step_ eb as c e5
      obtain rfl := ok_injective e5
      exact ⟨is,b,e4,by simpa using ok_injective eb⟩
    · simp at eb
  step_ run as s es
  obtain rfl := ok_injective es
  asked run as size e3
  have here : Row output entry row := ⟨at_,rest,at_val,e1,e2⟩
  have some_ {i2 : Std.U64} {r : Result Std.U64} (add : r = entry + 16#u64 ∨ r = lift (entry.wrapping_add 16#u64)) (h : r = ok i2)
      (run : core.bool.Bool.then_some (decide (size = old)) (some i2) = ok (some f)) : Place output info entry old f := by
    by_cases same : size = old
    · simp [same,core.bool.Bool.then_some] at run
      exact ⟨row,size,here,e3,.inr ⟨i2,run.symm,same,sum h add⟩⟩
    · simp [same,core.bool.Bool.then_some] at run
  split at run
  · split at run
    · rename_i names
      by_cases zero : old = 0#u64
      · simp [zero,core.bool.Bool.then_some] at run
      · simp [zero,core.bool.Bool.then_some] at run
        exact ⟨row,_,here,e3,.inl ⟨run.symm,rfl,zero,stub_ names⟩⟩
    · step_ run as i2 e4
      exact some_ (by simp) e4 run
  · step_ run as i2 e4
    exact some_ (by simp) e4 run

/-- What the plan writes for a symbol with the entry `slot` of a table at `table` of the output, if it has one. -/
def Written (output : Slice Std.U8) (info : Std.U8) (table : Std.U64) (slot : Option Std.Usize) (old new : Std.U64) (w : Option FieldWrite) : Prop :=
  match slot with
  | none => w = none
  | some k => table ≠ 0#u64 ∧ ∃ entry f, entry.val = (table.val + k.val * 24) % 2^64 ∧ Place output info entry old f ∧ w = f.map fun at_ => { target := .Section, output_offset := at_, value := new, width := 8#u8 }

theorem slot_write_sound {output : Slice Std.U8} {table old new : Std.U64} {slot : Option Std.Usize} {info : Std.U8} {w}
    (run : slot_write output (table,slot) info old new = ok (some w)) : Written output info table slot old new w := by
  unfold slot_write at run
  cases slot with
  | none => exact (Option.some.inj (ok_injective run)).symm
  | some k =>
    obtain ⟨some_,run⟩ := PlanParts.otherwise run
    step_ run as wide ew
    obtain rfl := ok_injective ew
    step_ run as off eo
    step_ run as entry ee
    asked run as f ef
    step_ run as w' em
    obtain rfl := Option.some.inj (ok_injective run)
    refine ⟨some_,entry,f,?_,size_field_sound ef,?_⟩
    · have wide : (UScalar.cast .U64 k).val = k.val := by simp
      have p : off.val = (k.val * 24) % 2^64 := by rw [← wide]; exact product (b := 24#u64) eo (by simp)
      rw [sum (a := table) (b := off) ee (by simp),p,Nat.add_mod_mod]
    · cases f with
      | none => exact (ok_injective em).symm
      | some at_ =>
        unfold core.option.Option.map at em
        dsimp only at em
        step_ em as made ea
        obtain rfl := ok_injective em
        obtain rfl := ok_injective ea
        rfl

/-- The tables of symbols in the output. -/
structure Tables where
  output : Slice Std.U8
  symtab : Std.U64
  dynsym : Std.U64

/-- The section of symbol `k`, whose entry in the symbol table `i` is `e`: its index field, or for the value `SHN_XINDEX` the entry in the table of
extended indices. -/
def Home (fp : bald_input_fingerprint.Fingerprint) (data : Slice Std.U8) (i k : Std.Usize) (e : Slice Std.U8) (home : Std.Usize) : Prop :=
  ∃ (x y : Std.U8) (raw : Std.U16) (wide : Option Std.U32), Slice.index_usize e 6#usize = ok x ∧ Slice.index_usize e 7#usize = ok y ∧
    raw = core.num.U16.from_le_bytes (Std.Array.make 2#usize [x,y]) ∧ symbol_home raw wide = ok (some home) ∧
    (raw = bald_elf_types.SHN_XINDEX → ∃ table, size_writes.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared6SliceU8.call_once
        (data,alloc.vec.Vec.len fp.secs,i) () = ok table ∧
      core.option.Option.and_then size_writes.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared6SliceU8OptionU32 table k = ok wide)

/-- The entry that the record has for symbol `id` in the symbol table. -/
def static_entry (pb : Record) (id : bald_input_types.SymbolId) : Result (Option Std.Usize) := do
  let o ← std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bald_input_types.SymbolId) bald_input_types.SymbolId.Insts.CoreCmpEq pb.sym_slots id
  core.option.Option.map size_writes.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared6SymbolTableIdUsize o ()
/-- The one in the table of dynamic symbols. -/
def dynamic_entry (pb : Record) (id : bald_input_types.SymbolId) : Result (Option Std.Usize) := do
  let o ← std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bald_input_types.SymbolId) bald_input_types.SymbolId.Insts.CoreCmpEq pb.dynsym_slots id
  core.option.Option.map size_writes.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared6DynamicSymbolIdUsize o ()

/-- The entries that symbol `id` has, of the type and binding `info`. A local symbol has no dynamic one. -/
def Entries (pb : Record) (id : bald_input_types.SymbolId) (info : Std.U8) (slot exported : Option Std.Usize) : Prop :=
  static_entry pb id = ok slot ∧ ∃ bind : Std.U8, info >>> 4#i32 = ok bind ∧
    ((bind ≠ 0#u8 ∧ pb.has_dynsym = true ∧ dynamic_entry pb id = ok exported) ∨ ((bind = 0#u8 ∨ pb.has_dynsym = false) ∧ exported = none))

/-- **The new sizes of one symbol**, `k` in the input. `patched` has the sections with new bytes, and `sec` is the input's symbol table,
its section `i`. -/
def Resized (pb : Record) (fp : bald_input_fingerprint.Fingerprint) (data : Slice Std.U8) (i : Std.Usize) (sec : Fresh) (patched : Slice Bool) (output : Slice Std.U8)
    (k : Std.Usize) (ws : List FieldWrite) : Prop :=
  ∃ (id : bald_input_types.SymbolId) (now was : Std.U32), bald_input_types.SymbolId.from_usize_unchecked k = ok id ∧ fp.sym_sizes.val[k.val]? = some now ∧ pb.sym_sizes.val[k.val]? = some was ∧
    ((now = was ∧ ws = []) ∨ now ≠ was ∧
      ∃ (a b home : Std.Usize) (e : Slice Std.U8) (info : Std.U8) (start size new old : Std.U64) (slot exported : Option Std.Usize) (w v : Option FieldWrite),
        -- The entry in the input, and its section, whose bytes are written anew.
        a.val = (sec.body.offset.val + 24 * k.val) % UScalar.size .Usize ∧ b.val = (a.val + 24) % UScalar.size .Usize ∧
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨a,b⟩ = ok e ∧ Slice.index_usize e 4#usize = ok info ∧
        Home fp data i k e home ∧ Slice.index_usize patched home = ok true ∧
        bald_binary_read.read_u64_le e 8#usize = ok (some start) ∧ bald_binary_read.read_u64_le e 16#usize = ok (some size) ∧
        -- The sizes that the new link and the old one write.
        linked_sizes rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher pb.deletions home start size (core.convert.num.FromU64U32.from was) = ok (new,old) ∧ Entries pb id info slot exported ∧
        Written output info pb.out_symtab_off slot old new w ∧ Written output info pb.out_dynsym_off exported old new v ∧ ws = w.toList ++ v.toList)

/-- Go on behind the same place `off + base` once more. The build without overflow checks also has the product `off` once more. -/
macro "again" run:ident off:ident at_:ident : tactic => `(tactic| (
  step_ $run as x ex
  first
    | (have same := ok_injective ($at_:ident |>.symm.trans ex); subst same)
    | (have same := ok_injective ($off:ident |>.symm.trans ex); subst same
       step_ $run as y ey
       have same := ok_injective ($at_:ident |>.symm.trans ey); subst same)))

theorem size_writes_sound {pb : Record} {fp : bald_input_fingerprint.Fingerprint} {data output : Slice Std.U8} {i : Std.Usize} {patched : Slice Bool} {ws}
    (run : size_writes pb fp data i patched output = ok (some ws)) :
    ∃ (sec : Fresh) (each : List (List FieldWrite)), alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Fresh) fp.secs i = ok sec ∧
      ws.val = each.flatten ∧ each.length = fp.sym_sizes.val.length ∧
      ∀ (k : Std.Usize) m, each[k.val]? = some m → Resized pb fp data i sec patched output k m := by
  unfold size_writes at run
  step_ run as sec e_
  step_ run as extended ex
  obtain rfl := ok_injective ex
  step_ run as olds eo
  have olds_ : olds.val = pb.sym_sizes.val := by
    obtain rfl := ok_injective eo
    rfl
  unfold size_writes_loop at run
  have ends := PartialLoop.returns
    (fun x : core.ops.range.Range Std.Usize × alloc.vec.Vec FieldWrite => ∃ each : List (List FieldWrite),
      x.1.start.val = each.length ∧ x.1.end.val = fp.sym_sizes.val.length ∧ each.length ≤ fp.sym_sizes.val.length ∧ x.2.val = each.flatten ∧
      ∀ (k : Std.Usize) m, each[k.val]? = some m → Resized pb fp data i sec patched output k m)
    (fun r => ∀ ws, r = some ws → ∃ each : List (List FieldWrite), ws.val = each.flatten ∧ each.length = fp.sym_sizes.val.length ∧
      ∀ (k : Std.Usize) m, each[k.val]? = some m → Resized pb fp data i sec patched output k m) ?_
    ⟨[],by simp,by simp,by simp,by simp,by simp⟩ run
  · obtain ⟨each,all⟩ := ends ws rfl
    exact ⟨sec,each,e_,all⟩
  clear run
  rintro ⟨⟨lo,hi⟩,ws⟩ r ⟨each,at_,stop,le,sum_,done_⟩ body
  dsimp only at at_ stop sum_
  unfold size_writes_loop.body at body
  step_ body as ⟨found,it'⟩ ef
  by_cases more : lo.val < hi.val
  case neg =>
    obtain ⟨rfl,rfl⟩ : found = none ∧ it' = ⟨lo,hi⟩ := by
      simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,more] at ef
      exact ⟨ef.1.symm,ef.2.symm⟩
    obtain rfl := ok_injective body
    rintro _ ⟨⟩
    exact ⟨each,sum_,by omega,done_⟩
  obtain ⟨next,rfl,rfl,after⟩ : ∃ next, found = some lo ∧ it' = ⟨next,hi⟩ ∧ next.val = lo.val + 1 := by
    obtain ⟨⟨a,b⟩,run,rfl,v,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo,hi⟩ more)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective (ef.symm.trans run))
    exact ⟨_,rfl,rfl,v⟩
  step_ body as id_ ei
  step_ body as now en
  step_ body as was ew
  have now_ : fp.sym_sizes.val[lo.val]? = some now := PartialLoop.got _ en
  have was_ : pb.sym_sizes.val[lo.val]? = some was := by
    rw [← olds_]
    unfold Slice.index_usize at ew
    split at ew
    · simp at ew
    · rename_i eq; rw [← ok_injective ew]; exact eq
  -- The loop goes on with the fields `m` of this symbol.
  have on {m : List FieldWrite} {v : alloc.vec.Vec FieldWrite} (h : v.val = ws.val ++ m) (is : Resized pb fp data i sec patched output lo m) :
      ∃ each : List (List FieldWrite), next.val = each.length ∧ hi.val = fp.sym_sizes.val.length ∧ each.length ≤ fp.sym_sizes.val.length ∧
        v.val = each.flatten ∧ ∀ (k : Std.Usize) m, each[k.val]? = some m → Resized pb fp data i sec patched output k m := by
    refine ⟨each ++ [m],by simp [after,at_],stop,by simp; omega,by rw [h,sum_]; simp,fun k t at' => ?_⟩
    rcases Nat.lt_trichotomy k.val each.length with lt | eq | gt
    · rw [List.getElem?_append_left lt] at at'
      exact done_ k t at'
    · obtain rfl : k = lo := UScalar.eq_of_val_eq (eq.trans at_.symm)
      rw [eq] at at'
      simp at at'
      exact at' ▸ is
    · rw [List.getElem?_eq_none (by simp; omega)] at at'
      cases at'
  split at body
  · rename_i same
    obtain rfl := ok_injective body
    exact on (m := []) (by simp) ⟨id_,now,was,ei,now_,was_,.inl ⟨same,rfl⟩⟩
  rename_i differ
  step_ body as _ _a
  step_ body as _ _a
  split at body
  · obtain rfl := ok_injective body; rintro _ ⟨⟩
  step_ body as off eoff
  step_ body as a ea
  again body eoff ea
  step_ body as b eb
  step_ body as e ee
  step_ body as info ei4
  step_ body as x ex
  step_ body as y ey
  step_ body as raw er
  obtain rfl := ok_injective er
  step_ body as wide ew
  step_ body as home eh
  rcases home with _ | home <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
  · step_ body as c ec
    obtain rfl := ok_injective ec
    obtain rfl := ok_injective body
    rintro _ ⟨⟩
  split at body
  · obtain rfl := ok_injective body; rintro _ ⟨⟩
  step_ body as anew en'
  cases anew with
  | false => obtain rfl := ok_injective body; rintro _ ⟨⟩
  | true =>
  rw [ite_eq_left rfl] at body
  step_ body as start es
  rcases start with _ | start <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
  · step_ body as c ec
    obtain rfl := ok_injective ec
    obtain rfl := ok_injective body
    rintro _ ⟨⟩
  step_ body as size ez
  rcases size with _ | size <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
  · step_ body as c ec
    obtain rfl := ok_injective ec
    obtain rfl := ok_injective body
    rintro _ ⟨⟩
  step_ body as rec er
  obtain rfl := ok_injective er
  step_ body as ⟨new,old⟩ el
  step_ body as o4 e4
  step_ body as slot e5
  step_ body as w ew'
  rcases w with _ | w <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
  · step_ body as c ec
    obtain rfl := ok_injective ec
    obtain rfl := ok_injective body
    rintro _ ⟨⟩
  step_ body as ws1 e1
  step_ body as bind e6
  step_ body as exported e7
  have entries : Entries pb id_ info slot exported := by
    refine ⟨by unfold static_entry; rw [e4,bind_ok]; exact e5,bind,e6,?_⟩
    by_cases b : bind = 0#u8
    · simp only [b,bne_self_eq_false,Bool.false_eq_true,ite_false] at e7
      exact .inr ⟨.inl b,(ok_injective e7).symm⟩
    · simp only [bne_iff_ne,ne_eq,b,not_false_eq_true,ite_true] at e7
      cases d : pb.has_dynsym with
      | false => rw [d] at e7; exact .inr ⟨.inr rfl,(ok_injective e7).symm⟩
      | true => rw [d] at e7; exact .inl ⟨b,rfl,e7⟩
  have home_ : Home fp data i lo e home := by
    refine ⟨x,y,_,wide,ex,ey,rfl,eh,fun is => ?_⟩
    rw [ite_eq_left is] at ew
    step_ ew as table et
    exact ⟨table,et,ew⟩
  have a_ : a.val = (sec.body.offset.val + 24 * lo.val) % UScalar.size .Usize := by
    have p : off.val = (24 * lo.val) % UScalar.size .Usize := offset (a := 24#usize) (b := lo) eoff (by simp)
    rw [PlanParts.sum (a := sec.body.offset) (b := off) ea (by simp),p,Nat.add_mod_mod]
  have ends {v} (h : slot_write output (pb.out_dynsym_off,exported) info old new = ok (some v)) {ws2} (e2 : alloc.vec.Vec.extend
      (core.iter.traits.collect.IntoIteratorOption FieldWrite) ws1 v = ok ws2) := on (m := w.toList ++ v.toList)
    (by rw [PlanLoop.extended rfl (.ofOption v) e2,PlanLoop.extended rfl (.ofOption w) e1,List.append_assoc])
    ⟨id_,now,was,ei,now_,was_,.inr ⟨differ,a,b,home,e,info,start,size,new,old,slot,exported,w,v,
      a_,PlanParts.sum (a := a) (b := 24#usize) eb (by simp),ee,ei4,home_,en',es,ez,el,entries,slot_write_sound ew',slot_write_sound h,rfl⟩⟩
  split at body
  · split at body
    · obtain rfl := ok_injective body; rintro _ ⟨⟩
    step_ body as v ev
    rcases v with _ | v <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
    · step_ body as c ec
      obtain rfl := ok_injective ec
      obtain rfl := ok_injective body
      rintro _ ⟨⟩
    step_ body as ws2 e2
    obtain rfl := ok_injective body
    exact ends ev e2
  · step_ body as v ev
    rcases v with _ | v <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
    · step_ body as c ec
      obtain rfl := ok_injective ec
      obtain rfl := ok_injective body
      rintro _ ⟨⟩
    step_ body as ws2 e2
    obtain rfl := ok_injective body
    exact ends ev e2

#print axioms size_field_sound
#print axioms slot_write_sound
#print axioms size_writes_sound

end PlanSizes
