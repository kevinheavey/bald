import WasmExportOrder

/-! The exports that `bald_wasm_image_sections` makes for things of the linker's own. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList WasmExportOrder
namespace WasmExportOwn
deriving instance DecidableEq for bald_wasm_options.SyntheticGlobal

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The string has these bytes. -/
def Named (s : String) (n : Str) : Prop := s.toByteArray = n.utf8

/-- Rows with these names, kinds and indices come at the end. -/
def Adds (own : List (Str × Std.U8 × Std.U32)) (rows rows' : List Row) : Prop :=
  ∃ new, rows' = rows ++ new ∧ List.Forall₂ (fun o x => Named x.1 o.1 ∧ x.2 = o.2) own new

theorem Adds.none (rows : List Row) : Adds [] rows rows := ⟨[],by simp,.nil⟩

theorem Adds.one {rows rows' : alloc.vec.Vec Row} {s : String} {n : Str} {k : Std.U8} {i : Std.U32} (h : Named s n)
    (pushed : alloc.vec.Vec.push rows (s,k,i) = ok rows') : Adds [(n,k,i)] rows.val rows'.val :=
  ⟨_,push_vec pushed,.cons ⟨h,rfl⟩ .nil⟩

theorem Adds.trans {a b : List (Str × Std.U8 × Std.U32)} {x y z : List Row} (h : Adds a x y) (g : Adds b y z) : Adds (a ++ b) x z := by
  obtain ⟨n,rfl,hn⟩ := h
  obtain ⟨m,rfl,hm⟩ := g
  exact ⟨n ++ m,by simp,List.rel_append hn hm⟩

theorem from_named {n : Str} {s : String} (h : alloc.string.String.Insts.CoreConvertFromShared0Str.from n = ok s) : Named s n := by
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from at h
  split at h
  · rename_i t e
    cases same h
    unfold String.fromUTF8? at e
    split at e
    · cases e; rfl
    · cases e
  · simp at h

theorem named_eq {s : String} {n : Str} (h : alloc.string.String.bytes s = n.val) : Named s n := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [Str.utf8,← h,alloc.string.String.bytes,List.map_map]
  refine ((List.map_congr_left fun b _ => ?_).trans (List.map_id _)).symm
  change UInt8.ofNat b.toNat = b
  simp

theorem memory_exact {n : Option Str} {taken : Bool} {rows rows' : alloc.vec.Vec Row}
    (run : exports.memory n taken rows = ok (.Ok (),rows')) : Adds (n.toList.map fun n => (n,2#u8,0#u32)) rows.val rows'.val := by
  unfold exports.memory at run
  cases n with
  | none => cases same run; exact .none _
  | some n =>
    obtain ⟨b,_,run⟩ := bind_ok.mp run
    split at run
    · iterate 3 obtain ⟨_,_,run⟩ := bind_ok.mp run
      cases same run
    · obtain ⟨s,name_,run⟩ := bind_ok.mp run
      obtain ⟨_,pushed,run⟩ := bind_ok.mp run
      cases same run
      exact .one (from_named name_) pushed

/-- A symbol with the name of the table has to be a table. -/
theorem table_exact {t : Option Std.U32} {memory : Option Str} {symbol : Option Ref} {patcher} {rows rows' : alloc.vec.Vec Row}
    (run : exports.table t memory symbol patcher rows = ok (.Ok (),rows')) :
    Adds (if symbol.isNone then t.toList.map fun t => (exports.TABLE,1#u8,t) else []) rows.val rows'.val ∧
      ∀ r, symbol = some r → t.isSome = true → ∃ v o y, bald_wasm_object.numbering.FinalInputs.objects patcher.inputs = ok v ∧
        v.val[r.1.val]? = some o ∧ o.symbols.val[r.2.val]? = some y ∧ y.kind = 5#u8 := by
  unfold exports.table at run
  cases t with
  | none => cases same run; exact ⟨by simpa using Adds.none _,by simp⟩
  | some t =>
    iterate 2 obtain ⟨_,_,run⟩ := bind_ok.mp run
    split at run
    · iterate 3 obtain ⟨_,_,run⟩ := bind_ok.mp run
      cases same run
    · cases symbol with
      | none =>
        obtain ⟨s,name_,run⟩ := bind_ok.mp run
        obtain ⟨_,pushed,run⟩ := bind_ok.mp run
        cases same run
        exact ⟨.one (from_named name_) pushed,by simp⟩
      | some r =>
        obtain ⟨v,hv,run⟩ := bind_ok.mp run
        obtain ⟨o,ho,run⟩ := bind_ok.mp run
        obtain ⟨y,hy,run⟩ := bind_ok.mp run
        obtain ⟨b,is,run⟩ := bind_ok.mp run
        obtain ⟨c,not,run⟩ := bind_ok.mp run
        cases same not
        split at run
        · iterate 3 obtain ⟨_,_,run⟩ := bind_ok.mp run
          cases same run
        · rename_i no
          cases same run
          refine ⟨.none _,fun r' e _ => ?_⟩
          cases e
          refine ⟨v,o,y,hv,at_vec ho,at_vec hy,?_⟩
          split at is
          · assumption
          · cases same is; simp at no

theorem function_exact {T : Type} {inst : core.ops.function.Fn T Str Bool} {n : Str} {id : Option Std.U32} {taken : T}
    {rows rows' : alloc.vec.Vec Row} (run : exports.function inst n id taken rows = ok (.Ok (),rows')) :
    Adds (id.toList.map fun i => (n,0#u8,i)) rows.val rows'.val := by
  unfold exports.function at run
  cases id with
  | none => cases same run; exact .none _
  | some i =>
    iterate 2 obtain ⟨_,_,run⟩ := bind_ok.mp run
    split at run
    · iterate 3 obtain ⟨_,_,run⟩ := bind_ok.mp run
      cases same run
    · obtain ⟨s,name_,run⟩ := bind_ok.mp run
      obtain ⟨_,pushed,run⟩ := bind_ok.mp run
      cases same run
      exact .one (from_named name_) pushed

/-- The functions that `functions` exports, with their names. -/
def ownFunctions (layout : bald_wasm_memory_types.FinalFunctions) (all : Bool) : List (Str × Std.U8 × Std.U32) :=
  (layout.data_relocs_id.toList.map fun i => (toStr "__wasm_apply_data_relocs",0#u8,i)) ++
    if all then
      (layout.global_relocs_id.toList.map fun i => (toStr "__wasm_apply_global_relocs",0#u8,i)) ++
        ((layout.start_id.toList.map fun i => (toStr "__wasm_start",0#u8,i)) ++
          ((layout.initializer.map (·.id)).toList.map fun i => (toStr "__wasm_init_memory",0#u8,i)))
    else []

theorem functions_exact {T : Type} {inst : core.ops.function.Fn T Str Bool} {layout} {all : Bool} {taken : T}
    {rows rows' : alloc.vec.Vec Row} (run : exports.functions inst layout all taken rows = ok (.Ok (),rows')) :
    Adds (ownFunctions layout all) rows.val rows'.val := by
  unfold exports.functions at run
  obtain ⟨⟨r,w⟩,first,run⟩ := bind_ok.mp run
  ask r as ⟨⟩ from run
  unfold ownFunctions
  refine (function_exact first).trans ?_
  cases all with
  | false => cases same run; exact .none _
  | true =>
    simp only [ite_true] at run ⊢
    obtain ⟨⟨r,w⟩,step,run⟩ := bind_ok.mp run
    ask r as ⟨⟩ from run
    refine (function_exact step).trans ?_
    obtain ⟨⟨r,w⟩,step,run⟩ := bind_ok.mp run
    ask r as ⟨⟩ from run
    refine (function_exact step).trans ?_
    obtain ⟨o,init,run⟩ := bind_ok.mp run
    obtain ⟨⟨r,w⟩,step,run⟩ := bind_ok.mp run
    ask r as ⟨⟩ from run
    cases same run
    have : o = layout.initializer.map (·.id) := by
      unfold bald_wasm_memory_types.FinalFunctions.init_memory_id at init
      cases h : layout.initializer with
      | none => rw [h] at init; exact (same init).symm
      | some v =>
        rw [h] at init
        obtain ⟨_,e,init⟩ := bind_ok.mp init
        cases same e
        exact (same init).symm
    exact this ▸ function_exact step

theorem any_back {T : Type} {pred : core.ops.function.FnMut Unit T Bool} {s : Slice T} {i i' b}
    (start : core.slice.Slice.iter s = ok i) (h : core.slice.iter.IteratorSliceIter.any pred i () = ok (b,i')) :
    b = true → ∃ t ∈ s.val, pred.call_mut () t = ok (true,()) := by
  cases same start
  unfold core.slice.iter.IteratorSliceIter.any core.iter.traits.iterator.Iterator.any.default at h
  obtain ⟨⟨o,rest⟩,find,h⟩ := bind_ok.mp h
  cases same h
  unfold core.iter.traits.iterator.Iterator.find.default at find
  have := walk (view := fun v : core.slice.iter.Iter T => v.slice.val.drop v.i)
    (fun ts (_ : Unit) (x : Option T × core.slice.iter.Iter T) => x.1.isSome = true → ∃ t ∈ ts, pred.call_mut () t = ok (true,())) ?_ ?_ _ _ _ _ rfl find
  · simpa using this
  · intro i b r here go
    obtain ⟨_,next⟩ := slice_nil here
    obtain ⟨⟨_,_⟩,step,go⟩ := bind_ok.mp go
    cases same (next.symm.trans step)
    cases same go
    exact ⟨_,rfl,by simp⟩
  · intro i b r t ts here go
    obtain ⟨_,next,left⟩ := slice_cons here
    obtain ⟨⟨_,_⟩,step,go⟩ := bind_ok.mp go
    cases same (next.symm.trans step)
    obtain ⟨⟨b,u⟩,test,go⟩ := bind_ok.mp go
    cases b with
    | true =>
      cases same go
      exact .inl ⟨_,rfl,fun _ => ⟨t,by simp,test⟩⟩
    | false =>
      cases same go
      refine .inr ⟨_,_,rfl,left,fun x h yes => ?_⟩
      obtain ⟨t,ht,is⟩ := h yes
      exact ⟨t,.tail _ ht,is⟩

/-- Nothing is added if a row has the name already. -/
theorem constructors_exact {id : Option Std.U32} {memory : Option Str} {rows rows' : alloc.vec.Vec Row}
    (run : exports.constructors id memory rows = ok (.Ok (),rows')) :
    (rows'.val = rows.val ∧ (id.isSome = true → ∃ x ∈ rows.val, Named x.1 exports.CTORS)) ∨
      ∃ i, id = some i ∧ Adds [(exports.CTORS,0#u8,i)] rows.val rows'.val := by
  unfold exports.constructors at run
  cases id with
  | none => cases same run; exact .inl ⟨rfl,by simp⟩
  | some i =>
    iterate 2 obtain ⟨_,_,run⟩ := bind_ok.mp run
    split at run
    · iterate 3 obtain ⟨_,_,run⟩ := bind_ok.mp run
      cases same run
    · obtain ⟨_,start,run⟩ := bind_ok.mp run
      obtain ⟨⟨b,_⟩,any,run⟩ := bind_ok.mp run
      change (if b = true then _ else _) = _ at run
      split at run
      · rename_i yes
        cases same run
        obtain ⟨x,hx,is⟩ := any_back start any yes
        refine .inl ⟨rfl,fun _ => ⟨x,by unfold alloc.vec.Vec.deref at hx; rwa [Slice.from_val] at hx,?_⟩⟩
        obtain ⟨c,eq,is⟩ := bind_ok.mp is
        cases same is
        exact named_eq (of_decide_eq_true (same eq))
      · obtain ⟨s,name_,run⟩ := bind_ok.mp run
        obtain ⟨_,pushed,run⟩ := bind_ok.mp run
        cases same run
        exact .inr ⟨i,rfl,.one (from_named name_) pushed⟩

/-- What an export for the runtime refers to. -/
inductive Serves (r : exports.Runtime) : bald_wasm_options.RuntimeExport → Std.U8 → Std.U32 → Prop
  | start {i} : r.init_tls = some i → Serves r .InitTls 0#u8 i
  | table {t} : r.table = some t → Serves r .IndirectTable 1#u8 t
  | global {g id i} : found r.global_ids g = some id → i.val = (r.imported.val+id.val)%2^32 → Serves r (.Global g) 3#u8 i

/-- Why an export for the runtime is left out: another export has the table, or the global is mutable and nobody asked for it. -/
inductive Omits (r : exports.Runtime) : bald_wasm_options.RuntimeExport → Prop
  | table : r.table = none → Omits r .IndirectTable
  | global {g n} : r.mutable_globals = false → bald_wasm_options.SyntheticGlobal.name g = ok n → requested r.opts n = ok false →
      Omits r (.Global g)

theorem target_exact {r : exports.Runtime} {e} {globals : Slice Global} {o}
    (run : exports.Runtime.target r e globals = ok (.Ok o)) :
    (o = none ∧ Omits r e) ∨ ∃ k i, o = some (k,i) ∧ Serves r e k i := by
  unfold exports.Runtime.target at run
  cases e with
  | InitTls =>
    obtain ⟨v,given,run⟩ := bind_ok.mp run
    cases same given
    cases h : r.init_tls with
    | none =>
      rw [h] at run
      obtain ⟨_,b,run⟩ := bind_ok.mp run
      cases same b
      obtain ⟨_,is⟩ := refused run
      cases is
    | some i =>
      rw [h] at run
      obtain ⟨_,b,run⟩ := bind_ok.mp run
      cases same b
      cases same run
      exact .inr ⟨_,_,rfl,.start h⟩
  | IndirectTable =>
    obtain ⟨v,given,run⟩ := bind_ok.mp run
    cases same run
    cases h : r.table with
    | none => rw [h] at given; cases same given; exact .inl ⟨rfl,.table h⟩
    | some t =>
      rw [h] at given
      obtain ⟨_,e,given⟩ := bind_ok.mp given
      cases same e
      cases same given
      exact .inr ⟨_,_,rfl,.table h⟩
  | Global g =>
    obtain ⟨v,got,run⟩ := bind_ok.mp run
    have is : v = found r.global_ids g := by
      refine fold_found (fun {a b c} eq => ?_) got
      obtain ⟨_,go,eq⟩ := bind_ok.mp eq
      cases same go
      change bald_wasm_options.SyntheticGlobal.Insts.CoreCmpPartialEqSyntheticGlobal.eq a b = ok c at eq
      rw [← same eq]
      cases a <;> cases b <;> simp [Discriminant.read_discriminant,bald_wasm_options.SyntheticGlobal.read_discriminant]
    subst is
    obtain ⟨v,given,run⟩ := bind_ok.mp run
    cases same given
    cases h : found r.global_ids g with
    | none =>
      rw [h] at run
      obtain ⟨_,b,run⟩ := bind_ok.mp run
      cases same b
      obtain ⟨_,is⟩ := refused run
      cases is
    | some id =>
      rw [h] at run
      obtain ⟨_,b,run⟩ := bind_ok.mp run
      cases same b
      have fine {x} (run : (do let i ← r.imported + id; ok (core.result.Result.Ok (E := anyhow.Error) (some (3#u8,i)))) = ok (.Ok x) ∨
          (do let i ← lift (Std.U32.wrapping_add r.imported id); ok (core.result.Result.Ok (E := anyhow.Error) (some (3#u8,i)))) = ok (.Ok x)) :
          ∃ k i, x = some (k,i) ∧ Serves r (.Global g) k i := by
        rcases run with run | run
        all_goals
          obtain ⟨i,sum,run⟩ := bind_ok.mp run
          cases same run
          refine ⟨_,_,rfl,.global h ?_⟩
        · have := plus sum
          have := i.hBounds
          simp at this
          omega
        · rw [← same sum,Std.U32.wrapping_add_val_eq]
          simp [UScalar.size_def]
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      split at run
      · split at run
        · exact .inr (fine (by first | exact .inl run | exact .inr run))
        · rename_i closed
          obtain ⟨n,named,run⟩ := bind_ok.mp run
          obtain ⟨b,asked,run⟩ := bind_ok.mp run
          split at run
          · exact .inr (fine (by first | exact .inl run | exact .inr run))
          · rename_i no
            cases same run
            exact .inl ⟨rfl,.global (by simpa using closed) named (by rw [asked]; simp_all)⟩
      · exact .inr (fine (by first | exact .inl run | exact .inr run))

/-- Exports for the runtime follow one another. Those that are left out have a reason. -/
theorem runtime_exact {r : exports.Runtime} {es : alloc.collections.btree.set.BTreeSet bald_wasm_options.RuntimeExport alloc.alloc.Global}
    {globals : Slice Global} {rows rows' : alloc.vec.Vec Row}
    (run : exports.Runtime.export r es globals rows = ok (.Ok (),rows')) :
    ∃ new, rows'.val = rows.val ++ new ∧
      (∀ x ∈ new, ∃ e ∈ es.entries, ∃ n, bald_wasm_options.RuntimeExport.name e.1 = ok n ∧ Named x.1 n ∧ Serves r e.1 x.2.1 x.2.2) ∧
      ∀ e ∈ es.entries, Omits r e.1 ∨ ∃ x ∈ new, ∃ n, bald_wasm_options.RuntimeExport.name e.1 = ok n ∧ Named x.1 n := by
  unfold exports.Runtime.export at run
  obtain ⟨i,start,run⟩ := bind_ok.mp run
  cases same start
  unfold exports.Runtime.export_loop at run
  refine walk (view := fun v : List (bald_wasm_options.RuntimeExport × Unit) => v)
    (fun es (b : alloc.vec.Vec Row) (x : core.result.Result Unit anyhow.Error × alloc.vec.Vec Row) =>
      x.1 = .Ok () → ∃ new, x.2.val = b.val ++ new ∧
        (∀ x ∈ new, ∃ e ∈ es, ∃ n, bald_wasm_options.RuntimeExport.name e.1 = ok n ∧ Named x.1 n ∧ Serves r e.1 x.2.1 x.2.2) ∧
        ∀ e ∈ es, Omits r e.1 ∨ ∃ x ∈ new, ∃ n, bald_wasm_options.RuntimeExport.name e.1 = ok n ∧ Named x.1 n)
    ?_ ?_ _ _ _ _ rfl run rfl
  · intro i b x here go
    cases here
    unfold exports.Runtime.export_loop.body at go
    obtain ⟨_,e,go⟩ := bind_ok.mp go
    cases same e
    cases same go
    exact ⟨_,rfl,fun _ => ⟨[],by simp,by simp,by simp⟩⟩
  · rintro i b x ⟨t,_⟩ ts here go
    cases here
    unfold exports.Runtime.export_loop.body at go
    obtain ⟨_,e,go⟩ := bind_ok.mp go
    cases same e
    obtain ⟨o,found_,go⟩ := bind_ok.mp go
    cases o with
    | Err =>
      obtain ⟨_,e,go⟩ := bind_ok.mp go
      cases same e
      obtain ⟨_,e,go⟩ := bind_ok.mp go
      obtain ⟨_,rfl⟩ := refused e
      cases same go
      exact .inl ⟨_,rfl,by simp⟩
    | Ok o =>
      obtain ⟨_,e,go⟩ := bind_ok.mp go
      cases same e
      rcases target_exact found_ with ⟨rfl,why⟩ | ⟨k,i,rfl,serves⟩
      · cases same go
        refine .inr ⟨_,_,rfl,rfl,fun x rest ok_ => ?_⟩
        obtain ⟨new,all,each,none_⟩ := rest ok_
        refine ⟨new,all,fun x hx => ?_,fun e he => ?_⟩
        · obtain ⟨e,he,more⟩ := each x hx
          exact ⟨e,.tail _ he,more⟩
        · rcases List.mem_cons.mp he with rfl | he
          · exact .inl why
          · exact none_ e he
      · obtain ⟨n,label,go⟩ := bind_ok.mp go
        obtain ⟨s,name_,go⟩ := bind_ok.mp go
        obtain ⟨w,pushed,go⟩ := bind_ok.mp go
        cases same go
        have name_ := from_named name_
        refine .inr ⟨_,_,rfl,rfl,fun x rest ok_ => ?_⟩
        obtain ⟨new,all,each,none_⟩ := rest ok_
        refine ⟨(s,k,i) :: new,by rw [all,push_vec pushed]; simp,fun x hx => ?_,fun e he => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨_,.head _,n,label,name_,serves⟩
          · obtain ⟨e,he,more⟩ := each x hx
            exact ⟨e,.tail _ he,more⟩
        · rcases List.mem_cons.mp he with rfl | he
          · exact .inr ⟨_,.head _,n,label,name_⟩
          · rcases none_ e he with why | ⟨x,hx,more⟩
            · exact .inl why
            · exact .inr ⟨x,.tail _ hx,more⟩

/-- The symbols, and the flag for initializing memory among them. -/
theorem export_exact {s : exports.Symbols} {es : alloc.vec.Vec (String × Ref)} {flag : Option (Std.Usize × Std.U64)}
    {globals globals' : alloc.vec.Vec Global} {rows rows' : alloc.vec.Vec Row}
    (run : exports.Symbols.export s es flag globals rows = ok (.Ok (),globals',rows')) :
    ∃ more new, globals'.val = globals.val ++ more ∧ rows'.val = rows.val ++ new ∧
      (∀ x ∈ new, (∃ e ∈ es.val, Exports s globals'.val e x) ∨
        ∃ f, flag = some f ∧ Named x.1 exports.FLAG ∧ x.2.1.val = 3 ∧ Points s.addresses globals'.val x.2.2.val f.2.val) ∧
      (∀ e ∈ es.val, ∃ x ∈ new, Exports s globals'.val e x) ∧
      (flag.isSome = true → ∃ x ∈ new, Named x.1 exports.FLAG) := by
  have sides {a b} (h : List.Forall₂ (Exports s globals'.val) a b) :
      (∀ x ∈ b, ∃ e ∈ a, Exports s globals'.val e x) ∧ ∀ e ∈ a, ∃ x ∈ b, Exports s globals'.val e x := by
    induction h with
    | nil => simp
    | cons here _ ih =>
      constructor
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_,.head _,here⟩
        · obtain ⟨e,he,more⟩ := ih.1 x hx
          exact ⟨e,.tail _ he,more⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_,.head _,here⟩
        · obtain ⟨e,he,more⟩ := ih.2 x hx
          exact ⟨e,.tail _ he,more⟩
  unfold exports.Symbols.export at run
  cases flag with
  | none =>
    obtain ⟨more,new,hg,hr,each⟩ := each_exact run
    exact ⟨more,new,hg,hr,fun x hx => .inl ((sides each).1 x hx),(sides each).2,by simp⟩
  | some f =>
    obtain ⟨before,address⟩ := f
    obtain ⟨⟨after,first⟩,cut,run⟩ := bind_ok.mp run
    have cut : es.val = first.val ++ after.val := by
      unfold alloc.vec.Vec.split_off at cut
      split at cut
      · cases same cut; simp
      · simp at cut
    obtain ⟨⟨r,g1,r1⟩,walked,run⟩ := bind_ok.mp run
    ask r as ⟨⟩ from run
    obtain ⟨⟨r,g2⟩,made,run⟩ := bind_ok.mp run
    ask r as id from run
    obtain ⟨label,name_,run⟩ := bind_ok.mp run
    obtain ⟨r2,pushed,run⟩ := bind_ok.mp run
    obtain ⟨m1,n1,hg1,hr1,each1⟩ := each_exact walked
    obtain ⟨at_,g,hg2,holds⟩ := constant_exact made
    obtain ⟨m3,n3,hg3,hr3,each3⟩ := each_exact run
    have each1 : List.Forall₂ (Exports s globals'.val) first.val n1 :=
      each1.imp fun _ _ h => by rw [hg3,hg2,List.append_assoc]; exact h.more _
    refine ⟨m1 ++ [g] ++ m3,n1 ++ (label,3#u8,id) :: n3,by simp [hg3,hg2,hg1],by simp [hr3,push_vec pushed,hr1],
      fun x hx => ?_,fun e he => ?_,fun _ => ⟨(label,3#u8,id),by simp,from_named name_⟩⟩
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨e,he,more⟩ := (sides each1).1 x hx
        exact .inl ⟨e,by rw [cut]; exact List.mem_append_left _ he,more⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · refine .inr ⟨_,rfl,from_named name_,rfl,g1.val.length,g,at_,?_,holds⟩
          rw [hg3,hg2]
          simp
        · obtain ⟨e,he,more⟩ := (sides each3).1 x hx
          exact .inl ⟨e,by rw [cut]; exact List.mem_append_right _ he,more⟩
    · rw [cut] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨x,hx,more⟩ := (sides each1).2 e he
        exact ⟨x,List.mem_append_left _ hx,more⟩
      · obtain ⟨x,hx,more⟩ := (sides each3).2 e he
        exact ⟨x,List.mem_append_right _ (.tail _ hx),more⟩

#print axioms memory_exact
#print axioms table_exact
#print axioms functions_exact
#print axioms constructors_exact
#print axioms runtime_exact
#print axioms export_exact
end WasmExportOwn
