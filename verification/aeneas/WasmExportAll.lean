import WasmExportOwn

/-! The export section of a module that `bald_wasm_image_sections` writes: every export is there for a reason, and none is
missing. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList WasmExportOrder
open WasmExportOwn
namespace WasmExportAll
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the exports are chosen from. -/
structure Chosen (input : Input) (memory : Option Str) (own asked : Bool) (table : Option Std.U32)
    (runtime : exports.Runtime) (symbols : exports.Symbols) : Prop where
  interface : bald_wasm_output_kind.memory.Interface.export (core.convert.AsRefBox Str) input.patcher.opts.memory_interface = ok memory
  exported : bald_wasm_output_kind.table.Policy.exported input.patcher.opts.table input.patcher.opts.export_all = ok own
  constructors : (if input.want_ctors then asks_for_constructors input.patcher.opts else ok false) = ok asked
  owned : table = if own then input.tables.indirect else none
  init_tls : runtime.init_tls = input.function_layout.tls_id
  other : runtime.table = if own then none else input.tables.indirect
  ids : runtime.global_ids = input.synthetic_global_ids
  opts : runtime.opts = input.patcher.opts
  imported : runtime.imported = symbols.addresses.imported
  objects : ∃ v, bald_wasm_object.numbering.FinalInputs.objects input.patcher.inputs = ok v ∧ symbols.objects = alloc.vec.Vec.deref v
  values : symbols.values = input.patcher.values
  wrappers : symbols.wrapper_ids = input.wrapper_ids

/-- Why a module has an export, in terms of its globals. -/
inductive Why (input : Input) (es : List (String × Ref)) (rs : List (bald_wasm_options.RuntimeExport × Unit)) (memory : Option Str)
    (table : Option Std.U32) (runtime : exports.Runtime) (symbols : exports.Symbols) (globals : List Global) : Row → Prop
  | memory {n s} : memory = some n → Named s n → Why input es rs memory table runtime symbols globals (s,2#u8,0#u32)
  | table {t s} : table = some t → Named s exports.TABLE → Why input es rs memory table runtime symbols globals (s,1#u8,t)
  | symbol {e x} : e ∈ es → Exports symbols globals e x → Why input es rs memory table runtime symbols globals x
  | flag {address : Std.U64} {x : Row} : initialization_flag input.function_layout = ok (some address) →
      input.patcher.opts.export_all = true → Named x.1 exports.FLAG → x.2.1.val = 3 →
      Points symbols.addresses globals x.2.2.val address.val → Why input es rs memory table runtime symbols globals x
  | function {n k i s} : (n,k,i) ∈ ownFunctions input.function_layout input.patcher.opts.export_all → Named s n →
      Why input es rs memory table runtime symbols globals (s,k,i)
  | constructors {i s} : input.function_layout.ctors_id = some i → Named s exports.CTORS →
      Why input es rs memory table runtime symbols globals (s,0#u8,i)
  | runtime {e n x} : e ∈ rs → bald_wasm_options.RuntimeExport.name e.1 = ok n → Named x.1 n → Serves runtime e.1 x.2.1 x.2.2 →
      Why input es rs memory table runtime symbols globals x

theorem filter_is {T F : Type} {inst : core.ops.function.FnOnce F T Bool} {x o : Option T} {f : F} {b : Bool}
    (is : ∀ t, inst.call_once f t = ok b) (h : core.option.Option.filter inst x f = ok o) : o = if b then x else none := by
  cases x with
  | none => cases same h; simp
  | some t =>
    unfold core.option.Option.filter at h
    obtain ⟨k,keep,h⟩ := bind_ok.mp h
    cases same ((is t).symm.trans keep)
    exact (same h).symm

theorem collected {T U I F : Type} {it : core.iter.traits.iterator.Iterator I T} {fn : core.ops.function.FnMut F T U} {i m} {f : F} {xs : List T}
    {g : T → U} (h : it.Yields i xs) (call : ∀ x ∈ xs, fn.call_mut f x = ok (g x,f)) (bound : xs.length ≤ Std.Usize.max) {v}
    (hm : core.iter.traits.iterator.Iterator.map.default it fn i f = ok m)
    (hv : core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorMap it fn)
      (core.iter.traits.collect.FromIteratorVec U) m = ok v) : v.val = xs.map g := by
  cases same hm
  obtain ⟨w,run,e⟩ := (h.map fn f g call).collect (by simpa using bound)
  cases same (run.symm.trans hv)
  exact e

theorem mapped {T U F : Type} {inst : core.ops.function.FnOnce F T U} {x : Option T} {f : F} {o : Option U}
    (h : core.option.Option.map inst x f = ok o) :
    (x = none ∧ o = none) ∨ ∃ t u, x = some t ∧ inst.call_once f t = ok u ∧ o = some u := by
  cases x with
  | none => cases same h; exact .inl ⟨rfl,rfl⟩
  | some t =>
    obtain ⟨u,go,h⟩ := bind_ok.mp h
    cases same h
    exact .inr ⟨t,u,rfl,go,rfl⟩

/-- Every export has its reason. The symbols that should be exported are there, as are memory, the functions that a loader calls
and what the runtime asks for. -/
theorem choose_exact {input : Input} {es : alloc.collections.btree.map.BTreeMap String Ref alloc.alloc.Global}
    {rs : alloc.collections.btree.set.BTreeSet bald_wasm_options.RuntimeExport alloc.alloc.Global} {a : exports.Addresses}
    {globals globals' : alloc.vec.Vec Global} {rows : alloc.vec.Vec Row}
    (run : choose_exports input es rs a globals = ok (.Ok rows,globals')) :
    ∃ memory own asked table runtime symbols, Chosen input memory own asked table runtime symbols ∧ symbols.addresses = a ∧
      (∃ more, globals'.val = globals.val ++ more) ∧
      (∀ x ∈ rows.val, Why input es.entries rs.entries memory table runtime symbols globals'.val x) ∧
      (∀ e ∈ es.entries, ∃ x ∈ rows.val, Exports symbols globals'.val e x) ∧
      (∀ n, memory = some n → ∃ x ∈ rows.val, Named x.1 n) ∧
      (table.isSome = true → (∃ r, alloc.collections.btree.map.BTreeMap.get core.alloc.AllocatorCloneGlobal
          alloc.string.String.Insts.CoreBorrowBorrowStr alloc.string.String.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd es exports.TABLE = ok (some r) ∧
          ∃ o y, symbols.objects.val[r.1.val]? = some o ∧ o.symbols.val[r.2.val]? = some y ∧ y.kind = 5#u8) ∨
        ∃ x ∈ rows.val, Named x.1 exports.TABLE ∧ x.2.1 = 1#u8) ∧
      (∀ f ∈ ownFunctions input.function_layout input.patcher.opts.export_all, ∃ x ∈ rows.val, Named x.1 f.1) ∧
      (asked = true → input.function_layout.ctors_id.isSome = true → ∃ x ∈ rows.val, Named x.1 exports.CTORS) ∧
      (∀ e ∈ rs.entries, Omits runtime e.1 ∨ ∃ x ∈ rows.val, ∃ n, bald_wasm_options.RuntimeExport.name e.1 = ok n ∧ Named x.1 n) := by
  unfold choose_exports at run
  obtain ⟨objects,hobjects,run⟩ := bind_ok.mp run
  obtain ⟨memory,hmemory,run⟩ := bind_ok.mp run
  obtain ⟨taken,_,run⟩ := bind_ok.mp run
  obtain ⟨⟨r,rows1⟩,h1,run⟩ := bind_ok.mp run
  ask r as ⟨⟩ from run
  obtain ⟨own,hown,run⟩ := bind_ok.mp run
  obtain ⟨there,hthere,run⟩ := bind_ok.mp run
  obtain ⟨symbol,hsymbol,run⟩ := bind_ok.mp run
  obtain ⟨table,htable,run⟩ := bind_ok.mp run
  obtain ⟨⟨r,rows2⟩,h2,run⟩ := bind_ok.mp run
  ask r as ⟨⟩ from run
  obtain ⟨asked,hasked,run⟩ := bind_ok.mp run
  iterate 11 obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨order,_,run⟩ := bind_ok.mp run
  obtain ⟨ranked,hranked,run⟩ := bind_ok.mp run
  iterate 3 obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨f1,hf1,run⟩ := bind_ok.mp run
  obtain ⟨f2,hf2,run⟩ := bind_ok.mp run
  iterate 2 obtain ⟨_,_,run⟩ := bind_ok.mp run
  split at run
  · iterate 5 obtain ⟨_,_,run⟩ := bind_ok.mp run
    cases same run
  obtain ⟨flag,hflag,run⟩ := bind_ok.mp run
  obtain ⟨_,hi,run⟩ := bind_ok.mp run
  obtain ⟨_,hm,run⟩ := bind_ok.mp run
  obtain ⟨symbols,hsymbols,run⟩ := bind_ok.mp run
  obtain ⟨⟨r,g3,rows3⟩,h3,run⟩ := bind_ok.mp run
  ask r as ⟨⟩ from run
  obtain ⟨⟨r,rows4⟩,h4,run⟩ := bind_ok.mp run
  ask r as ⟨⟩ from run
  obtain ⟨ctors,hctors,run⟩ := bind_ok.mp run
  obtain ⟨⟨r,rows5⟩,h5,run⟩ := bind_ok.mp run
  ask r as ⟨⟩ from run
  obtain ⟨other,hother,run⟩ := bind_ok.mp run
  obtain ⟨features,_,run⟩ := bind_ok.mp run
  obtain ⟨⟨r,rows6⟩,h6,run⟩ := bind_ok.mp run
  ask r as ⟨⟩ from run
  obtain ⟨⟨_,back⟩,split_,run⟩ := bind_ok.mp run
  cases same split_
  obtain ⟨sorted,hsorted,run⟩ := bind_ok.mp run
  cases same run
  have moved := sort_perm hsorted
  clear run
  have kept : symbols.val = ranked.val.map Prod.snd := by
    cases same hi
    exact collected (.ofVec ranked) (fun x _ => rfl) ranked.property hm hsymbols
  have members : ∀ e, e ∈ symbols.val ↔ e ∈ es.entries := fun e => by rw [kept]; exact (in_order_perm hranked).mem_iff
  have hf2 := filter_is (fun _ => rfl) hf2
  have htable := filter_is (fun _ => rfl) htable
  have hctors := filter_is (fun _ => rfl) hctors
  have hother := filter_is (b := !own) (fun _ => by cases own <;> rfl) hother
  obtain ⟨more,new3,hg,hr3,why3,all3,-⟩ := export_exact h3
  obtain ⟨new6,hr6,why6,all6⟩ := runtime_exact h6
  obtain ⟨new1,hr1,n1⟩ := memory_exact h1
  obtain ⟨new2,hr2,n2⟩ := (table_exact h2).1
  obtain ⟨new4,hr4,n4⟩ := functions_exact h4
  have h5 := constructors_exact h5
  have called : ctors.isSome = true → ∃ x ∈ rows5.val, Named x.1 exports.CTORS := by
    intro some_
    rcases h5 with ⟨all,there⟩ | ⟨i,_,new,h5,n⟩
    · obtain ⟨x,hx,is⟩ := there some_
      exact ⟨x,all ▸ hx,is⟩
    · cases n with
      | @cons _ x _ _ h n => exact ⟨x,by rw [h5]; simp,h.1⟩
  obtain ⟨new5,hr5,why5⟩ : ∃ new5, rows5.val = rows4.val ++ new5 ∧ ∀ x ∈ new5, ∃ i, ctors = some i ∧ Named x.1 exports.CTORS ∧ x.2 = (0#u8,i) := by
    rcases h5 with h5 | ⟨i,is,new,h5,n⟩
    · exact ⟨[],by simpa using h5.1,by simp⟩
    · refine ⟨new,h5,fun x hx => ⟨i,is,?_⟩⟩
      cases n with
      | cons h n =>
        cases n
        rcases List.mem_singleton.mp hx with rfl
        exact h
  have rows_ : rows6.val = new1 ++ (new2 ++ (new3 ++ (new4 ++ (new5 ++ new6)))) := by
    rw [hr6,hr5,hr4,hr3,hr2,hr1]
    simp
  have here : ∀ x, x ∈ sorted.val ↔ x ∈ new1 ++ (new2 ++ (new3 ++ (new4 ++ (new5 ++ new6)))) := fun x => by
    rw [← rows_]
    exact moved.mem_iff
  have back2 {A B : Type} {R : A → B → Prop} {us : List A} {vs : List B} (h : List.Forall₂ R us vs) :
      (∀ v ∈ vs, ∃ u ∈ us, R u v) ∧ ∀ u ∈ us, ∃ v ∈ vs, R u v := by
    induction h with
    | nil => simp
    | cons h _ ih =>
      simp only [List.mem_cons,forall_eq_or_imp,exists_eq_or_imp]
      exact ⟨⟨.inl h,fun b hb => .inr (ih.1 b hb)⟩,.inl h,fun a ha => .inr (ih.2 a ha)⟩
  refine ⟨memory,own,asked,table,
    ⟨input.patcher.opts,input.function_layout.tls_id,other,input.synthetic_global_ids,a.imported,features⟩,
    ⟨alloc.vec.Vec.deref objects,input.patcher.values,input.wrapper_ids,a⟩,
    ⟨hmemory,hown,hasked,htable,rfl,?_,rfl,rfl,rfl,⟨objects,hobjects,rfl⟩,rfl,rfl⟩,rfl,⟨more,hg⟩,
    fun x hx => ?_,fun e he => ?_,fun n is => ?_,fun some_ => ?_,fun f hf => ?_,fun yes there => ?_,fun e he => ?_⟩
  · cases own <;> simpa using hother
  · have hx := (here x).mp hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx | hx | hx | hx | hx
    · obtain ⟨u,hu,name_,rest⟩ := (back2 n1).1 x hx
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hu
      obtain ⟨s,k,i⟩ := x
      cases rest
      exact .memory (by simpa using hn) name_
    · split at n2
      · obtain ⟨u,hu,name_,rest⟩ := (back2 n2).1 x hx
        obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hu
        obtain ⟨s,k,i⟩ := x
        cases rest
        exact .table (by simpa using hn) name_
      · cases n2; cases hx
    · rcases why3 x hx with ⟨e,he,is⟩ | ⟨f,is,name_,kind,at_⟩
      · exact .symbol ((members e).mp he) is
      · rcases mapped hflag with ⟨_,no⟩ | ⟨address,u,yes,go,rfl⟩
        · rw [no] at is; cases is
        · cases is
          have go : f.2 = address := by
            iterate 2 obtain ⟨_,_,go⟩ := bind_ok.mp go
            cases same go
            rfl
          rw [yes] at hf2
          split at hf2
          · rename_i all
            exact .flag (by rw [hf1,← hf2]) all name_ kind (go ▸ at_)
          · cases hf2
    · obtain ⟨u,hu,name_,rest⟩ := (back2 n4).1 x hx
      obtain ⟨s,k,i⟩ := x
      obtain ⟨n,k',i'⟩ := u
      cases rest
      exact .function hu name_
    · obtain ⟨i,is,name_,rest⟩ := why5 x hx
      obtain ⟨s,k,i'⟩ := x
      cases rest
      rw [is] at hctors
      split at hctors
      · exact .constructors hctors.symm name_
      · cases hctors
    · obtain ⟨e,he,n,label,name_,serves⟩ := why6 x hx
      exact .runtime he label name_ serves
  · obtain ⟨x,hx,is⟩ := all3 e ((members e).mpr he)
    exact ⟨x,(here x).mpr (by simp [hx]),is⟩
  · obtain ⟨x,hx,is,_⟩ := (back2 n1).2 (n,2#u8,0#u32) (by simp [is])
    exact ⟨x,(here x).mpr (by simp [hx]),is⟩
  · obtain ⟨t,is⟩ := Option.isSome_iff_exists.mp some_
    cases there with
    | some r =>
      cases same hsymbol
      obtain ⟨v,o,y,hv,ho,hy,kind⟩ := (table_exact h2).2 r rfl some_
      cases same (hobjects.symm.trans hv)
      exact .inl ⟨r,hthere,o,y,by unfold alloc.vec.Vec.deref; rwa [Slice.from_val],hy,kind⟩
    | none =>
      cases same hsymbol
      obtain ⟨x,hx,name_,rest⟩ := (back2 n2).2 (exports.TABLE,1#u8,t) (by simp [is])
      exact .inr ⟨x,(here x).mpr (by simp [hx]),name_,by rw [rest]⟩
  · obtain ⟨x,hx,is,_⟩ := (back2 n4).2 f hf
    exact ⟨x,(here x).mpr (by simp [hx]),is⟩
  · obtain ⟨x,hx,is⟩ := called (by rw [hctors,yes]; simpa using there)
    exact ⟨x,(here x).mpr (by rw [← rows_,hr6]; exact List.mem_append_left _ hx),is⟩
  · rcases all6 e he with why | ⟨x,hx,more⟩
    · exact .inl why
    · exact .inr ⟨x,(here x).mpr (by simp [hx]),more⟩

#print axioms choose_exact
end WasmExportAll
