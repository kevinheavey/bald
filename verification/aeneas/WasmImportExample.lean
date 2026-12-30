import WasmImportAll

/-! A file whose undefined symbols are two functions with one name, a global, a tag and data, and which defines weak symbols. All that the theorems about
imports assume holds for it. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_import_rows WasmImportTables WasmImportUse WasmImportAll ParseRun
namespace WasmImportExample

instance : Foreign Unit := by constructor <;> (intros; exact Unit)

/-- Names and types stay what they are. -/
instance : Calls Unit := by
  constructor <;> intros <;> first | assumption | exact ok (by assumption) | exact ok (.Ok (by assumption)) | exact ok (.Ok 0#u32) | exact ok true | exact ok () | exact fail .panic

/-- Nothing in particular. -/
macro "blank" : tactic => `(tactic| repeat' (first | exact () | exact false | exact none | exact 0#u8 | exact 0#u32 | exact 0#u64 | exact 0#usize | exact "" | exact [] | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | constructor!))

def options : bald_wasm_options.Options := by blank
def nothing : bald_wasm_object.object.Object := by blank
def unnamed : bald_wasm_object.object.Symbol := by blank

def a : Str := toStr "a"
def x : Str := toStr "x"
def e : Str := toStr "e"
def d : Str := toStr "d"

def symbol (n : Str) (kind : Std.U8) (flags index : Std.U32) : bald_wasm_object.object.Symbol :=
  { unnamed with «name» := n, kind := kind, flags := flags, index := index }

def vec {α : Type} (l : List α) (h : l.length ≤ 9 := by decide) : alloc.vec.Vec α := .from l (by scalar_tac)

def object : bald_wasm_object.object.Object := { nothing with
  imports := vec [⟨env,a,0#u32⟩]
  globals := vec [⟨env,x,127#u32⟩]
  global_types := vec [126#u32]
  tag_imports := vec [⟨env,e,1#u32⟩]
  tags := vec [0#u32]
  symbols := vec [symbol a 0#u8 16#u32 0#u32,symbol a 0#u8 16#u32 0#u32,symbol x 2#u8 16#u32 0#u32,symbol e 4#u8 16#u32 0#u32,symbol d 1#u8 16#u32 0#u32] }

def symbols : Symbols := ⟨options,.from [object] (by simp; scalar_tac),.from [vec [5#u32,6#u32]] (by simp; scalar_tac),[],127#u8⟩
def refs : Slice Ref := .from [(0#usize,0#usize),(0#usize,1#usize),(0#usize,2#usize),(0#usize,3#usize),(0#usize,4#usize)] (by simp; scalar_tac)

def use (r : Ref) : Use := if r.2.val < 2 then .Function else if r.2.val = 2 then .Global else if r.2.val = 3 then .Tag else .Address
def decide_ : core.ops.function.FnMut Unit Ref (core.result.Result Use anyhow.Error) := ⟨⟨fun _ r => ok (.Ok (use r))⟩,fun _ r => ok (.Ok (use r),())⟩

theorem objects_ : symbols.objects.val = [object] := rfl
theorem maps_ : symbols.type_maps.val = [vec [5#u32,6#u32]] := rfl
theorem symbols_ : object.symbols.val = [symbol a 0#u8 16#u32 0#u32,symbol a 0#u8 16#u32 0#u32,symbol x 2#u8 16#u32 0#u32,symbol e 4#u8 16#u32 0#u32,symbol d 1#u8 16#u32 0#u32] := rfl
theorem imports_ : object.imports.val = [⟨env,a,0#u32⟩] := rfl

theorem indexed {α : Type} {v : Slice α} {i : Std.Usize} {y : α} (h : v.val[i.val]? = some y) : Slice.index_usize v i = ok y := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq,h]

theorem listed {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {y : α} (h : v.val[i.val]? = some y) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok y := by
  simp [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,h]

theorem file : Slice.index_usize symbols.objects 0#usize = ok object := indexed (by rw [objects_]; rfl)

theorem got {k : Std.Usize} {y} (h : object.symbols.val[k.val]? = some y) : Symbols.get symbols (0#usize,k) = ok y :=
  bind_ok.mpr ⟨_,file,listed h⟩

theorem spell {r : Ref} {i : Import} {y} (h : Symbols.get symbols r = ok y) : Symbols.spelled symbols r i = ok i :=
  bind_ok.mpr ⟨_,h,bind_ok.mpr ⟨_,rfl,rfl⟩⟩

theorem of_maps : Slice.index_usize symbols.type_maps 0#usize = ok (vec [5#u32,6#u32]) := indexed (by rw [maps_]; rfl)

/-- What the two references to the function are. -/
theorem called {k : Std.Usize} (h : object.symbols.val[k.val]? = some (symbol a 0#u8 16#u32 0#u32)) : Symbols.function symbols (0#usize,k) = ok (⟨env,a,0#u32⟩,5#u32) := by
  have wide : (UScalar.cast .Usize 0#u32 : Std.Usize).val = 0 := by simp
  have one : object.imports.val[(UScalar.cast .Usize 0#u32 : Std.Usize).val]? = some ⟨env,a,0#u32⟩ := by rw [wide]; rfl
  have two : (vec [5#u32,6#u32]).val[(UScalar.cast .Usize 0#u32 : Std.Usize).val]? = some 5#u32 := by rw [wide]; rfl
  exact bind_ok.mpr ⟨_,file,bind_ok.mpr ⟨_,got h,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,listed one,bind_ok.mpr ⟨_,of_maps,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,listed two,rfl⟩⟩⟩⟩⟩⟩⟩

/-- The number of a list's next item. -/
theorem counted {α : Type} {v : alloc.vec.Vec α} {i : Std.U32} (is : i.val = v.val.length) : lift (UScalar.cast .U32 (alloc.vec.Vec.len v)) = ok i := by
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [UScalar.cast_val_eq]
  have := i.hBounds
  simp only [alloc.vec.Vec.len_val] at *
  exact (Nat.mod_eq_of_lt (by simpa [← is] using this)).trans is.symm

/-- A list with room for one more. -/
theorem push {α : Type} {v w : alloc.vec.Vec α} {y : α} (few : v.val.length < 100) (is : w.val = v.val ++ [y]) : alloc.vec.Vec.push v y = ok w := by
  have room : v.val.length < Std.U32.max := by scalar_tac
  obtain ⟨u,run⟩ : ∃ u, alloc.vec.Vec.push v y = ok u := by
    unfold alloc.vec.Vec.push
    dsimp only
    split
    · exact ⟨_,rfl⟩
    · rename_i no
      simp at no
      omega
  rw [run]
  have same_ := (PartialLoop.pushed _ run).trans is.symm
  exact congrArg ok ((alloc.vec.Vec.eq_iff _ _).mpr same_)

section
variable {K V S A H Q : Type} {q : core.cmp.Eq K} {h : core.hash.Hash K} {b : core.hash.BuildHasher S H} {al : allocator_api2.stable.alloc.Allocator A}

/-- The key is new. -/
def Fresh (q : core.cmp.Eq K) (k : K) (m : List (K × V)) : Prop := ∀ p ∈ m, q.partialEqInst.eq k p.1 = ok false

theorem inserts {m : List (K × V)} {k : K} {v : V} (new : Fresh q k m) : hashbrown_1.map.HashMap.insert q h b al m k v = ok (none,(k,v) :: m) := by
  have old : m.foldr (fun (l,w) (rest : Result (Option V)) => do
      let same ← q.partialEqInst.eq k l
      if same then ok (some w) else rest) (ok none) = ok none := by
    induction m with
    | nil => rfl
    | cons p m ih => exact bind_ok.mpr ⟨_,new p (by simp),ih fun p hp => new p (List.mem_cons_of_mem _ hp)⟩
  exact bind_ok.mpr ⟨_,old,rfl⟩

theorem split_none {k : K} : ∀ {m l : List (K × V)}, Fresh q k m → hashbrown_1.map.HashMap.entry.split q k l m = ok none
  | [], _, _ => rfl
  | p :: m, l, new => bind_ok.mpr ⟨_,new p (by simp),split_none (l := l ++ [p]) fun p hp => new p (List.mem_cons_of_mem _ hp)⟩

theorem interns {T F : Type} {inst : core.ops.function.FnOnce F Unit T} {ids : List (K × Std.U32)} {items items' : alloc.vec.Vec T} {k : K} {item : F} {i : Std.U32} {y : T}
    (new : Fresh q k ids) (made : inst.call_once item () = ok y) (few : items.val.length < 100) (is : items'.val = items.val ++ [y]) (at_ : i.val = items.val.length) :
    bald_wasm_values.numbers.intern q h inst ids items k item = ok (i,(k,i) :: ids,items') := by
  have entry : hashbrown_1.map.HashMap.entry q h foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
      allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator ids k = ok (.Vacant (k,ids,none),hashbrown_1.map.HashMap.entry.back) :=
    bind_ok.mpr ⟨none,split_none new,rfl⟩
  have put : hashbrown_1.map.VacantEntry.insert allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator h
      foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher (k,ids,none) i = ok (i,fun v => (k,ids,some v)) := rfl
  refine bind_ok.mpr ⟨_,entry,?_⟩
  exact bind_ok.mpr ⟨(i,(k,i) :: ids,items',false),bind_ok.mpr ⟨i,counted at_,bind_ok.mpr ⟨_,made,bind_ok.mpr ⟨_,push few is,bind_ok.mpr ⟨_,put,rfl⟩⟩⟩⟩,rfl⟩

variable {hq : core.hash.Hash Q} {eq_ : equivalent.Equivalent Q K}

theorem looks_none {u : Q} : ∀ {m : List (K × V)}, (∀ p ∈ m, eq_.equivalent u p.1 = ok false) → hashbrown_1.map.HashMap.get q h b al hq eq_ m u = ok none
  | [], _ => rfl
  | p :: m, new => bind_ok.mpr ⟨_,new p (by simp),looks_none (m := m) fun p hp => new p (List.mem_cons_of_mem _ hp)⟩

theorem changes_none {u : Q} : ∀ {m : List (K × V)}, (∀ p ∈ m, eq_.equivalent u p.1 = ok false) → ∃ back, hashbrown_1.map.HashMap.get_mut.go eq_ u m = ok (none,back) ∧ ∀ w, back w = m
  | [], _ => ⟨_,rfl,fun _ => rfl⟩
  | p :: m, new => by
    obtain ⟨back,run,same_⟩ := changes_none (m := m) fun p hp => new p (List.mem_cons_of_mem _ hp)
    exact ⟨_,bind_ok.mpr ⟨_,new p (by simp),bind_ok.mpr ⟨_,run,rfl⟩⟩,fun w => congrArg (p :: ·) (same_ w)⟩
end

/-- Names that differ. -/
theorem other {m n : Str} (h : m ≠ n) : (equivalent.Equivalent.Blanket Str.Insts.CoreCmpEq (Shared0T.Insts.CoreBorrowBorrow Str)).equivalent m n = ok false :=
  bind_ok.mpr ⟨_,rfl,congrArg ok (decide_eq_false h)⟩

theorem names_none {m : bald_wasm_import_identities.FunctionImports} {n : Str} {rs : Slice Ref} {position : Std.Usize}
    (new : ∀ p ∈ (m.names : List (Str × bald_wasm_import_identities.Import)), n ≠ p.1) : bald_wasm_import_identities.FunctionImports.get m n rs position = ok (none,m) := by
  obtain ⟨back,run,same_⟩ := changes_none (eq_ := equivalent.Equivalent.Blanket Str.Insts.CoreCmpEq (Shared0T.Insts.CoreBorrowBorrow Str)) fun p hp => other (new p hp)
  refine bind_ok.mpr ⟨(none,back),bind_ok.mpr ⟨_,run,rfl⟩,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨none,rfl,?_⟩⟩⟩
  exact congrArg (fun x => ok (none,x)) (congrArg (fun x => (⟨x,m.aliases⟩ : bald_wasm_import_identities.FunctionImports)) (same_ none))

/-! ## The undefined symbols -/

def z : Str := toStr "o"
def p : Str := toStr "p"

def t2 : Rows := ⟨vec [(⟨env,z,0#u32⟩,4#u32)],[((env,z,4#u32),0#u32)],⟨[(z,⟨0#u32,4#u32,core.num.Usize.MAX⟩)],.new _⟩,vec [⟨env,p,127#u32⟩],[],[],[((env,p),0#u32)],
  .new _,[],[],[],⟨[],false⟩,.new _⟩

/-- The linker's own function and the base of data come first. -/
theorem start : ∃ t0 t1, Rows.new [] = ok t0 ∧ Rows.own_function t0 z 4#u32 = ok t1 ∧ Rows.base t1 p 127#u32 = ok t2 := by
  refine ⟨⟨.new _,[],⟨[],.new _⟩,.new _,[],[],[],.new _,[],[],[],⟨[],false⟩,.new _⟩,{ t2 with globals := .new _, loaded := [] },
    bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,rfl⟩⟩,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,rfl⟩⟩⟩⟩⟩,?_,?_⟩
  · exact bind_ok.mpr ⟨0#u32,counted rfl,bind_ok.mpr ⟨_,inserts (by simp [Fresh]),bind_ok.mpr ⟨_,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,inserts (by simp [Fresh]),rfl⟩⟩,
      bind_ok.mpr ⟨_,push (by simp) rfl,rfl⟩⟩⟩⟩
  · exact bind_ok.mpr ⟨0#u32,counted rfl,bind_ok.mpr ⟨_,inserts (by simp [Fresh]),bind_ok.mpr ⟨_,push (by simp) rfl,rfl⟩⟩⟩

theorem apart : a ≠ z ∧ x ≠ a ∧ env ≠ toStr "GOT.mem" := by decide +kernel

theorem range (k : Std.Usize) (k' : Std.Usize) (h : k.val < 5) (is : k'.val = k.val+1) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨k,Slice.len refs⟩ = ok (some k,⟨k',Slice.len refs⟩) := by
  obtain ⟨⟨u,v⟩,run,rfl,b,c⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨k,Slice.len refs⟩ h)
  rw [run]
  cases v
  simp only at b c
  subst c
  rw [show k' = _ from UScalar.eq_of_val_eq (is.trans b.symm)]

theorem again {α β : Type} {body : α → Result (ControlFlow α β)} {u v : α} {w : β} (one : body u = ok (cont v)) (rest : loop body v = ok w) : loop body u = ok w := by
  rw [loop.eq_def]
  exact bind_ok.mpr ⟨_,one,rest⟩

theorem over {α β : Type} {body : α → Result (ControlFlow α β)} {u : α} {w : β} (one : body u = ok (done w)) : loop body u = ok w := by
  rw [loop.eq_def]
  exact bind_ok.mpr ⟨_,one,rfl⟩

/-- After the first function. -/
def t3 : Rows := { t2 with
  functions := vec [(⟨env,z,0#u32⟩,4#u32),(⟨env,a,0#u32⟩,5#u32)], function_ids := ((env,a,5#u32),1#u32) :: t2.function_ids,
  function_names := ⟨(a,⟨1#u32,5#u32,0#usize⟩) :: t2.function_names.names,.new _⟩, values := [((0#usize,0#usize),1#u64)] }

theorem first : Rows.add t2 .Function symbols refs 0#usize = ok (.Ok (),t3) := by
  have here : Slice.index_usize refs 0#usize = ok (0#usize,0#usize) := indexed rfl
  have get_ := got (k := 0#usize) (y := symbol a 0#u8 16#u32 0#u32) rfl
  have what := called (k := 0#usize) rfl
  have look : bald_wasm_import_identities.FunctionImports.get t2.function_names a refs 0#usize = ok (none,t2.function_names) :=
    names_none fun p hp => by cases List.mem_singleton.mp hp; exact apart.1
  have row : Rows.function_row t2 symbols (0#usize,0#usize) = ok (1#u32,{ t3 with function_names := t2.function_names, values := [] }) :=
    bind_ok.mpr ⟨_,what,bind_ok.mpr ⟨_,spell get_,bind_ok.mpr ⟨_,interns (i := 1#u32) (items' := t3.functions) (y := (⟨env,a,0#u32⟩,5#u32)) (fun p hp => by
      cases List.mem_singleton.mp hp
      exact bind_ok.mpr ⟨true,by simp [core.str.traits.PartialEqStr.eq],bind_ok.mpr ⟨false,by simpa [core.str.traits.PartialEqStr.eq] using apart.1,rfl⟩⟩) rfl (by decide) rfl rfl,rfl⟩⟩⟩
  have both : Rows.function t2 symbols refs 0#usize = ok (1#u32,{ t3 with values := [] }) :=
    bind_ok.mpr ⟨_,here,bind_ok.mpr ⟨_,get_,bind_ok.mpr ⟨_,what,bind_ok.mpr ⟨_,look,bind_ok.mpr ⟨_,row,bind_ok.mpr ⟨_,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,inserts (fun p hp => by
      cases List.mem_singleton.mp hp; exact congrArg ok (decide_eq_false apart.1)),rfl⟩⟩,rfl⟩⟩⟩⟩⟩⟩
  exact bind_ok.mpr ⟨_,here,bind_ok.mpr ⟨_,both,bind_ok.mpr ⟨1#u64,rfl,bind_ok.mpr ⟨_,rfl,rfl⟩⟩⟩⟩

/-- After the second symbol, which has the same name and import. -/
def t4 : Rows := { t3 with
  function_names := ⟨t3.function_names.names,vec [((0#usize,1#usize),(0#usize,0#usize))]⟩, values := ((0#usize,1#usize),1#u64) :: t3.values }

theorem second : Rows.add t3 .Function symbols refs 1#usize = ok (.Ok (),t4) := by
  have here : Slice.index_usize refs 1#usize = ok (0#usize,1#usize) := indexed rfl
  have there : Slice.index_usize refs 0#usize = ok (0#usize,0#usize) := indexed rfl
  have get_ := got (k := 1#usize) (y := symbol a 0#u8 16#u32 0#u32) rfl
  have what := called (k := 1#usize) rfl
  have most : ¬(0#usize = core.num.Usize.MAX) := by
    intro h
    have := congrArg UScalar.val h
    simp [core.num.Usize.MAX] at this
    scalar_tac
  have look : bald_wasm_import_identities.FunctionImports.get t3.function_names a refs 1#usize = ok (some (1#u32,5#u32),t4.function_names) := by
    refine bind_ok.mpr ⟨_,bind_ok.mpr ⟨_,bind_ok.mpr ⟨true,bind_ok.mpr ⟨_,rfl,congrArg ok (decide_eq_true rfl)⟩,rfl⟩,rfl⟩,bind_ok.mpr ⟨_,rfl,?_⟩⟩
    refine (ite_eq_right most).trans ((ite_eq_left (by decide)).trans ?_)
    exact bind_ok.mpr ⟨_,here,bind_ok.mpr ⟨_,there,bind_ok.mpr ⟨_,push (w := t4.function_names.aliases) (by decide) rfl,rfl⟩⟩⟩
  have both : Rows.function t3 symbols refs 1#usize = ok (1#u32,{ t4 with values := t3.values }) := by
    refine bind_ok.mpr ⟨_,here,bind_ok.mpr ⟨_,get_,bind_ok.mpr ⟨_,what,bind_ok.mpr ⟨_,look,?_⟩⟩⟩⟩
    exact rfl
  exact bind_ok.mpr ⟨_,here,bind_ok.mpr ⟨_,both,bind_ok.mpr ⟨1#u64,rfl,bind_ok.mpr ⟨_,rfl,rfl⟩⟩⟩⟩

theorem global_ : Symbols.global symbols (0#usize,2#usize) = ok (.Ok (⟨env,x,127#u32⟩,127#u32)) := by
  have wide : (UScalar.cast .Usize 0#u32 : Std.Usize).val = 0 := by simp
  have one : object.globals.val[(UScalar.cast .Usize 0#u32 : Std.Usize).val]? = some ⟨env,x,127#u32⟩ := by rw [wide]; rfl
  exact bind_ok.mpr ⟨_,file,bind_ok.mpr ⟨_,got (k := 2#usize) (y := symbol x 2#u8 16#u32 0#u32) rfl,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,listed one,
    bind_ok.mpr ⟨_,of_maps,bind_ok.mpr ⟨.Ok 127#u32,rfl,bind_ok.mpr ⟨_,rfl,rfl⟩⟩⟩⟩⟩⟩⟩

/-- After the global. -/
def t5 : Rows := { t4 with
  globals := vec [⟨env,p,127#u32⟩,⟨env,x,127#u32⟩], global_ids := [((env,x,127#u32),1#u32)], global_names := [(x,1#u32)],
  values := ((0#usize,2#usize),1#u64) :: t4.values }

theorem third : Rows.add t4 .Global symbols refs 2#usize = ok (.Ok (),t5) := by
  have here : Slice.index_usize refs 2#usize = ok (0#usize,2#usize) := indexed rfl
  have get_ := got (k := 2#usize) (y := symbol x 2#u8 16#u32 0#u32) rfl
  have row : Rows.global t4 symbols refs (0#usize,2#usize) = ok (.Ok 1#u32,{ t5 with values := t4.values }) :=
    bind_ok.mpr ⟨_,get_,bind_ok.mpr ⟨_,global_,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨none,rfl,bind_ok.mpr ⟨_,spell get_,
      bind_ok.mpr ⟨_,interns (i := 1#u32) (items' := t5.globals) (y := ⟨env,x,127#u32⟩) (fun _ h => (List.not_mem_nil h).elim) rfl (by decide) rfl rfl,
        bind_ok.mpr ⟨_,inserts (fun _ h => (List.not_mem_nil h).elim),rfl⟩⟩⟩⟩⟩⟩⟩
  exact bind_ok.mpr ⟨_,here,bind_ok.mpr ⟨_,row,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨1#u64,rfl,bind_ok.mpr ⟨_,rfl,rfl⟩⟩⟩⟩⟩

theorem tag_ : Symbols.tag symbols (0#usize,3#usize) = ok (⟨env,e,1#u32⟩,6#u32) := by
  have wide : (UScalar.cast .Usize 0#u32 : Std.Usize).val = 0 := by simp
  have wide' : (UScalar.cast .Usize 1#u32 : Std.Usize).val = 1 := by simp
  have one : object.tag_imports.val[(UScalar.cast .Usize 0#u32 : Std.Usize).val]? = some ⟨env,e,1#u32⟩ := by rw [wide]; rfl
  have two : (vec [5#u32,6#u32]).val[(UScalar.cast .Usize 1#u32 : Std.Usize).val]? = some 6#u32 := by rw [wide']; rfl
  exact bind_ok.mpr ⟨_,file,bind_ok.mpr ⟨_,got (k := 3#usize) (y := symbol e 4#u8 16#u32 0#u32) rfl,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,listed one,
    bind_ok.mpr ⟨_,of_maps,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,listed two,rfl⟩⟩⟩⟩⟩⟩⟩

/-- After the tag. -/
def t6 : Rows := { t5 with
  tags := vec [(⟨env,e,1#u32⟩,6#u32)], tag_ids := [((env,e,6#u32),0#u32)], tag_names := [(e,0#u32)], values := ((0#usize,3#usize),0#u64) :: t5.values }

theorem fourth : Rows.add t5 .Tag symbols refs 3#usize = ok (.Ok (),t6) := by
  have here : Slice.index_usize refs 3#usize = ok (0#usize,3#usize) := indexed rfl
  have get_ := got (k := 3#usize) (y := symbol e 4#u8 16#u32 0#u32) rfl
  have row : Rows.tag t5 symbols refs (0#usize,3#usize) = ok (.Ok 0#u32,{ t6 with values := t5.values }) :=
    bind_ok.mpr ⟨_,get_,bind_ok.mpr ⟨_,tag_,bind_ok.mpr ⟨none,rfl,bind_ok.mpr ⟨_,spell get_,
      bind_ok.mpr ⟨_,interns (i := 0#u32) (items' := t6.tags) (y := (⟨env,e,1#u32⟩,6#u32)) (fun _ h => (List.not_mem_nil h).elim) rfl (by decide) rfl rfl,
        bind_ok.mpr ⟨_,inserts (fun _ h => (List.not_mem_nil h).elim),rfl⟩⟩⟩⟩⟩⟩
  exact bind_ok.mpr ⟨_,here,bind_ok.mpr ⟨_,row,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨0#u64,rfl,bind_ok.mpr ⟨_,rfl,rfl⟩⟩⟩⟩⟩

def loader : Import := ⟨toStr "GOT.mem",d,383#u32⟩

theorem address_ : Symbols.address symbols (0#usize,4#usize) = ok loader :=
  bind_ok.mpr ⟨_,got (k := 4#usize) (y := symbol d 1#u8 16#u32 0#u32) rfl,bind_ok.mpr ⟨.Mem,rfl,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨383#u32,rfl,rfl⟩⟩⟩⟩⟩⟩

/-- After the data. -/
def t7 : Rows := { t6 with
  globals := vec [⟨env,p,127#u32⟩,⟨env,x,127#u32⟩,loader], loaded := ((loader.module,d),2#u32) :: t6.loaded,
  addresses := ⟨[((0#usize,4#usize),2#u32)],true⟩, values := ((0#usize,4#usize),0#u64) :: t6.values }

theorem fifth : Rows.add t6 .Address symbols refs 4#usize = ok (.Ok (),t7) := by
  have here : Slice.index_usize refs 4#usize = ok (0#usize,4#usize) := indexed rfl
  have row : Rows.address t6 symbols (0#usize,4#usize) = ok (2#u32,{ t7 with values := t6.values }) :=
    bind_ok.mpr ⟨_,address_,bind_ok.mpr ⟨_,interns (i := 2#u32) (items' := t7.globals) (y := loader) (fun p hp => by
      cases List.mem_singleton.mp hp
      exact bind_ok.mpr ⟨false,congrArg ok (decide_eq_false apart.2.2.symm),rfl⟩) rfl (by decide) rfl rfl,
      bind_ok.mpr ⟨_,bind_ok.mpr ⟨_,rfl,ite_eq_left (by simp; scalar_tac)⟩,rfl⟩⟩⟩
  exact bind_ok.mpr ⟨_,here,bind_ok.mpr ⟨_,row,bind_ok.mpr ⟨_,rfl,rfl⟩⟩⟩

theorem marked {n : Str} {kind : Std.U8} {index : Std.U32} : bald_wasm_object.object.Symbol.undefined (symbol n kind 16#u32 index) = ok true :=
  bind_ok.mpr ⟨_,rfl,congrArg ok (show (16#u32 &&& 16#u32 != 0#u32) = true by decide)⟩

/-- One round of the loop, for symbol `k`. -/
theorem round {k k' : Std.Usize} {y : bald_wasm_object.object.Symbol} {t u : Rows} (few : k.val < 5) (is : k'.val = k.val+1) (here : Slice.index_usize refs k = ok (0#usize,k))
    (there : object.symbols.val[k.val]? = some y) (un : bald_wasm_object.object.Symbol.undefined y = ok true) (add : Rows.add t (use (0#usize,k)) symbols refs k = ok (.Ok (),u)) :
    Rows.add_undefined_loop.body decide_ symbols symbols.pointer_type refs ⟨k,Slice.len refs⟩ t () = ok (cont (⟨k',Slice.len refs⟩,u,())) :=
  bind_ok.mpr ⟨_,range k k' few is,bind_ok.mpr ⟨_,here,bind_ok.mpr ⟨_,got there,bind_ok.mpr ⟨_,un,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,add,bind_ok.mpr ⟨_,rfl,rfl⟩⟩⟩⟩⟩⟩⟩⟩

theorem last (t : Rows) : Rows.add_undefined_loop.body decide_ symbols symbols.pointer_type refs ⟨5#usize,Slice.len refs⟩ t () = ok (done (.Ok (),t)) := by
  have stop : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨5#usize,Slice.len refs⟩ = ok (none,⟨5#usize,Slice.len refs⟩) := by
    have : (Slice.len refs).val = 5 := by simp [refs]
    simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,this]
  exact bind_ok.mpr ⟨_,stop,rfl⟩

theorem all : Rows.add_undefined decide_ t2 symbols refs () = ok (.Ok (),t7) :=
  again (round (k := 0#usize) (k' := 1#usize) (by decide) rfl (indexed rfl) rfl marked first)
    (again (round (k := 1#usize) (k' := 2#usize) (by decide) rfl (indexed rfl) rfl marked second)
      (again (round (k := 2#usize) (k' := 3#usize) (by decide) rfl (indexed rfl) rfl marked third)
        (again (round (k := 3#usize) (k' := 4#usize) (by decide) rfl (indexed rfl) rfl marked fourth)
          (again (round (k := 4#usize) (k' := 5#usize) (by decide) rfl (indexed rfl) rfl marked fifth) (over (last t7))))))

/-- The tables are right before the first symbol. -/
theorem began (s : Symbols) (g : Ref → Use → Prop) : Kept s [(⟨env,z,0#u32⟩,4#u32)] [⟨env,p,127#u32⟩] [] g t2 := by
  obtain ⟨t0,t1,new,own,base⟩ := start
  have h0 := new_ok (s := s) (g := g) new
  have e0 : t0 = _ := (same (new.symm.trans (show Rows.new [] = ok ⟨.new _,[],⟨[],.new _⟩,.new _,[],[],[],.new _,[],[],[],⟨[],false⟩,.new _⟩ from
    bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,rfl⟩⟩,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,rfl⟩⟩⟩⟩⟩)))
  obtain ⟨h1,l1,_⟩ := own_function_ok h0 (by rw [e0]; exact ⟨by decide,by decide,by decide⟩) own
  exact (base_ok h1 (Room.later (n := 1) (by rw [e0]; exact ⟨by decide,by decide,by decide⟩) l1) base).1

/-- **All assumptions about undefined symbols hold together,** and each symbol has its import. -/
theorem undefined : Kept symbols [(⟨env,z,0#u32⟩,4#u32)] [⟨env,p,127#u32⟩] [] (fun r w => w = use r) t7 ∧
    ∀ r ∈ refs.val, Served symbols (fun r w => w = use r) t7 r (use r) := by
  obtain ⟨kept,_,served⟩ := add_undefined_ok (began symbols fun r w => w = use r) (by exact ⟨by decide,by decide,by decide⟩) (fun r _ _ _ w h => by
    exact (core.result.Result.Ok.inj (Prod.mk.inj (same h)).1).symm) all
  refine ⟨kept,fun r mem => ?_⟩
  have known : ∃ y, Symbols.get symbols r = ok y ∧ bald_wasm_object.object.Symbol.undefined y = ok true := by
    simp only [refs,Slice.from_val,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,got rfl,marked⟩
  obtain ⟨y,get_,un⟩ := known
  obtain ⟨_,_,w,decided,is⟩ := served r mem y get_ un
  rwa [← show use r = w from core.result.Result.Ok.inj (Prod.mk.inj (same decided)).1] at is

/-- What the rows say about the file. -/
theorem rows_read : (∃ y o types, Symbols.get symbols (0#usize,0#usize) = ok y ∧ symbols.objects.val[0]? = some o ∧ symbols.type_maps.val[0]? = some types ∧
      o.imports.val[y.index.val]? = some ⟨env,a,0#u32⟩ ∧ types.val[0]? = some 5#u32) ∧
    (∃ y o types, Symbols.get symbols (0#usize,2#usize) = ok y ∧ symbols.objects.val[0]? = some o ∧ symbols.type_maps.val[0]? = some types ∧
      o.globals.val[y.index.val]? = some ⟨env,x,127#u32⟩ ∧ bald_wasm_value_types.remap_value 127#u32 (alloc.vec.Vec.deref types) = ok (.Ok 127#u32)) ∧
    (∃ y o types, Symbols.get symbols (0#usize,3#usize) = ok y ∧ symbols.objects.val[0]? = some o ∧ symbols.type_maps.val[0]? = some types ∧
      o.tag_imports.val[y.index.val]? = some ⟨env,e,1#u32⟩ ∧ types.val[1]? = some 6#u32) ∧
    ∃ y, Symbols.get symbols (0#usize,4#usize) = ok y ∧ loader.module = (if y.kind = 0#u8 then toStr "GOT.func" else toStr "GOT.mem") ∧
      bald_wasm_wrap.wrap.output_name symbols.opts y.name = ok loader.name ∧ loader.ty = 256#u32 ||| core.convert.num.FromU32U8.from symbols.pointer_type :=
  ⟨function_is (called (k := 0#usize) rfl),global_is global_,tag_is tag_,address_is address_⟩

/-! ## Weak definitions -/

def w : Str := toStr "w"

/-- A library with an undefined function, a weak global, a weak tag and a weak function. -/
def library : bald_wasm_object.object.Object := { nothing with
  imports := vec [⟨env,a,0#u32⟩]
  globals := vec [⟨env,x,127#u32⟩]
  global_types := vec [126#u32]
  tag_imports := vec [⟨env,e,1#u32⟩]
  tags := vec [0#u32]
  symbols := vec [symbol a 0#u8 16#u32 0#u32,symbol w 2#u8 1#u32 1#u32,symbol w 4#u8 1#u32 1#u32,symbol w 0#u8 1#u32 1#u32] }

def offered : Symbols := { symbols with objects := .from [library] (by simp; scalar_tac) }
def members : Slice Ref := .from [(0#usize,0#usize),(0#usize,1#usize),(0#usize,2#usize),(0#usize,3#usize)] (by simp; scalar_tac)

theorem library_ : Slice.index_usize offered.objects 0#usize = ok library := indexed rfl
theorem member {k : Std.Usize} {y} (h : library.symbols.val[k.val]? = some y) : Symbols.get offered (0#usize,k) = ok y := bind_ok.mpr ⟨_,library_,listed h⟩
theorem member_maps : Slice.index_usize offered.type_maps 0#usize = ok (vec [5#u32,6#u32]) := indexed rfl

theorem preempts {kind : Std.U8} {index : Std.U32} : bald_wasm_import_names.preemptible (symbol w kind 1#u32 index) = ok true := by
  have weak_ : bald_wasm_object.object.Symbol.weak (symbol w kind 1#u32 index) = ok true := bind_ok.mpr ⟨_,rfl,congrArg ok (show decide (1#u32 &&& 3#u32 = 1#u32) = true by decide)⟩
  have undefined_ : bald_wasm_object.object.Symbol.undefined (symbol w kind 1#u32 index) = ok false := bind_ok.mpr ⟨_,rfl,congrArg ok (show (1#u32 &&& 16#u32 != 0#u32) = false by decide)⟩
  have local_ : bald_wasm_object.object.Symbol.local (symbol w kind 1#u32 index) = ok false := bind_ok.mpr ⟨_,rfl,congrArg ok (show decide (1#u32 &&& 3#u32 = 2#u32) = false by decide)⟩
  exact bind_ok.mpr ⟨_,weak_,bind_ok.mpr ⟨_,undefined_,bind_ok.mpr ⟨_,local_,bind_ok.mpr ⟨_,rfl,congrArg ok (show decide (1#u32 &&& 4#u32 = 0#u32) = true by decide)⟩⟩⟩⟩

theorem one_less {k : Std.Usize} (h : k.val = 1) : ∃ z : Std.Usize, k - 1#usize = ok z ∧ lift (Std.Usize.wrapping_sub k 1#usize) = ok z ∧ z.val = 0 := by
  obtain ⟨z,a,b,c⟩ := Straight.minusSize k 1#usize (by rw [h]; decide)
  exact ⟨z,a,congrArg ok b,by rw [c,h]; rfl⟩

theorem next {k k' : Nat} {r : Ref} (at_ : members.val[k]? = some r) (is : k' = k+1) :
    core.slice.iter.IteratorSliceIter.next ⟨members,k⟩ = ok (some r,⟨members,k'⟩) := by
  subst is
  have few := (List.getElem?_eq_some_iff.mp at_).1
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · refine congrArg ok (congrArg (fun x => (some x,(⟨members,k+1⟩ : core.slice.iter.Iter Ref))) ?_)
    exact (List.getElem?_eq_some_iff.mp at_).2
  · rename_i no
    exact absurd few (by simpa using no)

theorem ended : core.slice.iter.IteratorSliceIter.next (⟨members,4⟩ : core.slice.iter.Iter Ref) = ok (none,⟨members,4⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · rename_i more
    exact absurd more (by simp [members])
  · rfl

theorem wide_one : lift (UScalar.cast .Usize 1#u32) = ok 1#usize := congrArg ok (UScalar.eq_of_val_eq (by simp))
theorem wide_none : lift (UScalar.cast .Usize 0#u32) = ok 0#usize := congrArg ok (UScalar.eq_of_val_eq (by simp))

def weak_t : Rows := { t2 with
  globals := vec [⟨env,p,127#u32⟩,⟨env,w,126#u32⟩]
  tags := vec [(⟨env,w,0#u32⟩,5#u32)] }

theorem weak_run : Rows.weak_definitions t2 offered members = ok (.Ok true,weak_t) := by
  obtain ⟨m,checked,wraps,zero⟩ := one_less (k := 1#usize) rfl
  have type_ : library.global_types.val[m.val]? = some 126#u32 := by rw [zero]; rfl
  have tag : library.tags.val[m.val]? = some 0#u32 := by rw [zero]; rfl
  refine bind_ok.mpr ⟨⟨members,0⟩,rfl,bind_ok.mpr ⟨(.Ok true,weak_t.globals,weak_t.tags),?_,rfl⟩⟩
  refine again (v := (⟨members,1⟩,t2.globals,t2.tags)) (bind_ok.mpr ⟨_,next rfl rfl,bind_ok.mpr ⟨_,library_,bind_ok.mpr ⟨_,member (k := 0#usize) rfl,bind_ok.mpr ⟨false,rfl,rfl⟩⟩⟩⟩) ?_
  refine again (v := (⟨members,2⟩,weak_t.globals,t2.tags)) (bind_ok.mpr ⟨_,next rfl rfl,bind_ok.mpr ⟨_,library_,bind_ok.mpr ⟨_,member (k := 1#usize) rfl,bind_ok.mpr ⟨true,rfl,
    bind_ok.mpr ⟨_,preempts,bind_ok.mpr ⟨w,rfl,bind_ok.mpr ⟨_,wide_one,bind_ok.mpr ⟨_,member_maps,bind_ok.mpr ⟨m,by first | exact checked | exact wraps,bind_ok.mpr ⟨_,listed type_,
      bind_ok.mpr ⟨.Ok 126#u32,rfl,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,push (by decide) rfl,rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) ?_
  refine again (v := (⟨members,3⟩,weak_t.globals,weak_t.tags)) (bind_ok.mpr ⟨_,next rfl rfl,bind_ok.mpr ⟨_,library_,bind_ok.mpr ⟨_,member (k := 2#usize) rfl,bind_ok.mpr ⟨true,rfl,
    bind_ok.mpr ⟨_,preempts,bind_ok.mpr ⟨w,rfl,bind_ok.mpr ⟨_,wide_one,bind_ok.mpr ⟨_,member_maps,bind_ok.mpr ⟨m,by first | exact checked | exact wraps,bind_ok.mpr ⟨_,listed tag,
      bind_ok.mpr ⟨_,wide_none,bind_ok.mpr ⟨5#u32,listed rfl,bind_ok.mpr ⟨_,push (by decide) rfl,rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) ?_
  refine again (v := (⟨members,4⟩,weak_t.globals,weak_t.tags)) (bind_ok.mpr ⟨_,next rfl rfl,bind_ok.mpr ⟨_,library_,bind_ok.mpr ⟨_,member (k := 3#usize) rfl,bind_ok.mpr ⟨false,rfl,rfl⟩⟩⟩⟩) ?_
  refine over (bind_ok.mpr ⟨_,ended,?_⟩)
  exact congrArg (fun b => ok (done (core.result.Result.Ok b,weak_t.globals,weak_t.tags))) (by decide)

def weak_u : Rows := { weak_t with functions := vec [(⟨env,z,0#u32⟩,4#u32),(⟨env,w,0#u32⟩,5#u32)] }

theorem weak_calls_run : Rows.weak_calls weak_t offered members () = ok (.Ok (),weak_u) := by
  refine bind_ok.mpr ⟨⟨members,0⟩,rfl,bind_ok.mpr ⟨(.Ok (),weak_u.functions),?_,rfl⟩⟩
  refine again (v := (⟨members,1⟩,weak_t.functions)) (bind_ok.mpr ⟨_,next rfl rfl,bind_ok.mpr ⟨_,member (k := 0#usize) rfl,
    bind_ok.mpr ⟨false,bind_ok.mpr ⟨false,bind_ok.mpr ⟨_,rfl,rfl⟩,rfl⟩,rfl⟩⟩⟩) ?_
  refine again (v := (⟨members,2⟩,weak_t.functions)) (bind_ok.mpr ⟨_,next rfl rfl,bind_ok.mpr ⟨_,member (k := 1#usize) rfl,rfl⟩⟩) ?_
  refine again (v := (⟨members,3⟩,weak_t.functions)) (bind_ok.mpr ⟨_,next rfl rfl,bind_ok.mpr ⟨_,member (k := 2#usize) rfl,rfl⟩⟩) ?_
  refine again (v := (⟨members,4⟩,weak_u.functions)) (bind_ok.mpr ⟨_,next rfl rfl,bind_ok.mpr ⟨_,member (k := 3#usize) rfl,bind_ok.mpr ⟨_,preempts,bind_ok.mpr ⟨true,rfl,
    bind_ok.mpr ⟨_,member_maps,bind_ok.mpr ⟨.Ok 0#u32,rfl,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,wide_none,bind_ok.mpr ⟨5#u32,listed rfl,bind_ok.mpr ⟨w,rfl,
      bind_ok.mpr ⟨_,push (by decide) rfl,rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) ?_
  exact over (bind_ok.mpr ⟨_,ended,rfl⟩)

/-- **All assumptions about weak definitions hold together,** and each of the three has a row of its own. -/
theorem weak_all : ∃ fs gs ts, fs ≠ [] ∧ gs ≠ [] ∧ ts ≠ [] ∧
    Kept offered ([(⟨env,z,0#u32⟩,4#u32)] ++ fs) ([⟨env,p,127#u32⟩] ++ gs) ([] ++ ts) (fun _ _ => False) weak_u ∧
    List.Forall₂ (WeakGlobal offered) (members.val.filter (weak offered 2#u8)) gs ∧ List.Forall₂ (WeakTag offered) (members.val.filter (weak offered 4#u8)) ts ∧
    List.Forall₂ (WeakFunction offered) (members.val.filter (weakCall offered ())) fs := by
  obtain ⟨gs,ts,kept,_,more,_,globals,tags,tag_rows⟩ := weak_definitions_ok (began offered fun _ _ => False) weak_run
  obtain ⟨fs,kept,_,functions,rows⟩ := weak_calls_ok kept weak_calls_run
  refine ⟨fs,gs,ts,?_,of_decide_eq_true more.symm,?_,kept,globals,tag_rows,rows⟩
  · rintro rfl
    exact absurd (congrArg List.length functions) (by decide)
  · rintro rfl
    exact absurd (congrArg List.length tags) (by decide)

#print axioms undefined
#print axioms rows_read
#print axioms weak_all
end WasmImportExample
