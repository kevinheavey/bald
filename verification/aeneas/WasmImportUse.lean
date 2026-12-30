import WasmImportTables

/-! Which symbol each import stands for, and which import each symbol has. `decide` says what becomes of an undefined symbol, so `g r w`
stands for that decision and for whatever else asks for an import. -/
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_import_rows WasmImportTables ParseRun
namespace WasmImportUse
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Ref := Std.Usize × Std.Usize
abbrev Import := bald_wasm_object.object.Import
def env : Str := toStr "env"

/-! ## What the rows say -/

/-- The symbol has this name. -/
def Named (s : Symbols) (r : Ref) (n : Str) : Prop := ∃ y, Symbols.get s r = ok y ∧ y.name = n

/-- The row imports the function that the symbol refers to, under the name that the options give it. -/
def FunctionRow (s : Symbols) (r : Ref) (x : Import × Std.U32) : Prop :=
  ∃ i y, Symbols.function s r = ok (i,x.2) ∧ Symbols.spelled s r i = ok y ∧ x.1.module = y.module ∧ x.1.name = y.name

def TagRow (s : Symbols) (r : Ref) (x : Import × Std.U32) : Prop :=
  ∃ i y, Symbols.tag s r = ok (i,x.2) ∧ Symbols.spelled s r i = ok y ∧ x.1.module = y.module ∧ x.1.name = y.name

def GlobalRow (s : Symbols) (r : Ref) (x : Import) : Prop :=
  ∃ i y, Symbols.global s r = ok (.Ok (i,x.ty)) ∧ Symbols.spelled s r i = ok y ∧ x.module = y.module ∧ x.name = y.name

/-! These say where the parts of a row come from. -/

section
variable {s : Symbols} {r : Ref}

private theorem read {T : Type} {v : Slice T} {i : Std.Usize} {x : T} (h : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i e
    cases same h
    simpa using e

omit [Calls σ] in
/-- The import that a function symbol names in its file, and what that file's type is here. -/
theorem function_is {i : Import} {ty : Std.U32} (h : Symbols.function s r = ok (i,ty)) : ∃ y o types, Symbols.get s r = ok y ∧ s.objects.val[r.1.val]? = some o ∧
    s.type_maps.val[r.1.val]? = some types ∧ o.imports.val[y.index.val]? = some i ∧ types.val[i.ty.val]? = some ty := by
  unfold Symbols.function at h
  obtain ⟨o,object,h⟩ := bind_ok.mp h
  obtain ⟨y,get_,h⟩ := bind_ok.mp h
  obtain ⟨a,wa,h⟩ := bind_ok.mp h
  obtain ⟨i',at_,h⟩ := bind_ok.mp h
  obtain ⟨types,maps,h⟩ := bind_ok.mp h
  obtain ⟨b,wb,h⟩ := bind_ok.mp h
  obtain ⟨ty',type_,h⟩ := bind_ok.mp h
  cases same h
  have at_ := PartialLoop.got _ at_
  have type_ := PartialLoop.got _ type_
  rw [← same wa,widened] at at_
  rw [← same wb,widened] at type_
  exact ⟨y,o,types,get_,read object,read maps,at_,type_⟩

omit [Calls σ] in
theorem tag_is {i : Import} {ty : Std.U32} (h : Symbols.tag s r = ok (i,ty)) : ∃ y o types, Symbols.get s r = ok y ∧ s.objects.val[r.1.val]? = some o ∧
    s.type_maps.val[r.1.val]? = some types ∧ o.tag_imports.val[y.index.val]? = some i ∧ types.val[i.ty.val]? = some ty := by
  unfold Symbols.tag at h
  obtain ⟨o,object,h⟩ := bind_ok.mp h
  obtain ⟨y,get_,h⟩ := bind_ok.mp h
  obtain ⟨a,wa,h⟩ := bind_ok.mp h
  obtain ⟨i',at_,h⟩ := bind_ok.mp h
  obtain ⟨types,maps,h⟩ := bind_ok.mp h
  obtain ⟨b,wb,h⟩ := bind_ok.mp h
  obtain ⟨ty',type_,h⟩ := bind_ok.mp h
  cases same h
  have at_ := PartialLoop.got _ at_
  have type_ := PartialLoop.got _ type_
  rw [← same wa,widened] at at_
  rw [← same wb,widened] at type_
  exact ⟨y,o,types,get_,read object,read maps,at_,type_⟩

theorem global_is {i : Import} {ty : Std.U32} (h : Symbols.global s r = ok (.Ok (i,ty))) : ∃ y o types, Symbols.get s r = ok y ∧ s.objects.val[r.1.val]? = some o ∧
    s.type_maps.val[r.1.val]? = some types ∧ o.globals.val[y.index.val]? = some i ∧ bald_wasm_value_types.remap_value i.ty (alloc.vec.Vec.deref types) = ok (.Ok ty) := by
  unfold Symbols.global at h
  obtain ⟨o,object,h⟩ := bind_ok.mp h
  obtain ⟨y,get_,h⟩ := bind_ok.mp h
  obtain ⟨a,wa,h⟩ := bind_ok.mp h
  obtain ⟨i',at_,h⟩ := bind_ok.mp h
  obtain ⟨types,maps,h⟩ := bind_ok.mp h
  obtain ⟨_,type_,h⟩ := bind_ok.mp h
  obtain ⟨_,cf,h⟩ := bind_ok.mp h
  rcases branched.mp cf with ⟨v,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  case inr => exact (residual h).elim
  cases same h
  have at_ := PartialLoop.got _ at_
  rw [← same wa,widened] at at_
  exact ⟨y,o,types,get_,read object,read maps,at_,type_⟩

/-- A loader looks in `GOT.func` for the address of a function and in `GOT.mem` for that of data. -/
theorem address_is {x : Import} (h : Symbols.address s r = ok x) : ∃ y, Symbols.get s r = ok y ∧ x.module = (if y.kind = 0#u8 then toStr "GOT.func" else toStr "GOT.mem") ∧
    bald_wasm_wrap.wrap.output_name s.opts y.name = ok x.name ∧ x.ty = 256#u32 ||| core.convert.num.FromU32U8.from s.pointer_type := by
  unfold Symbols.address at h
  obtain ⟨y,get_,h⟩ := bind_ok.mp h
  obtain ⟨m,module_,h⟩ := bind_ok.mp h
  obtain ⟨n,name_,h⟩ := bind_ok.mp h
  obtain ⟨_,output,h⟩ := bind_ok.mp h
  obtain ⟨_,p,h⟩ := bind_ok.mp h
  obtain ⟨_,q,h⟩ := bind_ok.mp h
  cases same h
  cases same p
  cases same q
  refine ⟨y,get_,?_,output,rfl⟩
  split at module_ <;> (rename_i k; cases same module_; cases same name_; simp [k])
end

/-- These import a function. -/
def Called : Use → Prop | .Own | .Function | .UnusedFunction => True | _ => False

/-- Symbols with one name share the import that the first of them made, or the linker itself. -/
def FunctionFor (s : Symbols) (g : Ref → Use → Prop) (n : Str) (x : Import × Std.U32) : Prop :=
  (x.1.module = env ∧ x.1.name = n) ∨ ∃ r w, g r w ∧ Called w ∧ Named s r n ∧ FunctionRow s r x

/-- What the number of a symbol means. Types agree, or `mismatches` has the name, and the link fails. -/
def Meant (s : Symbols) (g : Ref → Use → Prop) (t : Rows) (r : Ref) (v : Std.U64) : Use → Prop
  | .Value x => v = x
  | .Own | .Function => ∃ (i : Std.U32) (x : Import × Std.U32) (n : Str), v.val = i.val ∧ t.functions.val[i.val]? = some x ∧ Named s r n ∧ FunctionFor s g n x ∧
      (t.mismatches.val = [] → ∃ j, Symbols.function s r = ok (j,x.2))
  | .Global => ∃ (i : Std.U32) (x : Import) (n : Str) (q : Ref), v.val = i.val ∧ t.globals.val[i.val]? = some x ∧ Named s r n ∧ (∃ j, Symbols.global s r = ok (.Ok (j,x.ty))) ∧
      Named s q n ∧ g q .Global ∧ GlobalRow s q x
  | .Tag => ∃ (i : Std.U32) (x : Import × Std.U32) (n : Str) (q : Ref), v.val = i.val ∧ t.tags.val[i.val]? = some x ∧ Named s r n ∧ (∃ j, Symbols.tag s r = ok (j,x.2)) ∧
      Named s q n ∧ g q .Tag ∧ TagRow s q x
  | .Address => v = 0#u64 ∧ ∃ i, (r,i) ∈ t.addresses.entries
  | .Other | .UnusedFunction => False

/-- The tables are right. `f0`, `g0` and `t0` are the rows that no undefined symbol asked for. -/
structure Kept (s : Symbols) (f0 : List (Import × Std.U32)) (g0 : List Import) (t0 : List (Import × Std.U32)) (g : Ref → Use → Prop) (t : Rows) : Prop where
  own : ∀ x ∈ g0, x.module = env
  /-- Each row has a reason. -/
  functions : ∀ x ∈ t.functions.val, x ∈ f0 ∨ ∃ r w, g r w ∧ Called w ∧ FunctionRow s r x
  globals : ∀ x ∈ t.globals.val, x ∈ g0 ∨ (∃ r, g r .Global ∧ GlobalRow s r x) ∨ ∃ r, g r .Address ∧ Symbols.address s r = ok x
  tags : ∀ x ∈ t.tags.val, x ∈ t0 ∨ ∃ r, g r .Tag ∧ TagRow s r x
  /-- Each number is that of the right row. -/
  values : ∀ p ∈ (t.values : List (Ref × Std.U64)), ∃ w, g p.1 w ∧ Meant s g t p.1 p.2 w
  addresses : ∀ p ∈ t.addresses.entries, ∃ x, t.globals.val[p.2.val]? = some x ∧ Symbols.address s p.1 = ok x
  functionIds : ∀ p ∈ (t.function_ids : List ((Str × Str × Std.U32) × Std.U32)), ∃ x, t.functions.val[p.2.val]? = some x ∧ (x.1.module,x.1.name,x.2) = p.1
  globalIds : ∀ p ∈ (t.global_ids : List ((Str × Str × Std.U32) × Std.U32)), ∃ x, t.globals.val[p.2.val]? = some x ∧ (x.module,x.name,x.ty) = p.1
  tagIds : ∀ p ∈ (t.tag_ids : List ((Str × Str × Std.U32) × Std.U32)), ∃ x, t.tags.val[p.2.val]? = some x ∧ (x.1.module,x.1.name,x.2) = p.1
  functionNames : ∀ p ∈ (t.function_names.names : List (Str × bald_wasm_import_identities.Import)), ∃ x, t.functions.val[p.2.index.val]? = some x ∧ x.2 = p.2.ty ∧ FunctionFor s g p.1 x
  globalNames : ∀ p ∈ (t.global_names : List (Str × Std.U32)), ∃ x r, t.globals.val[p.2.val]? = some x ∧ Named s r p.1 ∧ g r .Global ∧ GlobalRow s r x
  tagNames : ∀ p ∈ (t.tag_names : List (Str × Std.U32)), ∃ x r, t.tags.val[p.2.val]? = some x ∧ Named s r p.1 ∧ g r .Tag ∧ TagRow s r x
  loaded : ∀ p ∈ (t.loaded : List ((Str × Str) × Std.U32)), ∃ x, t.globals.val[p.2.val]? = some x ∧ (x.module,x.name) = p.1 ∧ (x ∈ g0 ∨ ∃ r, g r .Address ∧ Symbols.address s r = ok x)

/-- `u` has all of `t`, and at most `n` more rows in each list. -/
structure Later (n : Nat) (t u : Rows) : Prop where
  functions : t.functions.val <+: u.functions.val ∧ u.functions.val.length ≤ t.functions.val.length+n
  globals : t.globals.val <+: u.globals.val ∧ u.globals.val.length ≤ t.globals.val.length+n
  tags : t.tags.val <+: u.tags.val ∧ u.tags.val.length ≤ t.tags.val.length+n
  mismatches : t.mismatches.val <+: u.mismatches.val
  values : ∀ p ∈ (t.values : List (Ref × Std.U64)), p ∈ (u.values : List (Ref × Std.U64))
  addresses : ∀ r i, (r,i) ∈ t.addresses.entries → ∃ j, (r,j) ∈ u.addresses.entries

/-- There is room for the numbers of `n` more rows. -/
def Room (n : Nat) (t : Rows) : Prop := t.functions.val.length+n ≤ 2^32 ∧ t.globals.val.length+n ≤ 2^32 ∧ t.tags.val.length+n ≤ 2^32

theorem Later.refl (n : Nat) (t : Rows) : Later n t t :=
  ⟨⟨List.prefix_rfl,by omega⟩,⟨List.prefix_rfl,by omega⟩,⟨List.prefix_rfl,by omega⟩,List.prefix_rfl,fun _ h => h,fun _ i h => ⟨i,h⟩⟩

theorem Later.trans {n m : Nat} {t u v : Rows} (a : Later n t u) (b : Later m u v) : Later (n+m) t v where
  functions := ⟨a.functions.1.trans b.functions.1,by have := a.functions.2; have := b.functions.2; omega⟩
  globals := ⟨a.globals.1.trans b.globals.1,by have := a.globals.2; have := b.globals.2; omega⟩
  tags := ⟨a.tags.1.trans b.tags.1,by have := a.tags.2; have := b.tags.2; omega⟩
  mismatches := a.mismatches.trans b.mismatches
  values := fun p h => b.values p (a.values p h)
  addresses := fun r i h => let ⟨j,h⟩ := a.addresses r i h; b.addresses r j h

theorem Room.later {n m : Nat} {t u : Rows} (h : Room (n+m) t) (l : Later n t u) : Room m u := by
  have := l.functions.2; have := l.globals.2; have := l.tags.2
  exact ⟨by have := h.1; omega,by have := h.2.1; omega,by have := h.2.2; omega⟩

theorem still {α : Type} {l l' : List α} (h : l <+: l') {i : Nat} {x : α} (at_ : l[i]? = some x) : l'[i]? = some x := by
  obtain ⟨e,rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]
  exact at_

theorem Meant.later {s : Symbols} {g : Ref → Use → Prop} {n : Nat} {t u : Rows} (l : Later n t u) {r : Ref} {v : Std.U64} : ∀ {w : Use}, Meant s g t r v w → Meant s g u r v w
  | .Value _, h => h
  | .Own, ⟨i,x,n,a,b,c,d,e⟩ | .Function, ⟨i,x,n,a,b,c,d,e⟩ => ⟨i,x,n,a,still l.functions.1 b,c,d,fun h => e (List.prefix_nil.mp (h ▸ l.mismatches))⟩
  | .Global, ⟨i,x,n,q,a,b,c⟩ => ⟨i,x,n,q,a,still l.globals.1 b,c⟩
  | .Tag, ⟨i,x,n,q,a,b,c⟩ => ⟨i,x,n,q,a,still l.tags.1 b,c⟩
  | .Address, ⟨a,i,h⟩ => ⟨a,l.addresses r i h⟩
  | .Other, h | .UnusedFunction, h => h.elim

section
variable {s : Symbols} {f0 : List (Import × Std.U32)} {g0 : List Import} {t0 : List (Import × Std.U32)} {g : Ref → Use → Prop}

theorem Kept.meant {n : Nat} {t u : Rows} (h : Kept s f0 g0 t0 g t) (l : Later n t u) : ∀ p ∈ (t.values : List (Ref × Std.U64)), ∃ w, g p.1 w ∧ Meant s g u p.1 p.2 w :=
  fun p hp => let ⟨w,a,b⟩ := h.values p hp; ⟨w,a,b.later l⟩

/-! ## One row -/

theorem function_row_ok {t u : Rows} {r : Ref} {w : Use} {i : Std.U32} (h : Kept s f0 g0 t0 g t) (room : Room 1 t) (asked : g r w) (called : Called w)
    (run : Rows.function_row t s r = ok (i,u)) :
    Kept s f0 g0 t0 g u ∧ Later 1 t u ∧ u.function_names = t.function_names ∧ u.mismatches = t.mismatches ∧ ∃ x, u.functions.val[i.val]? = some x ∧ FunctionRow s r x := by
  unfold Rows.function_row at run
  obtain ⟨⟨a,ty⟩,what,run⟩ := bind_ok.mp run
  obtain ⟨y,spelled,run⟩ := bind_ok.mp run
  obtain ⟨⟨j,ids,items⟩,known,run⟩ := bind_ok.mp run
  cases same run
  rcases intern_ok (exact_triple exact_text exact_text exact_word) (by have := room.1; omega) known with ⟨rfl,rfl,mem⟩ | ⟨x,made,rfl,items_,last⟩
  · obtain ⟨x,at_,key⟩ := h.functionIds _ mem
    simp only [Prod.mk.injEq] at key
    exact ⟨h,Later.refl 1 t,rfl,rfl,x,at_,a,y,by rw [key.2.2]; exact what,spelled,key.1,key.2.1⟩
  · cases same made
    have new : FunctionRow s r (y,ty) := ⟨a,y,what,spelled,rfl,rfl⟩
    have more : t.functions.val <+: items.val := ⟨_,items_.symm⟩
    have at_ : items.val[i.val]? = some (y,ty) := by rw [items_,last]; simp
    have later : Later 1 t {t with functions := items, function_ids := ((y.module,y.name,ty),i) :: t.function_ids} :=
      { Later.refl 1 t with functions := ⟨more,by simp [items_]⟩ }
    refine ⟨{ h with functions := ?_, functionIds := ?_, functionNames := ?_, values := h.meant later },later,rfl,rfl,_,at_,new⟩
    · intro x hx
      rw [items_] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.functions x hx
      · cases List.mem_singleton.mp hx
        exact .inr ⟨r,w,asked,called,new⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,at_,rfl⟩
      · obtain ⟨x,b,c⟩ := h.functionIds p hp
        exact ⟨x,still more b,c⟩
    · intro p hp
      obtain ⟨x,b,c⟩ := h.functionNames p hp
      exact ⟨x,still more b,c⟩

/-- A lookup finds an entry and changes no number or type. -/
theorem names_get {m m' : bald_wasm_import_identities.FunctionImports} {n : Str} {refs : Slice Ref} {position : Std.Usize} {o}
    (run : bald_wasm_import_identities.FunctionImports.get m n refs position = ok (o,m')) :
    (∀ p, o = some p → ∃ e, (n,e) ∈ (m.names : List (Str × bald_wasm_import_identities.Import)) ∧ (e.index,e.ty) = p) ∧
      ∀ p ∈ (m'.names : List (Str × bald_wasm_import_identities.Import)), ∃ q ∈ (m.names : List (Str × bald_wasm_import_identities.Import)), q.1 = p.1 ∧ q.2.index = p.2.index ∧ q.2.ty = p.2.ty := by
  unfold bald_wasm_import_identities.FunctionImports.get at run
  obtain ⟨⟨found,back⟩,look,run⟩ := bind_ok.mp run
  obtain ⟨hit,rest⟩ := get_mut_ok (by_name n) look
  have kept : ∀ (e e' : bald_wasm_import_identities.Import), found = some e → e.index = e'.index → e.ty = e'.ty → ∀ p ∈ (back (some e') : List (Str × bald_wasm_import_identities.Import)),
      ∃ q ∈ (m.names : List (Str × bald_wasm_import_identities.Import)), q.1 = p.1 ∧ q.2.index = p.2.index ∧ q.2.ty = p.2.ty := by
    intro e e' is_ a b p hp
    rcases rest _ p hp with hp | ⟨v,here,other,name_⟩
    · exact ⟨p,hp,rfl,rfl,rfl⟩
    · cases is_.symm.trans here
      cases other
      exact ⟨_,hit _ is_,name_.symm,a,b⟩
  obtain ⟨⟨cf,out⟩,test,run⟩ := bind_ok.mp run
  dsimp only at run
  cases found with
  | none =>
    simp [core.option.Try.branch_mut] at test
    obtain ⟨rfl,rfl⟩ := test
    simp [core.option.FromResidual.from_residual] at run
    obtain ⟨rfl,rfl⟩ := run
    refine ⟨nofun,fun p hp => ?_⟩
    rcases rest _ p hp with hp | ⟨v,here,_⟩
    · exact ⟨p,hp,rfl,rfl,rfl⟩
    · cases here
  | some e =>
    simp [core.option.Try.branch_mut] at test
    obtain ⟨rfl,rfl⟩ := test
    replace run : (if e.representative = core.num.Usize.MAX then
        ok (some (e.index,e.ty),{ m with names := back (some { e with representative := position }) })
      else if e.representative != position then do
        let p ← Slice.index_usize refs position
        let q ← Slice.index_usize refs e.representative
        let v ← alloc.vec.Vec.push m.aliases (p,q)
        ok (some (e.index,e.ty),{ names := back (some e), aliases := v })
      else ok (some (e.index,e.ty),{ m with names := back (some e) })) = ok (o,m') := run
    split at run
    · cases same run
      exact ⟨fun p e_ => ⟨e,hit _ rfl,by simpa using e_⟩,kept e _ rfl rfl rfl⟩
    · split at run
      · obtain ⟨_,_,run⟩ := bind_ok.mp run
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        cases same run
        exact ⟨fun p e_ => ⟨e,hit _ rfl,by simpa using e_⟩,kept e _ rfl rfl rfl⟩
      · cases same run
        exact ⟨fun p e_ => ⟨e,hit _ rfl,by simpa using e_⟩,kept e _ rfl rfl rfl⟩

/-- An entry for a name. -/
theorem names_insert {m m' : bald_wasm_import_identities.FunctionImports} {n : Str} {i ty : Std.U32} {position : Option Std.Usize}
    (run : bald_wasm_import_identities.FunctionImports.insert m n (i,ty) position = ok m') :
    ∃ k, m'.names = (n,⟨i,ty,k⟩) :: (m.names : List (Str × bald_wasm_import_identities.Import)) := by
  unfold bald_wasm_import_identities.FunctionImports.insert at run
  obtain ⟨k,_,run⟩ := bind_ok.mp run
  obtain ⟨⟨_,_⟩,put,run⟩ := bind_ok.mp run
  cases same run
  exact ⟨k,insert_ok put⟩

theorem function_ok {t u : Rows} {refs : Slice Ref} {position : Std.Usize} {r : Ref} {w : Use} {i : Std.U32} {v : Std.U64} (h : Kept s f0 g0 t0 g t) (room : Room 1 t)
    (at_ : Slice.index_usize refs position = ok r) (asked : g r w) (is_ : w = .Own ∨ w = .Function) (cast : v.val = i.val)
    (run : Rows.function t s refs position = ok (i,u)) : Kept s f0 g0 t0 g u ∧ Later 1 t u ∧ Meant s g u r v w := by
  have called : Called w := by rcases is_ with rfl | rfl <;> trivial
  unfold Rows.function at run
  obtain ⟨r',at',run⟩ := bind_ok.mp run
  cases same (at_.symm.trans at')
  obtain ⟨y,get_,run⟩ := bind_ok.mp run
  obtain ⟨⟨a,ty⟩,what,run⟩ := bind_ok.mp run
  obtain ⟨⟨o,names⟩,look,run⟩ := bind_ok.mp run
  obtain ⟨hit,rest⟩ := names_get look
  have start : Kept s f0 g0 t0 g {t with function_names := names} := by
    refine { h with functionNames := fun p hp => ?_ }
    obtain ⟨q,mem,e1,e2,e3⟩ := rest p hp
    rw [← e1,← e2,← e3]
    exact h.functionNames q mem
  cases o with
  | none =>
    obtain ⟨⟨j,t1⟩,row,run⟩ := bind_ok.mp run
    obtain ⟨names1,put,run⟩ := bind_ok.mp run
    cases same run
    obtain ⟨h1,later,_,_,x,here,new⟩ := function_row_ok start room asked called row
    obtain ⟨k,names1_⟩ := names_insert put
    have for_ : FunctionFor s g y.name x := .inr ⟨r,w,asked,called,⟨y,get_,rfl⟩,new⟩
    have type_ : ty = x.2 := by
      obtain ⟨_,_,b,_⟩ := new
      exact congrArg Prod.snd (same (what.symm.trans b))
    refine ⟨{ h1 with functionNames := ?_ },⟨later.functions,later.globals,later.tags,later.mismatches,later.values,later.addresses⟩,?_⟩
    · intro p hp
      rw [names1_] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨x,here,type_.symm,for_⟩
      · exact h1.functionNames p hp
    · have : ∃ (i' : Std.U32) (x : Import × Std.U32) (n : Str), v.val = i'.val ∧ t1.functions.val[i'.val]? = some x ∧ Named s r n ∧ FunctionFor s g n x ∧
          (t1.mismatches.val = [] → ∃ j, Symbols.function s r = ok (j,x.2)) := ⟨i,x,y.name,cast,here,⟨y,get_,rfl⟩,for_,fun _ => ⟨a,by rw [← type_]; exact what⟩⟩
      rcases is_ with rfl | rfl <;> exact this
  | some p =>
    obtain ⟨j,old⟩ := p
    obtain ⟨e,mem,entry⟩ := hit _ rfl
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj entry
    obtain ⟨x,here,type_,for_⟩ := h.functionNames _ mem
    replace run : (if e.ty != ty then do
        let v ← alloc.vec.Vec.push t.mismatches y.name
        ok (e.index,{ t with function_names := names, mismatches := v })
      else ok (e.index,{ t with function_names := names })) = ok (i,u) := run
    split at run
    · obtain ⟨more,push,run⟩ := bind_ok.mp run
      cases same run
      have more_ := PartialLoop.pushed _ push
      have later : Later 1 t {t with function_names := names, mismatches := more} := { Later.refl 1 t with mismatches := ⟨_,more_.symm⟩ }
      refine ⟨{ start with values := h.meant later },later,?_⟩
      have : ∃ (i' : Std.U32) (x : Import × Std.U32) (n : Str), v.val = i'.val ∧ t.functions.val[i'.val]? = some x ∧ Named s r n ∧ FunctionFor s g n x ∧
          (more.val = [] → ∃ j, Symbols.function s r = ok (j,x.2)) := ⟨_,x,y.name,cast,here,⟨y,get_,rfl⟩,for_,fun h => by simp [more_] at h⟩
      rcases is_ with rfl | rfl <;> exact this
    · rename_i equal
      cases same run
      have later : Later 1 t {t with function_names := names} := { Later.refl 1 t with }
      refine ⟨start,later,?_⟩
      have : ∃ (i' : Std.U32) (x : Import × Std.U32) (n : Str), v.val = i'.val ∧ t.functions.val[i'.val]? = some x ∧ Named s r n ∧ FunctionFor s g n x ∧
          (t.mismatches.val = [] → ∃ j, Symbols.function s r = ok (j,x.2)) :=
        ⟨_,x,y.name,cast,here,⟨y,get_,rfl⟩,for_,fun _ => ⟨a,by rw [type_,show e.ty = ty from UScalar.eq_of_val_eq (by simpa using equal)]; exact what⟩⟩
      rcases is_ with rfl | rfl <;> exact this

/-- A step after an error returns that error. -/
theorem stopped {α β : Type} {e : anyhow.Error} {v : α} {t u : β}
    (h : (do let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame anyhow.Error) (.Err e); ok (r,t)) = ok (.Ok v,u)) : False := by
  obtain ⟨r,a,b⟩ := bind_ok.mp h
  cases same b
  exact residual a

theorem global_ok {t u : Rows} {refs : Slice Ref} {r : Ref} {i : Std.U32} {v : Std.U64} (h : Kept s f0 g0 t0 g t) (room : Room 1 t) (asked : g r .Global) (cast : v.val = i.val)
    (run : Rows.global t s refs r = ok (.Ok i,u)) : Kept s f0 g0 t0 g u ∧ Later 1 t u ∧ Meant s g u r v .Global := by
  unfold Rows.global at run
  obtain ⟨y,get_,run⟩ := bind_ok.mp run
  obtain ⟨p,what,run⟩ := bind_ok.mp run
  obtain ⟨_,test,run⟩ := bind_ok.mp run
  rcases branched.mp test with ⟨⟨a,ty⟩,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  case inr => exact (stopped run).elim
  obtain ⟨o,look,run⟩ := bind_ok.mp run
  cases o with
  | none =>
    obtain ⟨z,spelled,run⟩ := bind_ok.mp run
    obtain ⟨⟨j,ids,items⟩,known,run⟩ := bind_ok.mp run
    obtain ⟨⟨_,names⟩,put,run⟩ := bind_ok.mp run
    cases same run
    cases insert_ok put
    have named : Named s r y.name := ⟨y,get_,rfl⟩
    rcases intern_ok (exact_triple exact_text exact_text exact_word) (by have := room.2.1; omega) known with ⟨rfl,rfl,mem⟩ | ⟨x,made,rfl,items_,last⟩
    · obtain ⟨x,at_,key⟩ := h.globalIds _ mem
      simp only [Prod.mk.injEq] at key
      have row : GlobalRow s r x := ⟨a,z,by rw [key.2.2]; exact what,spelled,key.1,key.2.1⟩
      refine ⟨{ h with globalNames := ?_ },{ Later.refl 1 t with },i,x,y.name,r,cast,at_,named,⟨a,by rw [key.2.2]; exact what⟩,named,asked,row⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨x,r,at_,named,asked,row⟩
      · exact h.globalNames p hp
    · cases same made
      have row : GlobalRow s r { z with ty := ty } := ⟨a,z,what,spelled,rfl,rfl⟩
      have more : t.globals.val <+: items.val := ⟨_,items_.symm⟩
      have at_ : items.val[i.val]? = some { z with ty := ty } := by rw [items_,last]; simp
      have later : Later 1 t { t with globals := items, global_ids := ((z.module,z.name,ty),i) :: t.global_ids, global_names := (y.name,i) :: t.global_names } :=
        { Later.refl 1 t with globals := ⟨more,by simp [items_]⟩ }
      refine ⟨{ h with globals := ?_, globalIds := ?_, globalNames := ?_, loaded := ?_, addresses := ?_, values := h.meant later },later,
        i,_,y.name,r,cast,at_,named,⟨a,what⟩,named,asked,row⟩
      · intro x hx
        rw [items_] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact h.globals x hx
        · cases List.mem_singleton.mp hx
          exact .inr (.inl ⟨r,asked,row⟩)
      · intro p hp
        obtain ⟨x,b,c⟩ := h.addresses p hp
        exact ⟨x,still more b,c⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨_,at_,rfl⟩
        · obtain ⟨x,b,c⟩ := h.globalIds p hp
          exact ⟨x,still more b,c⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨_,r,at_,named,asked,row⟩
        · obtain ⟨x,q,b,c⟩ := h.globalNames p hp
          exact ⟨x,q,still more b,c⟩
      · intro p hp
        obtain ⟨x,b,c⟩ := h.loaded p hp
        exact ⟨x,still more b,c⟩
  | some j =>
    obtain ⟨n,wide,run⟩ := bind_ok.mp run
    obtain ⟨z,at_,run⟩ := bind_ok.mp run
    have at_ := PartialLoop.got _ at_
    rw [← same wide,widened] at at_
    split at run
    · obtain ⟨_,_,run⟩ := bind_ok.mp run
      cases same run
    · rename_i equal
      cases same run
      obtain ⟨x,q,here,named,wants,row⟩ := h.globalNames _ (get_ok (by_name y.name) look)
      cases at_.symm.trans here
      exact ⟨h,Later.refl 1 t,i,z,y.name,q,cast,at_,⟨y,get_,rfl⟩,⟨a,by rw [show z.ty = ty from UScalar.eq_of_val_eq (by simpa using equal)]; exact what⟩,named,wants,row⟩

theorem tag_ok {t u : Rows} {refs : Slice Ref} {r : Ref} {i : Std.U32} {v : Std.U64} (h : Kept s f0 g0 t0 g t) (room : Room 1 t) (asked : g r .Tag) (cast : v.val = i.val)
    (run : Rows.tag t s refs r = ok (.Ok i,u)) : Kept s f0 g0 t0 g u ∧ Later 1 t u ∧ Meant s g u r v .Tag := by
  unfold Rows.tag at run
  obtain ⟨y,get_,run⟩ := bind_ok.mp run
  obtain ⟨⟨a,ty⟩,what,run⟩ := bind_ok.mp run
  obtain ⟨o,look,run⟩ := bind_ok.mp run
  cases o with
  | none =>
    obtain ⟨z,spelled,run⟩ := bind_ok.mp run
    obtain ⟨⟨j,ids,items⟩,known,run⟩ := bind_ok.mp run
    obtain ⟨⟨_,names⟩,put,run⟩ := bind_ok.mp run
    cases same run
    cases insert_ok put
    have named : Named s r y.name := ⟨y,get_,rfl⟩
    rcases intern_ok (exact_triple exact_text exact_text exact_word) (by have := room.2.2; omega) known with ⟨rfl,rfl,mem⟩ | ⟨x,made,rfl,items_,last⟩
    · obtain ⟨x,at_,key⟩ := h.tagIds _ mem
      simp only [Prod.mk.injEq] at key
      have row : TagRow s r x := ⟨a,z,by rw [key.2.2]; exact what,spelled,key.1,key.2.1⟩
      refine ⟨{ h with tagNames := ?_ },{ Later.refl 1 t with },i,x,y.name,r,cast,at_,named,⟨a,by rw [key.2.2]; exact what⟩,named,asked,row⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨x,r,at_,named,asked,row⟩
      · exact h.tagNames p hp
    · cases same made
      have row : TagRow s r (z,ty) := ⟨a,z,what,spelled,rfl,rfl⟩
      have more : t.tags.val <+: items.val := ⟨_,items_.symm⟩
      have at_ : items.val[i.val]? = some (z,ty) := by rw [items_,last]; simp
      have later : Later 1 t { t with tags := items, tag_ids := ((z.module,z.name,ty),i) :: t.tag_ids, tag_names := (y.name,i) :: t.tag_names } :=
        { Later.refl 1 t with tags := ⟨more,by simp [items_]⟩ }
      refine ⟨{ h with tags := ?_, tagIds := ?_, tagNames := ?_, values := h.meant later },later,
        i,_,y.name,r,cast,at_,named,⟨a,what⟩,named,asked,row⟩
      · intro x hx
        rw [items_] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact h.tags x hx
        · cases List.mem_singleton.mp hx
          exact .inr ⟨r,asked,row⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨_,at_,rfl⟩
        · obtain ⟨x,b,c⟩ := h.tagIds p hp
          exact ⟨x,still more b,c⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨_,r,at_,named,asked,row⟩
        · obtain ⟨x,q,b,c⟩ := h.tagNames p hp
          exact ⟨x,q,still more b,c⟩
  | some j =>
    obtain ⟨n,wide,run⟩ := bind_ok.mp run
    obtain ⟨⟨z,old⟩,at_,run⟩ := bind_ok.mp run
    have at_ := PartialLoop.got _ at_
    rw [← same wide,widened] at at_
    replace run : (if old != ty then do
        let e ← bald_wasm_resolution.link.import_mismatch s.objects (toStr "tag type") refs r
        ok (core.result.Result.Err e,t)
      else ok (core.result.Result.Ok j,t)) = ok (.Ok i,u) := run
    split at run
    · obtain ⟨_,_,run⟩ := bind_ok.mp run
      cases same run
    · rename_i equal
      cases same run
      obtain ⟨x,q,here,named,wants,row⟩ := h.tagNames _ (get_ok (by_name y.name) look)
      cases at_.symm.trans here
      exact ⟨h,Later.refl 1 t,i,(z,old),y.name,q,cast,at_,⟨y,get_,rfl⟩,⟨a,by rw [show old = ty from UScalar.eq_of_val_eq (by simpa using equal)]; exact what⟩,named,wants,row⟩

/-- A loader's address has a module of its own, so it is no base. -/
theorem address_module {r : Ref} {x : Import} (h : Symbols.address s r = ok x) : x.module ≠ env ∧
    ∀ q y, Symbols.address s q = ok y → y.ty = x.ty := by
  have key : ∀ {q : Ref} {x : Import}, Symbols.address s q = ok x → x.module ≠ env ∧ x.ty = 256#u32 ||| core.convert.num.FromU32U8.from s.pointer_type := by
    intro q x h
    unfold Symbols.address at h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨m,_,h⟩ := bind_ok.mp h
    obtain ⟨n,name_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,p,h⟩ := bind_ok.mp h
    obtain ⟨_,q,h⟩ := bind_ok.mp h
    cases same h
    cases same p
    cases same q
    refine ⟨?_,rfl⟩
    cases m <;> (cases same name_; dsimp only; decide +kernel)
  exact ⟨(key h).1,fun q y hq => (key hq).2.trans (key h).2.symm⟩

theorem order_exact (x y : Ref) (h : (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp x y = ok .eq) : x = y := by
  have usize : ∀ {a b : Std.Usize}, core.cmp.OrdUsize.cmp a b = ok .eq → a = b := by
    intro a b h
    have := same (show ok (compare a.val b.val) = ok .eq from h)
    exact UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp this)
  obtain ⟨one,first,h⟩ := bind_ok.mp h
  cases one with
  | eq => exact Prod.ext (usize first) (usize h)
  | lt => cases same h
  | gt => cases same h

theorem address_ok {t u : Rows} {r : Ref} {i : Std.U32} (h : Kept s f0 g0 t0 g t) (room : Room 1 t) (asked : g r .Address)
    (run : Rows.address t s r = ok (i,u)) : Kept s f0 g0 t0 g u ∧ Later 1 t u ∧ ∃ j, (r,j) ∈ u.addresses.entries := by
  unfold Rows.address at run
  obtain ⟨y,what,run⟩ := bind_ok.mp run
  obtain ⟨⟨j,ids,items⟩,known,run⟩ := bind_ok.mp run
  obtain ⟨⟨_,m⟩,put,run⟩ := bind_ok.mp run
  cases same run
  obtain ⟨there,else_,others⟩ := ordered_insert order_exact put
  have keep : ∀ q k, (q,k) ∈ t.addresses.entries → ∃ j, (q,j) ∈ m.entries := by
    intro q k hq
    rcases others _ hq with e | hq
    · exact ⟨i,by rw [show q = r from e]; exact there⟩
    · exact ⟨k,hq⟩
  rcases intern_ok (exact_pair exact_text exact_text) (by have := room.2.1; omega) known with ⟨rfl,rfl,mem⟩ | ⟨x,made,rfl,items_,last⟩
  · obtain ⟨x,at_,key,why⟩ := h.loaded _ mem
    simp only [Prod.mk.injEq] at key
    have is_ : x = y := by
      rcases why with base | ⟨q,_,hq⟩
      · exact absurd (key.1.symm.trans (h.own x base)) (address_module what).1
      · have ty := (address_module what).2 q x hq
        cases x; cases y
        simp only at key ty
        rw [key.1,key.2,ty]
    have later : Later 1 t { t with addresses := m } := { Later.refl 1 t with addresses := keep }
    refine ⟨{ h with addresses := ?_, values := h.meant later },later,i,there⟩
    intro p hp
    rcases else_ p hp with rfl | hp
    · exact ⟨x,at_,by rw [is_]; exact what⟩
    · exact h.addresses p hp
  · cases same made
    have more : t.globals.val <+: items.val := ⟨_,items_.symm⟩
    have at_ : items.val[i.val]? = some y := by rw [items_,last]; simp
    have later : Later 1 t { t with globals := items, loaded := ((y.module,y.name),i) :: t.loaded, addresses := m } :=
      { Later.refl 1 t with globals := ⟨more,by simp [items_]⟩, addresses := keep }
    refine ⟨{ h with globals := ?_, globalIds := ?_, globalNames := ?_, loaded := ?_, addresses := ?_, values := h.meant later },later,i,there⟩
    · intro x hx
      rw [items_] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.globals x hx
      · cases List.mem_singleton.mp hx
        exact .inr (.inr ⟨r,asked,what⟩)
    · intro p hp
      rcases else_ p hp with rfl | hp
      · exact ⟨y,at_,what⟩
      · obtain ⟨x,b,c⟩ := h.addresses p hp
        exact ⟨x,still more b,c⟩
    · intro p hp
      obtain ⟨x,b,c⟩ := h.globalIds p hp
      exact ⟨x,still more b,c⟩
    · intro p hp
      obtain ⟨x,q,b,c⟩ := h.globalNames p hp
      exact ⟨x,q,still more b,c⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨y,at_,rfl,.inr ⟨r,asked,what⟩⟩
      · obtain ⟨x,b,c⟩ := h.loaded p hp
        exact ⟨x,still more b,c⟩

/-! ## All symbols -/

/-- A symbol got what was decided. -/
def Served (s : Symbols) (g : Ref → Use → Prop) (t : Rows) (r : Ref) : Use → Prop
  | .Other => True
  | .UnusedFunction => ∃ x ∈ t.functions.val, FunctionRow s r x
  | w => ∃ v, (r,v) ∈ (t.values : List (Ref × Std.U64)) ∧ Meant s g t r v w

theorem Served.later {n : Nat} {t u : Rows} (l : Later n t u) {r : Ref} : ∀ {w : Use}, Served s g t r w → Served s g u r w
  | .Other, _ => trivial
  | .UnusedFunction, ⟨x,h,a⟩ => ⟨x,l.functions.1.subset h,a⟩
  | .Value _, ⟨v,h,a⟩ | .Own, ⟨v,h,a⟩ | .Function, ⟨v,h,a⟩ | .Global, ⟨v,h,a⟩ | .Tag, ⟨v,h,a⟩ | .Address, ⟨v,h,a⟩ => ⟨v,l.values _ h,a.later l⟩

/-- A number is noted. -/
theorem noted {n : Nat} {t u : Rows} {r : Ref} {v : Std.U64} {w : Use} {o m} (h : Kept s f0 g0 t0 g t) (asked : g r w) (is_ : Meant s g t r v w) (l : Later n u t)
    (put : bald_wasm_values.values.SymbolValues.insert t.values r v = ok (o,m)) :
    Kept s f0 g0 t0 g { t with values := m } ∧ Later n u { t with values := m } ∧ ∃ v, (r,v) ∈ (m : List (Ref × Std.U64)) ∧ Meant s g { t with values := m } r v w := by
  unfold bald_wasm_values.values.SymbolValues.insert at put
  have put := (Prod.mk.inj (same put)).2
  subst put
  have later : Later 0 t { t with values := (r,v) :: t.values } := { Later.refl 0 t with values := fun p hp => List.mem_cons_of_mem _ hp }
  refine ⟨{ h with values := ?_ },l.trans later,v,by simp,is_.later later⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨w,asked,is_.later later⟩
  · exact h.meant later p hp

theorem add_ok {t u : Rows} {refs : Slice Ref} {position : Std.Usize} {r : Ref} {w : Use} (h : Kept s f0 g0 t0 g t) (room : Room 1 t)
    (at_ : Slice.index_usize refs position = ok r) (asked : g r w) (run : Rows.add t w s refs position = ok (.Ok (),u)) :
    Kept s f0 g0 t0 g u ∧ Later 1 t u ∧ Served s g u r w := by
  unfold Rows.add at run
  obtain ⟨r',at',run⟩ := bind_ok.mp run
  cases same (at_.symm.trans at')
  have wide : ∀ {i : Std.U32} {v : Std.U64}, lift (core.convert.num.FromU64U32.from i) = ok v → v.val = i.val := by
    intro i v e
    rw [← same e]
    simp
  cases w with
  | Other => cases same run; exact ⟨h,Later.refl 1 t,trivial⟩
  | Value x =>
    obtain ⟨⟨_,m⟩,put,run⟩ := bind_ok.mp run
    cases same run
    exact noted h asked rfl (Later.refl 1 t) put
  | Own =>
    obtain ⟨⟨i,t1⟩,one,run⟩ := bind_ok.mp run
    obtain ⟨v,cast,run⟩ := bind_ok.mp run
    obtain ⟨⟨_,m⟩,put,run⟩ := bind_ok.mp run
    cases same run
    obtain ⟨a,b,c⟩ := function_ok h room at_ asked (.inl rfl) (wide cast) one
    exact noted a asked c b put
  | Function =>
    obtain ⟨⟨i,t1⟩,one,run⟩ := bind_ok.mp run
    obtain ⟨v,cast,run⟩ := bind_ok.mp run
    obtain ⟨⟨_,m⟩,put,run⟩ := bind_ok.mp run
    cases same run
    obtain ⟨a,b,c⟩ := function_ok h room at_ asked (.inr rfl) (wide cast) one
    exact noted a asked c b put
  | UnusedFunction =>
    obtain ⟨⟨i,t1⟩,one,run⟩ := bind_ok.mp run
    cases same run
    obtain ⟨a,b,_,_,x,here,row⟩ := function_row_ok h room asked trivial one
    exact ⟨a,b,x,List.mem_of_getElem? here,row⟩
  | Global =>
    obtain ⟨⟨o,t1⟩,one,run⟩ := bind_ok.mp run
    obtain ⟨_,test,run⟩ := bind_ok.mp run
    rcases branched.mp test with ⟨i,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    case inr => exact (stopped run).elim
    obtain ⟨v,cast,run⟩ := bind_ok.mp run
    obtain ⟨⟨_,m⟩,put,run⟩ := bind_ok.mp run
    cases same run
    obtain ⟨a,b,c⟩ := global_ok h room asked (wide cast) one
    exact noted a asked c b put
  | Tag =>
    obtain ⟨⟨o,t1⟩,one,run⟩ := bind_ok.mp run
    obtain ⟨_,test,run⟩ := bind_ok.mp run
    rcases branched.mp test with ⟨i,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    case inr => exact (stopped run).elim
    obtain ⟨v,cast,run⟩ := bind_ok.mp run
    obtain ⟨⟨_,m⟩,put,run⟩ := bind_ok.mp run
    cases same run
    obtain ⟨a,b,c⟩ := tag_ok h room asked (wide cast) one
    exact noted a asked c b put
  | Address =>
    obtain ⟨⟨i,t1⟩,one,run⟩ := bind_ok.mp run
    obtain ⟨⟨_,m⟩,put,run⟩ := bind_ok.mp run
    cases same run
    obtain ⟨a,b,c⟩ := address_ok h room asked one
    exact noted a asked ⟨rfl,c⟩ b put
end

#print axioms function_is
#print axioms tag_is
#print axioms global_is
#print axioms address_is
#print axioms function_ok
#print axioms global_ok
#print axioms add_ok
#print axioms address_ok
end WasmImportUse
