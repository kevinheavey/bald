import WasmParseSections

/-! The import section. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink (External)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- Bald's record of an import, whose third number stands for the type `item`. -/
def Imported (item : Std.U32 → External → Prop) (i : Import) (w : WasmLink.Import) : Prop :=
  named i.module = w.module ∧ named i.name = w.name ∧ item i.ty w.item

def ofSpace (s : WasmLink.Space) (ws : List WasmLink.Import) : List WasmLink.Import := ws.filter (·.item.space == s)

/-- Bald keeps the imports of each index space apart, in order. -/
structure ImportsHeld (o : bald_wasm_object_sections.Imports) (ws : List WasmLink.Import) : Prop where
  functions : List.Forall₂ (Imported fun t e => e = .func t.val) o.functions.val (ofSpace .func ws)
  globals : List.Forall₂ (Imported fun t e => e = .global (WasmValues.global t)) o.globals.val (ofSpace .global ws)
  tags : List.Forall₂ (Imported fun t e => e = .tag t.val) o.tags.val (ofSpace .tag ws)
  tables : List.Forall₂ (Imported fun _ _ => True) o.tables.val (ofSpace .table ws)
  tableTypes : List.Forall₂ (fun t w => ∃ x, w.item = .table x ∧ TableHeld t x) o.table_types.val (ofSpace .table ws)
  /-- One memory at most. -/
  memory : match o.memory with
    | none => ofSpace .memory ws = []
    | some wide => ∃ m n l, ofSpace .memory ws = [⟨m,n,.memory l⟩] ∧ wide = l.wide

def itemOf (c : UInt8) : Get External :=
  if c = 0 then (do return .func (← Codec.u32.get))
  else if c = 1 then (do return .table (← WasmLink.Tables.tableType.get))
  else if c = 2 then (do return .memory (← WasmLink.Tables.limits.get))
  else if c = 3 then (do return .global (← WasmLink.Tables.globalType.get))
  else if c = 4 then (do return .tag (← WasmLink.Tables.tagType.get))
  else .fail "unsupported kind of import"

/-- An import in one line. -/
def flatImport : Get WasmLink.Import := do
  let m ← Codec.name.get
  let n ← Codec.name.get
  let c ← Get.byte
  let i ← itemOf c
  return ⟨m,n,i⟩

theorem import_flat {b : ByteArray} {p q : Nat} {w : WasmLink.Import} (h : WasmLink.Tables.importEntry.get b p = .ok (w,q)) :
    flatImport b p = .ok (w,q) := by
  obtain ⟨⟨m,n,i⟩,_,k0,e0⟩ := WasmLink.Parse.get_bind.1 h
  obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 e0
  obtain ⟨m',q1,h1,k1⟩ := WasmLink.Parse.get_bind.1 k0
  obtain ⟨⟨n',i'⟩,q2,k2,k3⟩ := WasmLink.Parse.get_bind.1 k1
  obtain ⟨e1,rfl⟩ := WasmLink.Parse.get_pure.1 k3
  cases e1
  obtain ⟨n',q3,h2,k4⟩ := WasmLink.Parse.get_bind.1 k2
  obtain ⟨i',q4,h3,k5⟩ := WasmLink.Parse.get_bind.1 k4
  obtain ⟨e2,rfl⟩ := WasmLink.Parse.get_pure.1 k5
  cases e2
  obtain ⟨c,q5,h4,h5⟩ := WasmLink.Parse.get_bind.1 h3
  refine WasmLink.Parse.get_bind.2 ⟨m,q1,h1,WasmLink.Parse.get_bind.2 ⟨n,q3,h2,WasmLink.Parse.get_bind.2 ⟨c,q5,h4,WasmLink.Parse.get_bind.2 ⟨i,_,?_,rfl⟩⟩⟩⟩
  beta_reduce at h5
  split at h5
  · exact h5
  · exact h5
  · exact h5
  · exact h5
  · exact h5
  · exact absurd h5 (WasmLink.Parse.get_fail (b := b))

theorem space_other {s : WasmLink.Space} {ws : List WasmLink.Import} {w : WasmLink.Import} (h : w.item.space ≠ s) :
    ofSpace s (ws ++ [w]) = ofSpace s ws := by
  have : (w.item.space == s) = false := beq_eq_false_iff_ne.mpr h
  simp [ofSpace,List.filter_append,List.filter_cons,this]

theorem space_same {s : WasmLink.Space} {ws : List WasmLink.Import} {w : WasmLink.Import} (h : w.item.space = s) :
    ofSpace s (ws ++ [w]) = ofSpace s ws ++ [w] := by
  have : (w.item.space == s) = true := beq_iff_eq.mpr h
  simp [ofSpace,List.filter_append,List.filter_cons,this]

theorem import_meets (r : Reader) {o : bald_wasm_object_sections.Imports} {ws : List WasmLink.Import} (held : ImportsHeld o ws) (room : ws.length < Std.Usize.max) :
    Meets r WasmLink.Tables.importEntry.get (fun x r' w => ∃ o', x = (.Ok (),r',o') ∧ ImportsHeld o' (ws ++ [w]))
      (fun x => ∃ e s o', x = (.Err e,s,o')) (bald_wasm_object_sections.import r o) := by
  refine Meets.weaken (g := flatImport) ?_ (fun w q h => ⟨w,import_flat h,fun _ _ h => h⟩)
  have few (s : WasmLink.Space) : (ofSpace s ws).length ≤ ws.length := List.length_filter_le _ _
  have lf := held.functions.length_eq
  have lg := held.globals.length_eq
  have lt := held.tags.length_eq
  have lu := held.tables.length_eq
  have lv := held.tableTypes.length_eq
  have ff := few .func
  have fg := few .global
  have ft := few .tag
  have fu := few .table
  unfold bald_wasm_object_sections.import flatImport
  refine Meets.bind (name_meets r) ?_ (by intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,_,rfl⟩)
  intro m r1 wm same1 ism
  refine Meets.as ?_ (Straight.pass rfl _)
  refine Meets.bind (name_meets r1) ?_ (by intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,_,rfl⟩)
  intro n r2 wn same2 isn
  refine Meets.as ?_ (Straight.pass rfl _)
  refine Meets.bind (byte_reads r2).meets ?_ (by intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,_,rfl⟩)
  intro c r3 wc same3 isc
  refine Meets.as ?_ (Straight.pass rfl _)
  subst isc
  dsimp only
  by_cases c0 : c = 0#u8
  · subst c0
    change Meets r3 ((Codec.u32.get >>= fun t => Pure.pure (External.func t)) >>= _) _ _ _
    rw [get_assoc]
    refine Meets.bind (u32_reads r3).meets ?_ (by intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,_,rfl⟩)
    intro t r4 wt same4 ist
    refine Meets.as ?_ (Straight.pass rfl _)
    obtain ⟨v,push,pv⟩ := pushes o.functions ⟨m,n,t⟩ (by omega)
    refine (Meets.pure ⟨{ o with functions := v },rfl,?_⟩).as (Straight.pass push _)
    have own : Imported (fun t e => e = .func t.val) ⟨m,n,t⟩ ⟨wm,wn,.func wt⟩ := ⟨ism,isn,by rw [← ist]⟩
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [space_same,pv]
      · exact List.rel_append held.functions (.cons own .nil)
      · rfl
    · rw [space_other]
      · exact held.globals
      · nofun
    · rw [space_other]
      · exact held.tags
      · nofun
    · rw [space_other]
      · exact held.tables
      · nofun
    · rw [space_other]
      · exact held.tableTypes
      · nofun
    · rw [space_other]
      · exact held.memory
      · nofun
  by_cases c1 : c = 1#u8
  · subst c1
    change Meets r3 ((WasmLink.Tables.tableType.get >>= fun t => Pure.pure (External.table t)) >>= _) _ _ _
    rw [get_assoc]
    refine Meets.bind (table_meets r3) ?_ (by intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,_,rfl⟩)
    intro t r4 wt same4 ist
    refine Meets.as ?_ (Straight.pass rfl _)
    refine Meets.as ?_ (Straight.pass rfl _)
    have s2 : 0 ≤ (2#i32).val ∧ (2#i32).toNat < 32 := by decide
    obtain ⟨y,shl,wshl⟩ : ∃ y, core.convert.num.FromU32Bool.from t.wide <<< 2#i32 = ok y ∧
        Std.U32.wrapping_shl (core.convert.num.FromU32Bool.from t.wide) (IScalar.hcast .U32 2#i32) = y :=
      ⟨_,Straight.shl _ 2#i32 s2,Straight.shlU32 _ 2#i32 s2⟩
    first
      | refine Meets.as ?_ (Straight.pass shl _)
      | refine Meets.as ?_ (Straight.pass (congrArg ok wshl) _)
    obtain ⟨v,push,pv⟩ := pushes o.tables ⟨m,n,y⟩ (by omega)
    obtain ⟨v',push',pv'⟩ := pushes o.table_types t (by omega)
    refine Meets.as ?_ (Straight.pass push _)
    refine (Meets.pure ⟨{ o with tables := v, table_types := v' },rfl,?_⟩).as (Straight.pass push' _)
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [space_other]
      · exact held.functions
      · nofun
    · rw [space_other]
      · exact held.globals
      · nofun
    · rw [space_other]
      · exact held.tags
      · nofun
    · rw [space_same,pv]
      · exact List.rel_append held.tables (.cons ⟨ism,isn,trivial⟩ .nil)
      · rfl
    · rw [space_same,pv']
      · exact List.rel_append held.tableTypes (.cons ⟨wt,rfl,ist⟩ .nil)
      · rfl
    · rw [space_other]
      · exact held.memory
      · nofun
  by_cases c2 : c = 2#u8
  · subst c2
    change Meets r3 ((WasmLink.Tables.limits.get >>= fun t => Pure.pure (External.memory t)) >>= _) _ _ _
    rw [get_assoc]
    refine Meets.as ?_ (Straight.pass (not_ok _) _)
    cases one : o.memory with
    | some _ =>
      refine Meets.as ?_ (ite_eq_left (by rfl))
      exact Meets.stop ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl),_,_,_,rfl⟩
    | none =>
    refine Meets.as ?_ (ite_eq_right (by simp))
    refine Meets.bind (memory_meets r3 _) ?_ (by intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,_,rfl⟩)
    intro t r4 wt same4 ist
    refine (Meets.pure ⟨{ o with memory := some t },rfl,?_⟩).as (Straight.pass rfl _)
    have before := held.memory
    rw [one] at before
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [space_other]
      · exact held.functions
      · nofun
    · rw [space_other]
      · exact held.globals
      · nofun
    · rw [space_other]
      · exact held.tags
      · nofun
    · rw [space_other]
      · exact held.tables
      · nofun
    · rw [space_other]
      · exact held.tableTypes
      · nofun
    · exact ⟨wm,wn,wt,(space_same (by rfl)).trans (by rw [before]; rfl),ist⟩
  by_cases c3 : c = 3#u8
  · subst c3
    change Meets r3 ((WasmLink.Tables.globalType.get >>= fun t => Pure.pure (External.global t)) >>= _) _ _ _
    rw [get_assoc]
    refine Meets.bind (global_meets r3) ?_ (by intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,_,rfl⟩)
    intro t r4 wt same4 ist
    refine Meets.as ?_ (Straight.pass rfl _)
    obtain ⟨v,push,pv⟩ := pushes o.globals ⟨m,n,t⟩ (by omega)
    refine (Meets.pure ⟨{ o with globals := v },rfl,?_⟩).as (Straight.pass push _)
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [space_other]
      · exact held.functions
      · nofun
    · rw [space_same,pv]
      · exact List.rel_append held.globals (.cons ⟨ism,isn,congrArg External.global ist.symm⟩ .nil)
      · rfl
    · rw [space_other]
      · exact held.tags
      · nofun
    · rw [space_other]
      · exact held.tables
      · nofun
    · rw [space_other]
      · exact held.tableTypes
      · nofun
    · rw [space_other]
      · exact held.memory
      · nofun
  by_cases c4 : c = 4#u8
  · subst c4
    change Meets r3 (((Get.byte >>= fun c => (match c with | 0 => Codec.u32 | _ => .none "unsupported tag attribute" : Codec Nat).get) >>=
      fun t => Pure.pure (External.tag t)) >>= _) _ _ _
    simp only [get_assoc,get_pure_bind]
    refine Meets.bind (byte_reads r3).meets ?_ (by intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,_,rfl⟩)
    intro k r4 _ same4 rfl
    refine Meets.as ?_ (Straight.pass rfl _)
    refine Meets.as ?_ (Straight.pass (not_ok _) _)
    by_cases zero : k = 0#u8
    case neg =>
      refine Meets.as ?_ (ite_eq_left (by rw [decide_eq_false zero]; rfl))
      exact Meets.stop ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl),_,_,_,rfl⟩
    refine Meets.as ?_ (ite_eq_right (by rw [decide_eq_true zero]; simp))
    subst zero
    refine Meets.bind (g := Codec.u32.get) (u32_reads r4).meets ?_ (by intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,_,rfl⟩)
    intro t r5 wt same5 ist
    refine Meets.as ?_ (Straight.pass rfl _)
    obtain ⟨v,push,pv⟩ := pushes o.tags ⟨m,n,t⟩ (by omega)
    refine (Meets.pure ⟨{ o with tags := v },rfl,?_⟩).as (Straight.pass push _)
    have own : Imported (fun t e => e = .tag t.val) ⟨m,n,t⟩ ⟨wm,wn,.tag wt⟩ := ⟨ism,isn,by rw [← ist]⟩
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [space_other]
      · exact held.functions
      · nofun
    · rw [space_other]
      · exact held.globals
      · nofun
    · rw [space_same,pv]
      · exact List.rel_append held.tags (.cons own .nil)
      · rfl
    · rw [space_other]
      · exact held.tables
      · nofun
    · rw [space_other]
      · exact held.tableTypes
      · nofun
    · rw [space_other]
      · exact held.memory
      · nofun
  · have fails : itemOf (raw c) = .fail "unsupported kind of import" := by
      have no (k : Std.U8) (h : ¬ c = k) : ¬ raw c = raw k := fun e => h (raw_inj e)
      unfold itemOf
      exact (ite_eq_right (no 0#u8 c0)).trans ((ite_eq_right (no 1#u8 c1)).trans ((ite_eq_right (no 2#u8 c2)).trans
        ((ite_eq_right (no 3#u8 c3)).trans (ite_eq_right (no 4#u8 c4)))))
    rw [fails]
    exact fun w q read => absurd (WasmLink.Parse.get_bind.1 read).choose_spec.choose_spec.1 WasmLink.Parse.get_fail

/-- **The import section.** -/
theorem imports_read (r : Reader) : Meets r (WasmLink.vec WasmLink.Tables.importEntry.get)
    (Gives fun o (ws : Array WasmLink.Import) => ImportsHeld o ws.toList) Fails (bald_wasm_object_sections.imports r) := by
  unfold bald_wasm_object_sections.imports
  refine Meets.bind (g := Codec.u32.get) (f := fun k => WasmLink.Tables.importEntry.get.many k #[]) (u32_reads r).meets ?_ (by quits)
  intro k r1 _ same rfl
  refine Meets.as ?_ (Straight.pass rfl _)
  obtain ⟨o,start,none_⟩ : ∃ o, bald_wasm_object_sections.Imports.Insts.CoreDefaultDefault.default = ok o ∧ ImportsHeld o [] := by
    refine ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl)),?_⟩
    exact ⟨by simp [ofSpace],by simp [ofSpace],by simp [ofSpace],by simp [ofSpace],by simp [ofSpace],rfl⟩
  refine Meets.as ?_ (Straight.pass start _)
  have run := loop_meets (g := WasmLink.Tables.importEntry.get)
    (step := fun ((iter1,s1,o1) : core.ops.range.Range Std.U32 × Reader × bald_wasm_object_sections.Imports) => bald_wasm_object_sections.imports_loop.body iter1 s1 o1)
    (st := fun (lo : Std.U32) (r : Reader) (o : bald_wasm_object_sections.Imports) => ((⟨lo,k⟩ : core.ops.range.Range Std.U32),r,o))
    (fun x => x.val) k.val (fun o r => ((.Ok o,r) : Answer bald_wasm_object_sections.Imports × Reader))
    (fun found o _ => ImportsHeld o found) (bad := Fails) ?_ ?_ k.val 0#u32 #[] o r1 (by simp) (by simp) none_
  · intro w q read
    obtain ⟨x,run,⟨r',e1,e2,o,rfl,-,held⟩ | no⟩ := run w q read
    · exact ⟨_,run,.inl ⟨r',e1,e2,o,rfl,held⟩⟩
    · exact ⟨_,run,.inr no⟩
  · intro lo found o r lt len held
    obtain ⟨j,next,jv⟩ := next32_some lo k lt
    beta_reduce
    unfold bald_wasm_object_sections.imports_loop.body
    refine Meets.as ?_ (Straight.pass next _)
    have := small32 k
    refine Meets.whole ?_
    refine Meets.then (import_meets r held (by omega)) ?_ ?_
    · rintro _ r' w e1 ⟨o',rfl,held'⟩
      exact (Meets.pure ⟨j,o',rfl,jv,held'⟩).as (Straight.pass rfl _)
    · rintro _ ⟨e,s,o',rfl⟩
      exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,rfl⟩
  · intro lo o r h
    beta_reduce
    unfold bald_wasm_object_sections.imports_loop.body
    exact Straight.pass (next32_none lo k h) _

#print axioms imports_read
end WasmParse
