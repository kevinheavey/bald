import ScanStart
import ParLaws

/-! `MemberLists` has the definitions and the strong references of each member, for the scans of a GNU link. A list says the same as the symbols that it was made from,
so what `scan_loads` assumes of the symbols is enough (`listed`). -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_extract_walks
open PartialLoop
namespace ListedRows
open bald_input_facts.member (LazySym LazyKind GsymMeta LazyRows)
open DrainRun DrainStep ScanReplay
open AppendRows (Reads Silent)
open ServeStep (Member)
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Entry_ := bald_resolve_lazy_table.EntryRef
abbrev State_ := bald_resolve_lazy_table.Definition
abbrev Sources := LazyRows (σ := σ) × Slice GsymMeta × Slice (Option Entry_)

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-! ### One member -/
/-- The definition of a symbol. -/
def stateOf : LazySym → Option State_
  | .Def _ => some .Weak
  | .StrongDef _ => some .Real
  | .Common _ => some .Common
  | _ => none
/-- The scan can ask for a member because of this symbol. -/
def asks : LazySym → Bool
  | .StrongUndef _ | .Common _ => true
  | _ => false

theorem defines_state (x : LazySym) : bald_resolve_extract_queue.defines x = ok (stateOf x) := by
  cases x <;> rfl

/-- What the list has of one row. -/
def defined (p : LazySym × Option Entry_) : List (Entry_ × State_) := match stateOf p.1, p.2 with
  | some k, some e => [(e,k)]
  | _, _ => []

def asked (syms : List LazySym) (n : Nat) : List Nat := (List.range n).filter fun i => syms[i]?.any asks

/-- The metadata of a member has the kinds of its symbols, or none. -/
def Kinds (syms : Slice LazySym) (meta_ : Slice GsymMeta) : Prop :=
  ∀ (i : Nat) (m : GsymMeta) k x, meta_.val[i]? = some m → m.lazy_kind = ok (some k) → syms.val[i]? = some x → LazySym.kind x = ok k

theorem pushed {T : Type} {v w : alloc.vec.Vec T} {x : T} (h : v.push x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rw [← ok_inj h]; simp
  · simp at h

theorem asked_next {syms : List LazySym} {k : Nat} {x : LazySym} (h : syms[k]? = some x) : asked syms (k+1) = asked syms k ++ if asks x then [k] else [] := by
  unfold asked
  rw [List.range_succ,List.filter_append]
  cases a : asks x <;> simp [List.filter,h,a]

/-- The kind that `list` works with is that of the symbol. -/
theorem kind_read {rows : LazyRows (σ := σ)} {syms : Slice LazySym} {meta_ : Slice GsymMeta} (look : LazyRows.Insts.CoreOpsDerefDerefSliceLazySym.deref rows = ok syms) (kinds : Kinds syms meta_)
    {i : Std.Usize} {x : LazySym} (hx : syms.val[i.val]? = some x) {o1 o2 kind}
    (h1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice GsymMeta) meta_ i = ok o1)
    (h2 : core.option.Option.and_then P.Insts.CoreOpsFunctionFnOnceTupleShared0GsymMetaOptionLazyKind o1 GsymMeta.lazy_kind = ok o2)
    (h3 : core.option.Option.unwrap_or_else lists.list.closure.Insts.CoreOpsFunctionFnOnceTupleLazyKind o2 (rows,i) = ok kind) : LazySym.kind x = ok kind := by
  have h1 : meta_.val[i.val]? = o1 := by simpa [core.slice.Slice.get,core.slice.index.Usize.get] using ok_inj h1
  have own : (do let ls ← Slice.index_usize syms i; LazySym.kind ls) = ok kind → LazySym.kind x = ok kind := by
    intro h
    obtain ⟨y,hy,h⟩ := bound h
    have : syms.val[i.val]? = some y := by
      unfold Slice.index_usize at hy
      split at hy
      · simp at hy
      · rename_i e; cases ok_inj hy; simpa using e
    rw [hx] at this; cases this; exact h
  have call (h : lists.list.closure.Insts.CoreOpsFunctionFnOnceTupleLazyKind.call_once (rows,i) () = ok kind) : LazySym.kind x = ok kind := by
    unfold lists.list.closure.Insts.CoreOpsFunctionFnOnceTupleLazyKind.call_once at h
    obtain ⟨s,hs,h⟩ := bound h
    cases ok_inj (look.symm.trans hs)
    exact own h
  cases o1 with
  | none =>
    cases ok_inj (show ok none = ok o2 from h2)
    exact call h3
  | some m =>
    change GsymMeta.lazy_kind m = ok o2 at h2
    cases o2 with
    | none => exact call h3
    | some k =>
      cases ok_inj (show ok k = ok kind from h3)
      exact kinds _ m _ x h1 h2 hx

/-- **`list` writes down the definitions of a member that have an entry, and the places of the symbols that ask for something.** -/
theorem list_exact {t : bald_resolve_lazy_table.LazyTable} {rows : LazyRows (σ := σ)} {syms : Slice LazySym} {meta_ : Slice GsymMeta} {resolved : Slice (Option Entry_)} {out out' : lists.Chunk}
    (look : LazyRows.Insts.CoreOpsDerefDerefSliceLazySym.deref rows = ok syms) (kinds : Kinds syms meta_) (same : resolved.val.length = syms.val.length) (small : syms.val.length ≤ 2^32)
    (run : lists.list t (rows,meta_,resolved) out = ok (true,out')) : out'.members = out.members ∧ out'.rows.val = out.rows.val ++ (syms.val.zip resolved.val).flatMap defined ∧
      ∃ r, out'.references.val = out.references.val ++ r ∧ r.map (·.val) = asked syms.val syms.val.length := by
  unfold lists.list at run
  obtain ⟨i,h1,run⟩ := bound run
  cases ok_inj (show ok (⟨resolved,0⟩ : core.slice.iter.Iter (Option Entry_)) = ok i from h1)
  obtain ⟨en,h2,run⟩ := bound run
  cases ok_inj (show ok (⟨⟨resolved,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Option Entry_))) = ok en from h2)
  obtain ⟨⟨b,v,v1⟩,h3,run⟩ := bound run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_inj run)
  refine ⟨rfl,?_⟩
  unfold lists.list_loop at h3
  have len : (syms.val.zip resolved.val).length = syms.val.length := by rw [List.length_zip]; omega
  refine Gives.loops (fun st => ∃ (k : Nat) (c : Std.Usize) (r : List Std.U32), st.1 = ⟨⟨resolved,k⟩,c⟩ ∧ c.val = k ∧ st.2.1.val = out.rows.val ++ ((syms.val.zip resolved.val).take k).flatMap defined ∧
      st.2.2.val = out.references.val ++ r ∧ r.map (·.val) = asked syms.val k ∧ k ≤ syms.val.length)
    (post := fun z => z.1 = true → z.2.1.val = out.rows.val ++ (syms.val.zip resolved.val).flatMap defined ∧ ∃ r, z.2.2.val = out.references.val ++ r ∧ r.map (·.val) = asked syms.val syms.val.length)
    ?_ ⟨0,_,[],rfl,rfl,by simp,by simp,rfl,by omega⟩ _ h3 rfl
  rintro ⟨_,v,v1⟩ ⟨k,c,r,rfl,at_,hv,hr,places,low⟩ res step
  dsimp only at hv hr step
  unfold lists.list_loop.body at step
  obtain ⟨⟨o,it⟩,next,step⟩ := bound step
  have next := ScanListed.one_next next
  cases found : resolved.val[k]? with
  | none =>
    rw [found] at next
    dsimp only at next
    subst next
    cases ok_inj step
    have : syms.val.length ≤ k := by have := List.getElem?_eq_none_iff.mp found; omega
    obtain rfl : k = syms.val.length := by omega
    exact fun _ => ⟨by rw [hv,← len,List.take_length],r,hr,places⟩
  | some entry =>
    rw [found] at next
    obtain ⟨c',eq,cv⟩ := next
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have inside : k < syms.val.length := by have := (List.getElem?_eq_some_iff.mp found).1; omega
    obtain ⟨x,hx⟩ : ∃ x, syms.val[k]? = some x := ⟨_,List.getElem?_eq_getElem inside⟩
    have both : (syms.val.zip resolved.val)[k]? = some (x,entry) := List.getElem?_zip_eq_some.mpr ⟨hx,found⟩
    -- What is there after this row.
    have grow {w : alloc.vec.Vec (Entry_ × State_)} {w1 : alloc.vec.Vec Std.U32} {n : List Std.U32} (h1 : w.val = v.val ++ defined (x,entry)) (h2 : w1.val = v1.val ++ n)
        (h3 : n.map (·.val) = if asks x then [k] else []) :
        ∃ (k' : Nat) (c : Std.Usize) (r : List Std.U32), (⟨⟨resolved,k+1⟩,c'⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Option Entry_))) = ⟨⟨resolved,k'⟩,c⟩ ∧ c.val = k' ∧
          w.val = out.rows.val ++ ((syms.val.zip resolved.val).take k').flatMap defined ∧ w1.val = out.references.val ++ r ∧ r.map (·.val) = asked syms.val k' ∧ k' ≤ syms.val.length := by
      refine ⟨k+1,c',r ++ n,rfl,by omega,?_,by rw [h2,hr,List.append_assoc],by rw [List.map_append,places,h3,asked_next hx],by omega⟩
      rw [h1,hv,List.take_add_one,both]
      simp [List.flatMap_append]
    have place : (UScalar.cast .U32 c).val = k := by
      rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega
    simp only [uncurry] at step
    obtain ⟨o1,h4,step⟩ := bound step
    obtain ⟨o2,h5,step⟩ := bound step
    obtain ⟨kind,h6,step⟩ := bound step
    have is := kind_read look kinds (i := c) (by rw [at_]; exact hx) h4 h5 h6
    have refs {w} (h : (do let i ← lift (UScalar.cast .U32 c); alloc.vec.Vec.push v1 i) = ok w) : w.val = v1.val ++ [UScalar.cast .U32 c] := pushed (by simpa [lift] using h)
    cases x with
    | StrongUndef n =>
      cases ok_inj (show ok LazyKind.StrongUndef = ok kind from is)
      obtain ⟨n1,h7,step⟩ := bound step
      cases ok_inj (show ok (UScalar.cast .U32 c) = ok n1 from h7)
      obtain ⟨w,h7,step⟩ := bound step
      cases ok_inj step
      exact grow (by simp [defined,stateOf]) (pushed h7) (by simp [asks,place])
    | WeakUndef n =>
      cases ok_inj (show ok LazyKind.WeakUndef = ok kind from is)
      cases ok_inj step
      exact grow (n := []) (by simp [defined,stateOf]) (by simp) (by simp [asks])
    | Def n =>
      cases ok_inj (show ok LazyKind.Def = ok kind from is)
      obtain ⟨b,h7,step⟩ := bound step
      cases ok_inj (show ok false = ok b from h7)
      obtain ⟨w,h8,step⟩ := bound step
      cases ok_inj (show ok v1 = ok w from h8)
      cases entry with
      | none =>
        obtain ⟨b1,_,step⟩ := bound step
        cases b1
        · cases ok_inj step; exact fun h => by cases h
        · cases ok_inj step; exact grow (n := []) (by simp [defined,stateOf]) (by simp) (by simp [asks])
      | some e =>
        obtain ⟨w2,h9,step⟩ := bound step
        cases ok_inj step
        exact grow (n := []) (pushed h9) (by simp) (by simp [asks])
    | StrongDef n =>
      cases ok_inj (show ok LazyKind.StrongDef = ok kind from is)
      obtain ⟨b,h7,step⟩ := bound step
      cases ok_inj (show ok false = ok b from h7)
      obtain ⟨w,h8,step⟩ := bound step
      cases ok_inj (show ok v1 = ok w from h8)
      cases entry with
      | none =>
        obtain ⟨b1,_,step⟩ := bound step
        cases b1
        · cases ok_inj step; exact fun h => by cases h
        · cases ok_inj step; exact grow (n := []) (by simp [defined,stateOf]) (by simp) (by simp [asks])
      | some e =>
        obtain ⟨w2,h9,step⟩ := bound step
        cases ok_inj step
        exact grow (n := []) (pushed h9) (by simp) (by simp [asks])
    | Common n =>
      cases ok_inj (show ok LazyKind.Common = ok kind from is)
      obtain ⟨b,h7,step⟩ := bound step
      cases ok_inj (show ok true = ok b from h7)
      obtain ⟨w,h8,step⟩ := bound step
      have h8 := refs h8
      cases entry with
      | none =>
        obtain ⟨b1,_,step⟩ := bound step
        cases b1
        · cases ok_inj step; exact fun h => by cases h
        · cases ok_inj step; exact grow (by simp [defined,stateOf]) h8 (by simp [asks,place])
      | some e =>
        obtain ⟨w2,h9,step⟩ := bound step
        cases ok_inj step
        exact grow (pushed h9) h8 (by simp [asks,place])



/-! ### The scan reads the same from both -/
theorem mem_asked {syms : List LazySym} {n i : Nat} : i ∈ asked syms n ↔ i < n ∧ ∃ x, syms[i]? = some x ∧ asks x = true := by
  simp [asked,Option.any_eq_true]

/-- The list leaves out the symbols that ask for nothing. -/
theorem reads_listed {a : Archives} {syms : Slice LazySym} {meta_ : Slice GsymMeta} {resolved : Slice (Option Entry_)} {l : List Std.Usize} {ds} (h : Reads a syms meta_ resolved l ds) :
    Reads a syms meta_ resolved (l.filter fun r => syms.val[r.val]?.any asks) ds := by
  have got {r : Std.Usize} {x} (h : Slice.index_usize syms r = ok x) : syms.val[r.val]? = some x := by
    unfold Slice.index_usize at h
    split at h
    · simp at h
    · rename_i e; cases ok_inj h; simpa using e
  induction h with
  | nil => exact .nil
  | skip symbol quiet entry _ ih =>
    rw [List.filter_cons_of_neg (by rw [got symbol]; revert quiet; rename_i x _ _; cases x <;> simp [Silent,asks])]
    exact ih
  | ask symbol entry hides _ ih => rw [List.filter_cons_of_pos (by rw [got symbol]; rfl)]; exact .ask symbol entry hides ih
  | cut symbol entry _ ih => rw [List.filter_cons_of_pos (by rw [got symbol]; rfl)]; exact .cut symbol entry ih

/-- This list says what the symbols of the member say. -/
def Says (row : Member) : Option (Slice (Entry_ × State_) × Slice Std.U32) → Prop
  | none => True
  | some (d,r) => d.val = (row.1.val.zip row.2.2.val).flatMap defined ∧ r.val.map (·.val) = asked row.1.val (min row.1.val.length row.2.2.val.length)

theorem rowNames_state {t : bald_resolve_lazy_table.LazyTable} (p : LazySym × Option Entry_) :
    ScanRecord.rowNames t p = match defined p with | [] => ok [] | q :: _ => ScanListed.entryNames t q := by
  obtain ⟨x,e⟩ := p
  cases h : stateOf x with
  | none =>
    unfold ScanRecord.rowNames
    rw [show bald_resolve_extract_queue.defines x = ok none from h ▸ defines_state x]
    simp [defined,h]
  | some k =>
    cases e with
    | none =>
      unfold ScanRecord.rowNames
      rw [show bald_resolve_extract_queue.defines x = ok (some k) from h ▸ defines_state x]
      simp [defined,h]
    | some e =>
      rw [ScanListed.same_names (show bald_resolve_extract_queue.defines x = ok (some k) from h ▸ defines_state x)]
      simp [defined,h]

/-- The names that a member writes down are the same, whether from its symbols or from its list. -/
theorem written_listed {t : bald_resolve_lazy_table.LazyTable} {row : Member} {listed} (own : Says row listed) {es} (h : Written t row listed es) : Written t row none es := by
  cases listed with
  | none => exact h
  | some p =>
    obtain ⟨d,r⟩ := p
    obtain ⟨ls,each_,rfl⟩ := h
    replace each_ : List.Forall₂ (fun p l => ScanListed.entryNames t p = ok l) d.val ls := each_
    rw [own.1] at each_
    suffices ∀ (ps : List (LazySym × Option Entry_)) ls, List.Forall₂ (fun p l => ScanListed.entryNames t p = ok l) (ps.flatMap defined) ls →
        ∃ ls', List.Forall₂ (fun p l => ScanRecord.rowNames t p = ok l) ps ls' ∧ ls.flatten = ls'.flatten from this _ _ each_
    intro ps
    induction ps with
    | nil => intro ls h; cases h; exact ⟨[],.nil,rfl⟩
    | cons p ps ih =>
      intro ls h
      have own := rowNames_state (t := t) p
      rw [List.flatMap_cons] at h
      have small : defined p = [] ∨ ∃ q, defined p = [q] := by
        unfold defined; split <;> simp
      rcases small with e | ⟨q,e⟩ <;> rw [e] at own h
      · obtain ⟨ls',f,same⟩ := ih _ h
        exact ⟨[] :: ls',.cons own f,by simpa using same⟩
      · cases h with
        | cons one h =>
          obtain ⟨ls',f,same⟩ := ih _ h
          exact ⟨_ :: ls',.cons (own.trans one) f,by simp [same]⟩

theorem numbers : ∀ n : Nat, n ≤ Std.Usize.max → ∃ ns : List Std.Usize, ns.map (·.val) = List.range n
  | 0, _ => ⟨[],rfl⟩
  | n+1, h => by
    obtain ⟨ns,e⟩ := numbers n (by omega)
    obtain ⟨i,_,hi⟩ := ParLaws.index_ok (n := n) (by omega)
    exact ⟨ns ++ [i],by rw [List.map_append,e,List.range_succ,List.map_singleton,hi]⟩

/-- **What `scan_loads` assumes of the members holds with their lists too**, if each list says what the symbols say. -/
theorem listed {M : Type} {members : core.ops.function.Fn M Std.Usize (Option Member)} {lists : Lists} {m : M} {raise : bald_resolve_lazy_table.LazyTable → Member → bald_resolve_lazy_table.LazyTable → Prop}
    {a : Archives} {start reg told : List LinkResolve.Object} {us : List (List LinkResolve.Shelf)} {place : LinkResolve.Object → LinkResolve.Place} {used : LinkResolve.Object → Prop}
    (w : Inputs members none m raise a start reg told us place used)
    (own : ∀ (i : Std.Usize) o row listed, a.member i.val = some o → members.call m i = ok (some row) → ServeScan.listOf lists i = ok listed → Says row listed) :
    Inputs members lists m raise a start reg told us place used where
  seated := w.seated
  base := w.base
  distinct := w.distinct
  just := w.just
  defs := w.defs
  plain := w.plain
  raises := w.raises
  writes t i o row l es built member call list written := w.writes t i o row none es built member call rfl (written_listed (own i o row l member call list) written)
  rows i o member := by
    obtain ⟨row,ds,call,thin,reads⟩ := w.rows i o member
    refine ⟨row,ds,call,thin,fun l list places spelled => ?_⟩
    have own := own i o row l member call list
    cases l with
    | none => exact reads none rfl places spelled
    | some p =>
      obtain ⟨d,r⟩ := p
      obtain ⟨ns,all⟩ := numbers (min row.1.val.length row.2.2.val.length) (by have := row.1.property; omega)
      have h := reads_listed (reads none rfl ns all)
      have same : (ns.filter fun r => row.1.val[r.val]?.any asks) = places := by
        refine (List.map_injective_iff (f := fun x : Std.Usize => x.val)).mpr (fun x y h => UScalar.eq_of_val_eq h) ?_
        rw [spelled]
        show _ = r.val.map (·.val)
        rw [own.2]
        unfold asked
        rw [← all,List.filter_map]
        rfl
      rw [same] at h
      exact h

#print axioms list_exact
#print axioms listed
end ListedRows
