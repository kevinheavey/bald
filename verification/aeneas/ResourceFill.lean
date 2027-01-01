import ResourceTypes
import ParLaws

/-! The rest of a resource tree: the entries of the data, the strings and the data itself. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resource_values
open ResourceStore ResourceSteps ResourceDirs ResourceTypes
namespace ResourceFill
set_option linter.unusedSimpArgs false

/-- The leaf that a waiting field is for. -/
def found (types : List tree.Typed) (d : tree.Data) : Option tree.Leaf := do
  let y ← types[d.typ.val]?
  let n ← y.names.val[d.name.val]?
  n.leaves.val[d.leaf.val]?

def dataTag (d : tree.Data) : Tag := .data d.typ.val d.name.val d.leaf.val

/-- The number of a word that a relocation changes. -/
def Moves (s : State) (p v : Nat) (t : Tag) : Prop := ∃ w : Std.U32, w.val = v ∧ Keeps s p (le32 w) t

/-! ## Data entries -/

/-- The entry of a leaf at `a` leads to its data entry at `p`, whose first word is still missing. -/
structure Entered (s : State) (pages : Bool) (l : tree.Leaf) (a p : Nat) : Prop where
  small : p < 2^31
  language : Holds s a 4 l.language.val
  lead : Holds s (a+4) 4 p
  size : Holds s (p+4) 4 l.data.val.length
  page : Holds s (p+8) 4 (if pages then l.codepage.val else 0)
  zero : Holds s (p+12) 4 0

theorem Entered.grow {T : Tag → Prop} {s s' : State} {b : Bool} {l : tree.Leaf} {a p : Nat} (h : Entered s b l a p) (g : Grows T s s') : Entered s' b l a p :=
  ⟨h.small,h.language.grow g,h.lead.grow g,h.size.grow g,h.page.grow g,h.zero.grow g⟩

private theorem zeros_unsigned (n : Nat) : Stub.unsigned (List.replicate n 0#u8) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,Stub.unsigned,ih]

private theorem entry_step {s : State} {out out1 : alloc.vec.Vec Std.U8} {s1 s3 s5 s7 : Slice Std.U8} {d : tree.Data} {l : tree.Leaf} {z i i1 i3 : Std.Usize} {v1 v2 page : Std.U32}
    (t : Tag) (same : t ≠ leafTag d) (is : s.out = out.val) (w : Waits s d.at.val 8 (leafTag d)) (zv : z.val = out.val.length+16) (grown : alloc.vec.Vec.resize core.clone.CloneU8 out z 0#u8 = ok out1)
    (iv : i.val = d.at.val+4) (i1v : i1.val = out.val.length+4) (i3v : i3.val = out.val.length+8) (v1v : v1.val = out.val.length) (small : v1.val < 2^31) (v2v : v2.val = l.data.val.length)
    (h1 : tree.put32 out1.slice d.at l.language = ok s1) (h3 : tree.put32 s1 i v1 = ok s3) (h5 : tree.put32 s3 i1 v2 = ok s5) (h7 : tree.put32 s5 i3 page = ok s7) :
    ∃ s', s'.out = s7.val ∧ Grows (· = leafTag d) s s' ∧ Waits s' out.val.length 4 t ∧ out.val.length < 2^31 ∧ Holds s' d.at.val 4 l.language.val ∧ Holds s' (d.at.val+4) 4 out.val.length ∧
      Holds s' (out.val.length+4) 4 l.data.val.length ∧ Holds s' (out.val.length+8) 4 page.val ∧ Holds s' (out.val.length+12) 4 0 := by
  have grown := resize_run (by omega) grown
  rw [show z.val-out.val.length = 16 by omega] at grown
  have lens : s.out.length = out.val.length := by rw [is]
  -- The new entry is waiting for the two words that it gets here, under the tag of the leaf.
  let own : Nat → Option Tag := fun b => if b < out.val.length+4 then some t else if b < out.val.length+12 then some (leafTag d) else none
  let a0 := s.add (List.replicate 16 0#u8) own
  have g0 : Grows (· = leafTag d) s a0 := (add_grows s _ own).mono (fun _ h => h.elim)
  have is0 : a0.out = out1.slice.val := by change s.out ++ _ = out1.val; rw [grown,is]
  have wait : Waits a0 out.val.length 4 t := by
    have := add_waits (s := s) (x := List.replicate 16 0#u8) (own := own) (k := 0) (n := 4) (t := t) (by simp) (fun b lo hi => by simp only [own]; rw [ite_eq_left (by omega)])
    rwa [Nat.add_zero,lens] at this
  have mid : Waits a0 (out.val.length+4) 8 (leafTag d) := by
    have := add_waits (s := s) (x := List.replicate 16 0#u8) (own := own) (k := 4) (n := 8) (t := leafTag d) (by simp) (fun b lo hi => by
      simp only [own]; rw [ite_eq_right (by omega),ite_eq_left (by omega)])
    rwa [lens] at this
  have last : Holds a0 (out.val.length+12) 4 0 := by
    have := add_has (s := s) (x := List.replicate 16 0#u8) (y := List.replicate 4 0#u8) (own := own) (k := 12) (by simp) (fun j lt => by
      simp at lt; rw [List.getElem?_replicate,List.getElem?_replicate,ite_eq_left (by omega),ite_eq_left (by omega)]) (fun b lo hi => by
      simp only [own]; rw [ite_eq_right (by omega),ite_eq_right (by omega)])
    rw [lens] at this
    exact ⟨_,this,by simp,zeros_unsigned 4⟩
  have field : Waits a0 d.at.val 8 (leafTag d) := by
    have g : Grows (fun _ => False) s a0 := add_grows s _ own
    exact w.grow g (by simp)
  have far : d.at.val+8 ≤ out.val.length := by have := w.room; omega
  -- The four stores.
  have w1 : Waits a0 d.at.val (le32 l.language).length (leafTag d) := by rw [le32_length]; exact field.part (Nat.le_refl _) (by omega)
  have e1 := put32_step is0 (by simpa using w1) h1
  let a1 := a0.put d.at.val (le32 l.language) none
  have g1 : Grows (· = leafTag d) a0 a1 := put_grows w1 none
  have w2 : Waits a1 i.val (le32 v1).length (leafTag d) := by rw [le32_length,iv]; exact put_beside w1 (field.part (by omega) (by omega)) (.inr (by simp))
  have e2 := put32_step (s := a1) e1.symm (by simpa using w2) h3
  let a2 := a1.put i.val (le32 v1) none
  have g2 : Grows (· = leafTag d) a1 a2 := put_grows w2 none
  have mid2 : Waits a2 (out.val.length+4) 8 (leafTag d) := put_beside w2 (put_beside w1 mid (.inr (by simp; omega))) (.inr (by simp; omega))
  have w3 : Waits a2 i1.val (le32 v2).length (leafTag d) := by rw [le32_length,i1v]; exact mid2.part (Nat.le_refl _) (by omega)
  have e3 := put32_step (s := a2) e2.symm (by simpa using w3) h5
  let a3 := a2.put i1.val (le32 v2) none
  have g3 : Grows (· = leafTag d) a2 a3 := put_grows w3 none
  have w4 : Waits a3 i3.val (le32 page).length (leafTag d) := by rw [le32_length,i3v]; exact put_beside w3 (mid2.part (by omega) (by omega)) (.inr (by simp; omega))
  have e4 := put32_step (s := a3) e3.symm (by simpa using w4) h7
  have g4 := put_grows w4 none
  have tail := g2.trans (g3.trans g4 (fun _ h => h) (fun _ h => h)) (fun _ h => h) (V := (· = leafTag d)) (fun _ h => h)
  have all := g1.trans tail (V := (· = leafTag d)) (fun _ h => h) (fun _ h => h)
  refine ⟨_,e4.symm,g0.trans all (fun _ h => h) (fun _ h => h),wait.grow all same,by omega,(holds32 (put_has w1)).grow tail,?_,?_,?_,last.grow all⟩
  · rw [← iv,← v1v]; exact (holds32 (put_has w2)).grow (g3.trans g4 (V := (· = leafTag d)) (fun _ h => h) (fun _ h => h))
  · rw [← i1v,← v2v]; exact (holds32 (put_has w3)).grow g4
  · rw [← i3v]; exact holds32 (put_has w4)

private theorem looked_up {types : Slice tree.Typed} {d : tree.Data} {y : tree.Typed} {n : tree.Named} {l : tree.Leaf} (h1 : Slice.index_usize types d.typ = ok y)
    (h2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice tree.Named) y.names d.name = ok n)
    (h3 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice tree.Leaf) n.leaves d.leaf = ok l) : found types.val d = some l := by
  unfold found
  rw [indexed h1]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [vec_indexed h2]
  exact vec_indexed h3

/-- The first `i` leaves have their data entries, and `ds` has the places of these. The others are as they were in `ds0`. -/
structure Half (s : State) (types : List tree.Typed) (pages : Bool) (i : Nat) (ds0 ds : List tree.Data) : Prop where
  length : ds.length = ds0.length
  done : ∀ k < i, ∀ d0, ds0[k]? = some d0 → ∃ d l, ds[k]? = some d ∧ dataTag d = dataTag d0 ∧ d.order = d0.order ∧ found types d0 = some l ∧ Entered s pages l d0.at.val d.at.val ∧
    Waits s d.at.val 4 (dataTag d0)
  rest : ∀ k ≥ i, ds[k]? = ds0[k]?

private theorem data_inj {d e : tree.Data} : dataTag d = dataTag e ↔ leafTag d = leafTag e := by simp [dataTag,leafTag]

set_option maxHeartbeats 1000000 in
private theorem data_loop (types : Slice tree.Typed) (pages : Bool) (ds0 : List tree.Data) (once : ds0.Pairwise fun d e => leafTag d ≠ leafTag e) (n : Nat) :
    ∀ (i m : Std.Usize) (s : State) (out out' : alloc.vec.Vec Std.U8) (leaves leaves' : Slice tree.Data), m.val = ds0.length → ds0.length-i.val = n → i.val ≤ ds0.length → s.out = out.val →
      Half s types.val pages i.val ds0 leaves.val → (∀ k ≥ i.val, ∀ d, ds0[k]? = some d → Waits s d.at.val 8 (leafTag d)) →
      tree.data_entries_loop ⟨i,m⟩ out types leaves pages = ok (.Ok (),out',leaves') →
      ∃ s', s'.out = out'.val ∧ Grows (fun t => ∃ i j k, t = .leaf i j k) s s' ∧ Half s' types.val pages ds0.length ds0 leaves'.val := by
  induction n with
  | zero =>
    intro i m s out out' leaves leaves' mv left le is half waits h
    unfold tree.data_entries_loop at h
    obtain ⟨c,run,h⟩ := step h
    simp only [tree.data_entries_loop.body,next_none i m (by omega),bind_ok,uncurry,bind_tc_ok] at run
    simp at run
    subst run
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨s,is,.refl _ _,by rwa [show ds0.length = i.val by omega]⟩
  | succ n ih =>
    intro i m s out out' leaves leaves' mv left le is half waits h
    unfold tree.data_entries_loop at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨i',iv,nx⟩ := next_some i m (by omega)
    have lt : i.val < ds0.length := by omega
    have top : out.val.length ≤ Std.Usize.max := out.property
    have mine0 := waits i.val (Nat.le_refl _) _ (List.getElem?_eq_getElem lt)
    generalize hd0 : ds0[i.val] = d0 at mine0
    have at0 : ds0[i.val]? = some d0 := by rw [List.getElem?_eq_getElem lt,hd0]
    simp only [tree.data_entries_loop.body,nx,bind_ok,uncurry,bind_tc_ok,lift] at run
    obtain ⟨d,hd,run⟩ := got run
    have same : d = d0 := by
      have := indexed hd
      rw [half.rest i.val (Nat.le_refl _),at0] at this
      exact (Option.some.inj this).symm
    subst same
    obtain ⟨y,hy,run⟩ := got run
    obtain ⟨nm,hn,run⟩ := got run
    obtain ⟨l,hl,run⟩ := got run
    have look := looked_up hy hn hl
    have lenv : (alloc.vec.Vec.len out).val = out.val.length := by simp
    cases sum : Std.Usize.checked_add (alloc.vec.Vec.len out) 16#usize with
    | none =>
      simp [sum,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,uncurry] at run
      subst run
      simp at h
    | some z =>
    have spec := Std.Usize.checked_add_bv_spec (alloc.vec.Vec.len out) 16#usize
    rw [sum] at spec
    obtain ⟨zmax,zv,_⟩ := spec
    rw [lenv] at zv
    have ztop : z.val ≤ Std.Usize.max := by scalar_tac
    simp only [UScalar.ofNatCore_val_eq] at zv
    simp only [sum,core.option.Option.ok_or,lift,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok] at run
    obtain ⟨out1,grown,run⟩ := got run
    simp only [alloc.vec.Vec.deref_mut,uncurry_apply_pair,bind_ok] at run
    obtain ⟨s1,h1,run⟩ := got run
    have room := mine0.room
    rw [is] at room
    obtain ⟨a,add,wadd,av⟩ := Straight.plusSize d.at 4#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at av
    simp only [add,wadd,bind_ok] at run
    obtain ⟨o,ho,run⟩ := got run
    cases o with
    | none =>
      simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,uncurry] at run
      subst run
      simp at h
    | some v1 =>
    obtain ⟨v1v,small⟩ := offset_run ho
    rw [lenv] at v1v small
    simp only [core.option.Option.ok_or,lift,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok] at run
    obtain ⟨s3,h3,run⟩ := got run
    obtain ⟨b,add1,wadd1,bv⟩ := Straight.plusSize (alloc.vec.Vec.len out) 4#usize (by rw [lenv]; simp; omega)
    simp only [UScalar.ofNatCore_val_eq,lenv] at bv
    simp only [add1,wadd1,bind_ok] at run
    obtain ⟨r,hr,run⟩ := got run
    obtain ⟨o2,ho2,run⟩ := got run
    cases o2 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,uncurry] at run
      subst run
      simp at h
    | Ok v2 =>
    have v2v := small32 hr (kept ho2) rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    obtain ⟨s5,h5,run⟩ := got run
    obtain ⟨e,add2,wadd2,ev⟩ := Straight.plusSize (alloc.vec.Vec.len out) 8#usize (by rw [lenv]; simp; omega)
    simp only [UScalar.ofNatCore_val_eq,lenv] at ev
    simp only [add2,wadd2,bind_ok] at run
    obtain ⟨page,hpage,run⟩ := got run
    have pagev : page.val = if pages then l.codepage.val else 0 := by cases pages <;> simp at hpage <;> rw [← hpage] <;> simp
    obtain ⟨s7,h7,run⟩ := got run
    have inside : i.val < leaves.val.length := by rw [half.length]; exact lt
    obtain ⟨⟨x,back⟩,cut,xv,backv⟩ := Straight.result (Slice.index_mut_usize_spec leaves i (by simpa using inside))
    simp only [cut,bind_ok,uncurry_apply_pair] at run
    have xd : x = d := by
      have := half.rest i.val (Nat.le_refl _)
      rw [at0,List.getElem?_eq_getElem inside] at this
      rw [xv]; exact Option.some.inj this
    subst xd
    subst backv
    simp at run
    subst run
    obtain ⟨s2,is2,g,wp,_,e1,e2,e3,e4,e5⟩ := ResourceFill.entry_step (dataTag x) (by simp [dataTag,leafTag]) is mine0 zv grown av bv ev v1v (by omega) (by simpa using v2v) h1 h3 h5 h7
    have fresh : Entered s2 pages l x.at.val out.val.length := ⟨by omega,e1,e2,e3,by rw [← pagev]; exact e4,e5⟩
    have apart : ∀ k d', k ≠ i.val → ds0[k]? = some d' → leafTag d' ≠ leafTag x := by
      intro k d' ne hk
      obtain ⟨lk,ek⟩ := List.getElem?_eq_some_iff.mp hk
      have pairs := List.pairwise_iff_getElem.mp once
      rcases Nat.lt_or_gt_of_ne ne with l | l
      · have := pairs k i.val lk lt l; rwa [ek,hd0] at this
      · have := pairs i.val k lt lk l; rw [ek,hd0] at this; exact fun e => this e.symm
    obtain ⟨s',is',g',half'⟩ := ih i' m s2 { slice := s7 } out' _ leaves' mv (by omega) (by omega) is2 (by
      refine ⟨by simp [half.length],fun k lt' d' hk => ?_,fun k ge => ?_⟩
      · by_cases here : k = i.val
        · subst here
          cases at0.symm.trans hk
          refine ⟨{ x with «at» := alloc.vec.Vec.len out },l,by simp [inside],rfl,rfl,look,?_,?_⟩
          · rw [lenv]; exact fresh
          · rw [lenv]; exact wp
        · obtain ⟨d2,l2,a1,a2,a3,a4,a5,a6⟩ := half.done k (by omega) d' hk
          exact ⟨d2,l2,by simp [List.getElem?_set_ne (Ne.symm here),a1],a2,a3,a4,a5.grow g,a6.grow g (by simp [dataTag,leafTag])⟩
      · simp [List.getElem?_set_ne (show i.val ≠ k by omega),half.rest k (by omega)])
      (fun k ge d' hk => (waits k (by omega) d' hk).grow g (apart k d' (by omega) hk)) h
    exact ⟨s',is',(g.trans g' (by rintro t rfl; exact ⟨_,_,_,rfl⟩) (fun _ h => h)),half'⟩

theorem data_run {types : Slice tree.Typed} {pages : Bool} {s : State} {out out' : alloc.vec.Vec Std.U8} {leaves leaves' : Slice tree.Data} (is : s.out = out.val)
    (once : leaves.val.Pairwise fun d e => leafTag d ≠ leafTag e) (waits : ∀ d ∈ leaves.val, Waits s d.at.val 8 (leafTag d))
    (h : tree.data_entries out types leaves pages = ok (.Ok (),out',leaves')) :
    ∃ s', s'.out = out'.val ∧ Grows (fun t => ∃ i j k, t = .leaf i j k) s s' ∧ Half s' types.val pages leaves.val.length leaves.val leaves'.val :=
  data_loop types pages leaves.val once _ 0#usize (Slice.len leaves) s out out' leaves leaves' (by simp) rfl (Nat.zero_le _) is
    ⟨rfl,fun k lt => by simp at lt,fun _ _ => rfl⟩ (fun k _ d hk => waits d (List.mem_of_getElem? hk)) h

/-! ## Strings -/

/-- The UTF-16 units of a name. -/
def units (cs : List Std.U16) : List Std.U8 := cs.flatMap le16

theorem units_length (cs : List Std.U16) : (units cs).length = 2*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [units] at ih ⊢; omega

/-- The field at `a` leads to a length and that many units. -/
def Spells (s : State) (a : Nat) (cs : List Std.U16) : Prop :=
  ∃ p, p < 2^31 ∧ Holds s a 4 (p+2^31) ∧ Holds s p 2 cs.length ∧ Has s (p+2) (units cs)

theorem Spells.grow {T : Tag → Prop} {s s' : State} {a : Nat} {cs : List Std.U16} (h : Spells s a cs) (g : Grows T s s') : Spells s' a cs := by
  obtain ⟨p,a,b,c,d⟩ := h; exact ⟨p,a,b.grow g,c.grow g,d.grow g⟩

theorem extended {out out' : alloc.vec.Vec Std.U8} {x : Slice Std.U8} (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out x = ok out') :
    out'.val = out.val ++ x.val := by
  by_cases room : out.val.length+x.val.length ≤ Std.Usize.max
  · obtain ⟨w,run,are⟩ := PeBytes.extend out x room
    rw [run] at h; simp at h; rw [← h]; exact are
  · unfold alloc.vec.Vec.extend_from_slice at h
    rw [dite_eq_right room] at h
    simp at h

private theorem units_loop (cs : Slice Std.U16) (n : Nat) : ∀ (i : Nat) (out out' : alloc.vec.Vec Std.U8), cs.val.length-i = n → i ≤ cs.val.length →
    tree.string_loop ⟨cs,i⟩ out = ok out' → out'.val = out.val ++ units (cs.val.drop i) := by
  induction n with
  | zero =>
    intro i out out' left le h
    unfold tree.string_loop at h
    obtain ⟨f,run,h⟩ := step h
    simp [tree.string_loop.body,core.slice.iter.IteratorSliceIter.next,show ¬ i < cs.val.length by omega] at run
    subst run
    simp at h
    rw [List.drop_eq_nil_of_le (by omega),h]; simp [units]
  | succ n ih =>
    intro i out out' left le h
    have lt : i < cs.val.length := by omega
    unfold tree.string_loop at h
    obtain ⟨f,run,h⟩ := step h
    have next : core.slice.iter.IteratorSliceIter.next ⟨cs,i⟩ = ok (some cs.val[i],⟨cs,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]; rfl
    simp only [tree.string_loop.body,next,bind_ok,uncurry,bind_tc_ok,lift] at run
    obtain ⟨o,ext,run⟩ := got run
    simp at run
    subst run
    rw [ih (i+1) o out' (by omega) (by omega) h,extended ext,List.drop_eq_getElem_cons lt]
    unfold units
    rw [List.flatMap_cons,← List.append_assoc]
    congr 2
    simp [le16,Array.to_slice]

/-- The string of a name, at the end of the file. A number has none. -/
theorem string_step {s : State} {out out' : alloc.vec.Vec Std.U8} {a : Std.Usize} {n : names.Name} {t : Tag} (is : s.out = out.val) (w : isText n = true → Waits s a.val 4 t)
    (h : tree.string out a n = ok (.Ok (),out')) :
    ∃ s', s'.out = out'.val ∧ Grows (· = t) s s' ∧ ∀ cs, n = .String cs → Spells s' a.val cs.val := by
  unfold tree.string at h
  cases n with
  | Id id =>
    simp at h
    subst h
    exact ⟨s,is,.refl _ _,by simp⟩
  | String cs =>
    have w := w rfl
    have lenv : (alloc.vec.Vec.len out).val = out.val.length := by simp
    dsimp only at h
    obtain ⟨o,ho,h⟩ := got h
    cases o with
    | none => simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
    | some v =>
    obtain ⟨vv,small⟩ := offset_run ho
    rw [lenv] at vv small
    simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift,bind_tc_ok,alloc.vec.Vec.deref_mut,uncurry_apply_pair] at h
    obtain ⟨s1,h1,h⟩ := got h
    obtain ⟨r,hr,h⟩ := got h
    obtain ⟨o2,ho2,h⟩ := got h
    cases o2 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
    | Ok v2 =>
    have v2v := small16 hr (kept ho2) rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    obtain ⟨o3,h3,h⟩ := got h
    obtain ⟨it,hit,h⟩ := got h
    have start : it = ⟨alloc.vec.Vec.deref cs,0⟩ := by simpa [alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter] using hit.symm
    subst start
    obtain ⟨o4,h4,h⟩ := got h
    simp at h
    subst h
    have w1 : Waits s a.val (le32 (v ||| 2147483648#u32)).length t := by rw [le32_length]; exact w
    have e1 := put32_step (s := s) (out := out.slice) (by rw [is]; rfl) w h1
    have e3 := extended h3
    have e4 := units_loop _ _ 0 o3 o4 rfl (Nat.zero_le _) h4
    let s2 := s.put a.val (le32 (v ||| 2147483648#u32)) none
    have g1 : Grows (· = t) s s2 := put_grows w1 none
    let s3 := s2.add (le16 v2 ++ units cs.val) (fun _ => none)
    have g2 : Grows (fun _ => False) s2 s3 := add_grows _ _ _
    have len2 : s2.out.length = out.val.length := by simp only [s2,State.put]; rw [PeStore.store_length w1.room,is]
    refine ⟨s3,?_,g1.trans g2 (fun _ h => h) (by simp),fun cs' e => ?_⟩
    · change s2.out ++ _ = _
      rw [e4,e3,show s2.out = s1.val from e1.symm]
      simp [le16,Array.to_slice,alloc.vec.Vec.deref]
      rfl
    · obtain rfl : cs = cs' := by simpa using e
      refine ⟨out.val.length,by omega,?_,?_,?_⟩
      · rw [← vv,← marked (by omega)]; exact (holds32 (put_has w1)).grow g2
      · have := add_has (s := s2) (x := le16 v2 ++ units cs.val) (y := le16 v2) (own := fun _ => none) (k := 0) (by simp) (fun i lt => by
          rw [Nat.zero_add,List.getElem?_append_left lt]) (fun _ _ _ => rfl)
        rw [Nat.add_zero,len2] at this
        have := holds16 this
        rwa [v2v,show (alloc.vec.Vec.len cs).val = cs.val.length by simp] at this
      · have := add_has (s := s2) (x := le16 v2 ++ units cs.val) (y := units cs.val) (own := fun _ => none) (k := 2) (by simp) (fun i lt => by
          rw [List.getElem?_append_right (by simp)]; simp) (fun _ _ _ => rfl)
        rwa [len2] at this

/-- The name that a waiting string is of. -/
def titleOf (types : List tree.Typed) (x : tree.Text) : Option names.Name := do
  let y ← types[x.typ.val]?
  if x.name.val = 0 then some y.name else (y.names.val[x.name.val-1]?).map (·.name)

set_option maxHeartbeats 1000000 in
private theorem strings_loop (types : Slice tree.Typed) (xs : Slice tree.Text) (once : xs.val.Pairwise fun x y => textTag x ≠ textTag y) (n : Nat) :
    ∀ (i : Nat) (s : State) (out out' : alloc.vec.Vec Std.U8), xs.val.length-i = n → i ≤ xs.val.length → s.out = out.val →
      (∀ k ≥ i, ∀ x, xs.val[k]? = some x → Waits s x.at.val 4 (textTag x)) → tree.strings_loop ⟨xs,i⟩ out types = ok (.Ok (),out') →
      ∃ s', s'.out = out'.val ∧ Grows (fun t => ∃ k ≥ i, ∃ x, xs.val[k]? = some x ∧ t = textTag x) s s' ∧
        ∀ k ≥ i, ∀ x, xs.val[k]? = some x → ∃ n, titleOf types.val x = some n ∧ ∀ cs, n = .String cs → Spells s' x.at.val cs.val := by
  induction n with
  | zero =>
    intro i s out out' left le is waits h
    unfold tree.strings_loop at h
    obtain ⟨f,run,h⟩ := step h
    simp [tree.strings_loop.body,core.slice.iter.IteratorSliceIter.next,show ¬ i < xs.val.length by omega] at run
    subst run
    simp at h
    subst h
    exact ⟨s,is,.refl _ _,fun k ge x hk => by have := (List.getElem?_eq_some_iff.mp hk).1; omega⟩
  | succ n ih =>
    intro i s out out' left le is waits h
    have lt : i < xs.val.length := by omega
    unfold tree.strings_loop at h
    obtain ⟨f,run,h⟩ := step h
    have at_ := List.getElem?_eq_getElem lt
    have next : core.slice.iter.IteratorSliceIter.next ⟨xs,i⟩ = ok (some xs.val[i],⟨xs,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]; rfl
    generalize hx : xs.val[i] = x at next at_
    simp only [tree.strings_loop.body,next,bind_ok,uncurry,bind_tc_ok] at run
    obtain ⟨y,hy,run⟩ := got run
    obtain ⟨nm,hn,run⟩ := got run
    have title : titleOf types.val x = some nm := by
      unfold titleOf
      rw [indexed hy]
      simp only [Option.bind_eq_bind,Option.bind_some]
      by_cases z : x.name = 0#usize
      · rw [ite_eq_left z] at hn
        simp at hn
        rw [ite_eq_left (by rw [z]; rfl),hn]
      · rw [ite_eq_right z] at hn
        have nz : x.name.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq e)
        obtain ⟨j,sub,wsub,jv⟩ := Straight.minusSize x.name 1#usize (by simp; omega)
        simp only [UScalar.ofNatCore_val_eq] at jv
        simp only [sub,wsub,lift,bind_ok,bind_tc_ok] at hn
        obtain ⟨n1,h1,hn⟩ := got hn
        simp at hn
        rw [ite_eq_right nz,← jv,vec_indexed h1,← hn]; rfl
    obtain ⟨⟨o,out1⟩,str,run⟩ := got run
    cases o with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,uncurry] at run
      subst run
      simp at h
    | Ok u =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    subst run
    obtain ⟨s1,is1,g1,sp⟩ := string_step is (fun _ => waits i (Nat.le_refl _) x at_) str
    have apart : ∀ k ≥ i+1, ∀ y, xs.val[k]? = some y → textTag y ≠ textTag x := by
      intro k ge y hk
      obtain ⟨lk,ek⟩ := List.getElem?_eq_some_iff.mp hk
      have := List.pairwise_iff_getElem.mp once i k lt lk (by omega)
      rw [ek,hx] at this
      exact fun e => this e.symm
    obtain ⟨s',is',g2,all⟩ := ih (i+1) s1 out1 out' (by omega) (by omega) is1 (fun k ge y hk => (waits k (by omega) y hk).grow g1 (apart k ge y hk)) h
    refine ⟨s',is',g1.trans g2 ?_ ?_,fun k ge z hk => ?_⟩
    · rintro t rfl; exact ⟨i,Nat.le_refl _,x,at_,rfl⟩
    · rintro t ⟨k,ge,e⟩; exact ⟨k,by omega,e⟩
    · by_cases here : k = i
      · subst here
        cases at_.symm.trans hk
        exact ⟨nm,title,fun cs e => (sp cs e).grow g2⟩
      · exact all k (by omega) z hk

theorem strings_run {types : Slice tree.Typed} {xs : Slice tree.Text} {s : State} {out out' : alloc.vec.Vec Std.U8} (is : s.out = out.val)
    (once : xs.val.Pairwise fun x y => textTag x ≠ textTag y) (waits : ∀ x ∈ xs.val, Waits s x.at.val 4 (textTag x)) (h : tree.strings out types xs = ok (.Ok (),out')) :
    ∃ s', s'.out = out'.val ∧ Grows (fun t => (∃ i, t = .typ i) ∨ ∃ i j, t = .name i j) s s' ∧
      ∀ x ∈ xs.val, ∃ n, titleOf types.val x = some n ∧ ∀ cs, n = .String cs → Spells s' x.at.val cs.val := by
  unfold tree.strings at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok] at h
  obtain ⟨s',is',g,all⟩ := strings_loop types xs once _ 0 s out out' rfl (Nat.zero_le _) is (fun k _ x hk => waits x (List.mem_of_getElem? hk)) h
  refine ⟨s',is',g.mono ?_,fun x m => ?_⟩
  · rintro t ⟨k,_,x,_,rfl⟩
    unfold textTag
    split
    · exact .inl ⟨_,rfl⟩
    · exact .inr ⟨_,_,rfl⟩
  · obtain ⟨k,lt,e⟩ := List.getElem_of_mem m
    exact all k (Nat.zero_le _) x (by rw [List.getElem?_eq_getElem lt,e])

/-! ## The data -/

theorem pad_run {s : State} {out out' : alloc.vec.Vec Std.U8} {a : Std.Usize} (is : s.out = out.val) (h : tree.pad out a = ok (.Ok (),out')) :
    ∃ s', s'.out = out'.val ∧ Grows (fun _ => False) s s' := by
  unfold tree.pad at h
  simp only [lift,bind_ok,bind_tc_ok] at h
  have spec := UScalar.checked_next_multiple_of_spec (alloc.vec.Vec.len out) a
  rw [show Std.Usize.checked_next_multiple_of (alloc.vec.Vec.len out) a = UScalar.checked_next_multiple_of (alloc.vec.Vec.len out) a from rfl] at h
  cases r : UScalar.checked_next_multiple_of (alloc.vec.Vec.len out) a with
  | none => simp [r,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
  | some n =>
    rw [r] at spec h
    simp only [core.option.Option.ok_or,lift,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok] at h
    obtain ⟨w,run,h⟩ := got h
    simp at h
    subst h
    have ge : out.val.length ≤ n.val := by
      have lenv : (alloc.vec.Vec.len out).val = out.val.length := by simp
      obtain ⟨pos,nv⟩ := spec
      rw [nv,lenv]
      exact (UScalar.roundUp_spec out.val.length a.val pos).1
    exact ⟨s.add _ (fun _ => none),by change s.out ++ _ = _; rw [resize_run ge run,is],add_grows _ _ _⟩

/-- The data of a leaf, whose entry at `p` leads there. -/
def Filled (s : State) (p : Nat) (x : List Std.U8) (t : Tag) : Prop := ∃ q, Moves s p q t ∧ Has s q x

theorem Filled.grow {T : Tag → Prop} {s s' : State} {p : Nat} {x : List Std.U8} {t : Tag} (h : Filled s p x t) (g : Grows T s s') (other : ¬ T t) : Filled s' p x t := by
  obtain ⟨q,⟨w,e,k⟩,b⟩ := h; exact ⟨q,⟨w,e,k.grow g other⟩,b.grow g⟩

set_option maxHeartbeats 1000000 in
private theorem contents_loop (types : Slice tree.Typed) (ds : Slice tree.Data) (once : ds.val.Pairwise fun d e => dataTag d ≠ dataTag e) (n : Nat) :
    ∀ (i : Nat) (s : State) (out out' : alloc.vec.Vec Std.U8), ds.val.length-i = n → i ≤ ds.val.length → s.out = out.val →
      (∀ k ≥ i, ∀ d, ds.val[k]? = some d → Waits s d.at.val 4 (dataTag d)) → tree.contents_loop ⟨ds,i⟩ out types = ok (.Ok (),out') →
      ∃ s', s'.out = out'.val ∧ Grows (fun t => ∃ k ≥ i, ∃ d, ds.val[k]? = some d ∧ t = dataTag d) s s' ∧
        ∀ k ≥ i, ∀ d, ds.val[k]? = some d → ∃ l, found types.val d = some l ∧ Filled s' d.at.val l.data.val (dataTag d) := by
  induction n with
  | zero =>
    intro i s out out' left le is waits h
    unfold tree.contents_loop at h
    obtain ⟨f,run,h⟩ := step h
    have next : core.slice.iter.IteratorSliceIter.next ⟨ds,i⟩ = ok (none,⟨ds,i⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,show ¬ i < ds.val.length by omega]
    simp only [tree.contents_loop.body,next,bind_ok,uncurry,bind_tc_ok] at run
    obtain ⟨⟨o,out1⟩,pad,run⟩ := got run
    simp at run
    subst run
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨s',is',g⟩ := pad_run is pad
    exact ⟨s',is',g.mono (fun _ h => h.elim),fun k ge x hk => by have := (List.getElem?_eq_some_iff.mp hk).1; omega⟩
  | succ n ih =>
    intro i s out out' left le is waits h
    have lt : i < ds.val.length := by omega
    unfold tree.contents_loop at h
    obtain ⟨f,run,h⟩ := step h
    have at_ := List.getElem?_eq_getElem lt
    have next : core.slice.iter.IteratorSliceIter.next ⟨ds,i⟩ = ok (some ds.val[i],⟨ds,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]; rfl
    generalize hx : ds.val[i] = d at next at_
    simp only [tree.contents_loop.body,next,bind_ok,uncurry,bind_tc_ok] at run
    obtain ⟨⟨o,out1⟩,pad,run⟩ := got run
    cases o with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,uncurry] at run
      subst run
      simp at h
    | Ok u =>
    obtain ⟨s1,is1,g1⟩ := pad_run is pad
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry_apply_pair] at run
    obtain ⟨r,hr,run⟩ := got run
    obtain ⟨o2,ho2,run⟩ := got run
    cases o2 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,uncurry] at run
      subst run
      simp at h
    | Ok v =>
    have vv := small32 hr (kept ho2) rfl
    rw [show (alloc.vec.Vec.len out1).val = out1.val.length by simp] at vv
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift,bind_tc_ok,alloc.vec.Vec.deref_mut,uncurry_apply_pair] at run
    obtain ⟨sl,h1,run⟩ := got run
    obtain ⟨y,hy,run⟩ := got run
    obtain ⟨nm,hn,run⟩ := got run
    obtain ⟨l,hl,run⟩ := got run
    have look := looked_up hy hn hl
    obtain ⟨out3,ext,run⟩ := got run
    simp at run
    subst run
    have w := (waits i (Nat.le_refl _) d at_).grow g1 (by simp)
    have w1 : Waits s1 d.at.val (le32 v).length (dataTag d) := by rw [le32_length]; exact w
    have e1 := put32_step (s := s1) (out := out1.slice) (by rw [is1]; rfl) w h1
    let s2 := s1.put d.at.val (le32 v) (some (dataTag d))
    have g2 : Grows (· = dataTag d) s1 s2 := put_grows w1 _
    let s3 := s2.add l.data.val (fun _ => none)
    have g3 : Grows (fun _ => False) s2 s3 := add_grows _ _ _
    have len2 : s2.out.length = out1.val.length := by simp only [s2,State.put]; rw [PeStore.store_length w1.room,is1]
    have is3 : s3.out = out3.val := by
      change s2.out ++ _ = _
      rw [extended ext,show s2.out = sl.val from e1.symm]
      rfl
    have fill : Filled s3 d.at.val l.data.val (dataTag d) := by
      refine ⟨v.val,⟨v,rfl,(put_keeps w1).grow g3 (by simp)⟩,?_⟩
      have := add_has (s := s2) (x := l.data.val) (y := l.data.val) (own := fun _ => none) (k := 0) (by simp) (fun i lt => by rw [Nat.zero_add]) (fun _ _ _ => rfl)
      rwa [Nat.add_zero,len2,← vv] at this
    have g : Grows (· = dataTag d) s s3 := g1.trans (g2.trans g3 (V := (· = dataTag d)) (fun _ h => h) (by simp)) (by simp) (fun _ h => h)
    have apart : ∀ k ≥ i+1, ∀ y, ds.val[k]? = some y → dataTag y ≠ dataTag d := by
      intro k ge y hk
      obtain ⟨lk,ek⟩ := List.getElem?_eq_some_iff.mp hk
      have := List.pairwise_iff_getElem.mp once i k lt lk (by omega)
      rw [ek,hx] at this
      exact fun e => this e.symm
    obtain ⟨s',is',g4,all⟩ := ih (i+1) s3 out3 out' (by omega) (by omega) is3 (fun k ge y hk => (waits k (by omega) y hk).grow g (apart k ge y hk)) h
    refine ⟨s',is',g.trans g4 ?_ ?_,fun k ge z hk => ?_⟩
    · rintro t rfl; exact ⟨i,Nat.le_refl _,d,at_,rfl⟩
    · rintro t ⟨k,ge,e⟩; exact ⟨k,by omega,e⟩
    · by_cases here : k = i
      · subst here
        cases at_.symm.trans hk
        refine ⟨l,look,fill.grow g4 ?_⟩
        rintro ⟨k,ge,z,hz,e⟩
        exact apart k ge z hz e.symm
      · exact all k (by omega) z hk

theorem contents_run {types : Slice tree.Typed} {ds : Slice tree.Data} {s : State} {out out' : alloc.vec.Vec Std.U8} (is : s.out = out.val)
    (once : ds.val.Pairwise fun d e => dataTag d ≠ dataTag e) (waits : ∀ d ∈ ds.val, Waits s d.at.val 4 (dataTag d)) (h : tree.contents out types ds = ok (.Ok (),out')) :
    ∃ s', s'.out = out'.val ∧ Grows (fun t => ∃ i j k, t = .data i j k) s s' ∧
      ∀ d ∈ ds.val, ∃ l, found types.val d = some l ∧ Filled s' d.at.val l.data.val (dataTag d) := by
  unfold tree.contents at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok] at h
  obtain ⟨s',is',g,all⟩ := contents_loop types ds once _ 0 s out out' rfl (Nat.zero_le _) is (fun k _ x hk => waits x (List.mem_of_getElem? hk)) h
  refine ⟨s',is',g.mono ?_,fun x m => ?_⟩
  · rintro t ⟨k,_,x,_,rfl⟩; exact ⟨_,_,_,rfl⟩
  · obtain ⟨k,lt,e⟩ := List.getElem_of_mem m
    exact all k (Nat.zero_le _) x (by rw [List.getElem?_eq_getElem lt,e])

/-! ## All of it -/

/-- The first word of an entry says what it is for. -/
def Spelled (s : State) (a : Nat) : names.Name → Prop
  | .Id id => Holds s a 4 id.val
  | .String cs => Spells s a cs.val

/-- **The finished tree.** Every directory is there with its entries, and each leaf leads to its data. `relocations` has the places of the words
that hold an address of data. Nothing else in the tree has one of these words, so it stays true if a linker adds a number to them. -/
structure Complete (s : State) (types : List tree.Typed) (pages : Bool) (relocations : List Nat) : Prop where
  counted : Counted s 0 types (·.name)
  types : ∀ (i : Nat) y, types[i]? = some y → Spelled s (16+8*i) y.name ∧ ∃ d, d < 2^31 ∧ Holds s (16+8*i+4) 4 (d+2^31) ∧ Counted s d y.names.val (·.name) ∧
    ∀ (j : Nat) n, y.names.val[j]? = some n → Spelled s (d+16+8*j) n.name ∧ ∃ e, e < 2^31 ∧ Holds s (d+16+8*j+4) 4 (e+2^31) ∧ Holds s (e+12) 2 0 ∧ Holds s (e+14) 2 n.leaves.val.length ∧
      ∀ (k : Nat) l, n.leaves.val[k]? = some l → ∃ p, Entered s pages l (e+16+8*k) p ∧ p ∈ relocations ∧ Filled s p l.data.val (.data i j k)
  /-- Each is of one leaf. -/
  words : ∀ p ∈ relocations, ∃ i j k, Waits s p 4 (.data i j k)
  apart : relocations.Nodup

private theorem sorted_perm {T K F : Type} {key : core.ops.function.FnMut F T K} {ord : core.cmp.Ord K} {s s' : Slice T} {f : F} {rank : T → Nat}
    (o : ∀ a b, (do let (x,_) ← key.call_mut f a; let (y,_) ← key.call_mut f b; ord.cmp x y) = ok (compare (rank a) (rank b)))
    (h : alloc.slice.Slice.sort_by_key key ord s f = ok s') : s'.val.Perm s.val := by
  have order : bald_par.sort.Order (fun a b => do let (x,_) ← key.call_mut f a; let (y,_) ← key.call_mut f b; ord.cmp x y) s.val fun a b => decide (rank a < rank b) := by
    refine ⟨fun a _ b _ => ⟨_,o a b,by rw [Bool.eq_iff_iff]; simp [Nat.compare_eq_lt]⟩,fun a _ b _ lt => ?_,fun a _ b _ c _ ab bc => ?_⟩
    · simp at lt ⊢; omega
    · simp at ab bc ⊢; omega
  obtain ⟨out,run,are⟩ := ParLaws.stable_ok order
  unfold alloc.slice.Slice.sort_by_key at h
  have := run.symm.trans h
  simp at this
  rw [← this,are]
  exact List.mergeSort_perm _ _

private theorem places_loop (ds : Slice tree.Data) (n : Nat) : ∀ (i : Nat) (r r' : alloc.vec.Vec Std.Usize), ds.val.length-i = n → i ≤ ds.val.length →
    tree.write_loop ⟨ds,i⟩ r = ok r' → r'.val = r.val ++ (ds.val.drop i).map (·.at) := by
  induction n with
  | zero =>
    intro i r r' left le h
    unfold tree.write_loop at h
    obtain ⟨f,run,h⟩ := step h
    simp [tree.write_loop.body,core.slice.iter.IteratorSliceIter.next,show ¬ i < ds.val.length by omega] at run
    subst run
    simp at h
    rw [List.drop_eq_nil_of_le (by omega),h]; simp
  | succ n ih =>
    intro i r r' left le h
    have lt : i < ds.val.length := by omega
    unfold tree.write_loop at h
    obtain ⟨f,run,h⟩ := step h
    have next : core.slice.iter.IteratorSliceIter.next ⟨ds,i⟩ = ok (some ds.val[i],⟨ds,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]; rfl
    simp only [tree.write_loop.body,next,bind_ok,uncurry,bind_tc_ok] at run
    obtain ⟨o,push,run⟩ := got run
    simp at run
    subst run
    rw [ih (i+1) o r' (by omega) (by omega) h,pushed push,List.drop_eq_getElem_cons lt,List.map_cons,List.append_assoc]
    rfl

/-- The steps after the directories, whatever the order of strings and data. -/
private theorem finish {types : Slice tree.Typed} {pages : Bool} {s0 : State} {o0 o1 o2 o3 o4 o5 : alloc.vec.Vec Std.U8} {texts : List tree.Text} {texts1 : Slice tree.Text}
    {leaves leaves1 leaves2 : Slice tree.Data} {relocations : alloc.vec.Vec Std.Usize} (is : s0.out = o0.val) (tree_ : Tree s0 types.val texts leaves.val) (open_ : Open s0 texts leaves.val)
    (h1 : tree.pad o0 4#usize = ok (.Ok (),o1)) (h2 : tree.data_entries o1 types leaves pages = ok (.Ok (),o2,leaves1)) (hr : relocations.val = leaves1.val.map (·.at))
    (pt : texts1.val.Perm texts) (pl : leaves2.val.Perm leaves1.val) (h3 : tree.strings o2 types texts1 = ok (.Ok (),o3))
    (h4 : ∀ s, s.out = o3.val → ∃ s', s'.out = o4.val ∧ Grows (fun _ => False) s s') (h5 : tree.contents o4 types leaves2 = ok (.Ok (),o5)) :
    ∃ s, s.out = o5.val ∧ Complete s types.val pages (relocations.val.map (·.val)) := by
  obtain ⟨s1,is1,g1⟩ := pad_run is h1
  have open1 := open_.grow g1 (by simp) (by simp)
  obtain ⟨s2,is2,g2,half⟩ := data_run is1 open1.each open1.leaves h2
  have tags : leaves1.val.map dataTag = leaves.val.map dataTag := by
    apply List.ext_getElem?
    intro m
    rw [List.getElem?_map,List.getElem?_map]
    by_cases lt : m < leaves.val.length
    · obtain ⟨d,_,a,b,_⟩ := half.done m lt _ (List.getElem?_eq_getElem lt)
      rw [a,List.getElem?_eq_getElem lt]; simp [b]
    · rw [List.getElem?_eq_none (by have := half.length; omega),List.getElem?_eq_none (by omega)]
  have once1 : leaves1.val.Pairwise fun d e => dataTag d ≠ dataTag e := by
    have : (leaves.val.map dataTag).Pairwise (· ≠ ·) := List.pairwise_map.mpr (open1.each.imp fun h e => h (data_inj.mp e))
    rw [← tags] at this
    exact List.pairwise_map.mp this
  have wait1 : ∀ d ∈ leaves1.val, Waits s2 d.at.val 4 (dataTag d) := by
    intro d m
    obtain ⟨k,lt,e⟩ := List.getElem_of_mem m
    have lt0 : k < leaves.val.length := by rw [← half.length]; exact lt
    obtain ⟨d',_,a,b,_,_,_,w⟩ := half.done k lt0 _ (List.getElem?_eq_getElem lt0)
    rw [List.getElem?_eq_getElem lt,e] at a
    cases a
    rw [b]; exact w
  have open2 : ∀ x ∈ texts, Waits s2 x.at.val 4 (textTag x) := fun x m => (open1.texts x m).grow g2 (by unfold textTag; split <;> simp)
  obtain ⟨s3,is3,g3,spells⟩ := strings_run is2 (pt.symm.pairwise open1.once fun h e => h e.symm) (fun x m => open2 x (pt.mem_iff.mp m)) h3
  obtain ⟨s4,is4,g4⟩ := h4 s3 is3
  obtain ⟨s5,is5,g5,fills⟩ := contents_run is4 (pl.symm.pairwise once1 fun h e => h e.symm)
    (fun d m => ((wait1 d (pl.mem_iff.mp m)).grow g3 (by simp [dataTag])).grow g4 (by simp)) h5
  have g45 : Grows (fun t => ∃ i j k, t = .data i j k) s3 s5 := g4.trans g5 (by simp) (fun _ h => h)
  have late : Grows (fun _ => True) s2 s5 := (g3.trans g45 (V := fun _ => True) (by simp) (by simp))
  have all : Grows (fun _ => True) s0 s5 := (g1.trans g2 (V := fun _ => True) (by simp) (by simp)).trans late (by simp) (by simp)
  have spelled : ∀ (a i j : Nat) n, Titled s0 texts a i j n → (∀ x : tree.Text, x.typ.val = i → x.name.val = j → titleOf types.val x = some n) → Spelled s5 a n := by
    intro a i j n t same
    cases n with
    | Id id => exact Holds.grow t all
    | String cs =>
      obtain ⟨x,m,e⟩ := List.mem_map.mp t
      simp only [text,Prod.mk.injEq] at e
      obtain ⟨n,title,sp⟩ := spells x (pt.mem_iff.mpr m)
      rw [same x e.2.1 e.2.2] at title
      cases title
      have := (sp cs rfl).grow g45
      rwa [e.1] at this
  have filled : ∀ d ∈ leaves1.val, ∃ l, found types.val d = some l ∧ Filled s5 d.at.val l.data.val (dataTag d) := fun d m => fills d (pl.mem_iff.mpr m)
  refine ⟨s5,is5,⟨tree_.counted.1.grow all,tree_.counted.2.grow all⟩,fun i y hy => ?_,?_,?_⟩
  · obtain ⟨d,small,lead,titled,counted,names_⟩ := tree_.types i y hy
    refine ⟨spelled _ i 0 _ titled (fun x a b => by simp [titleOf,a,b,hy]),d,small,lead.grow all,⟨counted.1.grow all,counted.2.grow all⟩,fun j n hn => ?_⟩
    obtain ⟨e,small,lead,titled,zero,count,leaves_⟩ := names_ j n hn
    refine ⟨spelled _ i (j+1) _ titled (fun x a b => by simp [titleOf,a,b,hy,hn]),e,small,lead.grow all,zero.grow all,count.grow all,fun k l hl => ?_⟩
    obtain ⟨d0,m0,e0⟩ := List.mem_map.mp (leaves_ k (List.getElem?_eq_some_iff.mp hl).1)
    simp only [data,Prod.mk.injEq] at e0
    obtain ⟨ea,ei,ej,ek⟩ := e0
    obtain ⟨m,lt,at_⟩ := List.getElem_of_mem m0
    obtain ⟨d1,l1,a,b,_,look,entered,_⟩ := half.done m lt d0 (by rw [List.getElem?_eq_getElem lt,at_])
    have look' : found types.val d0 = some l := by simp [found,ei,ej,ek,hy,hn,hl]
    cases look.symm.trans look'
    have m1 := List.mem_of_getElem? a
    obtain ⟨l2,look2,fill⟩ := filled d1 m1
    have same : found types.val d1 = found types.val d0 := by
      simp only [dataTag,Tag.data.injEq] at b
      simp only [found,b.1,b.2.1,b.2.2]
    cases (look2.symm.trans same).trans look
    refine ⟨d1.at.val,?_,?_,?_⟩
    · rw [← ea]; exact entered.grow late
    · rw [hr]; simp only [List.map_map]; exact List.mem_map.mpr ⟨d1,m1,rfl⟩
    · rw [b] at fill
      simpa [dataTag,ei,ej,ek] using fill
  · intro p m
    rw [hr,List.map_map] at m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,_,_,⟨w,_,keeps⟩,_⟩ := filled d md
    have w := keeps.waits
    rw [le32_length] at w
    exact ⟨_,_,_,w⟩
  · rw [hr,List.map_map]
    refine List.pairwise_map.mpr (once1.imp_of_mem fun {d e} md me ne same => ne ?_)
    have a := (wait1 d md).own d.at.val (Nat.le_refl _) (by omega)
    have b := (wait1 e me).own d.at.val (by simp at same; omega) (by simp at same; omega)
    exact Option.some.inj (a.symm.trans b)

set_option maxHeartbeats 1000000 in
/-- **If the writer succeeds, then the file has the tree that it got.** -/
theorem write_reads {types : Slice tree.Typed} {gnu : Bool} {out : alloc.vec.Vec Std.U8} {relocations : alloc.vec.Vec Std.Usize}
    (h : tree.write types gnu = ok (some (out,relocations))) :
    ∃ s, s.out = out.val ∧ Complete s types.val gnu (relocations.val.map (·.val)) := by
  unfold tree.write at h
  obtain ⟨⟨r0,o0,texts,leaves⟩,h0,h⟩ := got h
  cases r0 with
  | Err e => simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual,uncurry] at h
  | Ok u =>
  obtain ⟨s0,is0,tree_,open_⟩ := directories_run h0
  simp only [uncurry_apply_pair,core.result.Result.ok,core.option.Try.branch,bind_ok] at h
  obtain ⟨⟨r1,o1⟩,h1,h⟩ := got h
  cases r1 with
  | Err e => simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual,uncurry] at h
  | Ok u =>
  simp only [uncurry_apply_pair,core.result.Result.ok,core.option.Try.branch,bind_ok,lift,bind_tc_ok,alloc.vec.Vec.deref_mut] at h
  obtain ⟨⟨r2,o2,leaves1⟩,h2,h⟩ := got h
  cases r2 with
  | Err e => simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual,uncurry] at h
  | Ok u =>
  simp only [uncurry_apply_pair,core.result.Result.ok,core.option.Try.branch,bind_ok] at h
  obtain ⟨it,hit,h⟩ := got h
  have start : it = ⟨alloc.vec.Vec.deref { slice := leaves1 },0⟩ := by simpa [alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter] using hit.symm
  subst start
  obtain ⟨rs,hrs,h⟩ := got h
  have hr := places_loop _ _ 0 _ rs rfl (Nat.zero_le _) hrs
  have hr : rs.val = leaves1.val.map (·.at) := by
    simp [alloc.vec.Vec.deref,alloc.vec.Vec.with_capacity] at hr
    exact hr
  cases gnu with
  | true =>
    simp only [ite_true,bind_ok,uncurry_apply_pair] at h
    obtain ⟨⟨r3,o3⟩,h3,h⟩ := got h
    cases r3 with
    | Err e => simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual,uncurry] at h
    | Ok u =>
    simp only [uncurry_apply_pair,core.result.Result.ok,core.option.Try.branch,bind_ok] at h
    obtain ⟨⟨r5,o5⟩,h5,h⟩ := got h
    cases r5 with
    | Err e => simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual,uncurry] at h
    | Ok u =>
    simp [core.result.Result.ok,core.option.Try.branch] at h
    obtain ⟨rfl,rfl⟩ := h
    refine finish is0 tree_ open_ h1 h2 hr ?_ ?_ h3 (fun s is => ⟨s,is,.refl _ _⟩) h5
    · simp [alloc.vec.Vec.deref]
    · exact .of_eq (by simp [alloc.vec.Vec.deref]; rfl)
  | false =>
    simp only [Bool.false_eq_true,ite_false,bind_ok,uncurry_apply_pair] at h
    obtain ⟨⟨texts1,leaves2⟩,sort,h⟩ := got h
    obtain ⟨xs,hx,sort⟩ := got sort
    obtain ⟨ds,hd,sort⟩ := got sort
    simp at sort
    obtain ⟨rfl,rfl⟩ := sort
    have rank : ∀ a b : Std.Usize, core.cmp.OrdUsize.cmp a b = ok (compare a.val b.val) := fun a b => rfl
    have px := sorted_perm (rank := fun x : tree.Text => x.order.val) (fun a b => by
      simp only [tree.write.closure.Insts.CoreOpsFunctionFnMutTupleShared2TextUsize.call_mut,bind_ok]; exact rank a.order b.order) hx
    have pd := sorted_perm (rank := fun x : tree.Data => x.order.val) (fun a b => by
      simp only [tree.write.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2DataUsize.call_mut,bind_ok]; exact rank a.order b.order) hd
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨r3,o3⟩,h3,h⟩ := got h
    cases r3 with
    | Err e => simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual,uncurry] at h
    | Ok u =>
    simp only [uncurry_apply_pair,core.result.Result.ok,core.option.Try.branch,bind_ok] at h
    obtain ⟨⟨r4,o4⟩,h4,h⟩ := got h
    cases r4 with
    | Err e => simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual,uncurry] at h
    | Ok u =>
    simp only [uncurry_apply_pair,core.result.Result.ok,core.option.Try.branch,bind_ok] at h
    obtain ⟨⟨r5,o5⟩,h5,h⟩ := got h
    cases r5 with
    | Err e => simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual,uncurry] at h
    | Ok u =>
    simp [core.result.Result.ok,core.option.Try.branch] at h
    obtain ⟨rfl,rfl⟩ := h
    refine finish is0 tree_ open_ h1 h2 hr ?_ ?_ h3 (fun s is => pad_run is h4) h5
    · simp [alloc.vec.Vec.deref] at px ⊢; exact px
    · simp [alloc.vec.Vec.deref] at pd ⊢; exact pd

#print axioms data_run
#print axioms write_reads
end ResourceFill
