import MachoOpcodeBinds

/-! The stream of opcodes that Bald writes for the pointers which all images
share, merged with the names that this image defines for the others. -/
open Aeneas Aeneas.Std Result bald_macho_dyld bald_macho_dyld.bald_macho_opcodes SharedTypes.bald_macho_opcodes LinkBytes MachoOpcodeWrite MachoOpcodeRebase MachoOpcodeBinds
open _root_.Aeneas.Std.core.result.Result (Ok Err)
namespace MachoOpcodeWeak
set_option linter.unusedSimpArgs false

abbrev Text := List Std.U8

/-- The order of the bytes. -/
def before : Text → Text → Bool
  | a :: s, b :: t => if a = b then before s t else a.val < b.val
  | s, t => s.length < t.length

/-- A name that is set, or a pointer that is bound after the addend `old`. -/
inductive Step where
  | call (text : Text) (flags : Nat)
  | pointer (b : WeakBind) (old : Int)

def Step.bytes : Step → ByteArray
  | .call text flags => symbol text flags
  | .pointer b old => MachoOpcodeBinds.pointer b.seg.val b.seg_off.val old b.addend.val

def written (l : List Step) : ByteArray := l.foldr (fun s b => s.bytes ++ b) .empty

theorem written_append (l m : List Step) : written (l ++ m) = written l ++ written m := by
  induction l with
  | nil => simp [written]
  | cons s l ih => simp only [written,List.cons_append,List.foldr_cons] at *; rw [ih,ByteArray.append_assoc]

/-- This image's own definitions, whose names carry flag 8. -/
def own (strong : List Text) : List Step := strong.map (.call · 8)

/-- The name of a pointer, unless it is still set, and the definitions that are left. -/
def naming (text : Text) (last : Option Text) (strong : List Text) : List Step × List Text :=
  if last = some text then ([],strong)
  else if strong.head? = some text then ([.call text 8],strong.tail) else ([.call text 0],strong)

def steps : List WeakBind → Option Text → List Text → Int → List Step
  | [], _, strong, _ => own strong
  | b :: l, last, strong, old =>
    let (named,left) := naming b.name.val last (strong.dropWhile (before · b.name.val))
    own (strong.takeWhile (before · b.name.val)) ++ (named ++ (.pointer b old :: steps l (some b.name.val) left b.addend.val))

/-- The whole stream, without the padding. -/
def stream (l : List WeakBind) (strong : List Text) : ByteArray :=
  (if l = [] then .empty else op 5 1) ++ (written (steps l none strong 0) ++ op 0 0)

theorem index {α} {s : Slice α} {i : Std.Usize} {x : α} {r : List α} (h : s.val.drop i.val = x :: r) :
    i.val < s.val.length ∧ Slice.index_usize s i = ok x ∧ s.val.drop (i.val+1) = r := by
  have less : i.val < s.val.length := by
    have := congrArg List.length h
    simp at this; omega
  have cut := h
  rw [List.drop_eq_getElem_cons less,List.cons.injEq] at cut
  refine ⟨less,?_,cut.2⟩
  obtain ⟨y,run,e⟩ := Straight.result (Slice.index_usize_spec s i (by simpa using less))
  rw [run,e,← cut.1]

theorem plus {x y : Std.Usize} (h : x.val + y.val ≤ Std.Usize.max) :
    ∃ z : Std.Usize, z.val = x.val + y.val ∧ x + y = ok z ∧ Std.Usize.wrapping_add x y = z := by
  obtain ⟨z,run,e⟩ := Straight.result (Std.Usize.add_spec (x := x) (y := y) h)
  refine ⟨z,e,run,?_⟩
  apply UScalar.eq_of_val_eq
  rw [Std.Usize.wrapping_add_val_eq,e]
  apply Nat.mod_eq_of_lt
  have := z.hBounds
  rw [e] at this; rwa [UScalar.size_def]

/-- One step of the order of byte slices, once the first difference may be known. -/
private def differ (known : Option Bool) (p : Std.U8 × Std.U8) : Result (Option Bool) :=
  if known.isSome then ok known else do
    let less ← core.cmp.PartialOrdU8.lt p.1 p.2
    if less then ok (some true) else do
      let more ← core.cmp.PartialOrdU8.lt p.2 p.1
      if more then ok (some false) else ok none

private theorem fold_known (l : List (Std.U8 × Std.U8)) (r : Bool) : l.foldlM differ (some r) = ok (some r) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldlM_cons,show differ (some r) x = ok (some r) from rfl]; simpa using ih

private theorem differ_none (x y : Std.U8) : differ none (x,y) = ok (if x = y then none else some (decide (x < y))) := by
  have e : (x = y) ↔ x.val = y.val := ⟨fun h => h ▸ rfl,UScalar.eq_of_val_eq⟩
  by_cases h : x.val < y.val
  · have n : ¬ x = y := fun q => by rw [q] at h; omega
    simp [differ,core.cmp.PartialOrdU8,core.cmp.impls.PartialOrdU8.lt,h,n]
  · by_cases k : y.val < x.val
    · have n : ¬ x = y := fun q => by rw [q] at k; omega
      simp [differ,core.cmp.PartialOrdU8,core.cmp.impls.PartialOrdU8.lt,h,k,n]
    · have q : x = y := e.mpr (by omega)
      subst q
      simp [differ,core.cmp.PartialOrdU8,core.cmp.impls.PartialOrdU8.lt]

private theorem fold_first : ∀ a b : Text, ((a.zip b).foldlM differ none >>= fun first =>
    ok (first.getD (decide (a.length < b.length)))) = ok (before a b)
  | [], b => by cases b <;> simp [before]
  | _ :: _, [] => by simp [before]
  | a :: s, b :: t => by
    have ih := fold_first s t
    rw [List.zip_cons_cons,List.foldlM_cons,before,differ_none]
    by_cases e : a = b
    · simpa [e] using ih
    · simp [e,fold_known]

/-- Rust's order of byte slices. -/
theorem precedes (a b : Slice Std.U8) :
    core.cmp.impls.PartialOrdShared.lt (Slice.Insts.CoreCmpPartialOrdSlice core.cmp.PartialOrdU8) a b = ok (before a.val b.val) := by
  simp only [core.cmp.impls.PartialOrdShared.lt,Slice.Insts.CoreCmpPartialOrdSlice.lt]
  exact fold_first a.val b.val

/-- The names of the definitions that are not written yet. -/
def left (strong : Slice (Slice Std.U8)) (next : Nat) : List Text := (strong.val.drop next).map (·.val)

theorem put_strong {out : Buffer} {strong : Slice (Slice Std.U8)} {i : Std.Usize} {x r} (h : strong.val.drop i.val = x :: r) :
    Puts out (symbol x.val 8) (bald_macho_opcodes.put_strong out strong i) := by
  unfold bald_macho_opcodes.put_strong
  rw [(index h).2.1]
  have := put_symbol out x bald_macho_types.BIND_SYMBOL_FLAGS_NON_WEAK_DEFINITION
    (by simp [bald_macho_types.BIND_SYMBOL_FLAGS_NON_WEAK_DEFINITION])
  simpa [bald_macho_types.BIND_SYMBOL_FLAGS_NON_WEAK_DEFINITION] using this

private theorem early_turn (strong : Slice (Slice Std.U8)) (text : Slice Std.U8) (out : Buffer) (next : Std.Usize) :
    put_strong_before_loop out strong next text = (do
      let turn ← put_strong_before_loop.body strong text out next
      match turn with
      | ControlFlow.cont (a,b) => put_strong_before_loop a strong b text
      | ControlFlow.done r => ok r) := by
  rw [put_strong_before_loop,loop.eq_def]
  dsimp only
  congr 1; funext c
  rcases c with ⟨a,b⟩ | r <;> rfl

theorem bytes_own (x : Text) (l : List Text) : written (own (x :: l)) = symbol x 8 ++ written (own l) := rfl

theorem put_strong_before (strong : Slice (Slice Std.U8)) (text : Slice Std.U8) : ∀ (l : List (Slice Std.U8)) (out : Buffer) (next : Std.Usize),
    strong.val.drop next.val = l →
    out.val.length + (written (own ((left strong next.val).takeWhile (before · text.val)))).size ≤ Std.Usize.max →
    ∃ n w, put_strong_before_loop out strong next text = ok (n,w) ∧
      left strong n.val = (left strong next.val).dropWhile (before · text.val) ∧
      bytes w.val = bytes out.val ++ written (own ((left strong next.val).takeWhile (before · text.val)))
  | [], out, next, h, _ => by
    have past := List.drop_eq_nil_iff.mp h
    refine ⟨next,out,?_,by simp [left,h],by simp [left,h,own,written]⟩
    rw [early_turn]
    unfold put_strong_before_loop.body strong_precedes
    have : (Slice.len strong).val = strong.val.length := by simp
    simp only [show ¬ next < Slice.len strong by scalar_tac,ite_false,bind_ok,Bool.false_eq_true]
  | x :: l, out, next, h, room => by
    obtain ⟨less,get,rest⟩ := index h
    have : (Slice.len strong).val = strong.val.length := by simp
    have here : left strong next.val = x.val :: left strong (next.val+1) := by simp [left,h,rest]
    rw [here] at room ⊢
    rw [early_turn]
    unfold put_strong_before_loop.body strong_precedes
    simp only [show next < Slice.len strong by scalar_tac,ite_true,get,bind_ok,precedes]
    cases e : before x.val text.val with
    | false => exact ⟨next,out,by simp,by simp [here,e],by simp [e,own,written]⟩
    | true =>
      simp only [List.takeWhile_cons,List.dropWhile_cons,e,ite_true,bytes_own,ByteArray.size_append] at room ⊢
      obtain ⟨w,w1,w2⟩ := put_strong (out := out) h (by omega)
      obtain ⟨j,j1,j2,j3⟩ := plus (x := next) (y := 1#usize) (by have := strong.property; simp; omega)
      have j1 : j.val = next.val + 1 := by simpa using j1
      obtain ⟨n,z,n1,n2,n3⟩ := put_strong_before strong text l w j (by rw [j1]; exact rest) (by rw [j1]; have := grown w2; omega)
      rw [j1] at n2 n3
      exact ⟨n,z,by simpa only [w1,bind_ok,j2,j3,lift] using n1,n2,by rw [n3,w2,ByteArray.append_assoc]⟩

/-- The name of the pointer before, if there is one. -/
def last (l : Slice WeakBind) (i : Nat) : Option Text := if i = 0 then none else (l.val[i-1]?).map (·.name.val)

private theorem same_text (a b : Text) : (a.map UScalar.val == b.map UScalar.val) = decide (a = b) := by
  have := (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) : Function.Injective (List.map (UScalar.val (ty := .U8))))
  rw [Bool.eq_iff_iff]; simp [this.eq_iff]

theorem starts_name {l : Slice WeakBind} {i : Std.Usize} {b r} (h : l.val.drop i.val = b :: r) :
    bald_macho_opcodes.starts_name l i = ok (decide (last l i.val ≠ some b.name.val)) := by
  obtain ⟨less,get,rest⟩ := index h
  unfold bald_macho_opcodes.starts_name last
  by_cases zero : i.val = 0
  · have : i = 0#usize := UScalar.eq_of_val_eq zero
    simp [this]
  · have : i ≠ 0#usize := fun e => zero (by rw [e]; rfl)
    obtain ⟨j,run,j1⟩ := Straight.result (Std.Usize.sub_spec (x := i) (y := 1#usize) (by simp; omega))
    have j1 : j.val = i.val - 1 := by have := j1; simp at this; omega
    have wrap : Std.Usize.wrapping_sub i 1#usize = j := by
      apply UScalar.eq_of_val_eq
      rw [Std.Usize.wrapping_sub_val_eq,j1]
      have top := i.hBounds
      have : (1#usize).val = 1 := rfl
      rw [UScalar.size_def,this] at *
      rw [show i.val + (2 ^ UScalarTy.Usize.numBits - 1) = i.val - 1 + 2 ^ UScalarTy.Usize.numBits by omega,Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have inside : i.val - 1 < l.val.length := by omega
    have prev := index (s := l) (i := j) (x := l.val[i.val-1]) (r := l.val.drop i.val) (by
      rw [j1,List.drop_eq_getElem_cons inside]; congr 2; omega)
    simp only [this,zero,ite_false,run,wrap,lift,bind_ok,prev.2.1,get]
    simp only [core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      core.slice.cmp.PartialEqSlice.eq_u8,same_text,deref_val,bind_ok,List.getElem?_eq_getElem inside]
    simp [same_text]

theorem strong_is {strong : Slice (Slice Std.U8)} {i : Std.Usize} {text : Slice Std.U8} :
    bald_macho_opcodes.strong_is strong i text = ok (decide ((left strong i.val).head? = some text.val)) := by
  have : (Slice.len strong).val = strong.val.length := by simp
  unfold bald_macho_opcodes.strong_is
  cases h : strong.val.drop i.val with
  | nil =>
    have := List.drop_eq_nil_iff.mp h
    simp only [show ¬ i < Slice.len strong by scalar_tac,ite_false]
    simp [left,h]
  | cons x r =>
    obtain ⟨less,get,rest⟩ := index h
    simp only [show i < Slice.len strong by scalar_tac,ite_true,get,bind_ok,core.slice.cmp.PartialEqSlice.eq_u8,same_text]
    simp [left,h]

/-- The name before a pointer, after the definitions that come before it. -/
theorem put_weak_name {out : Buffer} {l : Slice WeakBind} {i next : Std.Usize} {strong : Slice (Slice Std.U8)} {b r}
    (h : l.val.drop i.val = b :: r)
    (room : out.val.length + (written (own ((left strong next.val).takeWhile (before · b.name.val)) ++
      (naming b.name.val (last l i.val) ((left strong next.val).dropWhile (before · b.name.val))).1)).size ≤ Std.Usize.max) :
    ∃ n w, bald_macho_opcodes.put_weak_name out l i strong next = ok (n,w) ∧
      left strong n.val = (naming b.name.val (last l i.val) ((left strong next.val).dropWhile (before · b.name.val))).2 ∧
      bytes w.val = bytes out.val ++ written (own ((left strong next.val).takeWhile (before · b.name.val)) ++
        (naming b.name.val (last l i.val) ((left strong next.val).dropWhile (before · b.name.val))).1) := by
  obtain ⟨less,get,rest⟩ := index h
  rw [written_append] at room ⊢
  rw [ByteArray.size_append] at room
  have text := deref_val b.name
  obtain ⟨n,w,n1,n2,n3⟩ := put_strong_before strong (alloc.vec.Vec.deref b.name) _ out next rfl (by rw [text]; omega)
  rw [text] at n2 n3
  have g := grown n3
  unfold bald_macho_opcodes.put_weak_name bald_macho_opcodes.put_strong_before
  simp only [get,bind_ok,n1,uncurry_apply_pair,starts_name h,strong_is,text,n2]
  rw [← n2] at room ⊢
  unfold naming at room ⊢
  by_cases same : last l i.val = some b.name.val
  · simp only [same,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,ite_true]
    exact ⟨n,w,rfl,rfl,by simp [n3,written]⟩
  · simp only [same,ne_eq,not_false_eq_true,decide_true,ite_true,ite_false] at room ⊢
    by_cases both : (left strong n.val).head? = some b.name.val
    · simp only [both,decide_true,ite_true] at room ⊢
      cases e : strong.val.drop n.val with
      | nil => simp [left,e] at both
      | cons x t =>
        have is : x.val = b.name.val := by simpa [left,e] using both
        have one : written [.call b.name.val 8] = symbol x.val 8 := by simp [written,Step.bytes,is]
        rw [one] at room ⊢
        obtain ⟨z,z1,z2⟩ := put_strong (out := w) e (by omega)
        obtain ⟨less,_,rest⟩ := index e
        obtain ⟨j,j1,j2,j3⟩ := plus (x := n) (y := 1#usize) (by have := strong.property; simp; omega)
        have j1 : j.val = n.val + 1 := by simpa using j1
        exact ⟨j,z,by simp only [z1,bind_ok,j2,j3,lift],by simp [left,j1,e,rest],by rw [z2,n3,ByteArray.append_assoc]⟩
    · simp only [both,decide_false,Bool.false_eq_true,ite_false] at room ⊢
      have one : written [.call b.name.val 0] = symbol b.name.val 0 := by simp [written,Step.bytes]
      rw [one] at room ⊢
      have named := put_symbol w (alloc.vec.Vec.deref b.name) 0#u8 (by decide)
      rw [text] at named
      obtain ⟨z,z1,z2⟩ := named (by simp only [show (0#u8).val = 0 from rfl]; omega)
      exact ⟨n,z,by simp only [z1,bind_ok],rfl,by rw [z2,n3,ByteArray.append_assoc]; rfl⟩

private theorem rest_turn (strong : Slice (Slice Std.U8)) (out : Buffer) (next : Std.Usize) :
    put_weak_binds_loop0_loop0 out strong next = (do
      let turn ← put_weak_binds_loop0_loop0.body strong out next
      match turn with
      | ControlFlow.cont (a,b) => put_weak_binds_loop0_loop0 a strong b
      | ControlFlow.done r => ok r) := by
  rw [put_weak_binds_loop0_loop0,loop.eq_def]
  dsimp only
  congr 1; funext c
  rcases c with ⟨a,b⟩ | r <;> rfl

/-- The definitions after the last pointer. -/
private theorem put_rest (strong : Slice (Slice Std.U8)) : ∀ (l : List (Slice Std.U8)) (out : Buffer) (next : Std.Usize),
    strong.val.drop next.val = l → Puts out (written (own (left strong next.val))) (put_weak_binds_loop0_loop0 out strong next)
  | [], out, next, h => by
    have past := List.drop_eq_nil_iff.mp h
    have : (Slice.len strong).val = strong.val.length := by simp
    have none : written (own (left strong next.val)) = .empty := by simp [left,h,own,written]
    rw [none,rest_turn]
    unfold put_weak_binds_loop0_loop0.body
    simp only [show ¬ next < Slice.len strong by scalar_tac,ite_false,bind_ok]
    exact Puts.done out
  | x :: l, out, next, h => by
    obtain ⟨less,get,rest⟩ := index h
    have : (Slice.len strong).val = strong.val.length := by simp
    have here : left strong next.val = x.val :: left strong (next.val+1) := by simp [left,h,rest]
    obtain ⟨j,j1,j2,j3⟩ := plus (x := next) (y := 1#usize) (by have := strong.property; simp; omega)
    have j1 : j.val = next.val + 1 := by simpa using j1
    have go := fun w => put_rest strong l w j (by rw [j1]; exact rest)
    rw [j1] at go
    intro room
    rw [here,bytes_own,ByteArray.size_append] at room
    obtain ⟨w,w1,w2⟩ := put_strong (out := out) h (by omega)
    obtain ⟨z,z1,z2⟩ := go w (by have := grown w2; omega)
    rw [here,bytes_own,rest_turn]
    unfold put_weak_binds_loop0_loop0.body
    simp only [show next < Slice.len strong by scalar_tac,ite_true,w1,bind_ok,j2,j3,lift]
    exact ⟨z,z1,by rw [z2,w2,ByteArray.append_assoc]⟩

private theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem advance (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

private theorem turn (l : Slice WeakBind) (strong : Slice (Slice Std.U8)) (it : core.ops.range.Range Std.Usize) (out : Buffer)
    (next : Std.Usize) (old : Std.I64) : put_weak_binds_loop0 it out l strong next old = (do
      let turn ← put_weak_binds_loop0.body l strong it out next old
      match turn with
      | ControlFlow.cont (a,b,c,d) => put_weak_binds_loop0 a b l strong c d
      | ControlFlow.done r => ok r) := by
  rw [put_weak_binds_loop0,loop.eq_def]
  dsimp only
  congr 1; funext c
  rcases c with ⟨a,b,c,d⟩ | r <;> rfl

private theorem loop_ok (s : Slice WeakBind) (strong : Slice (Slice Std.U8)) (few : ∀ b ∈ s.val, b.seg.val ≤ 15) :
    ∀ (l : List WeakBind) (i next : Std.Usize) (out : Buffer) (old : Std.I64), s.val.drop i.val = l →
      Ends out (written (steps l (last s i.val) (left strong next.val) old.val) ++ op 0 0)
        (put_weak_binds_loop0 ⟨i,Slice.len s⟩ out s strong next old)
  | [], i, next, out, old, h => by
    have past := List.drop_eq_nil_iff.mp h
    have : (Slice.len s).val = s.val.length := by simp
    rw [turn]
    unfold put_weak_binds_loop0.body
    simp only [stop i (Slice.len s) (by omega),bind_ok,uncurry_apply_pair,steps]
    intro room
    rw [ByteArray.size_append,op_size] at room
    obtain ⟨w,w1,w2⟩ := put_rest strong _ out next rfl (by omega)
    obtain ⟨x,z,n,h1,h2,h3,h4,h5⟩ := finish w (by have := grown w2; omega)
    exact ⟨z,n,by simp only [w1,bind_ok,h1,h2],h3,h4,by rw [h5,w2]; simp only [ByteArray.append_assoc]⟩
  | b :: l, i, next, out, old, h => by
    obtain ⟨less,get,rest⟩ := index h
    have low := few b (List.mem_of_mem_drop (h ▸ List.mem_cons_self ..))
    have : (Slice.len s).val = s.val.length := by simp
    obtain ⟨j,j1,j2⟩ := advance i (Slice.len s) (by omega)
    have named : last s j.val = some b.name.val := by
      have : s.val[i.val]? = some b := by
        have := congrArg (·[0]?) h
        simpa using this
      simp [last,j1,this]
    rw [turn]
    unfold put_weak_binds_loop0.body
    simp only [j2,bind_ok,uncurry_apply_pair,steps]
    intro room
    rw [← List.append_assoc,written_append] at room ⊢
    have one (l) : written (.pointer b old :: l) = pointer b.seg.val b.seg_off.val old b.addend.val ++ written l := rfl
    rw [one,ByteArray.append_assoc,ByteArray.append_assoc] at room ⊢
    obtain ⟨n,w,n1,n2,n3⟩ := put_weak_name (out := out) (next := next) (strong := strong) h
      (by simp only [ByteArray.size_append] at room ⊢; omega)
    obtain ⟨z,z1,z2⟩ := put_pointer w b.seg b.seg_off old b.addend low
      (by have := grown n3; simp only [ByteArray.size_append] at *; omega)
    have go := loop_ok s strong few l j n z b.addend (by rw [j1]; exact rest)
    rw [named,n2] at go
    have go := Ends.after n3 (Ends.after z2 go) room
    simpa only [n1,get,z1,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] using go

/-- For any pointers in the first 16 segments, the writer appends `stream`. -/
theorem put_weak_binds {out : Buffer} {l : Slice WeakBind} {strong : Slice (Slice Std.U8)} (few : ∀ b ∈ l.val, b.seg.val ≤ 15) :
    Ends out (stream l.val (strong.val.map (·.val))) (bald_macho_opcodes.put_weak_binds out l strong) := by
  have go := fun w => loop_ok l strong few l.val 0#usize 0#usize w 0#i64 rfl
  simp only [show last l (0#usize).val = none by simp [last],show left strong (0#usize).val = strong.val.map (·.val) by simp [left],
    show (0#i64).val = 0 from rfl] at go
  have tag : bald_macho_types.BIND_OPCODE_SET_TYPE_IMM ||| bald_macho_types.BIND_TYPE_POINTER = 81#u8 := by
    simp only [bald_macho_types.BIND_OPCODE_SET_TYPE_IMM,bald_macho_types.BIND_TYPE_POINTER]; rfl
  have test : core.slice.Slice.is_empty l = ok (decide (l.val = [])) := by
    simp [core.slice.Slice.is_empty,Slice.length,List.length_eq_zero_iff]
  unfold bald_macho_opcodes.put_weak_binds stream
  simp only [test,bind_ok,tag,lift]
  by_cases none : l.val = []
  · simp only [none,decide_true,ite_true,bind_ok,ByteArray.empty_append] at go ⊢
    exact go out
  · simp only [none,decide_false,Bool.false_eq_true,ite_false]
    intro room
    obtain ⟨w,h1,h2⟩ := put out (b := 81#u8) 5 1 rfl (by simp only [ByteArray.size_append,op_size] at *; omega)
    simpa only [h1,bind_ok] using Ends.after h2 (go w) room

#print axioms precedes
#print axioms put_strong_before
#print axioms put_weak_name
#print axioms put_weak_binds

end MachoOpcodeWeak
