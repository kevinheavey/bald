import TargetBits

/-! GC's table of targets: each symbol that an edge refers to gets the section that its definition names.
Several files can look up one global, so a shared cache keeps the answers. Each answer that the cache gives
is assumed to be one that some lookup of the same global stored. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open ScanFrames (split round indexed next_)
open TargetBits
namespace TargetTable
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ] {D : Type}

/-- The word for a global, without the cache. -/
def word (find : targets.Definitions D) (files : Slice bald_input_types.ObjectFile) (d : D) (recorded : Slice Std.U32)
    (slot : Std.Usize) : Result GcTarget := do
  let definition ← find.definition d slot
  let o ← targets.defined_in files definition recorded slot
  match o with
  | none => ok GcTarget.UNRESOLVED
  | some s => GcTarget.resolved s

/-- What the ring holds for a symbol: its global, or no slot. -/
def Slot (find : targets.Definitions D) (d : D) (file : bald_input_types.FileId) (symbols : Nat) : Option Nat → Std.Usize → Prop
  | none,s => s = targets.NO_SLOT
  | some n,s => if n < symbols then ∃ (i : Std.Usize) (o : Option Std.Usize), i.val = n ∧ find.slot d file i = ok o ∧ s = o.getD targets.NO_SLOT
      else s = targets.NO_SLOT

theorem next_slot_exact (find : targets.Definitions D) {c c' : targets.Referenced} (file : bald_input_types.FileId)
    (symbols : Std.Usize) (d : D) (cache : targets.TargetCache) {s : Std.Usize} (inside : Inside c)
    (small : 64 * c.words.val.length ≤ Std.Usize.max) (run : targets.next_slot find c file symbols d cache = ok (s,c')) :
    c'.words = c.words ∧ Inside c' ∧ rest c' = (rest c).tail ∧ Slot find d file symbols.val (rest c).head? s := by
  unfold targets.next_slot at run
  obtain ⟨⟨o,c1⟩,next,run⟩ := split run
  obtain ⟨words,inside1,head,tail⟩ := next_exact inside small next
  rw [← head]
  cases o with
  | none =>
    simp only [uncurry,ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨words,inside1,tail,rfl⟩
  | some i =>
    simp only [uncurry,Option.map_some,Slot] at run ⊢
    by_cases here : i.val < symbols.val
    · simp only [UScalar.lt_equiv,here,ite_true] at run ⊢
      obtain ⟨o,found,run⟩ := split run
      cases o with
      | none =>
        simp only [ok.injEq,Prod.mk.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        exact ⟨words,inside1,tail,i,none,rfl,found,rfl⟩
      | some slot =>
        dsimp only at run
        obtain ⟨o2,-,run⟩ := split run
        obtain ⟨c2,same,run⟩ := split run
        obtain ⟨_,-,run⟩ := split run
        obtain ⟨_,-,run⟩ := split run
        simp only [ok.injEq,Prod.mk.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        have : c1 = c2 := by
          cases o2 with
          | none => exact ok_injective same
          | some w =>
            obtain ⟨_,-,same⟩ := split same
            exact ok_injective same
        subst this
        exact ⟨words,inside1,tail,i,some slot,rfl,found,rfl⟩
    · simp only [UScalar.lt_equiv,here,ite_false,ok.injEq,Prod.mk.injEq] at run ⊢
      obtain ⟨rfl,rfl⟩ := run
      exact ⟨words,inside1,tail,rfl⟩

/-- The rule of the cache. -/
def Honest (find : targets.Definitions D) (files : Slice bald_input_types.ObjectFile) (d : D) (recorded : Slice Std.U32)
    (cache : targets.TargetCache) : Prop :=
  ∀ slot w, targets.TargetCache.get cache slot = ok (some w) → word find files d recorded slot = ok w

/-- With such a cache a lookup is right, so what it stores keeps the rule. -/
theorem slot_target_exact (find : targets.Definitions D) (files : Slice bald_input_types.ObjectFile) (slot : Std.Usize) (d : D)
    (recorded : Slice Std.U32) (cache : targets.TargetCache) (honest : Honest find files d recorded cache) {w : GcTarget}
    (run : targets.slot_target find files slot d recorded cache = ok w) : word find files d recorded slot = ok w := by
  unfold targets.slot_target at run
  obtain ⟨o,got,run⟩ := split run
  cases o with
  | some t =>
    rw [← ok_injective run]
    exact honest slot t got
  | none =>
    dsimp only at run
    obtain ⟨definition,known,run⟩ := split run
    obtain ⟨o1,within,run⟩ := split run
    obtain ⟨t,target,run⟩ := split run
    obtain ⟨_,-,run⟩ := split run
    rw [← ok_injective run]
    simp only [word,known,within,bind_ok]
    exact target

private theorem stored {n : Std.Usize} {α : Type} {r r' : Std.Array α n} {i : Std.Usize} {x : α} (h : i.val < n.val)
    (run : Std.Array.update r i x = ok r') : r'.val = r.val.set i.val x := by
  obtain ⟨r1,go,is⟩ := Straight.result (Array.update_spec r i x (by simpa using h))
  rw [go] at run
  rw [← ok_injective run,is]
  simp

private theorem written {α : Type} {r r' : Slice α} {i : Std.Usize} {x : α} (h : i.val < r.val.length)
    (run : Slice.update r i x = ok r') : r'.val = r.val.set i.val x := by
  obtain ⟨r1,go,is⟩ := Straight.result (Slice.update_spec r i x (by simpa using h))
  rw [go] at run
  rw [← ok_injective run,is]
  simp

private theorem ahead : targets.AHEAD = 8#usize := by unfold targets.AHEAD; rfl

private theorem head_drop (l : List Nat) (k : Nat) : (l.drop k).head? = l[k]? := by
  rw [List.head?_eq_getElem?,List.getElem?_drop,Nat.add_zero]

/-- The first eight symbols go into the ring. -/
private theorem fill (find : targets.Definitions D) (d : D) (file : bald_input_types.FileId) (symbols : Std.Usize) (cache : targets.TargetCache)
    (words : Slice Std.U64) (small : 64 * words.val.length ≤ Std.Usize.max) (l : List Nat) :
    ∀ (n : Nat) (index : Std.Usize) (c : targets.Referenced) (ring ring' : Std.Array Std.Usize 8#usize) (i : Std.Usize) (b : Std.U64) (s : Slice Std.U64),
      8 - index.val = n → index.val ≤ 8 → c.words = words → Inside c → rest c = l.drop index.val →
      (∀ j, j < index.val → ∀ x, ring.val[j]? = some x → Slot find d file symbols.val l[j]? x) →
      targets.file_targets_loop0 find cache file d symbols c ring index = ok (s,i,b,ring') →
      s = words ∧ Inside ⟨words,i,b⟩ ∧ rest ⟨words,i,b⟩ = l.drop 8 ∧ ∀ j, j < 8 → ∀ x, ring'.val[j]? = some x → Slot find d file symbols.val l[j]? x
  | n,index,c,ring,ring',i,b,s,left,le,same,inside,after,held,run => by
    unfold targets.file_targets_loop0 at run
    have wide : 8 < Std.Usize.max := by scalar_tac
    by_cases more : index.val < 8
    · obtain ⟨up,plus,wrap,value⟩ := next_ index (by omega)
      rcases round run with ⟨⟨c2,r2,i2⟩,body,again⟩ | body
      all_goals
        simp only [targets.file_targets_loop0.body,ahead,UScalar.lt_equiv,show (8#usize : Std.Usize).val = 8 from rfl,more,ite_true] at body
        obtain ⟨⟨x,c1⟩,took,body⟩ := split body
        obtain ⟨words1,inside1,tail,slot⟩ := next_slot_exact find file symbols d cache inside (same ▸ small) took
        simp only [uncurry] at body
        obtain ⟨r1,put,body⟩ := split body
        simp only [plus,wrap,lift,bind_ok] at body
      · obtain ⟨rfl,both⟩ := Prod.mk.inj (ControlFlow.cont.inj (ok_injective body))
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj both
        have is := stored (by simpa using more) put
        refine fill find d file symbols cache words small l (n-1) up c1 r1 ring' i b s (by omega) (by omega) (words1.trans same) inside1
          (by rw [tail,after,List.tail_drop,value]) (fun j hj y hit => ?_) (by unfold targets.file_targets_loop0; exact again)
        rw [is,List.getElem?_set] at hit
        by_cases last : index.val = j
        · subst last
          simp only [ite_true] at hit
          split at hit
          · obtain rfl := Option.some.inj hit
            rw [after,head_drop] at slot
            exact slot
          · cases hit
        · simp only [last,ite_false] at hit
          exact held j (by omega) y hit
      · cases ok_injective body
    · have eight : index.val = 8 := by omega
      have body : targets.file_targets_loop0.body find cache file d symbols c ring index = ok (.done (c.words,c.index,c.bits,ring)) := by
        simp only [targets.file_targets_loop0.body,ahead,UScalar.lt_equiv,show (8#usize : Std.Usize).val = 8 from rfl,more,ite_false]
      rw [LoopRounds.last (by exact body)] at run
      simp only [ok.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl,rfl,rfl⟩ := run
      subst same
      exact ⟨rfl,inside,by rw [← eight]; exact after,fun j hj => held j (by omega)⟩
  termination_by n => n
  decreasing_by omega

/-- What the table holds for its row `k`, where it held `old` before. -/
def Row (find : targets.Definitions D) (files : Slice bald_input_types.ObjectFile) (d : D) (recorded : Slice Std.U32)
    (file : bald_input_types.FileId) (symbols : Nat) (l : List Nat) (old : Option GcTarget) (k : Nat) (new : Option GcTarget) : Prop :=
  ∃ s, Slot find d file symbols l[k]? s ∧
    if s = targets.NO_SLOT then new = old else ∃ w, new = some w ∧ word find files d recorded s = ok w

private theorem table (find : targets.Definitions D) (files : Slice bald_input_types.ObjectFile) (d : D) (recorded : Slice Std.U32)
    (file : bald_input_types.FileId) (symbols : Std.Usize) (cache : targets.TargetCache) (honest : Honest find files d recorded cache)
    (words : Slice Std.U64) (small : 64 * words.val.length ≤ Std.Usize.max) (l : List Nat) (out0 : List GcTarget) :
    ∀ (n : Nat) (index : Std.Usize) (out out' : Slice GcTarget) (i : Std.Usize) (b : Std.U64) (ring : Std.Array Std.Usize 8#usize),
      out.val.length - index.val = n → index.val ≤ out.val.length → out.val.length = out0.length →
      Inside ⟨words,i,b⟩ → rest ⟨words,i,b⟩ = l.drop (index.val + 8) →
      (∀ j, j < 8 → ∀ x, ring.val[(index.val + j) % 8]? = some x → Slot find d file symbols.val l[index.val + j]? x) →
      (∀ k, k < index.val → Row find files d recorded file symbols.val l out0[k]? k out.val[k]?) →
      (∀ k, index.val ≤ k → out.val[k]? = out0[k]?) →
      targets.file_targets_loop1 find cache files file d recorded out symbols words i b ring index = ok out' →
      out'.val.length = out0.length ∧ ∀ k, k < out0.length → Row find files d recorded file symbols.val l out0[k]? k out'.val[k]?
  | n,index,out,out',i,b,ring,left,le,length,inside,after,held,done_,todo,run => by
    unfold targets.file_targets_loop1 at run
    have limit : out.val.length ≤ Std.Usize.max := out.property
    have size : (Slice.len out).val = out.val.length := by simp
    have full : ring.val.length = 8 := ring.property
    by_cases more : index.val < out.val.length
    · obtain ⟨up,plus,wrap,value⟩ := next_ index (by omega)
      obtain ⟨p,mod_,pv⟩ : ∃ p, index % 8#usize = ok p ∧ p.val = index.val % 8 := by
        obtain ⟨p,go,is⟩ := Straight.result (UScalar.rem_spec index (y := 8#usize) (by simp))
        exact ⟨p,go,by simpa using is⟩
      have at_ : p.val < 8 := by omega
      rcases round run with ⟨⟨o2,s2,i2,b2,r2,n2⟩,body,again⟩ | body
      all_goals
        simp only [targets.file_targets_loop1.body,ahead,UScalar.lt_equiv,size,more,ite_true,mod_,bind_ok] at body
        obtain ⟨slot,load,body⟩ := split body
        obtain ⟨⟨x,c1⟩,took,body⟩ := split body
        obtain ⟨words1,inside1,tail,fresh⟩ := next_slot_exact find file symbols d cache inside small took
        simp only [uncurry] at body
        obtain ⟨r1,put,body⟩ := split body
        obtain ⟨o1,change,body⟩ := split body
        simp only [plus,wrap,lift,bind_ok] at body
      · have both := ControlFlow.cont.inj (ok_injective body)
        simp only [Prod.mk.injEq] at both
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := both
        have is := stored (by simpa using at_) put
        have old : ring.val[index.val % 8]? = some slot := by
          rw [← pv]
          have inside : p.val < ring.val.length := by omega
          obtain ⟨y,go,is⟩ := Straight.result (Array.index_usize_spec ring p (by simpa using at_))
          rw [go] at load
          rw [← ok_injective load,is,List.getElem?_eq_getElem inside]
        have mine := held 0 (by omega) slot (by simpa using old)
        rw [Nat.add_zero] at mine
        have next : o1.val.length = out0.length ∧ Row find files d recorded file symbols.val l out0[index.val]? index.val o1.val[index.val]? ∧
            ∀ k, k ≠ index.val → o1.val[k]? = out.val[k]? := by
          by_cases none_ : slot = targets.NO_SLOT
          · have same : out = o1 := by simpa [none_] using change
            subst same
            exact ⟨length,⟨slot,mine,by simp only [none_,ite_true]; exact todo _ le_rfl⟩,fun _ _ => rfl⟩
          · have other : (slot != targets.NO_SLOT) = true := bne_iff_ne.mpr none_
            simp only [other,ite_true] at change
            obtain ⟨w,found,change⟩ := split change
            have is := written more change
            refine ⟨by rw [is,List.length_set]; exact length,⟨slot,mine,?_⟩,fun k hk => by rw [is,List.getElem?_set_ne (Ne.symm hk)]⟩
            simp only [none_,ite_false]
            exact ⟨w,by rw [is,List.getElem?_set_self more],slot_target_exact find files slot d recorded cache honest found⟩
        obtain ⟨length1,row,others⟩ := next
        have same_ : c1 = ⟨words,c1.index,c1.bits⟩ := by
          obtain ⟨w,_,_⟩ := c1
          exact congrArg (targets.Referenced.mk · _ _) words1
        rw [words1] at again
        refine table find files d recorded file symbols cache honest words small l out0 (n-1) up o1 out' c1.index c1.bits r1
          (by omega) (by omega) length1 (same_ ▸ inside1) (same_ ▸ tail.trans (by rw [after,List.tail_drop,value]))
          (fun j hj y hit => ?_) (fun k hk => ?_) (fun k hk => ?_) (by unfold targets.file_targets_loop1; exact again)
        · rw [is,pv,value,List.getElem?_set] at hit
          by_cases last : j = 7
          · subst last
            have : index.val % 8 = (index.val + 1 + 7) % 8 := by omega
            simp only [this,ite_true] at hit
            split at hit
            · obtain rfl := Option.some.inj hit
              rw [after,head_drop] at fresh
              rw [value,show index.val + 1 + 7 = index.val + 8 by omega]
              exact fresh
            · cases hit
          · have : ¬ index.val % 8 = (index.val + 1 + j) % 8 := by omega
            simp only [this,ite_false] at hit
            have := held (j+1) (by omega) y (by rw [show index.val + (j+1) = index.val + 1 + j by omega]; exact hit)
            rw [value,show index.val + 1 + j = index.val + (j+1) by omega]
            exact this
        · by_cases last : k = index.val
          · subst last; exact row
          · rw [others k last]; exact done_ k (by omega)
        · rw [others k (by omega)]; exact todo k (by omega)
      · cases ok_injective body
    · have body : targets.file_targets_loop1.body find cache files file d recorded symbols out words i b ring index = ok (.done out) := by
        simp only [targets.file_targets_loop1.body,UScalar.lt_equiv,size,more,ite_false]
      rw [LoopRounds.last (by exact body)] at run
      obtain rfl := ok_injective run
      exact ⟨length,fun k hk => done_ k (by omega)⟩
  termination_by n => n
  decreasing_by omega

/-- Row `k` of the table is for the symbol number `k` among those that edges refer to. It holds the section
that the definition of this symbol names. A symbol without a global keeps the empty row. -/
theorem targets_exact (find : targets.Definitions D) (files : Slice bald_input_types.ObjectFile) (d : D) (recorded : Slice Std.U32)
    (file : bald_input_types.FileId) (words : Slice Std.U64) (cache : targets.TargetCache) (honest : Honest find files d recorded cache)
    (small : 64 * words.val.length ≤ Std.Usize.max) {out out' : Slice GcTarget}
    (run : targets.file_targets find files file words d recorded cache out = ok out') :
    ∃ obj, files.val[file.val]? = some obj ∧ out'.val.length = out.val.length ∧
      ∀ k, k < out.val.length → Row find files d recorded file obj.symbols.val.length
        ((List.range (64 * words.val.length)).filter (DenseRank.bit words.val)) out.val[k]? k out'.val[k]? := by
  unfold targets.file_targets at run
  simp only [bald_input_types.FileId.index,bind_ok] at run
  obtain ⟨obj,load,run⟩ := split run
  obtain ⟨c,new_,words_,inside,all⟩ := new_exact words
  rw [new_,bind_ok] at run
  obtain ⟨⟨s,i,b,ring⟩,first,last⟩ := split run
  have size : (Slice.len obj.symbols).val = obj.symbols.val.length := by simp
  obtain ⟨rfl,inside1,after,held⟩ := fill find d file _ cache words small (rows 0 words.val) _ 0#usize c _ ring i b s rfl (by simp) words_ inside
    (by simpa using all) (fun j hj => by simp at hj) first
  have := table find files d recorded file _ cache honest s small (rows 0 s.val) out.val _ 0#usize out out' i b ring rfl (by simp) rfl inside1
    (by simpa using after) (fun j hj x hit => by
      simp only [show (0#usize : Std.Usize).val = 0 from rfl,Nat.zero_add,Nat.mod_eq_of_lt hj] at hit ⊢
      exact held j hj x hit) (fun k hk => by simp at hk) (fun _ _ => rfl) last
  rw [bits_exact,size] at this
  exact ⟨obj,by simpa using indexed load,this⟩

#print axioms next_slot_exact
#print axioms slot_target_exact
#print axioms targets_exact
end TargetTable
