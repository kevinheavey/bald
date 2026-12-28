import DsoAcceptSymbol
import DsoAcceptTable
import DsoLibrary

set_option linter.unusedSimpArgs false

/-! Bald accepts all symbols of a tidy library, and makes the list of their names. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic
open bald_dso_definitions bald_dso_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The calls outside of the translation that the scan of a symbol table needs. -/
structure ScanCalls (σ : Type) [Foreign σ] [Calls σ] : Prop extends SymbolCalls σ where
  /-- The length of a range. -/
  length : ∀ r : core.ops.range.Range Std.Usize, ∃ n, core.iter.traits.exact_size.ExactSizeIterator.len.default (σ := σ)
    core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize r = ok n ∧ n.val = r.end.val - r.start.val
  /-- Rayon can say how many workers it has. -/
  workers : ∃ b, several_workers (σ := σ) = ok b
  /-- The runs of names can be joined, if each versioned name can be spelt and each run has a symbol for each key. A library below 4 GiB has at most
  this many names, two for each symbol. -/
  joins : ∀ {T : Type} (f : core.ops.function.Fn T (Std.Usize × Std.Usize × Std.Usize) (Slice Std.U8)) par
    (runs : alloc.vec.Vec (alloc.vec.Vec (Slice Std.U8) × alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))) spell,
    (∀ (r : Std.Usize) (h : r.val < runs.val.length), ∀ v ∈ runs.val[r.val].2.2.val, ∃ k, f.call spell (r,v.1,v.2.1) = ok k) →
    (∀ r ∈ runs.val, r.2.1.val.length = r.1.val.length) →
    (runs.val.map (·.1.val.length)).sum + (runs.val.map (·.2.2.val.length)).sum ≤ 2^29 →
    ∃ out, join_runs (σ := σ) (Shared0T.Insts.CoreMarkerCopy (Slice Std.U8)) f par runs spell = ok out
  /-- There is room for the records of all symbols, and for the ranges that the loader protects. -/
  room : ∀ st (n : Std.Usize), n.val ≤ 2^28 → ∃ r, records.Records.new (σ := σ) DsoSym.Insts.CoreMarkerCopy st n = ok r
  base : ∀ r, ∃ n, records.Records.base (σ := σ) DsoSym.Insts.CoreMarkerCopy r = ok n
  copied : ∀ st s, ∃ r, bald_input_storage.LinkStorage.copy_slice (σ := σ) (BuiltinCopy (Std.U64 × Std.U64)) st s = ok r
  cell : ∃ c, cell.MapCell.new (σ := σ) = ok c
  /-- A map can be walked to its end. -/
  values : ∀ m : bald_dso_definitions.Map, ∃ it xs, std.collections.hash.map.HashMap.values (σ := σ) m = ok it ∧
    (std.collections.hash.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV (σ := σ) (Slice Std.U8) DsoSym).Yields it xs

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem new_gives {n : Std.Usize} (total bytes : Std.Usize) (versioned : Bool) (few : n.val ≤ 2^28) (wide : 2^63 ≤ Std.Usize.max) :
    ∃ k p, KeyListBuilder.for_run n total bytes versioned = ok k ∧ DynsymPart.new k = ok p ∧ p.Within 0 ∧ p.verneed_names = none := by
  let versions := if versioned then n else 0#usize
  have picked : (if versioned then ok n else ok 0#usize) = ok versions := by cases versioned <;> rfl
  have bound : versions.val ≤ 2^28 := by unfold versions; split <;> first | exact few | simp
  obtain ⟨both,add,add',_⟩ := Straight.plusSize n versions (by omega)
  have entries : (if n = total then ok both else ok n) = ok (if n = total then both else n) := by split <;> rfl
  obtain ⟨mean,div,_⟩ := UScalar.div_spec bytes (y := core.cmp.impls.OrdUsize.max total 1#usize) (by
    unfold core.cmp.impls.OrdUsize.max
    split <;> scalar_tac)
  have large : 20 < UScalarTy.Usize.numBits := by
    change 20 < System.Platform.numBits
    rcases System.Platform.numBits_eq with h|h <;> omega
  let limit := Std.Usize.wrapping_shl 1#usize (IScalar.hcast .U32 20#i32)
  have shift : 1#usize <<< 20#i32 = ok limit := by
    rw [Straight.shl 1#usize 20#i32 ⟨by decide, large⟩]
    refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (1#usize : Std.Usize).bv.shiftLeft ?_))
    exact (Nat.mod_eq_of_lt large).symm
  let count := core.cmp.impls.OrdUsize.min versions limit
  have small : count.val ≤ 2^28 := by
    unfold count core.cmp.impls.OrdUsize.min
    split <;> scalar_tac
  obtain ⟨_,a,a',_⟩ := Straight.timesSize count 64#usize (by show _ * 64 ≤ _; omega)
  obtain ⟨_,b,b',_⟩ := Straight.timesSize count 128#usize (by show _ * 128 ≤ _; omega)
  obtain ⟨_,c,c',_⟩ := Straight.timesSize count 256#usize (by show _ * 256 ≤ _; omega)
  unfold count limit at a a' b b' c c'
  unfold DynsymPart.new KeyListBuilder.for_run
  simp only [picked,add,add',entries,lift,Std.bind_ok,div,shift]
  split_ifs <;> simp only [Std.bind_ok,lift,limit,a,a',b,b',c,c']
  all_goals exact ⟨_,_,rfl,rfl,⟨by simp [alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity],
    by simp [alloc.vec.Vec.with_capacity],by simp,by simp,by simp⟩,rfl⟩

/-- The scan of a run of symbols, if each can be read. -/
theorem scan_accepts (host : Host σ) (joins : Joins σ) (calls : ScanCalls σ) {d : Dynsyms (σ := σ)} (gnu : d.library.lld = false)
    (needs : ∃ names, parse_verneed (σ := σ) d.library.data d.library.sections = ok names) (short : d.strtab.val.length < 2^32)
    (wide : 2^63 ≤ Std.Usize.max) {range : core.ops.range.Range Std.Usize} (inside : range.end.val ≤ d.syms.val.length) (few : d.syms.val.length < 2^28)
    (read : ∀ i (h : i < d.syms.val.length), 1 ≤ i → Readable d i d.syms.val[i]) (start : range.start.val < range.end.val → 1 ≤ range.start.val) :
    ∃ part, scan range d = ok (.Ok part) ∧ part.Within (range.end.val - range.start.val) := by
  have looped := loop_gives (body := fun (x : core.ops.range.Range Std.Usize × DynsymPart) => scan_into_loop.body Dynsyms.Insts.Bald_dynamicReadSymbol d x.1 x.2)
    (fun x => x.1.end = range.end ∧ range.start.val ≤ x.1.start.val ∧ (x.1.start.val ≤ range.end.val ∨ x.1.start.val = range.start.val) ∧
      x.2.Within (x.1.start.val - range.start.val) ∧ Kept d x.2)
    (fun x => x.1.end.val - x.1.start.val) (fun u => u.1 = .Ok () ∧ u.2.Within (range.end.val - range.start.val)) (by
      rintro ⟨⟨a,z⟩,p⟩ ⟨ends,low,high,within,kept⟩
      dsimp only at ends low high within kept ⊢
      subst ends
      unfold scan_into_loop.body
      simp only [again]
      by_cases more : a.val < range.end.val
      · obtain ⟨n,isN,go⟩ := LoopRounds.number a range.end more
        have here : a.val < d.syms.val.length := by omega
        have start := start (by omega)
        obtain ⟨y,at_,y_⟩ := Straight.result (Slice.index_usize_spec d.syms a here)
        have y_ : y = d.syms.val[a.val] := y_
        obtain ⟨p',run,within',kept'⟩ := symbol_accepts host joins calls.toSymbolCalls gnu needs short (y_ ▸ read a.val here (by omega)) kept within (by omega) wide
        have reads : Dynsyms.Insts.Bald_dynamicReadSymbol.read d a p = ok (.Ok (),p') := by
          unfold Dynsyms.Insts.Bald_dynamicReadSymbol.read
          simp only [again,at_,Std.bind_ok,run]
        simp only [go,Std.bind_ok,uncurry,reads,core.result.Result.Insts.CoreOpsTry.branch]
        refine ⟨_,rfl,?_⟩
        dsimp only
        exact ⟨⟨rfl,by omega,.inl (by omega),within'.more (by omega),kept'⟩,by omega⟩
      · simp only [LoopRounds.noNumber a range.end more,Std.bind_ok,uncurry]
        exact ⟨_,rfl,rfl,within.more (by omega)⟩)
  obtain ⟨n,size,n_⟩ := calls.length range
  have n_ : n.val ≤ 2^28 := by omega
  obtain ⟨v,flags⟩ : ∃ v : Bool, (if core.option.Option.is_some d.library.versym then do
      let b ← core.slice.Slice.is_empty d.library.versions
      ok (¬ b)
    else ok false) = ok v := by split <;> simp [core.slice.Slice.is_empty, Classical.em]
  obtain ⟨k,p,built,made,within,none_⟩ := new_gives (core.num.Usize.saturating_sub (Slice.len d.syms) 1#usize)
    (Slice.len d.strtab) v n_ wide
  obtain ⟨⟨r,p'⟩,run,rfl,within'⟩ := looped (range,p) ⟨rfl,Nat.le_refl _,.inr rfl,by simpa using within,.inl none_⟩
  refine ⟨p',?_,within'⟩
  unfold scan scan_into scan_into_loop
  simp only [again,flags,lift,size,Std.bind_ok,built,made,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem extend_gives {α : Type} (v w : alloc.vec.Vec α) (room : v.val.length + w.val.length ≤ Std.Usize.max) :
    ∃ u, alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorVec α) v w = ok u ∧ u.val = v.val ++ w.val := by
  have run := alloc.vec.Vec.extend_run (core.iter.traits.iterator.Iterator.Yields.ofVec w) v (by simpa using room)
  refine ⟨alloc.vec.Vec.from (v.val ++ w.val) (by simpa using room),?_,alloc.vec.Vec.from_val _ _⟩
  unfold alloc.vec.Vec.extend
  exact (Straight.pass rfl _).trans run

theorem pops {α : Type} (it : alloc.vec.into_iter.IntoIter α) : ∃ o it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (o,it') ∧
    ((o = none ∧ alloc.vec.Vec.val it = []) ∨ ∃ x, o = some x ∧ alloc.vec.Vec.val it = x :: alloc.vec.Vec.val it') := by
  have gives : ∃ r, alloc.vec.into_iter.IteratorIntoIter.next it = ok r := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split <;> exact ⟨_,rfl⟩
  obtain ⟨⟨o,it'⟩,run⟩ := gives
  exact ⟨o,it',run,popped run⟩

/-- The parts of a scan put together so far. -/
structure DynsymPart.Joined (p : DynsymPart) (n k : Nat) : Prop where
  refs : p.refs.val.length ≤ n
  undefs : p.strong_undefs.val.length ≤ n
  later : p.keys.later.val.length ≤ k
  names : (p.keys.runs.map (·.keys.val.length)).sum + (p.keys.runs.map (·.versioned.val.length)).sum ≤ 2*n

theorem DynsymPart.Joined.more {p : DynsymPart} {n k n' k' : Nat} (h : p.Joined n k) (a : n ≤ n') (b : k ≤ k') : p.Joined n' k' :=
  ⟨Nat.le_trans h.refs a,Nat.le_trans h.undefs a,Nat.le_trans h.later b,Nat.le_trans h.names (by omega)⟩

theorem DynsymPart.Within.joined {p : DynsymPart} {n : Nat} (h : p.Within n) : p.Joined n 0 := by
  refine ⟨h.refs,h.undefs,by rw [h.later]; exact Nat.le_refl _,?_⟩
  have a := h.keys
  have b := h.versioned
  unfold KeyListBuilder.runs
  rw [h.later]
  show p.keys.keys.val.length + 0 + (p.keys.versioned.val.length + 0) ≤ _
  omega

theorem part_append_gives {p q : DynsymPart} {n m k : Nat} (a : p.Joined n k) (b : q.Within m) (few : n + m ≤ 2^28) (runs : k < 2^28) (wide : 2^63 ≤ Std.Usize.max) :
    ∃ r, p.append q = ok r ∧ r.Joined (n+m) (k+1) := by
  have a1 := a.refs
  have a2 := a.undefs
  have a3 := a.later
  have b1 := b.refs
  have b2 := b.undefs
  obtain ⟨v,push,v_⟩ := push_gives p.keys.later (KeyListBuilder.mk q.keys.keys q.keys.symbols q.keys.versioned q.keys.bytes (alloc.vec.Vec.new _) q.keys.pairs) (by omega)
  obtain ⟨u,extend0,u_⟩ := extend_gives v q.keys.later (by rw [b.later]; simp)
  have take : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault KeyListBuilder) q.keys.later = ok (q.keys.later,alloc.vec.Vec.new _) := by
    unfold core.mem.take; exact Straight.pass rfl _
  have keys : p.keys.append q.keys = ok (KeyListBuilder.mk p.keys.keys p.keys.symbols p.keys.versioned p.keys.bytes u p.keys.pairs) := by
    unfold KeyListBuilder.append
    simp only [take,Std.bind_ok,uncurry,push,extend0]
  obtain ⟨w1,extend1,w1_⟩ := extend_gives p.refs q.refs (by omega)
  obtain ⟨w2,extend2,w2_⟩ := extend_gives p.strong_undefs q.strong_undefs (by omega)
  refine ⟨_,by unfold DynsymPart.append; simp only [again,keys,Std.bind_ok,extend1,extend2]; rfl,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · show w1.val.length ≤ _; rw [w1_,List.length_append]; omega
  · show w2.val.length ≤ _; rw [w2_,List.length_append]; omega
  · show u.val.length ≤ _; rw [u_,b.later,List.append_nil]; omega
  · have both := (append_ok keys).2
    have one := a.names
    have two := b.joined.names
    rw [show KeyListBuilder.runs _ = _ from both,List.map_append,List.map_append,List.sum_append,List.sum_append]
    omega

/-- All parts can be joined. -/
theorem joined_accepts {parts : alloc.vec.Vec (core.result.Result DynsymPart anyhow.Error)} {sizes : List Nat} (wide : 2^63 ≤ Std.Usize.max)
    (each : List.Forall₂ (fun p n => ∃ part, p = .Ok part ∧ DynsymPart.Within part n) parts.val sizes) (few : sizes.sum ≤ 2^28) (runs : sizes.length ≤ 2^28) :
    ∃ whole, joined parts = ok (.Ok whole) ∧ whole.Joined (2^28) (2^28) := by
  obtain ⟨it,start,it_⟩ : ∃ it : alloc.vec.into_iter.IntoIter (core.result.Result DynsymPart anyhow.Error),
    alloc.vec.IntoIteratorVec.into_iter parts = ok it ∧ alloc.vec.Vec.val it = parts.val := ⟨parts,rfl,rfl⟩
  obtain ⟨o,rest,next,cases_⟩ := pops it
  rw [it_] at cases_
  unfold joined
  simp only [again,start,Std.bind_ok]
  rcases cases_ with ⟨rfl,_⟩ | ⟨x,rfl,is⟩
  · obtain ⟨k,p,built,made,within,_⟩ := new_gives (n := 0#usize) 0#usize 0#usize true (by simp) wide
    simp only [next,Std.bind_ok,uncurry,KeyListBuilder.with_capacity,built,made]
    exact ⟨_,rfl,within.joined.more (by omega) (by omega)⟩
  rw [is] at each
  cases each with | @cons _ n _ sizes here others => ?_
  obtain ⟨first,rfl,within⟩ := here
  rw [List.sum_cons] at few
  rw [List.length_cons] at runs
  simp only [next,Std.bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  unfold joined_loop
  suffices gives : Gives _ (fun u => ∃ whole, u = core.result.Result.Ok whole ∧ DynsymPart.Joined whole (2^28) (2^28)) by
    obtain ⟨_,run,whole,rfl,j⟩ := gives
    exact ⟨whole,run,j⟩
  refine loop_gives (fun x : alloc.vec.into_iter.IntoIter (core.result.Result DynsymPart anyhow.Error) × alloc.vec.Vec (Slice Std.U8) ×
        alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32) × alloc.vec.Vec Std.U8 × alloc.vec.Vec KeyListBuilder × Bool × alloc.vec.Vec DsoRef ×
        alloc.vec.Vec (Slice Std.U8 × Option NeededVersion) × Option (alloc.vec.Vec (Option NeededVersion)) × Bool × Bool × Bool × Bool × Bool =>
      let ⟨it,keys,symbols,versions,bytes,queued,paired,refs,strong,needs,a,c,e,f,g⟩ := x
      ∃ n k sizes, List.Forall₂ (fun p n => ∃ part, p = .Ok part ∧ DynsymPart.Within part n) (alloc.vec.Vec.val it) sizes ∧
        n + sizes.sum ≤ 2^28 ∧ k + sizes.length < 2^28 ∧
        DynsymPart.Joined ⟨⟨keys,symbols,versions,bytes,queued,paired⟩,refs,strong,needs,a,c,e,f,g⟩ n k)
    (fun x => (alloc.vec.Vec.val x.1).length) _ ?_ _
    ⟨n,0,sizes,others,few,by omega,by rw [again]; exact within.joined⟩
  rintro ⟨it,v,v1,v2,v3,v4,paired,v5,v6,o,b,b1,b2,b3,b4⟩ ⟨n,k,sizes,each,few,runs,have_⟩
  dsimp only at each have_ ⊢
  obtain ⟨o,rest,next,cases_⟩ := pops it
  unfold joined_loop.body
  simp only [again]
  rcases cases_ with ⟨rfl,_⟩ | ⟨x,rfl,is⟩
  · simp only [next,Std.bind_ok,uncurry]
    exact .value ⟨_,rfl,have_.more (by omega) (by omega)⟩
  · rw [is] at each
    cases each with | @cons _ m _ sizes here others => ?_
    obtain ⟨part,rfl,within⟩ := here
    rw [List.sum_cons] at few
    rw [List.length_cons] at runs
    obtain ⟨r,append,joined_⟩ := part_append_gives have_ within (by omega) (by omega) wide
    simp only [next,Std.bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,append]
    refine ⟨_,rfl,?_⟩
    dsimp only
    refine ⟨⟨n+m,k+1,sizes,others,by omega,by omega,?_⟩,by rw [is]; simp⟩
    rw [again]; exact joined_

theorem each_gives {α β : Type} {f : α → Result β} : ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, f x = ok y) → ∃ ys, bald_par.each f xs = ok ys ∧ ys.length = xs.length
  | [], _ => ⟨[],rfl,rfl⟩
  | x :: xs, h => by
    obtain ⟨y,one⟩ := h x List.mem_cons_self
    obtain ⟨ys,rest,len⟩ := each_gives (f := f) (xs := xs) fun z mem => h z (List.mem_cons_of_mem _ mem)
    exact ⟨y :: ys,by unfold bald_par.each; simp only [one,rest,Std.bind_ok],by simp [len]⟩

open RangeSteps in
theorem offsets_few {step len a : Nat} {xs : List Std.Usize} (h : Offsets step len a xs) (pos : 0 < step) : xs.length ≤ len - a ∧ ∀ x ∈ xs, a ≤ x.val := by
  induction h with
  | nil done => exact ⟨Nat.zero_le _,by simp⟩
  | cons x rest more tail ih =>
    refine ⟨by rw [List.length_cons]; omega,fun y mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_refl _
    · have := ih.2 y mem; omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
open RangeSteps core.iter.traits.iterator core.iter.adapters in
/-- The scans of all runs return if each does. -/
theorem in_runs_gives {T F : Type} (f : core.ops.function.Fn F (core.ops.range.Range Std.Usize) T) (par : bald_par.Par) {count : Std.Usize} (state : F)
    (workers : ∃ b, several_workers (σ := σ) = ok b) (small : count.val < 2^28) (wide : 2^63 ≤ Std.Usize.max)
    (scans : ∀ r : core.ops.range.Range Std.Usize, 1 ≤ r.start.val → r.end.val ≤ count.val → ∃ t, f.call state r = ok t) :
    ∃ v, in_runs (σ := σ) f par count state = ok v ∧ v.val.length ≤ count.val + 1 := by
  obtain ⟨t,one⟩ := scans ⟨1#usize,count⟩ (Nat.le_refl 1) (Nat.le_refl _)
  have alone : ∃ v, (do
      let t ← f.call state ⟨1#usize,count⟩
      let y ← lift (Std.Array.to_slice (Array.make 1#usize [ t ] : Array T 1#usize))
      ok (alloc.slice.Slice.into_vec y)) = ok v ∧ v.val.length ≤ count.val + 1 := by
    refine ⟨_,by simp only [one,lift,Std.bind_ok]; rfl,?_⟩
    have : (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [ t ] : Array T 1#usize))).val = [t] := Slice.from_val _ _
    rw [this]; simp
  have isRun : in_runs.RUN.val = 4096 := by unfold in_runs.RUN; rfl
  obtain ⟨least,two,two',least_⟩ := Straight.timesSize 2#usize in_runs.RUN (by rw [isRun]; show 2 * 4096 ≤ _; omega)
  obtain ⟨b,several⟩ := workers
  unfold in_runs
  simp only [two,two',lift,Std.bind_ok,several]
  by_cases big : count ≥ least
  swap
  · rw [ite_eq_right big]; simpa only [lift,Std.bind_ok] using alone
  rw [ite_eq_left big]
  cases b with
  | false => rw [ite_eq_right (by decide)]; simpa only [lift,Std.bind_ok] using alone
  | true =>
    rw [ite_eq_left rfl]
    have least_ : least.val = 8192 := by rw [least_,isRun]; rfl
    have big : 8192 ≤ count.val := by rw [← least_]; exact big
    obtain ⟨xs,starts,offsets⟩ := stepped in_runs.RUN 1#usize count (by omega) (by show 1 ≤ _; omega)
    obtain ⟨len,from_⟩ := offsets_few offsets (by omega)
    have step : Iterator.step_by.trait_default (IteratorRange core.iter.range.StepUsize) ⟨1#usize,count⟩ in_runs.RUN = ok ⟨⟨1#usize,count⟩,in_runs.RUN⟩ := by
      show Iterator.step_by.default _ _ = _
      rw [Iterator.step_by.default,ite_eq_right (by omega)]
    let piece (x : Std.Usize) : core.ops.range.Range Std.Usize :=
      ⟨x,core.cmp.impls.OrdUsize.min (Std.Usize.wrapping_add x in_runs.RUN) count⟩
    have ends (x : Std.Usize) (more : x.val < count.val) : (piece x).end.val = min (x.val + in_runs.RUN.val) count.val := by
      obtain ⟨n,_,add2,isN⟩ := Straight.plusSize x in_runs.RUN (by omega)
      show (core.cmp.impls.OrdUsize.min _ count).val = _
      rw [add2,← isN]
      unfold core.cmp.impls.OrdUsize.min
      split <;> scalar_tac
    have pieces := starts.map (in_runs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeRangeUsize f) count piece fun x mem => by
      have := RangeSteps.below offsets x mem
      obtain ⟨n,add1,add2,_⟩ := Straight.plusSize x in_runs.RUN (by omega)
      show in_runs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeRangeUsize.call_mut f count x = _
      unfold in_runs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeRangeUsize.call_mut
      dsimp only [piece]
      first
        | exact (Straight.pass (add1.trans (congrArg ok add2.symm)) _).trans (Straight.pass rfl _)
        | exact (Straight.pass rfl _).trans (Straight.pass rfl _)
    have len_ : (1#usize : Std.Usize).val = 1 := rfl
    rw [len_] at len from_
    obtain ⟨runs,gather,runs_⟩ := pieces.collect (by rw [List.length_map]; omega)
    obtain ⟨ys,all,ys_⟩ := each_gives (f := f.call state) (xs := xs.map piece) (fun r mem => by
      obtain ⟨x,at_,rfl⟩ := List.mem_map.mp mem
      exact scans _ (from_ x at_) (by rw [ends x (RangeSteps.below offsets x at_)]; exact Nat.min_le_right _ _))
    rw [List.length_map] at ys_
    obtain ⟨v,collect,v_⟩ := ParLaws.collect_ok (ParLaws.gives_map f state (ParLaws.gives_vec par runs) (by rw [runs_]; exact all)) (by omega)
    refine ⟨v,?_,by rw [v_]; omega⟩
    simp only [step,Std.bind_ok]
    refine (Straight.pass rfl _).trans ?_
    refine (Straight.pass gather _).trans ?_
    refine (Straight.pass rfl _).trans ?_
    refine (Straight.pass rfl _).trans ?_
    exact collect

theorem finish_loop_gives (joins : Joins σ) (calls : ScanCalls σ) (runs : alloc.vec.Vec KeyListBuilder) (storage) (sound : ∀ r ∈ runs.val, r.Sound) (few : runs.val.length ≤ 2^29) (wide : 2^63 ≤ Std.Usize.max) :
    ∃ out, KeyListBuilder.finish_loop (σ := σ) runs storage (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) = ok out := by
  have looped := loop_gives (body := fun (x : alloc.vec.into_iter.IntoIter KeyListBuilder × _ × alloc.vec.Vec (Slice Std.U8)) =>
      KeyListBuilder.finish_loop.body (σ := σ) storage x.1 x.2.1 x.2.2)
    (fun x => x.2.1.val.length + (alloc.vec.Vec.val x.1).length ≤ 2^29 ∧ x.2.2.val.length + (alloc.vec.Vec.val x.1).length ≤ 2^29 ∧
      ∀ r ∈ alloc.vec.Vec.val x.1, r.Sound)
    (fun x => (alloc.vec.Vec.val x.1).length) (fun _ => True) (by
      rintro ⟨it,l,b⟩ ⟨a1,a2,good⟩
      dsimp only at a1 a2 ⊢
      obtain ⟨o,rest,next,cases_⟩ := pops it
      unfold KeyListBuilder.finish_loop.body
      rcases cases_ with ⟨rfl,_⟩ | ⟨x,rfl,is⟩
      · simp only [next,Std.bind_ok,uncurry]; exact .value trivial
      · rw [is,List.length_cons] at a1 a2
        obtain ⟨so,owner⟩ := calls.owner storage
        obtain ⟨l1,one,l1_⟩ := push_gives l (x.keys,x.symbols,x.versioned) (by omega)
        obtain ⟨b1,two,b1_⟩ := push_gives b (alloc.vec.Vec.deref x.bytes) (by omega)
        rw [is,List.forall_mem_cons] at good
        simp only [next,Std.bind_ok,uncurry,place_ok joins good.1 owner,KeyListBuilder.parts,one,two]
        refine ⟨_,rfl,?_⟩
        dsimp only
        exact ⟨⟨by omega,by omega,good.2⟩,by rw [is]; simp⟩)
    (runs,alloc.vec.Vec.new _,alloc.vec.Vec.new _) ⟨by simpa using few,by simpa using few,sound⟩
  obtain ⟨out,run,_⟩ := looped
  exact ⟨out,run⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem finish_gives (joins : Joins σ) (calls : ScanCalls σ) {b : KeyListBuilder} (par storage) (few : b.later.val.length ≤ 2^28)
    (names : (b.runs.map (·.keys.val.length)).sum + (b.runs.map (·.versioned.val.length)).sum ≤ 2^29) (sound : ∀ r ∈ b.runs, r.Sound) (wide : 2^63 ≤ Std.Usize.max) : ∃ l, b.finish (σ := σ) par storage = ok l := by
  have take : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault KeyListBuilder) b.later = ok (b.later,alloc.vec.Vec.new _) := by
    unfold core.mem.take; exact Straight.pass rfl _
  have chain : core.iter.traits.iterator.Iterator.chain.default (core.iter.traits.iterator.IteratorOnce KeyListBuilder)
      (core.iter.traits.collect.IntoIteratorVec KeyListBuilder) ⟨some b.alone⟩ b.later = ok ⟨some ⟨some b.alone⟩,b.later⟩ := Straight.pass rfl _
  have size : b.runs.length = b.later.val.length + 1 := by unfold KeyListBuilder.runs; simp
  obtain ⟨runs,gather,runs_⟩ := (core.iter.traits.iterator.Iterator.Yields.chain (.once b.alone) (.ofVec b.later)).collect
    (by show b.runs.length ≤ _; omega)
  change runs.val = b.runs at runs_
  have yields := (core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref runs) 0).map
    KeyListBuilder.finish.closure.Insts.CoreOpsFunctionFnMutTupleShared1KeyListBuilderUsize () (fun x => alloc.vec.Vec.len x.keys)
    fun x _ => rfl
  rw [List.drop_zero,deref_val,runs_] at yields
  have small : (0#usize : Std.Usize).val + ((b.runs.map fun x => alloc.vec.Vec.len x.keys).map (·.val)).sum ≤ Std.Usize.max := by
    rw [List.map_map]
    have same_ : b.runs.map ((·.val) ∘ fun x : KeyListBuilder => alloc.vec.Vec.len x.keys) = b.runs.map fun x => x.keys.val.length :=
      List.map_congr_left fun x _ => by simp
    rw [same_]
    show 0 + _ ≤ _
    omega
  obtain ⟨n,total⟩ : ∃ n, core.iter.traits.iterator.Iterator.sum.default (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter KeyListBuilder)
      KeyListBuilder.finish.closure.Insts.CoreOpsFunctionFnMutTupleShared1KeyListBuilderUsize) core.iter.traits.accum.checked.SumUsize
      ⟨⟨alloc.vec.Vec.deref runs,0⟩,()⟩ = ok n :=
    (sum_ok (add := fun a b => a + b) (fun a b h => (Straight.plusSize a b h).imp fun _ h => ⟨h.1,h.2.2⟩) yields 0#usize small).imp fun _ h => h.1
  obtain ⟨n',total'⟩ : ∃ n, core.iter.traits.iterator.Iterator.sum.default (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter KeyListBuilder)
      KeyListBuilder.finish.closure.Insts.CoreOpsFunctionFnMutTupleShared1KeyListBuilderUsize) core.iter.traits.accum.wrapping.SumUsize
      ⟨⟨alloc.vec.Vec.deref runs,0⟩,()⟩ = ok n :=
    (sum_ok (add := fun a b => ok (UScalar.wrapping_add a b)) (fun a b h => (Straight.plusSize a b h).imp fun _ h => ⟨congrArg ok h.2.1,h.2.2⟩)
      yields 0#usize small).imp fun _ h => h.1
  obtain ⟨⟨lists,bytes⟩,copied⟩ := finish_loop_gives joins calls runs storage (by rw [runs_]; exact sound) (by rw [runs_]; omega) wide
  obtain ⟨lists_,bytes_⟩ := finish_loop_ok joins (by rw [runs_]; exact sound) copied
  have lists_ : lists.val = b.runs.map KeyListBuilder.parts := by rw [lists_,runs_]
  rw [runs_] at bytes_
  have sizeB : bytes.val.length = b.runs.length := by simpa using congrArg List.length bytes_
  obtain ⟨⟨k,s⟩,joined_⟩ := calls.joins
    KeyListBuilder.finish.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsizeUsizeShared1SliceU8 par lists bytes
    (by
      rw [lists_]
      intro r h v mem
      rw [List.length_map] at h
      rw [List.getElem_map] at mem
      have hr : r.val < bytes.val.length := by rw [sizeB]; exact h
      have text_ : bytes.val[r.val].val = b.runs[r.val].bytes.val := by
        have := congrArg (·[r.val]?) bytes_
        simpa [List.getElem?_eq_getElem hr,List.getElem?_eq_getElem h] using this
      have fits := (sound _ (List.getElem_mem h)).inside v mem
      rw [← text_] at fits
      have most := bytes.val[r.val].property
      obtain ⟨s,at_,s_⟩ := Straight.result (alloc.vec.Vec.index_usize_spec bytes r hr)
      have s_ : s = bytes.val[r.val] := s_
      obtain ⟨z,add1,add2,z_⟩ := Straight.plusSize v.1 v.2.1 (by omega)
      obtain ⟨k,cut⟩ := cuts (d := s) (a := v.1) (z := z) (by omega) (by rw [s_]; omega)
      refine ⟨k,?_⟩
      show KeyListBuilder.finish.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsizeUsizeShared1SliceU8.call bytes (r,v.1,v.2.1) = _
      unfold KeyListBuilder.finish.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsizeUsizeShared1SliceU8.call
      have at_ := (alloc.vec.Vec.index_slice_index _ _).trans at_
      simp only [uncurry,at_,add1,add2,lift,Std.bind_ok]
      exact cut)
    (by
      rw [lists_]
      intro r mem
      obtain ⟨x,at_,rfl⟩ := List.mem_map.mp mem
      exact (sound x at_).paired)
    (by rw [lists_,List.map_map,List.map_map]; exact names)
  have gives : Gives (b.finish (σ := σ) par storage) fun _ => True := by
    unfold KeyListBuilder.finish
    refine .next ⟨_,take,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    refine .next (P := fun x => x = ⟨some b.alone⟩) ⟨_,rfl,rfl⟩ fun x _ x_ => ?_
    subst x_
    refine .next ⟨_,chain,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    refine .next ⟨_,gather,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    refine .next (P := fun x => x = ⟨alloc.vec.Vec.deref runs,0⟩) ⟨_,rfl,rfl⟩ fun x _ x_ => ?_
    subst x_
    refine .next (P := fun x => x = ⟨⟨alloc.vec.Vec.deref runs,0⟩,()⟩) ⟨_,rfl,rfl⟩ fun x _ x_ => ?_
    subst x_
    refine .next (P := fun _ => True) (by first | exact ⟨_,total,trivial⟩ | exact ⟨_,total',trivial⟩) fun x _ _ => ?_
    refine .next (P := fun x => x = runs) ⟨_,rfl,rfl⟩ fun x _ x_ => ?_
    subst x_
    refine .next ⟨_,copied,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    refine .next ⟨_,joined_,trivial⟩ fun x _ (_ : True) => ?_
    exact ⟨_,rfl,trivial⟩
  exact ⟨_,gives.choose_spec.1⟩

/-- The definitions are ready to be looked up. -/
theorem lazy_gives (joins : Joins σ) (calls : ScanCalls σ)
    (shared : ∀ (A : Type) (a : alloc.rcs.arc.Arc (Source (σ := σ))), alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref (σ := σ) A a = ok a) {b : KeyListBuilder} (par storage lookup sections relro any) (count : lookup.syms.val.length ≤ 2^28) (few : b.later.val.length ≤ 2^28)
    (names : (b.runs.map (·.keys.val.length)).sum + (b.runs.map (·.versioned.val.length)).sum ≤ 2^29) (sound : ∀ r ∈ b.runs, r.Sound) (wide : 2^63 ≤ Std.Usize.max) :
    ∃ d, Definitions.lazy (σ := σ) par storage lookup sections relro any b = ok d ∧ ∃ n, d.records_base (σ := σ) = ok n := by
  obtain ⟨l,finish⟩ := finish_gives joins calls par storage few names sound wide
  obtain ⟨r,room⟩ := calls.room storage (Slice.len lookup.syms) (by simpa using count)
  obtain ⟨c,cell⟩ := calls.cell
  obtain ⟨n,base⟩ := calls.base r
  have gives : Gives (Definitions.lazy (σ := σ) par storage lookup sections relro any b) fun d => ∃ n, d.records_base (σ := σ) = ok n := by
    unfold Definitions.lazy
    refine .next ⟨_,finish,trivial⟩ fun l _ (_ : True) => ?_
    refine .next (P := fun x => x = lookup.syms) ⟨_,rfl,rfl⟩ fun x _ x_ => ?_
    subst x_
    refine .next ⟨_,room,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun o _ _ => ?_
    refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun ro _ _ => ?_
    refine .next ⟨_,cell,trivial⟩ fun mc _ (_ : True) => ?_
    refine .plain ?_
    refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun ro1 _ _ => ?_
    refine ⟨_,rfl,n,?_⟩
    unfold Definitions.records_base
    refine (Straight.pass rfl _).trans ?_
    show Definitions.records_base.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ArcSourceUsize.call_once () _ = _
    unfold Definitions.records_base.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ArcSourceUsize.call_once
    rw [shared,Std.bind_ok]
    exact base
  exact gives

theorem relro_gives (hs : Slice bald_elf_abi.Phdr) : ∃ v, relro hs = ok v := by
  have yields := (((core.iter.traits.iterator.Iterator.Yields.ofSlice hs 0).filter relro.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1PhdrBool ()
    (fun h => decide (h.p_type.val = 0x6474e552)) fun h _ => by
      show relro.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1PhdrBool.call_mut () h = _
      unfold relro.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1PhdrBool.call_mut
      congr 2
      refine decide_eq_decide.mpr ⟨fun h => by rw [h,bald_elf_types.PT_GNU_RELRO]; rfl,fun h => UScalar.eq_of_val_eq (by rw [h,bald_elf_types.PT_GNU_RELRO]; rfl)⟩)).map
    relro.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PhdrPairU64U64 () (fun h => (h.p_vaddr,h.p_memsz)) fun h _ => rfl
  obtain ⟨v,run,_⟩ := yields.collect (by
    rw [List.length_map,List.drop_zero]
    exact Nat.le_trans (List.length_filter_le _ _) hs.property)
  refine ⟨v,?_⟩
  unfold relro
  refine (Straight.pass rfl _).trans ?_
  refine (Straight.pass rfl _).trans ?_
  refine (Straight.pass rfl _).trans ?_
  exact run

/-- The strong references that are collected so far fit in memory. -/
def Few (s : Symbols (σ := σ)) : Prop := s.strong_undefs.val.length ≤ 2^61

/-- Whether a symbol needs a special calling convention can be read off the map. -/
theorem variant_gives (calls : ScanCalls σ) {d : Definitions (σ := σ)} {m : bald_dso_definitions.Map} (mapped : Definitions.impl.map d = ok m) :
    ∃ b, any_variant_cc (σ := σ) d = ok b := by
  obtain ⟨it,xs,start,yields⟩ := calls.values m
  have flag (x : DsoSym) : ∃ b, x.variant_cc = ok b := by
    unfold DsoSym.variant_cc
    exact ⟨_,Straight.pass rfl _⟩
  choose key flag using flag
  obtain ⟨j,run,_⟩ := yields.any any_variant_cc.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3DsoSymBool () key fun x _ => by
    show any_variant_cc.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3DsoSymBool.call_mut () x = _
    unfold any_variant_cc.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3DsoSymBool.call_mut
    rw [flag,Std.bind_ok]
  refine ⟨xs.any key,?_⟩
  unfold any_variant_cc
  refine (Straight.pass mapped _).trans <| (Straight.pass start _).trans <| (Straight.pass run _).trans rfl

open bald_dso_gnu_hash (TableCalls) in
theorem read_symbols_accepts (host : Host σ) (joins : Joins σ) (concats : Concats σ) (calls : ScanCalls σ)
    {content : bald_dso_definitions.cell.MapCell (σ := σ) → Option bald_dso_definitions.Map} (cells : bald_dso_definitions.Cells σ content) (allocates : Allocates σ content) (tables : TableCalls σ)
    (layout : Casts σ bald_elf_abi.Sym.Insts.BytemuckPodPod 24 SymOf) (raw : Casts σ U8.Insts.BytemuckPodPod 1 fun _ _ => True) {l : Library (σ := σ)}
    (gnu : l.lld = false) (small : l.data.val.length < 2^32) (wide : 2^63 ≤ Std.Usize.max)
    (at_ : CastsAt σ bald_elf_abi.Sym.Insts.BytemuckPodPod 24 8 l.data.val) (byte : CastsAt σ U8.Insts.BytemuckPodPod 1 1 l.data.val)
    {x : bald_elf_abi.Shdr} (table : Symbols_ l.data.val l.sections.val (l.versym.map Slice.len) x)
    (hashes : ∀ h ∈ l.sections.val, h.sh_type.val = 0x6ffffff6 → h.sh_offset.val + h.sh_size.val ≤ l.data.val.length)
    (needs : ∃ names, parse_verneed (σ := σ) l.data l.sections = ok names)
    (read : ∀ (t : Tables), Found (σ := σ) l.data.val l.ehdr l.sections.val x (l.versym.map Slice.len) t →
      ∀ i (h : i < t.syms.val.length), 1 ≤ i → Readable (σ := σ) ⟨l,t.syms,t.strtab,UScalar.cast .Usize x.sh_info⟩ i t.syms.val[i])
    (par) {symbols : Symbols (σ := σ)} (few : Few symbols) {refs : alloc.vec.Vec DsoRef} (short : refs.val.length ≤ 2^61) :
    ∃ symbols' refs', l.read_symbols (σ := σ) par x symbols refs = ok (.Ok (),symbols',refs') ∧ refs'.val.length ≤ refs.val.length + 2^28 := by
  obtain ⟨t,found_,long⟩ := dynsym_accepts host layout raw tables at_ byte (nm := l.name) (eh := l.ehdr) table hashes
  have found := dynsym_ok host layout found_
  have read := read t found
  have strings : t.strtab.val.length < 2^32 := by omega
  have count_ := found.count
  have fits := table.fits
  obtain ⟨lookup,looked⟩ := bald_dso_gnu_hash.lookup_gives tables t.syms t.strtab l.versym l.versions (UScalar.cast .Usize x.sh_info) l.ehdr.e_machine t.hash
  have size_ : (Slice.len t.syms).val = t.syms.val.length := by simp
  have scans (r : core.ops.range.Range Std.Usize) (ends : r.end.val ≤ t.syms.val.length) (start : r.start.val < r.end.val → 1 ≤ r.start.val) :
      ∃ part, Library.read_symbols.closure.Insts.CoreOpsFunctionFnTupleRangeUsizeResultDynsymPartError.call (σ := σ)
        ⟨l,t.syms,t.strtab,UScalar.cast .Usize x.sh_info⟩ r = ok (.Ok part) ∧ part.Within (r.end.val - r.start.val) :=
    scan_accepts host joins calls (d := ⟨l,t.syms,t.strtab,UScalar.cast .Usize x.sh_info⟩) gnu needs strings wide ends (by show t.syms.val.length < 2^28; omega) read start
  obtain ⟨v,ran,v_⟩ := in_runs_gives (σ := σ) Library.read_symbols.closure.Insts.CoreOpsFunctionFnTupleRangeUsizeResultDynsymPartError par (count := Slice.len t.syms)
    (⟨l,t.syms,t.strtab,UScalar.cast .Usize x.sh_info⟩ : Dynsyms (σ := σ)) calls.workers (by omega) wide
    (fun r a b => (scans r (by omega) fun _ => a).elim fun p h => ⟨_,h.1⟩)
  obtain ⟨rs,each,ends,cover⟩ := in_runs_ok (by omega) ran
  have all := each_all each
  have sizes : (rs.map fun r => r.end.val - r.start.val).sum = t.syms.val.length - 1 := by
    have := congrArg List.length cover
    rw [List.length_flatMap,List.length_range'] at this
    rw [← size_,← this]
    exact congrArg List.sum (List.map_congr_left fun r _ => by simp [spanned])
  have few_ : rs.length = v.val.length := all.length_eq
  obtain ⟨whole,joined_,parts⟩ := joined_accepts (parts := v) (sizes := rs.map fun r => r.end.val - r.start.val) wide (by
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_iff_get.mpr ⟨few_.symm,fun i h1 h2 => ?_⟩
    have one := (List.forall₂_iff_get.mp all).2 i h2 h1
    have mem : rs.get ⟨i,h2⟩ ∈ rs := List.get_mem _ _
    obtain ⟨part,run,within⟩ := scans (rs.get ⟨i,h2⟩) (by have := ends _ mem; omega) fun some_ => by
      have : (rs.get ⟨i,h2⟩).start.val ∈ rs.flatMap spanned := List.mem_flatMap.mpr ⟨_,mem,by
        unfold spanned; rw [List.mem_range'_1]; omega⟩
      rw [cover,List.mem_range'_1] at this; exact this.1
    exact ⟨part,same (one.symm.trans run),within⟩) (by omega) (by rw [List.length_map]; omega)
  obtain ⟨a1,a2,a3,a4,a5,a6,_⟩ := lookup_ok looked
  have collected : Collected ⟨l,t.syms,t.strtab,UScalar.cast .Usize x.sh_info⟩ lookup (List.range' 1 (lookup.syms.val.length - 1)) whole := by
    rw [a1,← size_,← cover,List.flatMap_def]
    refine joined_ok (ranges := rs.map spanned) ?_ joined_
    have all := List.forall₂_iff_get.mp all
    refine List.forall₂_iff_get.mpr ⟨by rw [List.length_map]; exact all.1.symm,fun j h1 h2 => ?_⟩
    rw [List.length_map] at h2
    have one := all.2 j h2 h1
    intro part is
    rw [is] at one
    have := scan_ok host joins concats (l := lookup) ⟨a2,a3,a4,a5,a6⟩ a1 (by show t.syms.val.length < 2^32; omega)
      (by have := ends _ (List.get_mem rs ⟨j,h2⟩); show _ ≤ t.syms.val.length; omega) one
    simpa using this
  have two := parts.undefs
  have one := parts.refs
  unfold Few at few
  obtain ⟨p,protected_⟩ := relro_gives l.phdrs
  obtain ⟨kept,copied⟩ := calls.copied l.storage (alloc.vec.Vec.deref p)
  obtain ⟨w,extend1,_⟩ := extend_gives symbols.strong_undefs whole.strong_undefs (by omega)
  obtain ⟨w',extend2,w'_⟩ := extend_gives refs whole.refs (by omega)
  obtain ⟨d,lazy,n,base⟩ := lazy_gives joins calls cells.shared par l.storage lookup l.sections kept whole.any (by rw [a1]; omega) parts.later parts.names collected.sound wide
  obtain ⟨m,mapped⟩ : ∃ m, Definitions.impl.map d = ok m := by
    obtain ⟨list,s,finished,b1,b2,b3,_,_,b6,b7,_⟩ := lazy_ok allocates lazy
    obtain ⟨paired,inside⟩ := list_inside joins finished collected.sound collected.names collected.written
    exact bald_dso_definitions.map_gives cells b1 b7 b2 (by rw [b6]; exact paired) (by rw [b3,a1]; omega) (by rw [b6,b3]; exact inside)
  obtain ⟨b,variant⟩ := variant_gives calls mapped
  suffices gives : Gives (l.read_symbols (σ := σ) par x symbols refs) fun r => r.1 = .Ok () ∧ r.2.2 = w' by
    obtain ⟨⟨r,s,u⟩,run,rfl,rfl⟩ := gives
    exact ⟨s,_,run,by rw [w'_,List.length_append]; omega⟩
  have versions_ : core.option.Option.map (P.Insts.CoreOpsFunctionFnOnceTupleShared0SliceUsize Std.U16) l.versym (fun s => ok (Slice.len s)) =
      ok (l.versym.map Slice.len) := by
    cases l.versym with
    | none => rfl
    | some v => simp [core.option.Option.map,P.Insts.CoreOpsFunctionFnOnceTupleShared0SliceUsize,P.Insts.CoreOpsFunctionFnOnceTupleShared0SliceUsize.call_once]
  unfold Library.read_symbols
  refine .next ⟨_,versions_,rfl⟩ fun o _ (o_ : _ = _) => ?_
  subst o_
  rw [gnu]
  refine .next ⟨_,found_,rfl⟩ fun o _ (o_ : _ = _) => ?_
  subst o_
  refine .next (P := fun r => r = .Continue t) ⟨_,rfl,rfl⟩ fun r _ r_ => ?_
  subst r_
  dsimp only
  refine .plain ?_
  refine .next ⟨_,looked,rfl⟩ fun o _ (o_ : _ = _) => ?_
  subst o_
  refine .next ⟨_,ran,rfl⟩ fun o _ (o_ : _ = _) => ?_
  subst o_
  refine .next ⟨_,joined_,rfl⟩ fun o _ (o_ : _ = _) => ?_
  subst o_
  refine .next (P := fun r => r = .Continue whole) ⟨_,rfl,rfl⟩ fun r _ r_ => ?_
  subst r_
  dsimp only
  refine .next ⟨_,protected_,rfl⟩ fun o _ (o_ : _ = _) => ?_
  subst o_
  refine .next ⟨_,copied,rfl⟩ fun o _ (o_ : _ = _) => ?_
  subst o_
  refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun hashed _ _ => ?_
  refine .next ⟨_,extend1,trivial⟩ fun o _ (_ : True) => ?_
  refine .next ⟨_,extend2,rfl⟩ fun o _ (o_ : _ = _) => ?_
  subst o_
  rw [again]
  refine .next ⟨_,lazy,rfl⟩ fun o _ (o_ : _ = _) => ?_
  subst o_
  refine .next ⟨_,base,trivial⟩ fun o _ (_ : True) => ?_
  refine .either (fun _ => .either (fun _ => ?_) fun _ => ⟨_,rfl,rfl,rfl⟩) fun _ => ?_
  · exact .next ⟨_,variant,trivial⟩ fun o _ (_ : True) => ⟨_,rfl,rfl,rfl⟩
  · exact .next ⟨_,variant,trivial⟩ fun o _ (_ : True) => ⟨_,rfl,rfl,rfl⟩

#print axioms lazy_gives
#print axioms read_symbols_accepts
#print axioms relro_gives
#print axioms finish_gives
#print axioms joined_accepts
#print axioms in_runs_gives
#print axioms part_append_gives
#print axioms scan_accepts
#print axioms extend_gives
end bald_dynamic
