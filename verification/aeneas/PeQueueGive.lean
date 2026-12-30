import PeQueueTake
import PeQueueSteps

/-! Every worker gives some names their members (`Providers::provide_all`), when Bald reads large libraries together. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue
open bald_pe_extract_level.providers (Providers)
namespace PeQueueRust
-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open PeLevelRust (wordAt add_checked add_usize update_slice)

/-- The entry of a name, or `u32::MAX`. -/
def entryAt (l : List Std.U32) (id : Nat) : Nat := ((l[id]?).map (·.val)).getD (2^32-1)

/-- What becomes of a name's word `w` if its entry is `e`: `M` has the member of each entry, and `W` the names that are asked for. -/
def Gave (M : Nat → Nat × Nat) (W : Nat → Bool) (e id w w' : Nat) : Prop :=
  if e = 2^32-1 then w' = w else (M e).1 < 2^19 ∧ (M e).2 < 2^43 ∧
    w' = (if w &&& 2^63 = 0 ∧ W id = true then 2^63 else w &&& 2^63) ||| ((M e).1 * 2^43 + (M e).2)

/-- What is fetched for the name: its entry and the name. -/
def grant (W : Nat → Bool) (e id w : Nat) : Option (Nat × Nat) := if e ≠ 2^32-1 ∧ w &&& 2^63 = 0 ∧ W id = true then some (e,id) else none

/-- A fetch in numbers. -/
def numbers (x : Std.U32 × Std.Usize) : Nat × Nat := (x.1.val,x.2.val)

variable {T0 T1 : Type} {mf : core.ops.function.Fn T0 Std.U32 (Std.Usize × Std.U64)} {wf : core.ops.function.Fn T1 Std.Usize Bool} {mem : T0} {want : T1}
  {M : Nat → Nat × Nat} {W : Nat → Bool}

/-- **`provide_part`** -/
theorem provide_part_ok (_wide : System.Platform.numBits = 64) {words words' : Slice Std.U64} {first : Slice Std.U32} {start : Std.Usize} {fetches : alloc.vec.Vec (Std.U32 × Std.Usize)}
    (_small : start.val + words.val.length < 2^64) (member_ : ∀ e m, mf.call mem e = ok m → plainly m = M e.val) (wanted : ∀ id b, wf.call want id = ok b → b = W id.val)
    (h : bald_pe_extract_level.providers.provide_part mf wf words first start mem want = ok (fetches,words')) :
    words'.val.length = words.val.length ∧
      (∀ at_ < words.val.length, Gave M W (entryAt first.val (start.val+at_)) (start.val+at_) (wordAt words.val at_) (wordAt words'.val at_)) ∧
      fetches.val.map numbers = (List.range words.val.length).filterMap fun at_ => grant W (entryAt first.val (start.val+at_)) (start.val+at_) (wordAt words.val at_) := by
  unfold bald_pe_extract_level.providers.provide_part at h
  dsimp only at h
  obtain ⟨stop,add,h⟩ := bind_ok.mp h
  have add : stop.val = start.val + words.val.length := by
    first
    | exact (add_checked add).trans (by simp)
    | exact (add_usize _wide add (by simpa using _small)).trans (by simp)
  obtain ⟨s,cut_,h⟩ := bind_ok.mp h
  have cut_ : s.val = (first.val.drop start.val).take words.val.length ∧ s.val.length = words.val.length := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at cut_
    split at cut_
    · rename_i ok_
      cases same cut_
      obtain ⟨_,ok_⟩ := ok_
      simp only [Slice.length] at ok_
      have : start.val + words.val.length ≤ first.val.length := by rw [← add]; exact ok_
      have long : stop.val - start.val = words.val.length := by omega
      simp only [Slice.from_val,List.slice,long]
      exact ⟨trivial,by rw [List.length_take,List.length_drop]; omega⟩
    · simp at cut_
  obtain ⟨cut_,size⟩ := cut_
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  unfold bald_pe_extract_level.providers.provide_part_loop at h
  have at_entry : ∀ i, i < words.val.length → s.val[i]?.map (·.val) = some (entryAt first.val (start.val+i)) := fun i lt => by
    have there : i < s.val.length := by omega
    unfold entryAt
    have : first.val[start.val+i]? = s.val[i]? := by rw [cut_,List.getElem?_take_of_lt lt,List.getElem?_drop]
    rw [this,List.getElem?_eq_getElem there]; rfl
  have whole : ForLoops.numbered ⟨⟨s,0⟩,0#usize⟩ = s.val.zipIdx 0 := by simp [ForLoops.numbered,ForLoops.left]
  refine ForLoops.over (rem := ForLoops.numbered)
    (inv := fun (seen : List (Std.U32 × Nat)) (x : Slice Std.U64 × alloc.vec.Vec (Std.U32 × Std.Usize)) => x.1.val.length = words.val.length ∧
      (∀ at_ < seen.length, Gave M W (entryAt first.val (start.val+at_)) (start.val+at_) (wordAt words.val at_) (wordAt x.1.val at_)) ∧
      (∀ at_, seen.length ≤ at_ → wordAt x.1.val at_ = wordAt words.val at_) ∧
      x.2.val.map numbers = (List.range seen.length).filterMap fun at_ => grant W (entryAt first.val (start.val+at_)) (start.val+at_) (wordAt words.val at_))
    (post := fun y => y.2.val.length = words.val.length ∧
      (∀ at_ < words.val.length, Gave M W (entryAt first.val (start.val+at_)) (start.val+at_) (wordAt words.val at_) (wordAt y.2.val at_)) ∧
      y.1.val.map numbers = (List.range words.val.length).filterMap fun at_ => grant W (entryAt first.val (start.val+at_)) (start.val+at_) (wordAt words.val at_))
    h ⟨rfl,by simp,fun _ _ => rfl,by simp [alloc.vec.Vec.new]⟩ ?_
  rintro seen jt ⟨ws,fs⟩ r cut ⟨len,gave,rest,list⟩ run
  dsimp only at len gave rest list run
  unfold bald_pe_extract_level.providers.provide_part_loop.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := ForLoops.reads_numbered _ _ _ next
  cases o with
  | none =>
    cases same run
    refine ⟨next,fun x => ?_⟩
    have : (ForLoops.numbered ⟨⟨s,0⟩,0#usize⟩).length = words.val.length := by rw [whole,List.length_zipIdx,size]
    obtain ⟨a,b,_,d⟩ := x
    rw [this] at b d
    exact ⟨a,b,d⟩
  | some x =>
    obtain ⟨at_,entry⟩ := x
    dsimp only at next run
    -- Its place and its entry.
    have here : s.val[seen.length]? = some entry ∧ at_.val = seen.length := by
      have : (s.val.zipIdx 0)[seen.length]? = some (entry,at_.val) := by rw [← whole,cut,next]; simp
      rw [List.getElem?_zipIdx] at this
      obtain ⟨y,is,e⟩ := Option.map_eq_some_iff.mp this
      obtain ⟨rfl,e⟩ := Prod.mk.inj e
      exact ⟨is,by omega⟩
    obtain ⟨here,place⟩ := here
    have lt : seen.length < words.val.length := by rw [← size]; exact (List.getElem?_eq_some_iff.mp here).1
    have entry_ : entryAt first.val (start.val+seen.length) = entry.val := by
      have := at_entry _ lt
      rw [here] at this
      exact (Option.some.inj this).symm
    obtain ⟨id,add_,run⟩ := bind_ok.mp run
    have id_ : id.val = start.val + seen.length := by
      rw [← place]
      first
      | exact add_checked add_
      | exact add_usize _wide add_ (by omega)
    have old := rest seen.length (Nat.le_refl _)
    -- How it goes on after one word was written.
    have step : ∀ {ws' : Slice Std.U64} {fs' : alloc.vec.Vec (Std.U32 × Std.Usize)}, ws'.val.length = ws.val.length →
        (∀ a, a ≠ seen.length → wordAt ws'.val a = wordAt ws.val a) → Gave M W entry.val id.val (wordAt words.val seen.length) (wordAt ws'.val seen.length) →
        fs'.val.map numbers = fs.val.map numbers ++ (grant W entry.val id.val (wordAt words.val seen.length)).toList →
        ws'.val.length = words.val.length ∧
          (∀ a < (seen ++ [(entry,at_.val)]).length, Gave M W (entryAt first.val (start.val+a)) (start.val+a) (wordAt words.val a) (wordAt ws'.val a)) ∧
          (∀ a, (seen ++ [(entry,at_.val)]).length ≤ a → wordAt ws'.val a = wordAt words.val a) ∧
          fs'.val.map numbers = (List.range (seen ++ [(entry,at_.val)]).length).filterMap fun a => grant W (entryAt first.val (start.val+a)) (start.val+a) (wordAt words.val a) := by
      intro ws' fs' same_ others mine more
      simp only [List.length_append,List.length_singleton]
      refine ⟨same_.trans len,fun a lt => ?_,fun a le => ?_,?_⟩
      · by_cases e : a = seen.length
        · subst e; rw [entry_,← id_]; exact mine
        · rw [others a e]; exact gave a (by omega)
      · rw [others a (by omega)]; exact rest a (by omega)
      · rw [more,list,List.range_succ,List.filterMap_append]
        congr 1
        rw [List.filterMap_cons,List.filterMap_nil,entry_,← id_]
        generalize grant W entry.val id.val (wordAt words.val seen.length) = g
        cases g <;> rfl
    split at run
    · rename_i none_
      cases same run
      have none_ : entry.val = 2^32-1 := by rw [none_]; rfl
      refine ⟨_,next,step rfl (fun _ _ => rfl) (by unfold Gave; rw [ite_eq_left none_]; exact old) (by simp [grant,none_])⟩
    · rename_i some_
      have some_ : entry.val ≠ 2^32-1 := fun e => some_ (UScalar.eq_of_val_eq e)
      obtain ⟨w,read,run⟩ := bind_ok.mp run
      have read : wordAt ws.val seen.length = w.val := by
        unfold Slice.index_usize at read
        split at read
        · simp at read
        · rename_i y get
          cases same read
          rw [Slice.getElem?_Usize_eq,place] at get
          unfold wordAt; rw [get]; rfl
      have word_ : wordAt words.val seen.length = w.val := old.symm.trans read
      rw [settled_val,Std.bind_ok] at run
      obtain ⟨set,c,run⟩ := bind_ok.mp run
      cases same c
      obtain ⟨m,call,run⟩ := bind_ok.mp run
      have mine := member_ entry m call
      obtain ⟨o,packed,run⟩ := bind_ok.mp run
      obtain ⟨k,known,run⟩ := bind_ok.mp run
      have known : o = some k := by
        cases o with
        | none => simp [core.option.Option.expect] at known
        | some k' => rw [show k' = k from same known]
      obtain ⟨hs,ho,k_⟩ := pack_ok packed k known
      have mem1 : (M entry.val).1 = m.1.val := by rw [← mine]; rfl
      have mem2 : (M entry.val).2 = m.2.val := by rw [← mine]; rfl
      have high : (w &&& 0x8000000000000000#u64).val = w.val &&& 2^63 := by rw [UScalar.val_and]; rfl
      -- After a word was written.
      have write : ∀ {x : Std.U64} {ws' : Slice Std.U64}, Slice.update ws at_ x = ok ws' →
          x.val = (if w.val &&& 2^63 = 0 ∧ W id.val = true then 2^63 else w.val &&& 2^63) ||| k.val →
          ws'.val.length = ws.val.length ∧ (∀ a, a ≠ seen.length → wordAt ws'.val a = wordAt ws.val a) ∧
            Gave M W entry.val id.val (wordAt words.val seen.length) (wordAt ws'.val seen.length) := by
        intro x ws' upd is
        obtain ⟨inside,upd⟩ := update_slice upd
        rw [place] at upd inside
        refine ⟨by rw [upd,List.length_set],fun a ne => by unfold wordAt; rw [upd,List.getElem?_set_ne (Ne.symm ne)],?_⟩
        unfold Gave
        rw [ite_eq_right some_,word_,mem1,mem2,← k_]
        refine ⟨hs,ho,?_⟩
        unfold wordAt
        rw [upd,List.getElem?_set_self inside,Option.map_some,Option.getD_some]
        exact is
      split at run
      · rename_i zero
        have zero : w.val &&& 2^63 = 0 := by rw [← high,zero]; rfl
        obtain ⟨b,ask,run⟩ := bind_ok.mp run
        have ask := wanted id b ask
        split at run
        · rename_i yes
          obtain ⟨_,c,run⟩ := bind_ok.mp run
          cases same c
          obtain ⟨ws',upd,run⟩ := bind_ok.mp run
          obtain ⟨fs',push,run⟩ := bind_ok.mp run
          cases same run
          have on : w.val &&& 2^63 = 0 ∧ W id.val = true := ⟨zero,ask.symm.trans yes⟩
          obtain ⟨a,b,c⟩ := write upd (by rw [ite_eq_left on,UScalar.val_or]; rfl)
          refine ⟨_,next,step a b c ?_⟩
          rw [PartialLoop.pushed _ push,List.map_append]
          unfold grant
          rw [ite_eq_left ⟨some_,word_ ▸ on.1,on.2⟩]; rfl
        · rename_i no
          obtain ⟨_,c,run⟩ := bind_ok.mp run
          cases same c
          obtain ⟨ws',upd,run⟩ := bind_ok.mp run
          cases same run
          have off : ¬(w.val &&& 2^63 = 0 ∧ W id.val = true) := fun x => no (ask.trans x.2)
          obtain ⟨a,b,c⟩ := write upd (by rw [ite_eq_right off,UScalar.val_or,high])
          refine ⟨_,next,step a b c ?_⟩
          unfold grant
          rw [ite_eq_right fun x => off ⟨word_ ▸ x.2.1,x.2.2⟩]; simp
      · rename_i nonzero
        have nonzero : w.val &&& 2^63 ≠ 0 := fun e => nonzero (UScalar.eq_of_val_eq (by rw [high,e]; rfl))
        obtain ⟨_,c,run⟩ := bind_ok.mp run
        cases same c
        obtain ⟨ws',upd,run⟩ := bind_ok.mp run
        cases same run
        have off : ¬(w.val &&& 2^63 = 0 ∧ W id.val = true) := fun x => nonzero x.1
        obtain ⟨a,b,c⟩ := write upd (by rw [ite_eq_right off,UScalar.val_or,high])
        refine ⟨_,next,step a b c ?_⟩
        unfold grant
        rw [ite_eq_right fun x => off ⟨word_ ▸ x.2.1,x.2.2⟩]; simp
#print axioms provide_part_ok

theorem filterMap_same {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x::l, h => by rw [List.filterMap_cons,List.filterMap_cons,h x List.mem_cons_self,filterMap_same fun y m => h y (List.mem_cons_of_mem _ m)]

/-- A range in pieces. -/
theorem range_pieces (B n : Nat) : ∀ c, (List.range c).flatMap (fun k => (List.range (min B (n - k*B))).map (k*B + ·)) = List.range (min n (c*B))
  | 0 => by simp
  | c+1 => by
    rw [List.range_succ,List.flatMap_append,range_pieces B n c]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have : min n ((c+1)*B) = min n (c*B) + min B (n - c*B) := by rw [Nat.succ_mul]; omega
    rw [this,List.range_add]
    by_cases le : c*B ≤ n
    · rw [Nat.min_eq_right le]
    · rw [show n - c*B = 0 by omega]; simp

open PeLevelRust (each_all numbered_all pieces_back shl16 shl16_wraps extended) in
/-- **`Providers::provide_all`** gives each name the member of its entry, and lists the names that were asked for. -/
theorem provide_all_ok (wide : System.Platform.numBits = 64) {p p' : Providers} {par} {first : Slice Std.U32} {fetches : alloc.vec.Vec (Std.U32 × Std.Usize)}
    (member_ : ∀ e m, mf.call mem e = ok m → plainly m = M e.val) (wanted : ∀ id b, wf.call want id = ok b → b = W id.val)
    (h : Providers.provide_all mf wf p par first mem want = ok (fetches,p')) :
    p'.spilled = p.spilled ∧ p'.words.val.length = p.words.val.length ∧
      (∀ id < p.words.val.length, Gave M W (entryAt first.val id) id (word p id) (word p' id)) ∧
      fetches.val.map numbers = (List.range p.words.val.length).filterMap fun id => grant W (entryAt first.val id) id (word p id) := by
  unfold Providers.provide_all at h
  dsimp only at h
  obtain ⟨width,shift,h⟩ := bind_ok.mp h
  have width_ : width.val = 2^16 := by
    have : width.val = (1#usize : Std.Usize).val * 2^16 := by
      first
      | exact shl16 wide shift (by decide)
      | exact shl16_wraps wide shift (by decide)
    simpa using this
  have pos : 0 < width.val := by rw [width_]; decide
  obtain ⟨count,_,h⟩ := bind_ok.mp h
  obtain ⟨blank,_,h⟩ := bind_ok.mp h
  obtain ⟨⟨words,back0⟩,c,h⟩ := bind_ok.mp h
  have first_ : words.val = p.words.val ∧ ∀ x : Slice Std.U64, (back0 x).val = x.val := by
    simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexRangeFullSlice.index_mut] at c
    obtain ⟨⟨_,_⟩,c1,c⟩ := bind_ok.mp c
    cases same c1
    cases same c
    exact ⟨rfl,fun _ => rfl⟩
  obtain ⟨words_is,back0_⟩ := first_
  obtain ⟨⟨cm,back1⟩,c,h⟩ := bind_ok.mp h
  rw [ParLaws.chunks_mut_ok _ _ pos] at c
  cases same c
  obtain ⟨⟨all_,back2⟩,c,h⟩ := bind_ok.mp h
  have back2_ : ∀ x : Slice (alloc.vec.Vec (Std.U32 × Std.Usize)), (back2 x).val = x.val := by
    simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexRangeFullSlice.index_mut] at c
    obtain ⟨⟨_,_⟩,c1,c⟩ := bind_ok.mp c
    cases same c1
    cases same c
    exact fun _ => rfl
  obtain ⟨⟨im,back3⟩,c,h⟩ := bind_ok.mp h
  rw [ParLaws.iter_mut_ok] at c
  cases same c
  obtain ⟨⟨parts,back4,back5⟩,c,h⟩ := bind_ok.mp h
  cases same ((ParLaws.zip_parallel _ (ParLaws.gives_chunks_mut par words width)).symm.trans c)
  obtain ⟨⟨e,back6,back7⟩,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨⟨e1,e2⟩,c,h⟩ := bind_ok.mp h
  obtain ⟨it,start_,h⟩ := bind_ok.mp h
  cases same start_
  obtain ⟨flat,ran,h⟩ := bind_ok.mp h
  cases same h
  have both := ParLaws.gives_zip (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U64)
    (right := rayon.slice.IterMut.Insts.RayonIterIndexedParallelIteratorMutT (alloc.vec.Vec (Std.U32 × Std.Usize)))
    (ParLaws.gives_chunks_mut par words width) (ParLaws.gives_iter_mut par all_)
  obtain ⟨zs,num,_n1,_n2⟩ := ParLaws.numbered_ok ((bald_par.pieces width.val words).zip all_.val) 0 (by
    have := all_.property
    rw [List.length_zip]
    omega)
  obtain ⟨items,drive,all_is⟩ := ParLaws.gives_enumerate (inst := rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair _ _) both num
  simp only [rayon.iter.ParallelIterator.for_each.default,rayon.iter.ParallelIterator.ForEach.run] at c
  obtain ⟨items',drive',c⟩ := bind_ok.mp c
  cases same (drive.symm.trans drive')
  obtain ⟨out,calls,c⟩ := bind_ok.mp c
  obtain ⟨after,put,c⟩ := bind_ok.mp c
  cases same c
  rw [all_is] at calls
  have calls := each_all calls
  have nums := numbered_all num
  clear c
  unfold bald_par.LendsTwo.put at put
  obtain ⟨z,put1,c1⟩ := bind_ok.mp put
  cases same c1
  obtain ⟨a1,one,put2⟩ := bind_ok.mp put1
  obtain ⟨m1,two,c2⟩ := bind_ok.mp put2
  cases same c2
  have two := ParLaws.iter_mut_put two
  obtain ⟨many,words_⟩ := pieces_back width_ one rfl
  rw [words_is] at many words_
  rw [width_] at nums
  generalize n_ : p.words.val.length = n at many
  have fits : n < 2^64 := by
    have := p.words.property
    have : Std.Usize.max < 2^64 := by simp only [Std.Usize.max,Std.Usize.numBits,UScalarTy.numBits,wide]; decide
    omega
  -- What each worker did.
  have worker : ∀ k (lt : k < out.length), out[k].1.val.length = min (2^16) (n - k*2^16) ∧
      (∀ i < min (2^16) (n - k*2^16), Gave M W (entryAt first.val (k*2^16+i)) (k*2^16+i) (word p (k*2^16+i)) (wordAt out[k].1.val i)) ∧
      out[k].2.val.map numbers = (List.range (min (2^16) (n - k*2^16))).filterMap fun i => grant W (entryAt first.val (k*2^16+i)) (k*2^16+i) (word p (k*2^16+i)) := by
    intro k lt
    have sum : k*2^16 + min (2^16) (n - k*2^16) < 2^64 := by
      have := Nat.min_le_right (2^16) (n - k*2^16)
      have : k*2^16 ≤ n := by omega
      omega
    have ltz : k < zs.length := by rw [calls.length_eq]; exact lt
    have call := (List.forall₂_iff_get.mp calls).2 k ltz lt
    simp only [List.get_eq_getElem] at call
    have item := congrArg (·[k]?) nums
    simp only [List.getElem?_map,List.getElem?_eq_getElem ltz,Option.map_some,List.getElem?_zipIdx,Nat.zero_add] at item
    generalize zs[k] = z at call item
    obtain ⟨part,w,f0⟩ := z
    obtain ⟨q,q_,item⟩ := Option.map_eq_some_iff.mp item.symm
    obtain ⟨rfl,k_⟩ := Prod.mk.inj item
    dsimp only at k_
    obtain ⟨w_,_⟩ := List.getElem?_zip_eq_some.mp q_
    dsimp only at w_
    have w_ : w.val = (p.words.val.drop (k*2^16)).take (2^16) := by
      obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp w_
      rw [← words_is]
      exact ParLaws.pieces_get ..
    have len : w.val.length = min (2^16) (n - k*2^16) := by rw [w_,List.length_take,List.length_drop,n_]
    have small : part.val*2^16 < 2^64 := by rw [← k_]; exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) sum
    generalize out[k] = o at call
    obtain ⟨w',f⟩ := o
    obtain ⟨start,mul,call⟩ := bind_ok.mp call
    have start_ : start.val = k*2^16 := by
      rw [k_,← width_]
      first
      | have := UScalar.mul_equiv part width
        have e : UScalar.mul part width = ok start := mul
        rw [e] at this
        exact this.2.1
      | cases same mul
        refine (UScalar.wrapping_mul_val_eq ..).trans (Nat.mod_eq_of_lt ?_)
        rw [width_]
        have : UScalar.size .Usize = 2^64 := PeLevelRust.size64 wide
        rw [this]; exact small
    obtain ⟨⟨f1,w1⟩,did,call⟩ := bind_ok.mp call
    cases same call
    obtain ⟨a,b,c⟩ := provide_part_ok wide (by rw [start_,len]; exact sum) member_ wanted did
    rw [len,start_] at b c
    have old : ∀ i < min (2^16) (n - k*2^16), wordAt w.val i = word p (k*2^16+i) := fun i lt => by
      have cut_ : ∀ {B K : Nat}, i < B → ((p.words.val.drop K).take B)[i]? = p.words.val[K+i]? := fun lt => by
        rw [List.getElem?_take_of_lt lt,List.getElem?_drop]
      unfold wordAt word
      rw [w_,cut_ (Nat.lt_of_lt_of_le lt (Nat.min_le_left ..))]
    refine ⟨a.trans len,fun i lt => ?_,?_⟩
    · rw [← old i lt]; exact b i lt
    · rw [c]
      refine filterMap_same fun i mem => ?_
      rw [old i (List.mem_range.mp mem)]
  refine ⟨rfl,?_,fun id lt => ?_,?_⟩
  · show (back0 a1.slice).val.length = n
    rw [back0_,words_.same]; exact n_
  · have lt' : id/2^16 < out.length := by omega
    obtain ⟨len,gave,_⟩ := worker _ lt'
    have inner : id % 2^16 < min (2^16) (n - id/2^16*2^16) := by omega
    have e : id/2^16*2^16 + id%2^16 = id := by omega
    have y := words_.value (id/2^16) (id%2^16) lt' (by rw [List.getElem?_eq_getElem lt']; exact Nat.lt_of_lt_of_eq inner len.symm)
    rw [e,List.getElem?_eq_getElem lt'] at y
    have := gave _ inner
    rw [e] at this
    have w_ : word ⟨back0 a1.slice,p.spilled⟩ id = wordAt out[id/2^16].1.val (id%2^16) := by
      unfold word wordAt
      show ((back0 a1.slice).val[id]?.map _).getD _ = _
      rw [back0_,y]; rfl
    rw [w_]; exact this
  · have all : fetches.val = (out.map (·.2.val)).flatten := by
      unfold Providers.provide_all_loop at ran
      have rows : (back2 m1.slice).val = out.map (·.2) := by rw [back2_]; exact two
      rw [show out.map (·.2.val) = (out.map (·.2)).map (·.val) by rw [List.map_map]; rfl,← rows]
      refine ForLoops.over (rem := fun v : alloc.vec.into_iter.IntoIter (alloc.vec.Vec (Std.U32 × Std.Usize)) => alloc.vec.Vec.val v)
        (inv := fun seen (x : alloc.vec.Vec (Std.U32 × Std.Usize)) => x.val = (seen.map (·.val)).flatten) (post := fun x => x.val = ((back2 m1.slice).val.map (·.val)).flatten) ran (by simp [alloc.vec.Vec.new]) ?_
      rintro seen jt x r cut here run
      unfold Providers.provide_all_loop.body at run
      obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
      have next := ForLoops.reads_vec _ _ _ next
      cases o with
      | none => cases same run; exact ⟨next,fun y => y⟩
      | some v =>
        obtain ⟨x1,ext,run⟩ := bind_ok.mp run
        cases same run
        exact ⟨v,next,by rw [extended ext,here]; simp⟩
    rw [all,List.map_flatten]
    have each_ : (out.map (·.2.val)).map (List.map numbers) = (List.range out.length).map fun k => ((List.range (min (2^16) (n - k*2^16))).map (k*2^16 + ·)).filterMap
        fun id => grant W (entryAt first.val id) id (word p id) := by
      apply List.ext_getElem (by simp)
      intro k h1 h2
      simp only [List.getElem_map,List.getElem_range,List.filterMap_map]
      exact (worker k (by simpa using h1)).2.2
    rw [each_,← List.flatMap_def,← List.filterMap_flatMap,range_pieces]
    congr 2
    omega
#print axioms provide_all_ok

end PeQueueRust
