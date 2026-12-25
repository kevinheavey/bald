import FrameFirsts

/-! The output records that one worker makes of a section are those that the collector for small links adds. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_collect bald_eh_frame_collect.bald_layout_script_types bald_eh_frame_collect.bald_input_types
open FrameGather FrameShare FrameCount
namespace FrameRun

variable {σ : Type} [Foreign σ] [ForeignCalls σ] {K : Type} [DecidableEq K]

abbrev next (r : parallel.Run) := parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.next r

private theorem skip {r r' : parallel.Run} (h : next r = next r') : ∀ n, bald_par.exactly next n r = bald_par.exactly next n r'
  | 0 => by simp only [bald_par.exactly,h]
  | n+1 => by simp only [bald_par.exactly,h]

theorem lengths_le (s : InputSectionId) : ∀ (rs : List Rec) (ks met : List K) (its : List (Item K)) (out : List (Item K × Nat)),
    items s met rs ks = some its → lengths (adds out its) ≤ bytes rs
  | [], _, _, _, _, is => by cases is; simp [adds,lengths]
  | r :: rs, ks, met, _, out, is => by
    have cut : bytes (r :: rs) = r.len.val+bytes rs := by simp [bytes]
    rcases items_cons is with ⟨f,k,rest,_,is',rfl⟩ | ⟨f,k,ks',rest,rfl,is',rfl⟩
    · have := lengths_le s rs ks met rest (place out ⟨s,r,k⟩) is'
      rw [adds,lengths_append,cut]; simp [f,lengths] at this ⊢; omega
    · have := lengths_le s rs ks' _ rest (place out ⟨s,r,k⟩) is'
      rw [adds,lengths_append,cut]; simp only [f]; split <;> [skip; split] <;> simp [lengths] at this ⊢ <;> omega

theorem made (mine : Nat → Bool) (s : InputSectionId) (every : List K) (fin : List (Item K × Nat)) :
    ∀ (rs : List Rec) (ks met : List K) (its : List (Item K)) (out : List (Item K × Nat)) (r : parallel.Run) (c : Nat),
    r.section = s → r.records.val.drop r.next.val = rs → items s met rs ks = some its → every = met ++ ks → r.met.val = met.length →
    (rows c rs).length = ks.length → New mine out met.length ks → (∀ k ∈ met, (owner out k).isSome) →
    (∀ (j : Nat) k, every[j]? = some k → ∃ id : Std.U32, r.cies.val[j]? = some (id,mine j) ∧ owner fin k = some id.val) →
    (∃ more, fin = its.foldl place out ++ more) → r.left.val = (adds out its).length → r.out_off.val+bytes rs < 2^64 →
    ∃ fs, bald_par.exactly next r.left.val r = ok fs ∧ List.Forall₂ Draws fs (adds out its) ∧
      FrameCollect.Tight r.out_off.val fs (r.out_off.val+lengths (adds out its)) := by
  intro rs
  induction rs with
  | nil =>
    intro ks met its out r c _ at_ is _ _ _ _ _ _ _ left _
    cases is
    simp only [adds,List.length_nil] at left
    refine ⟨[],?_,by simp [adds],by simp [adds,lengths,FrameCollect.Tight]⟩
    have past : ¬ r.next < Slice.len r.records := by
      have : r.records.val.length ≤ r.next.val := by simpa using at_
      simp; exact this
    have stop : parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.next_loop r.section r.records r.next r.cies r.met r.out_off r.left =
        ok (none,r.next,r.met,r.out_off,r.left) := LoopRounds.last (by
      simp only [parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.next_loop.body,past,ite_false])
    rw [left]
    simp only [bald_par.exactly,next,parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.next,stop,bind_ok,uncurry,
      Option.isSome_none,Bool.false_eq_true,ite_false]
  | cons x rs ih =>
    intro ks met its out r c sec at_ is every_ metIs same new known ids more left small
    have inside : r.next.val < r.records.val.length := by
      by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at at_; cases at_
    have here : r.records.val[r.next.val]? = some x := by
      have := congrArg List.head? at_; simpa [List.head?_drop] using this
    have rest : r.records.val.drop (r.next.val+1) = rs := by
      rw [← List.tail_drop,at_]; rfl
    have room := r.records.property
    have within : r.next < Slice.len r.records := by simp; exact inside
    obtain ⟨n,add,wrap,isn⟩ := Straight.plusSize r.next 1#usize (by simp; omega)
    have isn : n.val = r.next.val+1 := by simpa using isn
    have cut : bytes (x :: rs) = x.len.val+bytes rs := by simp [bytes]
    rw [cut] at small
    obtain ⟨off,addo,wrapo,iso⟩ := Straight.plus64 r.out_off (core.convert.num.FromU64U32.from x.len) (by
      simp [Std.U64.max,Std.U64.numBits]; omega)
    have iso : off.val = r.out_off.val+x.len.val := by simpa using iso
    have pure_ {α : Type} (x : α) : lift x = ok x := rfl
    -- What the run does after a record that it returns.
    have returns (f : Frag) (e : Item K × Nat) (ks' met' : List K) (its' : List (Item K)) (m : Std.Usize) (c' : Nat) (key : K)
        (draws : Draws f e) (at' : f.out_off = r.out_off) (long : f.len = x.len) (item : e.1 = ⟨s,x,key⟩)
        (are : adds out its = e :: adds (place out ⟨s,x,key⟩) its') (fold : its.foldl place out = its'.foldl place (place out ⟨s,x,key⟩))
        (go : ∀ l : Std.Usize, r.left - 1#usize = ok l → Std.Usize.wrapping_sub r.left 1#usize = l →
          next r = ok (some f,{r with next := n, met := m, out_off := off, left := l}))
        (is' : items s met' rs ks' = some its') (every' : every = met' ++ ks') (metIs' : m.val = met'.length)
        (same' : (rows c' rs).length = ks'.length) (new' : New mine (place out ⟨s,x,key⟩) met'.length ks')
        (known' : ∀ k ∈ met', (owner (place out ⟨s,x,key⟩) k).isSome) :
        ∃ fs, bald_par.exactly next r.left.val r = ok fs ∧ List.Forall₂ Draws fs (adds out its) ∧
          FrameCollect.Tight r.out_off.val fs (r.out_off.val+lengths (adds out its)) := by
      rw [are,List.length_cons] at left
      obtain ⟨l,sub,wraps,isl⟩ := Straight.minusSize r.left 1#usize (by simp; omega)
      have isl : l.val = r.left.val-1 := by simpa using isl
      obtain ⟨fs,run,draw,tight⟩ := ih ks' met' its' (place out ⟨s,x,key⟩) {r with next := n, met := m, out_off := off, left := l} c' sec
        (by simp only [isn]; exact rest) is' every' metIs' same' new' known' ids (by rw [← fold]; exact more) (by simp only; omega) (by simp only; omega)
      simp only at run tight
      refine ⟨f :: fs,?_,by rw [are]; exact .cons draws draw,?_⟩
      · rw [show r.left.val = l.val+1 by omega]
        simp only [bald_par.exactly,go l sub wraps,bind_ok,uncurry,run]
      · have total : lengths (adds out its) = x.len.val+lengths (adds (place out ⟨s,x,key⟩) its') := by
          rw [are]; simp [lengths,item]
        refine ⟨congrArg UScalar.val at',?_⟩
        rw [long,total,← Nat.add_assoc,← iso]
        exact tight
    rcases items_cons is with ⟨f,k,later,named,is',rfl⟩ | ⟨f,k,ks',later,rfl,is',rfl⟩
    · have old := known k (List.mem_of_getElem? named)
      obtain ⟨place_,own⟩ := Option.isSome_iff_exists.mp old
      have low := (List.getElem?_eq_some_iff.mp named).1
      obtain ⟨id,there,final⟩ := ids x.payload.val k (by rw [every_,List.getElem?_append_left low]; exact named)
      have agree : id.val = place_ := by
        obtain ⟨more,rfl⟩ := more
        rw [fold_adds,List.append_assoc] at final
        have := owner_more own (adds out (⟨s,x,k⟩ :: later) ++ more)
        rw [final] at this; exact Option.some.inj this
      refine returns ⟨r.section,x.in_off,x.len,r.out_off,.Fde id x.pc_enc⟩ (⟨s,x,k⟩,place_) ks met later r.met (c+1) k
        ⟨sec,rfl,rfl,by simp only [f,ite_true]; exact ⟨id,rfl,agree⟩⟩ rfl rfl rfl (by rw [adds]; simp [f,own]) rfl ?_ is' every_ metIs
        (by simpa [rows,f] using same) (new.fde f) (fun k' m => (known_place ..).mpr (.inl (known k' m)))
      intro l sub wraps
      have both := And.intro (And.intro (And.intro add wrap) (And.intro addo wrapo)) (And.intro (And.intro sub wraps) @pure_)
      have entry : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (EhFrameFragmentId × Bool)) r.cies (UScalar.cast .Usize x.payload) =
          ok (id,mine x.payload.val) := at_vec (by simpa using there)
      have run : parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.next_loop r.section r.records r.next r.cies r.met r.out_off r.left =
          ok (some ⟨r.section,x.in_off,x.len,r.out_off,.Fde id x.pc_enc⟩,n,r.met,off,l) := LoopRounds.last (by
        simp only [parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.next_loop.body,within,ite_true,at_slice here,bind_ok,uncurry,both,
          is_cie_exact,f,Bool.not_true,Bool.false_eq_true,ite_false,entry])
      simp only [next,parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.next,run,bind_ok,uncurry]
    · have off_ : rows c (x :: rs) = (c,x.len.val) :: rows c rs := by simp [rows,f]
      rw [off_] at same
      obtain ⟨id,there,final⟩ := ids r.met.val k (by rw [every_,metIs,List.getElem?_append_right (Nat.le_refl _)]; simp)
      have low := (List.getElem?_eq_some_iff.mp there).1
      have room' := r.cies.property
      obtain ⟨m,addm,wrapm,ism⟩ := Straight.plusSize r.met 1#usize (by simp; omega)
      have ism : m.val = r.met.val+1 := by simpa using ism
      have head := new.head
      have entry : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (EhFrameFragmentId × Bool)) r.cies r.met =
          ok (id,mine r.met.val) := at_vec there
      have known' : ∀ k' ∈ met ++ [k], (owner (place out ⟨s,x,k⟩) k').isSome := by
        intro k' mem
        rcases List.mem_append.mp mem with mem | mem
        · exact (known_place ..).mpr (.inl (known k' mem))
        · cases List.mem_singleton.mp mem; exact (known_place ..).mpr (.inr ⟨f,rfl⟩)
      have new' : New mine (place out ⟨s,x,k⟩) (met ++ [k]).length ks' := by simpa using new.cie (x := ⟨s,x,k⟩) f rfl
      cases own : mine met.length with
      | true =>
        rw [own] at head
        have fresh : owner out k = none := by simpa using head
        obtain ⟨kind,cie⟩ : ∃ kind, cie_fragment x = ok (.Cie kind) := by
          simp only [cie_fragment,RecKind.Insts.CoreCmpPartialEqRecKind.eq,bind_ok]
          split <;> exact ⟨_,rfl⟩
        refine returns ⟨r.section,x.in_off,x.len,r.out_off,.Cie kind⟩ (⟨s,x,k⟩,out.length) ks' (met ++ [k]) later m c k
          ⟨sec,rfl,rfl,by simp only [f,Bool.false_eq_true,ite_false]; exact ⟨kind,rfl⟩⟩ rfl rfl rfl (by rw [adds]; simp [f,fresh]) rfl ?_ is'
          (by simp [every_]) (by simp [ism,metIs]) (by simpa using same) new' known'
        intro l sub wraps
        have both := And.intro (And.intro (And.intro add wrap) (And.intro addo wrapo)) (And.intro (And.intro sub wraps) (And.intro (And.intro addm wrapm) @pure_))
        have run : parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.next_loop r.section r.records r.next r.cies r.met r.out_off r.left =
            ok (some ⟨r.section,x.in_off,x.len,r.out_off,.Cie kind⟩,n,m,off,l) := LoopRounds.last (by
          simp only [parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.next_loop.body,within,ite_true,at_slice here,bind_ok,uncurry,both,
            is_cie_exact,f,Bool.not_false,entry,metIs,own,cie])
        simp only [next,parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.next,run,bind_ok,uncurry]
      | false =>
        rw [own] at head
        have there' : (owner out k).isSome = true := by simpa using head
        have kept : place out ⟨s,x,k⟩ = out := by simp [place,f,there']
        have same_ : adds out (⟨s,x,k⟩ :: later) = adds out later := by rw [adds,kept]; simp [f,there']
        rw [same_] at left ⊢
        rw [kept] at new' known'
        obtain ⟨fs,run,draw,tight⟩ := ih ks' (met ++ [k]) later out {r with next := n, met := m} c sec (by simp only [isn]; exact rest) is'
          (by simp [every_]) (by simp [ism,metIs]) (by simpa using same) new' known' ids (by rw [List.foldl_cons,kept] at more; exact more) left
          (by simp only; omega)
        refine ⟨fs,(skip ?_ _).trans run,draw,tight⟩
        have both := And.intro (And.intro (And.intro add wrap) (And.intro addm wrapm)) @pure_
        have step : parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.next_loop r.section r.records r.next r.cies r.met r.out_off r.left =
            parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.next_loop r.section r.records n r.cies m r.out_off r.left := LoopRounds.more (by
          simp only [parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.next_loop.body,within,ite_true,at_slice here,bind_ok,uncurry,both,
            is_cie_exact,f,Bool.not_false,entry,metIs,own,Bool.false_eq_true,ite_false])
        simp only [next,parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.next,step]

end FrameRun
