import IfuncPlaces
/-! The IFUNCs of a whole link. Each file has a list of the names that it uses, and one of those whose address its code computes. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases
set_option linter.unusedSimpArgs false
namespace IfuncSlots
open MapLooks
open bald_got_key (GotTarget)
open bald_iplt_table (IpltTable IpltSlotId)
variable {σ : Type} [Foreign σ]

/-- The names whose address the code of this file computes. -/
def direct (s : bald_reloc_scan.ScanResult) : List GotTarget := match s.canonical_ifuncs with
  | some v => v.val
  | none => []

/-- A loop over a list keeps an invariant about the part that it has seen. -/
theorem each {α σ β : Type} (body : core.slice.iter.Iter α × σ → Result (ControlFlow (core.slice.iter.Iter α × σ) β)) (s : Slice α) (I : List α → σ → Prop) (Q : β → Prop)
    (step : ∀ n x xs a, s.val.drop n = x :: xs → I (s.val.take n) a → ∃ b, body (⟨s,n⟩,a) = ok (.cont (⟨s,n+1⟩,b)) ∧ I (s.val.take n ++ [x]) b)
    (done_ : ∀ n a, s.val.drop n = [] → I s.val a → ∃ b, body (⟨s,n⟩,a) = ok (.done b) ∧ Q b) {a : σ} (start : I [] a) : ∃ b, loop body (⟨s,0⟩,a) = ok b ∧ Q b := by
  refine LoopRun.run body s.val.length (fun n x => ∃ a, x = (⟨s,n⟩,a) ∧ I (s.val.take n) a) Q ?_ 0 _ ⟨a,rfl,by simpa using start⟩
  rintro n _ ⟨a,rfl,i⟩
  cases d : s.val.drop n with
  | nil => exact .inr (done_ n a d (by rwa [List.take_of_length_le (List.drop_eq_nil_iff.1 d)] at i))
  | cons x xs =>
    obtain ⟨inside,more⟩ := took d
    obtain ⟨b,run,i⟩ := step n x xs a d i
    exact .inl ⟨_,run,inside,b,rfl,by rwa [more]⟩

/-- Two names with one slot are the same name if there are as many slots as names. -/
theorem alone {Same : GotTarget → GotTarget → Prop} {t : IpltTable} (h : Stubs Same t) (count : t.slots.entries.length = t.keys.val.length) {a b : GotTarget} {s : IpltSlotId}
    (x : look t.slots a = some s) (y : look t.slots b = some s) : a = b := by
  by_contra ne
  have known : ∀ k, look t.slots k ≠ none → k ∈ t.slots.entries.map (·.1) := by
    intro k yes
    unfold look at yes
    simp only [ne_eq,Option.map_eq_none_iff,List.find?_eq_none,not_forall] at yes
    obtain ⟨e,mem,is⟩ := yes
    exact List.mem_map.2 ⟨e,mem,by simpa using (by simpa using is : k = e.1).symm⟩
  -- The keys are different names, and one of the two is none of them.
  have distinct : t.keys.val.Nodup := by
    rw [List.nodup_iff_injective_get]
    rintro ⟨i,hi⟩ ⟨j,hj⟩ e
    obtain ⟨u,lu,vu⟩ := h.own i _ (List.getElem?_eq_getElem hi)
    obtain ⟨v,lv,vv⟩ := h.own j _ (List.getElem?_eq_getElem hj)
    have e : t.keys.val[i] = t.keys.val[j] := e
    rw [e,lv] at lu
    cases lu
    exact Fin.ext (vu.symm.trans vv)
  have other : ∀ c, look t.slots c = some s → c ∈ t.keys.val → t.keys.val[s.val]? = some c := by
    intro c at_ mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.1 mem
    obtain ⟨u,lu,vu⟩ := h.own i _ (List.getElem?_eq_getElem hi)
    rw [at_] at lu
    cases lu
    rw [vu]; exact List.getElem?_eq_getElem hi
  obtain ⟨c,at_,no⟩ : ∃ c, look t.slots c = some s ∧ c ∉ t.keys.val := by
    by_cases m : a ∈ t.keys.val
    · refine ⟨b,y,fun n => ne ?_⟩
      have := (other a x m).symm.trans (other b y n)
      exact Option.some.inj this
    · exact ⟨a,x,m⟩
  have sub : (c :: t.keys.val) ⊆ t.slots.entries.map (·.1) := by
    intro k mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact known _ (by rw [at_]; simp)
    · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.1 mem
      obtain ⟨u,lu,_⟩ := h.own i _ (List.getElem?_eq_getElem hi)
      exact known _ (by rw [lu]; simp)
  have := ((List.nodup_cons.2 ⟨no,distinct⟩).subperm sub).length_le
  simp at this
  omega

/-- **All names with one stub have it as their address, or none has**, whichever files use them. The names whose address some code computes have it. -/
theorem link_shares {Same : GotTarget → GotTarget → Prop} (t : IpltTable) (h : Stubs Same t) (scans : Slice bald_reloc_scan.ScanResult) (canonical : std.collections.hash.set.HashSet GotTarget)
    (among : ∀ s ∈ scans.val, ∀ k ∈ direct s, ∃ r ∈ scans.val, k ∈ r.ifunc_targets.val) (first : ∀ k, k ∈ canonical.keys ↔ ∃ s ∈ scans.val, k ∈ direct s)
    (slots : ∀ s ∈ scans.val, ∀ k ∈ s.ifunc_targets.val, look t.slots k ≠ none) (few : t.slots.entries.length ≤ Std.Usize.max) :
    ∃ c, stubs.share_marked t scans canonical = ok c ∧ (∀ s ∈ scans.val, ∀ k ∈ direct s, k ∈ c.keys) ∧
      ∀ r ∈ scans.val, ∀ a ∈ r.ifunc_targets.val, ∀ s ∈ scans.val, ∀ b ∈ s.ifunc_targets.val, look t.slots a = look t.slots b → (a ∈ c.keys ↔ b ∈ c.keys) := by
  have among' : ∀ s ∈ scans.val, ∀ k ∈ direct s, ∃ r, look t.slots k = some r ∧ r.val < t.keys.val.length := by
    intro s ms k mk
    obtain ⟨r,mr,m⟩ := among s ms k mk
    obtain ⟨x,at_⟩ := Option.ne_none_iff_exists'.1 (slots r mr k m)
    obtain ⟨j,key,_⟩ := h.right k x at_
    exact ⟨x,at_,(List.getElem?_eq_some_iff.1 key).1⟩
  have used : ∀ r ∈ scans.val, ∀ k ∈ r.ifunc_targets.val, ∃ x, look t.slots k = some x ∧ x.val < t.keys.val.length := by
    intro r mr k m
    obtain ⟨x,at_⟩ := Option.ne_none_iff_exists'.1 (slots r mr k m)
    obtain ⟨j,key,_⟩ := h.right k x at_
    exact ⟨x,at_,(List.getElem?_eq_some_iff.1 key).1⟩
  have sizes : ∃ n, std.collections.hash.map.HashMap.len t.slots = ok n ∧ (n = alloc.vec.Vec.len t.keys → t.slots.entries.length = t.keys.val.length) := by
    obtain ⟨n,run,is⟩ := Straight.result (std.collections.hash.map.HashMap.len.step_spec t.slots few)
    exact ⟨n,run,fun e => by rw [← is,e]; simp⟩
  obtain ⟨n,len,same⟩ := sizes
  unfold stubs.share_marked
  simp only [len,bind_ok]
  by_cases e : n = alloc.vec.Vec.len t.keys
  · simp only [e,ite_true]
    refine ⟨canonical,rfl,fun s ms k mk => (first k).2 ⟨s,ms,mk⟩,fun r mr a ma s ms b mb eq => ?_⟩
    obtain ⟨x,at_,_⟩ := used r mr a ma
    rw [alone h (same e) at_ (eq ▸ at_)]
  obtain ⟨blank,made,wide_,all_⟩ : ∃ v : alloc.vec.Vec Bool, alloc.vec.from_elem_global core.clone.CloneBool false (alloc.vec.Vec.len t.keys) = ok v ∧ v.val.length = t.keys.val.length ∧ ∀ i : Nat, v.val[i]? ≠ some true := by
    obtain ⟨v,run,is⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false (alloc.vec.Vec.len t.keys) (by simp [core.clone.CloneBool]))
    refine ⟨v,run,by simp [is],fun i x => ?_⟩
    have := List.mem_of_getElem? x
    simp [is] at this
  -- The slots of the names whose address some code computes.
  obtain ⟨marks,mark,size,marked_⟩ := each (fun (x : core.slice.iter.Iter bald_reloc_scan.ScanResult × alloc.vec.Vec Bool) => stubs.share_marked_loop0.body t.slots t.keys t.canonical t.resolver_words x.1 x.2) scans
    (fun l v => v.val.length = t.keys.val.length ∧ ∀ i : Nat, v.val[i]? = some true ↔ ∃ s ∈ l, ∃ k ∈ direct s, ∃ x, look t.slots k = some x ∧ x.val = i)
    (fun v => v.val.length = t.keys.val.length ∧ ∀ i : Nat, v.val[i]? = some true ↔ ∃ s ∈ scans.val, ∃ k ∈ direct s, ∃ x, look t.slots k = some x ∧ x.val = i) (by
      rintro n s rest v d ⟨size,q⟩
      obtain ⟨next,_,mem⟩ := LoopRounds.item scans n s rest d
      have q' (w : alloc.vec.Vec Bool) (more : ∀ i : Nat, w.val[i]? = some true ↔ v.val[i]? = some true ∨ ∃ k ∈ direct s, ∃ x, look t.slots k = some x ∧ x.val = i) :
          ∀ i : Nat, w.val[i]? = some true ↔ ∃ r ∈ scans.val.take n ++ [s], ∃ k ∈ direct r, ∃ x, look t.slots k = some x ∧ x.val = i := by
        intro i
        rw [more,q]
        simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left]
      cases c : s.canonical_ifuncs with
      | none => exact ⟨v,by simp only [stubs.share_marked_loop0.body,next,bind_ok,uncurry,c],size,q' v fun i => by simp [direct,c]⟩
      | some names =>
        have names_ : direct s = names.val := by simp [direct,c]
        obtain ⟨w,run,same_,q''⟩ := marked t (alloc.vec.Vec.deref names) (alloc.vec.Vec.deref v) (by
          intro k m
          obtain ⟨x,at_,small⟩ := among' s mem k (by rw [names_]; simpa [alloc.vec.Vec.deref] using m)
          exact ⟨x,at_,by simpa [alloc.vec.Vec.deref,size] using small⟩)
        have back : (alloc.vec.Vec.deref_mut v).1 = alloc.vec.Vec.deref v := by
          simp only [alloc.vec.Vec.deref_mut,alloc.vec.Vec.deref]
          apply Slice.ext; exact (Slice.from_val _ _).symm
        have value : ((alloc.vec.Vec.deref_mut v).2 w).val = w.val := rfl
        refine ⟨(alloc.vec.Vec.deref_mut v).2 w,by simp only [stubs.share_marked_loop0.body,next,bind_ok,uncurry,c,lift,back,run],?_,q' _ fun i => ?_⟩
        · rw [value]; simpa [alloc.vec.Vec.deref,size] using same_
        · have := q'' i
          rw [names_,value]
          simpa [alloc.vec.Vec.deref] using this) (by
      rintro n v d ⟨size,q⟩
      exact ⟨v,by simp only [stubs.share_marked_loop0.body,LoopRounds.noItem scans n d,bind_ok,uncurry],size,q⟩) (a := blank) ⟨wide_,fun i => by simp [all_]⟩
  -- The names with these slots.
  obtain ⟨c,share,has⟩ := each (fun (x : core.slice.iter.Iter bald_reloc_scan.ScanResult × std.collections.hash.set.HashSet GotTarget) => stubs.share_marked_loop1.body t.slots t.keys t.canonical t.resolver_words marks x.1 x.2) scans
    (fun l c => ∀ k, k ∈ c.keys ↔ k ∈ canonical.keys ∨ ∃ s ∈ l, k ∈ s.ifunc_targets.val ∧ ∃ x, look t.slots k = some x ∧ marks.val[x.val]? = some true)
    (fun c => ∀ k, k ∈ c.keys ↔ k ∈ canonical.keys ∨ ∃ s ∈ scans.val, k ∈ s.ifunc_targets.val ∧ ∃ x, look t.slots k = some x ∧ marks.val[x.val]? = some true) (by
      rintro n s rest c d q
      obtain ⟨next,_,mem⟩ := LoopRounds.item scans n s rest d
      obtain ⟨c',run,q'⟩ := stubs_shared t (alloc.vec.Vec.deref s.ifunc_targets) (alloc.vec.Vec.deref marks) c (by
        intro k m
        obtain ⟨x,at_,small⟩ := used s mem k (by simpa [alloc.vec.Vec.deref] using m)
        exact ⟨x,at_,by simpa [alloc.vec.Vec.deref,size] using small⟩)
      refine ⟨c',by simp only [stubs.share_marked_loop1.body,next,bind_ok,uncurry,run],fun k => ?_⟩
      have more := q' k
      simp only [alloc.vec.Vec.deref,Slice.from_val] at more
      rw [more,q k]
      simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left,or_assoc]) (by
      rintro n c d q
      exact ⟨c,by simp only [stubs.share_marked_loop1.body,LoopRounds.noItem scans n d,bind_ok,uncurry],q⟩) (a := canonical) (fun k => by simp)
  have all : ∀ r ∈ scans.val, ∀ k ∈ r.ifunc_targets.val, k ∈ c.keys ↔ ∃ x, look t.slots k = some x ∧ marks.val[x.val]? = some true := by
    intro r mr k m
    rw [has]
    refine ⟨?_,fun y => .inr ⟨r,mr,m,y⟩⟩
    rintro (y | ⟨_,_,_,y⟩)
    · obtain ⟨s,ms,mk⟩ := (first k).1 y
      obtain ⟨x,at_,_⟩ := among' s ms k mk
      exact ⟨x,at_,(marked_ _).2 ⟨s,ms,k,mk,x,at_,rfl⟩⟩
    · exact y
  refine ⟨c,?_,fun s ms k mk => (has k).2 (.inl ((first k).2 ⟨s,ms,mk⟩)),fun r mr a ma s ms b mb eq => by rw [all r mr a ma,all s ms b mb,eq]⟩
  simp only [e,ite_false,made,bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,stubs.share_marked_loop0,stubs.share_marked_loop1]
  refine (Straight.pass mark _).trans ?_
  exact share

/-- What the notes of one file do: some sets gain the names whose address its code computes, and in LLD mode these are no IFUNCs any more. -/
structure Noted (how : stubs.Uses) (names : List GotTarget) (flags flags' : Slice Std.U8) (canonical canonical' direct direct' : List GotTarget) : Prop where
  stub : ∀ k, k ∈ canonical' ↔ k ∈ canonical ∨ k ∈ names ∧ how.descriptor_direct = false ∧ (how.lld = true ∨ how.gnu_canonical = true)
  own : ∀ k, k ∈ direct' ↔ k ∈ direct ∨ k ∈ names ∧ how.separate_direct = true
  size : flags'.val.length = flags.val.length
  flag : ∀ g : bald_input_types.GlobalId, ∀ x, flags.val[g.val]? = some x → flags'.val[g.val]? = some
    (if GotTarget.Global g ∈ names ∧ how.descriptor_direct = false ∧ how.lld = true then x &&& ~~~16#u8 else x)

theorem Noted.nothing (how : stubs.Uses) (flags : Slice Std.U8) (c d : List GotTarget) : Noted how [] flags flags c c d d := ⟨by simp,by simp,rfl,by simp⟩

theorem Noted.trans {how : stubs.Uses} {a b : List GotTarget} {f g h : Slice Std.U8} {c d e x y z : List GotTarget} (p : Noted how a f g c d x y) (q : Noted how b g h d e y z) : Noted how (a++b) f h c e x z where
  stub k := by rw [q.stub,p.stub]; simp only [List.mem_append]; tauto
  own k := by rw [q.own,p.own]; simp only [List.mem_append]; tauto
  size := q.size.trans p.size
  flag n v at_ := by
    rw [q.flag n _ (p.flag n v at_)]
    simp only [List.mem_append]
    have twice : v &&& ~~~16#u8 &&& ~~~16#u8 = v &&& ~~~16#u8 := by
      apply UScalar.eq_of_val_eq
      show ((v.bv &&& ~~~16#8) &&& ~~~16#8).toNat = (v.bv &&& ~~~16#8).toNat
      congr 1
      have all : ∀ w : BitVec 8, (w &&& ~~~16#8) &&& ~~~16#8 = w &&& ~~~16#8 := by decide +kernel
      exact all v.bv
    split_ifs <;> first | rfl | exact congrArg some twice | (exfalso; tauto)

theorem one_noted (how : stubs.Uses) (names : Slice GotTarget) (flags : Slice Std.U8) (t : IpltTable) (d : std.collections.hash.set.HashSet GotTarget)
    (known : ∀ g : bald_input_types.GlobalId, GotTarget.Global g ∈ names.val → g.val < flags.val.length) :
    ∃ r, stubs.gather_loop0_loop0 ⟨names,0⟩ how.lld how.gnu_canonical how.separate_direct how.descriptor_direct flags t d = ok r ∧
      r.2.1 = {t with canonical := r.2.1.canonical} ∧ Noted how names.val flags r.1 t.canonical.keys r.2.1.canonical.keys d.keys r.2.2.keys := by
  have insert_ (s : std.collections.hash.set.HashSet GotTarget) (k : GotTarget) : ∃ b s', std.collections.hash.set.HashSet.insert bald_got_key.GotTarget.Insts.CoreCmpEq s k = ok (b,s') ∧
      ∀ j, j ∈ s'.keys ↔ j ∈ s.keys ∨ j = k := by
    refine ⟨_,_,std.collections.hash.set.HashSet.insert.spec bald_got_key.GotTarget.Insts.CoreCmpEq s k (fun y => target_eq y k),fun j => ?_⟩
    split
    · rename_i old
      exact ⟨.inl,fun x => x.elim id fun e => e ▸ old⟩
    · simp only [List.mem_cons]; tauto
  obtain ⟨r,run,q⟩ := each (fun (x : core.slice.iter.Iter GotTarget × Slice Std.U8 × IpltTable × std.collections.hash.set.HashSet GotTarget) =>
      stubs.gather_loop0_loop0.body how.lld how.gnu_canonical how.separate_direct how.descriptor_direct x.1 x.2.1 x.2.2.1 x.2.2.2) names
    (fun l r => r.2.1 = {t with canonical := r.2.1.canonical} ∧ Noted how l flags r.1 t.canonical.keys r.2.1.canonical.keys d.keys r.2.2.keys)
    (fun r => r.2.1 = {t with canonical := r.2.1.canonical} ∧ Noted how names.val flags r.1 t.canonical.keys r.2.1.canonical.keys d.keys r.2.2.keys) (by
      rintro n k ks ⟨f,u,e⟩ dr ⟨same,so_far⟩
      obtain ⟨next,_,mem⟩ := LoopRounds.item names n k ks dr
      -- One name more.
      suffices one : ∃ r : Slice Std.U8 × IpltTable × std.collections.hash.set.HashSet GotTarget,
          stubs.gather_loop0_loop0.body how.lld how.gnu_canonical how.separate_direct how.descriptor_direct ⟨names,n⟩ f u e = ok (.cont (⟨names,n+1⟩,r)) ∧
          r.2.1 = {u with canonical := r.2.1.canonical} ∧ Noted how [k] f r.1 u.canonical.keys r.2.1.canonical.keys e.keys r.2.2.keys by
        obtain ⟨r,run,same',one⟩ := one
        refine ⟨r,run,?_,so_far.trans one⟩
        have same : u = {t with canonical := u.canonical} := same
        have a := congrArg IpltTable.slots same
        have b := congrArg IpltTable.keys same
        have c := congrArg IpltTable.resolver_words same
        rw [same']
        simp only at a b c ⊢
        rw [a,b,c]
      have direct_ : ∃ e', (if how.separate_direct then do let (_,x) ← std.collections.hash.set.HashSet.insert bald_got_key.GotTarget.Insts.CoreCmpEq e k; ok x else ok e) = ok e' ∧
          ∀ j, j ∈ e'.keys ↔ j ∈ e.keys ∨ j ∈ [k] ∧ how.separate_direct = true := by
        cases s : how.separate_direct with
        | false => exact ⟨e,rfl,fun j => by simp⟩
        | true =>
          obtain ⟨b,s',run,is⟩ := insert_ e k
          exact ⟨s',by simp [run],fun j => by simp [is]⟩
      obtain ⟨e',own,own_⟩ := direct_
      obtain ⟨b,c',put,put_⟩ := insert_ u.canonical k
      unfold stubs.gather_loop0_loop0.body
      simp only [next,bind_ok,uncurry]
      cases desc : how.descriptor_direct with
      | true => exact ⟨(f,u,e'),(Straight.pass own _).trans (by simp),rfl,⟨fun j => by simp [desc],own_,rfl,fun g x at_ => by simp [desc,at_]⟩⟩
      | false =>
        cases l : how.lld with
        | false =>
          cases gnu : how.gnu_canonical with
          | false => exact ⟨(f,u,e'),(Straight.pass own _).trans (by simp),rfl,⟨fun j => by simp [l,gnu],own_,rfl,fun g x at_ => by simp [l,at_]⟩⟩
          | true => exact ⟨(f,{u with canonical := c'},e'),(Straight.pass own _).trans (by simp [put]),rfl,⟨fun j => by simp [put_,desc,gnu],own_,rfl,fun g x at_ => by simp [l,at_]⟩⟩
        | true =>
          rcases k with g | ⟨file,sym⟩
          · have inside : g.val < f.val.length := by rw [so_far.size]; exact known g mem
            have small : (UScalar.cast .Usize g : Std.Usize).val = g.val := GotTables.wide g
            obtain ⟨x,read,xv⟩ := Straight.result (Slice.index_usize_spec f (UScalar.cast .Usize g) (by show _ < f.val.length; omega))
            obtain ⟨f',write,fv⟩ := Straight.result (Slice.update_spec f (UScalar.cast .Usize g) (x &&& ~~~16#u8) (by show _ < f.val.length; omega))
            have bit : bald_reloc_scan.GF_IFUNC = ok 16#u8 := by unfold bald_reloc_scan.GF_IFUNC; rfl
            refine ⟨(f',{u with canonical := c'},e'),(Straight.pass own _).trans (by simp only [put,bit,lift,bind_ok,uncurry,Bool.false_eq_true,ite_true,ite_false,bald_input_types.GlobalId.index,read,write]),rfl,
              ⟨fun j => by simp [put_,desc,l],own_,by rw [fv]; simp,fun h y at_ => ?_⟩⟩
            rw [fv]
            simp only [Slice.set_val_eq,List.getElem?_set]
            by_cases e : g.val = h.val
            · obtain rfl : g = h := UScalar.eq_of_val_eq e
              have : x = y := by
                rw [xv]
                have := at_
                simp only [small] at *
                rw [List.getElem?_eq_getElem inside] at this
                exact Option.some.inj this
              simp [small,inside,this,desc,l]
            · have other : GotTarget.Global h ≠ GotTarget.Global g := by rintro ⟨⟩; exact e rfl
              simp [small,e,at_,other]
          · exact ⟨(f,{u with canonical := c'},e'),(Straight.pass own _).trans (by simp [put]),rfl,⟨fun j => by simp [put_,desc,l],own_,rfl,fun g x at_ => by simp [at_]⟩⟩) (by
      rintro n ⟨f,u,e⟩ dr q
      exact ⟨_,by simp only [stubs.gather_loop0_loop0.body,LoopRounds.noItem names n dr,bind_ok,uncurry],q⟩) (a := (flags,t,d)) ⟨rfl,Noted.nothing _ _ _ _⟩
  exact ⟨r,run,q⟩

/-- How many names the files list. -/
def total (l : List bald_reloc_scan.ScanResult) : Nat := (l.map fun s => s.ifunc_targets.val.length).sum

/-- What the files of a link ask of their IFUNCs is in the table: each name that a file uses has a stub, names with one resolver share it, and the sets have
the names whose address some code computes. -/
structure Gathered (place : GotTarget → Option Place) (how : stubs.Uses) (scans : List bald_reloc_scan.ScanResult) (flags flags' : Slice Std.U8) (t : IpltTable)
    (own : std.collections.hash.set.HashSet GotTarget) : Prop where
  shares : ∃ places, Shared place t places
  all : ∀ s ∈ scans, ∀ k ∈ s.ifunc_targets.val, look t.slots k ≠ none
  just : ∀ k, look t.slots k ≠ none → ∃ s ∈ scans, k ∈ s.ifunc_targets.val
  size : t.keys.val.length ≤ total scans
  entries : t.slots.entries.length ≤ total scans
  words : t.resolver_words.keys = []
  noted : Noted how (scans.flatMap direct) flags flags' [] t.canonical.keys [] own.keys

/-- One round of the loop, with the fields of the resolution that it takes apart. -/
private abbrev round (r : bald_resolve_types.Resolution (σ := σ)) (files : Slice (bald_input_types.ObjectFile (σ := σ))) (how : stubs.Uses)
    (x : core.slice.iter.Iter bald_reloc_scan.ScanResult × Slice Std.U8 × IpltTable × std.collections.hash.set.HashSet GotTarget × std.collections.hash.map.HashMap Place IpltSlotId ×
      Slice bald_got_key.GotEntry × Bool) :=
  stubs.gather_loop0.body r how files r.lld_symbol_ranks r.lazy_definitions r.lazy_default_versions
    r.globals r.values r.file_globals r.shards.maps r.shards.keyed
    r.start_stop_defined r.start_stop_renamed r.linker_aliases r.defsym_aliases
    r.has_common r.mixed_tls r.undefined r.undefined_tail r.positional_history
    r.strong_dynamic_references r.absolute_assigned r.fixed_assigned
    r.moving_absolute_assigned r.script_symbols
    r.dso_name_globals r.rejected_symbols r.active_script_provides
    r.script_locals r.inherited_version_nodes r.original_script_defs
    r.discarded_dynamic_sizes r.excluded_visibility r.gc_parents
    r.gc_dead_globals r.undefined_assigned r.script_sections
    r.cross_ref_sections r.debug_unwraps x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2

/-- What holds after some files, with the places that have a slot. -/
private def Upto (place : GotTarget → Option Place) (how : stubs.Uses) (flags : Slice Std.U8) (l : List bald_reloc_scan.ScanResult)
    (x : Slice Std.U8 × IpltTable × std.collections.hash.set.HashSet GotTarget × std.collections.hash.map.HashMap Place IpltSlotId × Slice bald_got_key.GotEntry × Bool) : Prop :=
  Shared place x.2.1 x.2.2.2.1 ∧ Gathered place how l flags x.1 x.2.1 x.2.2.1

/-- One file more. -/
private theorem Upto.more {place how flags l} {f f' : Slice Std.U8} {t u : IpltTable} {places places' : std.collections.hash.map.HashMap Place IpltSlotId} {d d' : std.collections.hash.set.HashSet GotTarget}
    {g g' b b'} (h : Upto place how flags l (f,t,d,places,g,b)) (s : bald_reloc_scan.ScanResult) {c : std.collections.hash.set.HashSet GotTarget} (own : Shared place u places')
    (gains : Gains {t with canonical := c} u s.ifunc_targets.val) (notes : Noted how (direct s) f f' t.canonical.keys c.keys d.keys d'.keys) :
    Upto place how flags (l ++ [s]) (f',u,d',places',g',b') := by
  obtain ⟨_,h⟩ := h
  refine ⟨own,⟨⟨_,own⟩,?_,?_,?_,?_,?_,?_⟩⟩
  · intro r mem k m
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨x,at_⟩ := Option.ne_none_iff_exists'.1 (h.all r mem k m)
      rw [gains.old k x at_]; simp
    · obtain rfl := List.mem_singleton.1 mem
      exact gains.all k m
  · intro k at_
    rcases gains.extra k at_ with at_ | m
    · obtain ⟨r,mem,m⟩ := h.just k at_
      exact ⟨r,List.mem_append_left _ mem,m⟩
    · exact ⟨s,by simp,m⟩
  · have := gains.size; have := h.size
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at *
    omega
  · have := gains.entries; have := h.entries
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at *
    omega
  · rw [gains.resolver]; exact h.words
  · rw [List.flatMap_append,gains.canonical]
    simpa using h.noted.trans notes

/-- **The table of all IFUNCs of a link.** -/
theorem link_gathers (r : bald_resolve_types.Resolution (σ := σ)) (files : Slice (bald_input_types.ObjectFile (σ := σ))) (scans : Slice bald_reloc_scan.ScanResult) (how : stubs.Uses) (flags : Slice Std.U8)
    (place : GotTarget → Option Place) (few : total scans.val < 2^32)
    (knows : ∀ s ∈ scans.val, ∀ k ∈ s.ifunc_targets.val, (if how.lld then ok none else resolver_place files r k) = ok (place k))
    (known : ∀ s ∈ scans.val, ∀ g : bald_input_types.GlobalId, GotTarget.Global g ∈ direct s → g.val < flags.val.length) :
    ∃ longest flags' t own, stubs.gather scans (files,r) how flags ⟨⟨[]⟩,.new _,⟨[]⟩,⟨[]⟩⟩ ⟨[]⟩ = ok (some longest,flags',t,own) ∧ Gathered place how scans.val flags flags' t own := by
  obtain ⟨r_,run,longest,flags',t,own,rfl,done_⟩ := each (round r files how) scans (Upto place how flags) (fun x => ∃ longest flags' t own, x = (some longest,flags',t,own) ∧ Gathered place how scans.val flags flags' t own) (by
      rintro n s rest ⟨f,t,d,places,g,b⟩ dr h
      obtain ⟨next,_,mem⟩ := LoopRounds.item scans n s rest dr
      have room : t.keys.val.length + s.ifunc_targets.val.length < 2^32 := by
        have a := h.2.size
        have b : total (scans.val.take n) + s.ifunc_targets.val.length ≤ total scans.val := by
          conv_rhs => rw [← List.take_append_drop n scans.val,dr]
          simp [total]
        simp only at a
        omega
      -- Longest list so far.
      obtain ⟨g',b',longest⟩ : ∃ g' b', (if alloc.vec.Vec.len s.got > Slice.len g then ok (alloc.vec.Vec.deref s.got,s.deferred_global_addresses) else ok (g,b)) = ok (g',b') := by
        split <;> exact ⟨_,_,rfl⟩
      -- The names that this file uses, in a table with any set.
      have gain (c : std.collections.hash.set.HashSet GotTarget) : ∃ u places', Shared place u places' ∧ Gains {t with canonical := c} u s.ifunc_targets.val ∧
          (s.ifunc_targets.val = [] ∧ u = {t with canonical := c} ∧ places' = places ∨
            s.ifunc_targets.val ≠ [] ∧ add_targets {t with canonical := c} places (files,r) (alloc.vec.Vec.deref s.ifunc_targets) how.lld = ok (true,u,places')) := by
        have own : Shared place {t with canonical := c} places := ⟨⟨h.1.stubs.own,h.1.stubs.right⟩,h.1.whole,h.1.real⟩
        by_cases e : s.ifunc_targets.val = []
        · exact ⟨_,places,own,by rw [e]; exact Gains.nothing _,.inl ⟨e,rfl,rfl⟩⟩
        · obtain ⟨u,places',run,own',gains⟩ := shared r files (alloc.vec.Vec.deref s.ifunc_targets) how.lld place own (by simpa [alloc.vec.Vec.deref] using room)
            (by simpa [alloc.vec.Vec.deref] using knows s mem)
          exact ⟨u,places',own',by simpa [alloc.vec.Vec.deref] using gains,.inr ⟨e,run⟩⟩
      cases c : s.canonical_ifuncs with
      | none =>
        obtain ⟨u,places',own,gains,ways⟩ := gain t.canonical
        have notes : Noted how (direct s) f f t.canonical.keys t.canonical.keys d.keys d.keys := by simpa [direct,c] using Noted.nothing how f t.canonical.keys d.keys
        refine ⟨(f,u,d,places',g',b'),?_,h.more s own gains notes⟩
        simp only [round,stubs.gather_loop0.body,next,bind_ok,uncurry]
        refine (Straight.pass longest _).trans ?_
        rcases ways with ⟨e,rfl,rfl⟩ | ⟨e,run⟩
        · simp [c,alloc.vec.Vec.is_empty,e]
        · simp only [c,alloc.vec.Vec.is_empty,bind_ok]
          show (if decide (s.ifunc_targets.length = 0) = true then _ else _) = _
          rw [ite_eq_right (by simpa using e)]
          refine (Straight.pass run _).trans ?_
          simp
      | some names =>
        obtain ⟨⟨f',t',d'⟩,run_,same,notes⟩ := one_noted how (alloc.vec.Vec.deref names) f t d (by
          intro x m
          have : x.val < flags.val.length := known s mem x (by simpa [direct,c,alloc.vec.Vec.deref] using m)
          rw [h.2.noted.size]; exact this)
        obtain ⟨u,places',own,gains,ways⟩ := gain t'.canonical
        refine ⟨(f',u,d',places',g',b'),?_,h.more s own gains (by simpa [direct,c,alloc.vec.Vec.deref] using notes)⟩
        have same : t' = {t with canonical := t'.canonical} := same
        simp only [round,stubs.gather_loop0.body,next,bind_ok,uncurry]
        refine (Straight.pass longest _).trans ?_
        simp only [c,std.collections.hash.set.HashSet.is_empty,std.collections.hash.set.HashSet.reserve,bind_ok,ite_self,core.slice.Slice.iter]
        refine (Straight.pass run_ _).trans ?_
        rw [same]
        rcases ways with ⟨e,rfl,rfl⟩ | ⟨e,run⟩
        · simp [alloc.vec.Vec.is_empty,e]
        · simp only [alloc.vec.Vec.is_empty,bind_ok]
          show (if decide (s.ifunc_targets.length = 0) = true then _ else _) = _
          rw [ite_eq_right (by simpa using e)]
          refine (Straight.pass run _).trans ?_
          simp) (by
      rintro n ⟨f,t,d,places,g,b⟩ dr h
      exact ⟨(some (g,b),f,t,d),by simp only [round,stubs.gather_loop0.body,LoopRounds.noItem scans n dr,bind_ok,uncurry],(g,b),f,t,d,rfl,h.2⟩)
    (a := (flags,⟨⟨[]⟩,.new _,⟨[]⟩,⟨[]⟩⟩,⟨[]⟩,⟨[]⟩,Array.to_slice (Std.Array.empty bald_got_key.GotEntry),false)) (by
      refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,⟨⟨⟨[]⟩,⟨⟨?_,?_⟩,?_,?_⟩⟩,by simp,?_,by simp [total],by simp [total],rfl,Noted.nothing _ _ _ _⟩⟩ <;> simp [look])
  refine ⟨longest,flags',t,own,?_,done_⟩
  unfold stubs.gather
  simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,lift,bind_ok,uncurry,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,stubs.gather_loop0]
  exact run

#print axioms one_noted
#print axioms link_shares
#print axioms link_gathers
end IfuncSlots
