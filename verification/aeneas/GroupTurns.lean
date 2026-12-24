import GroupOrder
import BaldStage

/-! Bald takes the COMDAT groups of its files in the order in which the reference loads them. Bald gives ranks to all files, or
only to members that it extracted from an archive. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_load_order
open bald_input_types (ObjectFile)
open BaldStage (InOrder Grouped Match)
variable {σ : Type} [Foreign σ]

private theorem parts {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem alike {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

/-- The rank in the origin of a file, zero without one. -/
def loadOf (w : Std.U32) : Nat := (w &&& 2147483647#u32).val

/-- The same for an extracted member only. -/
def memberOf (w : Std.U32) : Nat := if w &&& 2147483648#u32 = 0#u32 then 0 else loadOf w

private theorem member_load {w : Std.U32} (h : memberOf w ≠ 0) : memberOf w = loadOf w := by
  unfold memberOf at h ⊢; split <;> simp_all

/-- The file has section groups or `.gnu.linkonce` sections. -/
def Sharing (f : ObjectFile (σ := σ)) : Prop :=
  f.comdat_groups.val ≠ [] ∨ bald_section_class.features.SectionFeatures.has_linkonce f.section_features = ok true

/-- A file that the command names has a rank. -/
def Exact (files : List (ObjectFile (σ := σ))) : Prop :=
  ∃ f ∈ files, memberOf f.origin.extraction_order = 0 ∧ loadOf f.origin.extraction_order ≠ 0

open Classical in
/-- The rank by which a file takes its turn. -/
noncomputable def rankOf (files : List (ObjectFile (σ := σ))) (a : Nat) : Option Nat :=
  files[a]?.bind fun f => if Sharing f then
      if Exact files then some (loadOf f.origin.extraction_order)
      else if memberOf f.origin.extraction_order = 0 then none else some (memberOf f.origin.extraction_order)
    else none

private theorem member_read (o : bald_input_origin.Origin) : ∃ n, bald_input_origin.Origin.impl.extraction_order o = ok n ∧
    n.val = memberOf o.extraction_order := by
  by_cases h : o.extraction_order &&& 2147483648#u32 = 0#u32
  · exact ⟨0#u32,by simp [bald_input_origin.Origin.impl.extraction_order,lift,h],by simp [memberOf,h]⟩
  · exact ⟨_,by simp only [bald_input_origin.Origin.impl.extraction_order,lift,bind_ok,bne_iff_ne,ne_eq,h,not_false_eq_true,ite_true]; rfl,
      by simp only [memberOf,h,ite_false]; rfl⟩

private theorem sharing_ranked {files : Slice (ObjectFile (σ := σ))} {exact_ : Bool} (is : exact_ = true ↔ Exact files.val) :
    Ranked Groups.Insts.Bald_resolve_load_orderGroupsRanks ⟨files,exact_⟩ (rankOf files.val) := by
  intro i o ran
  change Groups.Insts.Bald_resolve_load_orderGroupsRanks.rank _ _ = _ at ran
  unfold Groups.Insts.Bald_resolve_load_orderGroupsRanks.rank at ran
  obtain ⟨f,read,ran⟩ := parts ran
  have at_ := slot_read read
  obtain ⟨empty,first,ran⟩ := parts ran
  have empty_ : empty = true ↔ f.comdat_groups.val = [] := by
    simp only [core.slice.Slice.is_empty,ok.injEq] at first
    rw [← first]; simp
  have rest {o} (ran : (if exact_ = true then do let i ← bald_input_origin.Origin.load_order f.origin; ok (some i)
      else do
        let i ← bald_input_origin.Origin.impl.extraction_order f.origin
        core.option.Option.filter RanksGroups.rank.closure.Insts.CoreOpsFunctionFnOnceTupleShared3U32Bool (some i) ()) = ok o)
      (sharing : Sharing f) : o.map (·.val) = rankOf files.val i.val := by
    simp only [rankOf,at_,Option.bind_some,sharing,ite_true]
    split at ran
    · rename_i yes
      rw [ite_eq_left (is.mp yes),← show some _ = o by simpa [bald_input_origin.Origin.load_order] using ran]
      rfl
    · rename_i no
      rw [ite_eq_right fun h => no (is.mpr h)]
      obtain ⟨n,member,nv⟩ := member_read f.origin
      rw [member,bind_ok] at ran
      simp only [core.option.Option.filter,RanksGroups.rank.closure.Insts.CoreOpsFunctionFnOnceTupleShared3U32Bool.call_once,bind_ok] at ran
      by_cases zero : n = 0#u32
      · subst zero
        have : o = none := by simpa using ran.symm
        rw [this,← nv]; rfl
      · have : o = some n := by simpa [zero] using ran.symm
        have : n.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
        rw [‹o = some n›,← nv,ite_eq_right this]; rfl
  split at ran
  · rename_i nothing
    obtain ⟨linkonce,second,ran⟩ := parts ran
    split at ran
    · rename_i yes
      exact rest ran (.inr (yes ▸ second))
    · rename_i no
      have none_ : ¬ Sharing f := by
        rintro (h | h)
        · exact h (empty_.mp nothing)
        · rw [second,ok.injEq] at h; exact no h
      simp only [rankOf,at_,Option.bind_some,none_,ite_false]
      rw [← show none = o by simpa using ran]; rfl
  · rename_i no
    exact rest ran (.inl (fun h => no (empty_.mpr h)))

/-- Bald takes every file once. Those with groups and a rank come in the order of their ranks, and the others keep their places. -/
theorem group_files_ordered {files : Slice (ObjectFile (σ := σ))} {r} (ran : group_files files = ok r) :
    (taken files.val.length r).Perm (List.range files.val.length) ∧
      ((taken files.val.length r).filter fun i => (rankOf files.val i).isSome).Pairwise (Before (rankOf files.val)) ∧
      ∀ i < files.val.length, rankOf files.val i = none → (taken files.val.length r)[i]? = some i := by
  classical
  let key (f : ObjectFile (σ := σ)) : Bool := decide (memberOf f.origin.extraction_order = 0 ∧ loadOf f.origin.extraction_order ≠ 0)
  have calls (f : ObjectFile (σ := σ)) : group_files.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3ObjectFileBool.call_mut () f = ok (key f,()) := by
    obtain ⟨n,member,nv⟩ := member_read f.origin
    unfold group_files.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3ObjectFileBool.call_mut
    rw [member,bind_ok]
    by_cases zero : n = 0#u32
    · rw [ite_eq_left zero]
      simp only [bald_input_origin.Origin.load_order,bind_ok,ok.injEq,Prod.mk.injEq,and_true,key]
      have : memberOf f.origin.extraction_order = 0 := by rw [← nv,zero]; rfl
      rw [Bool.eq_iff_iff]
      simp only [bne_iff_ne,ne_eq,decide_eq_true_eq,this,true_and,loadOf]
      exact ⟨fun h e => h (UScalar.eq_of_val_eq e),fun h e => h (by rw [e]; rfl)⟩
    · rw [ite_eq_right zero]
      have : memberOf f.origin.extraction_order ≠ 0 := by rw [← nv]; exact fun h => zero (UScalar.eq_of_val_eq h)
      simp [key,this]
  unfold group_files at ran
  simp only [core.slice.Slice.iter,bind_ok] at ran
  rw [core.slice.iter.IteratorSliceIter.any_eq _ () key (fun f => calls f) files 0] at ran
  simp only [bind_ok,List.drop_zero] at ran
  have is : files.val.any key = true ↔ Exact files.val := by simp [Exact,key]
  have := read_ordered (sharing_ranked is) ran
  simpa using this

open Classical in
/-- So the files with COMDAT groups come in the order in which the reference loads them. -/
theorem group_turns {files : Slice (ObjectFile (σ := σ))} {r} (ran : group_files files = ok r) {m : Match} {i : LinkResolve.Input}
    {origins : List bald_output_apply_types.bald_input_origin.Origin} (order : InOrder m i origins)
    (same : origins.map (·.extraction_order) = files.val.map (·.origin.extraction_order))
    (shares : ∀ a f, files.val[a]? = some f → Grouped m i a → Sharing f) :
    ((taken files.val.length r).filter fun a => decide (Grouped m i a)).Pairwise fun a b => m.turn i a ≤ m.turn i b := by
  obtain ⟨perm,ranks,stay⟩ := group_files_ordered ran
  generalize taken files.val.length r = l at perm ranks stay ⊢
  rw [List.pairwise_filter] at ranks ⊢
  rw [List.pairwise_iff_getElem] at ranks ⊢
  intro p q hp hq lt ga gb
  have ranks := ranks p q hp hq lt
  have once : l.Nodup := perm.nodup_iff.mpr List.nodup_range
  have ne : l[p] ≠ l[q] := fun h => by have := (once.getElem_inj_iff).mp h; omega
  have ga : Grouped m i l[p] := by simpa using ga
  have gb : Grouped m i l[q] := by simpa using gb
  have len : l.length = files.val.length := by simpa using perm.length_eq
  have inside {a} (h : a ∈ l) : a < files.val.length := List.mem_range.mp (perm.mem_iff.mp h)
  have la := inside (List.getElem_mem hp)
  have lb := inside (List.getElem_mem hq)
  have home {k} (hk : k < l.length) (h : rankOf files.val l[k] = none) : l[k] = k := by
    have low := inside (List.getElem_mem hk)
    have := stay _ low h
    rw [List.getElem?_eq_getElem (by omega),Option.some.injEq] at this
    exact once.getElem_inj_iff.mp this
  -- The rank in the origin of each file, as the laws say it.
  let w (a : Nat) : Std.U32 := (files.val[a]?.map (·.origin.extraction_order)).getD 0#u32
  have origin {a} (h : a < files.val.length) : ∃ x, origins[a]? = some x ∧ x.extraction_order = w a := by
    have at_ : files.val[a]? = some files.val[a] := List.getElem?_eq_getElem h
    have := congrArg (·[a]?) same
    simp only [List.getElem?_map,at_,Option.map_some] at this
    obtain ⟨x,is,eq⟩ := Option.map_eq_some_iff.mp this
    exact ⟨x,is,by simp [w,at_,eq]⟩
  have word {f} (mem : f ∈ files.val) : ∃ x ∈ origins, x.extraction_order = f.origin.extraction_order := by
    have : f.origin.extraction_order ∈ files.val.map (·.origin.extraction_order) := List.mem_map_of_mem mem
    rw [← same] at this
    simpa using this
  have back {x} (mem : x ∈ origins) : ∃ f ∈ files.val, f.origin.extraction_order = x.extraction_order := by
    have : x.extraction_order ∈ origins.map (·.extraction_order) := List.mem_map_of_mem mem
    rw [same] at this
    simpa using this
  have loads (x : bald_output_apply_types.bald_input_origin.Origin) : ∃ k, bald_output_apply_types.bald_input_origin.Origin.load_order x = ok k ∧
      k.val = loadOf x.extraction_order := ⟨_,rfl,rfl⟩
  have members (x : bald_output_apply_types.bald_input_origin.Origin) : ∃ n, bald_output_apply_types.bald_input_origin.Origin.impl.extraction_order x = ok n ∧
      n.val = memberOf x.extraction_order := member_read ⟨x.archive_name_len,x.rank,x.extraction_order⟩
  have before {a b} (ha : a < files.val.length) (hb : b < files.val.length) (lt : a < b) (ga : Grouped m i a) (gb : Grouped m i b) :
      (loadOf (w b) ≠ 0 ∧ loadOf (w a) ≠ 0 ∧ loadOf (w b) < loadOf (w a)) ↔ m.turn i b < m.turn i a := by
    obtain ⟨x,ax,wx⟩ := origin ha
    obtain ⟨y,ay,wy⟩ := origin hb
    obtain ⟨late,run,iff⟩ := order.pairs a b x y lt ax ay (.inl ⟨ga,gb⟩)
    rw [← iff,← wx,← wy]
    obtain ⟨k,rk,vk⟩ := loads y
    obtain ⟨l,rl,vl⟩ := loads x
    have zero (n : Std.U32) : (n != 0#u32) = decide (n.val ≠ 0) := by
      refine Bool.eq_iff_iff.mpr (bne_iff_ne.trans (Iff.trans ?_ decide_eq_true_iff.symm))
      exact not_congr ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    unfold bald_output_apply_types.bald_input_origin.Origin.loaded_before at run
    simp only [rk,rl,bind_ok,zero,vk,vl,decide_eq_true_iff] at run
    have less : (k < l) ↔ loadOf y.extraction_order < loadOf x.extraction_order := by rw [← vk,← vl]; exact Iff.rfl
    split at run
    · split at run
      · have := alike run
        subst this
        rename_i one two
        simp [one,two,less]
      · have := alike run
        subst this
        simp_all
    · have := alike run
      subst this
      simp_all
  have eager (no : ¬ Exact files.val) {a b} (ha : a < files.val.length) (hb : b < files.val.length) (lt : a < b) (gb : Grouped m i b)
      (ranked : memberOf (w a) ≠ 0) : memberOf (w b) ≠ 0 := by
    obtain ⟨x,ax,wx⟩ := origin ha
    obtain ⟨y,ay,wy⟩ := origin hb
    obtain ⟨n,rn,vn⟩ := members x
    obtain ⟨k,rk,vk⟩ := members y
    rw [← wy,← vk]
    refine order.eager (fun z mz n first zero k second => ?_) a b x y n k lt gb ax ay rn rk (by rw [vn,wx]; exact ranked)
    obtain ⟨f,mf,wf⟩ := back mz
    obtain ⟨n',rn',vn'⟩ := members z
    obtain ⟨k',rk',vk'⟩ := loads z
    obtain rfl := alike (first.symm.trans rn')
    obtain rfl := alike (second.symm.trans rk')
    by_contra some_
    exact no ⟨f,mf,by rw [wf,← vn']; exact zero,by rw [wf,← vk']; exact some_⟩
  have whole (yes : Exact files.val) {a} (ha : a < files.val.length) : loadOf (w a) ≠ 0 := by
    obtain ⟨f,mf,zero,some_⟩ := yes
    obtain ⟨x,mx,wx⟩ := word mf
    obtain ⟨y,ay,wy⟩ := origin ha
    obtain ⟨n,rn,vn⟩ := members x
    obtain ⟨k,rk,vk⟩ := loads x
    obtain ⟨l,rl,vl⟩ := loads y
    rw [← wy,← vl]
    exact order.whole x mx n k rn (by rw [vn,wx]; exact zero) rk (by rw [vk,wx]; exact some_) y (List.mem_of_getElem? ay) l rl
  have rank {a} (ha : a < files.val.length) : rankOf files.val a = if Sharing files.val[a] then
      if Exact files.val then some (loadOf (w a)) else if memberOf (w a) = 0 then none else some (memberOf (w a)) else none := by
    simp [rankOf,w,List.getElem?_eq_getElem ha]
  have shared {a} (ha : a < files.val.length) (g : Grouped m i a) : Sharing files.val[a] := shares a _ (List.getElem?_eq_getElem ha) g
  -- Two files with ranks.
  have both {x y} (ex : rankOf files.val l[p] = some x) (ey : rankOf files.val l[q] = some y) (hx : x = loadOf (w l[p])) (hy : y = loadOf (w l[q]))
      (nx : x ≠ 0) (ny : y ≠ 0) : m.turn i l[p] ≤ m.turn i l[q] := by
    have first := ranks (by rw [ex]; rfl) (by rw [ey]; rfl) x y ex ey
    rcases Nat.lt_or_gt_of_ne ne with up | down
    · have := before la lb up ga gb
      rw [← hx,← hy] at this
      by_contra no
      have := this.mpr (by omega)
      omega
    · exact Nat.le_of_lt ((before lb la down gb ga).mp (by rw [← hx,← hy]; omega))
  have ra := rank la
  have rb := rank lb
  rw [ite_eq_left (shared la ga)] at ra
  rw [ite_eq_left (shared lb gb)] at rb
  by_cases yes : Exact files.val
  · rw [ite_eq_left yes] at ra rb
    exact both ra rb rfl rfl (whole yes la) (whole yes lb)
  rw [ite_eq_right yes] at ra rb
  by_cases za : memberOf (w l[p]) = 0
  · have low : ¬ l[q] < l[p] := by
      intro down
      by_cases zb : memberOf (w l[q]) = 0
      · rw [ite_eq_left za] at ra
        rw [ite_eq_left zb] at rb
        have := home hp ra
        have := home hq rb
        omega
      · exact eager yes lb la down ga zb za
    have none_ : loadOf (w l[p]) = 0 := by
      by_contra some_
      exact yes ⟨files.val[l[p]],List.getElem_mem _,by simpa [w,List.getElem?_eq_getElem la] using za,by simpa [w,List.getElem?_eq_getElem la] using some_⟩
    have := before la lb (by omega) ga gb
    by_contra no
    exact (this.mpr (by omega)).2.1 none_
  rw [ite_eq_right za] at ra
  by_cases zb : memberOf (w l[q]) = 0
  · rw [ite_eq_left zb] at rb
    have place := home hq rb
    have some_ : memberOf (w p) ≠ 0 := by
      intro none_
      have rp : rankOf files.val p = none := by rw [rank (by omega : p < files.val.length)]; simp [yes,none_]
      have := stay p (by omega) rp
      rw [List.getElem?_eq_getElem hp,Option.some.injEq] at this
      rw [this] at za
      exact za none_
    exact absurd zb (eager yes (a := p) (by omega) lb (by omega) gb some_)
  rw [ite_eq_right zb] at rb
  exact both ra rb (member_load za) (member_load zb) za zb
#print axioms group_files_ordered
#print axioms group_turns
end bald_resolve_load_order
