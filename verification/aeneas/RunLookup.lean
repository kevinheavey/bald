import StoreGnu
import StoreLld

/-! The parallel binner remembers which section a name got last. This changes nothing: a run of sections gets the section, and
leaves the table, that the lookup without the cache gives. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
open bald_layout_bin_hinted (HintedSections)
open bald_section_hints (HintedName)
open OutputLookup (keyOf Table bound)
open StoreInput StoreLink
namespace RunLookup
variable {σ : Type} [Foreign σ]
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- What the proof assumes of addresses. No two `names` of a link share an address and a length, and none is at address 0.
A hint stands for the bytes that it was made from.

This can't hold for all names that there could be, since there are more of them than pairs of an address and a length. -/
structure Honest (σ : Type) [Foreign σ] (names : Slice Std.U8 → Prop) : Prop where
  spot : ∀ n, names n → ∃ p, runs.spot n = ok p ∧ p.1.val ≠ 0
  same : ∀ n m p, names n → names m → runs.spot n = ok p → runs.spot m = ok p → n = m
  hint : ∀ n, names n → ∃ h, HintedName.from_output n = ok h ∧ ∀ k, h = some k → k.val < 33 ∧ HintedName.bytes k = ok n

/-- The slot of an address is one of the 64. -/
theorem slot_exact (a : Std.Usize) : ∃ k, runs.cache_slot a = ok k ∧ k.val < 64 := by
  have wide : core.num.Usize.BITS.val = System.Platform.numBits := by simp [core.num.Usize.BITS]
  have sizes := System.Platform.numBits_eq
  have most : core.num.U64.BITS.val = 64 := by simp [core.num.U64.BITS]
  have bits : runs.SEC_CACHE_BITS.val = 6 := by simp only [global_simps]; rfl
  obtain ⟨m,isM⟩ : ∃ m, runs.cache_slot.MULTIPLIER = ok m := by
    obtain ⟨d,sub,wrap,dv⟩ := Straight.minus32 core.num.U64.BITS core.num.Usize.BITS (by rw [wide,most]; omega)
    have low : d.val < 64 := by rw [dv,wide,most]; omega
    unfold runs.cache_slot.MULTIPLIER
    simp only [sub,wrap,lift,bind_ok]
    first
      | exact ⟨_,(Straight.pass (Straight.shrBy (11400714819323198485#u64 : Std.U64) d (by simpa using low)) _).trans rfl⟩
      | exact ⟨_,rfl⟩
  obtain ⟨d,sub,wrap,dv⟩ := Straight.minus32 core.num.Usize.BITS runs.SEC_CACHE_BITS (by rw [wide,bits]; omega)
  have shift : d.val < UScalarTy.Usize.numBits := by rw [dv,wide,bits]; show _ < System.Platform.numBits; omega
  have small : ∀ x : Std.Usize, (⟨x.bv >>> d.val⟩ : Std.Usize).val < 64 := by
    intro x
    show (x.bv >>> d.val).toNat < 64
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    have : x.bv.toNat < 2^System.Platform.numBits := x.bv.isLt
    calc x.bv.toNat < 2^System.Platform.numBits := this
      _ = 64 * 2^d.val := by rw [show 64 = 2^6 from rfl,← Nat.pow_add]; congr 1; rw [dv,wide,bits]; omega
  refine ⟨⟨(core.num.Usize.wrapping_mul a m).bv >>> d.val⟩,?_,small _⟩
  unfold runs.cache_slot
  simp only [isM,sub,wrap,lift,bind_ok]
  first
    | exact Straight.shrBy _ d shift
    | exact congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (core.num.Usize.wrapping_mul a m).bv.ushiftRight (Nat.mod_eq_of_lt shift)))

variable {names : Slice Std.U8 → Prop}

/-- Each remembered section exists and has the name. -/
def Remembers (names : Slice Std.U8 → Prop) (recent : runs.Recent) (out : OutSecs) : Prop :=
  ∀ n last, names n → runs.Recent.get recent n = ok (some last) → ∃ s, out.secs.val[last.id.val]? = some s ∧ s.name = n

theorem Remembers.grows {recent : runs.Recent} {out out' : OutSecs} (h : Remembers names recent out) (g : Grows out out') : Remembers names recent out' := by
  intro n last mine run
  obtain ⟨s,at_,called⟩ := h n last mine run
  obtain ⟨s',at',same⟩ := g _ s at_
  exact ⟨s',at',same.trans called⟩

theorem get_total (honest : Honest σ names) (recent : runs.Recent) {n : Slice Std.U8} (mine : names n) : ∃ o, runs.Recent.get recent n = ok o := by
  obtain ⟨p,run,_⟩ := honest.spot n mine
  obtain ⟨k,slot,low⟩ := slot_exact p.1
  obtain ⟨e,at_,_⟩ := Straight.result (Array.index_usize_spec recent k (by simpa using low))
  unfold runs.Recent.get
  simp only [run,slot,at_,bind_ok,uncurry]
  split
  · split <;> exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem new_remembers (honest : Honest σ names) (out : OutSecs) : ∃ recent, runs.Recent.new = ok recent ∧ Remembers names recent out := by
  obtain ⟨recent,made,all⟩ : ∃ recent : runs.Recent, runs.Recent.new = ok recent ∧ ∀ e ∈ recent.val, e.1 = 0#usize := by
    unfold runs.Recent.new OutputSectionId.from_u32
    refine ⟨_,by simp only [bind_ok]; rfl,fun e h => ?_⟩
    rw [Array.repeat_val] at h
    rw [List.eq_of_mem_replicate h]
  refine ⟨recent,made,fun n last mine run => ?_⟩
  obtain ⟨p,at_,real⟩ := honest.spot n mine
  obtain ⟨k,slot,low⟩ := slot_exact p.1
  obtain ⟨e,seek,is⟩ := Straight.result (Array.index_usize_spec recent k (by simpa using low))
  have zero := all e (by rw [is]; exact List.getElem_mem _)
  unfold runs.Recent.get at run
  simp only [at_,slot,seek,bind_ok,uncurry,zero] at run
  rw [ite_eq_right (fun h : (0#usize : Std.Usize) = p.1 => real (by rw [← h]; rfl))] at run
  simp at run

/-- After a lookup the cache has the new section. -/
theorem set_remembers (honest : Honest σ names) {recent : runs.Recent} {out : OutSecs} (h : Remembers names recent out) {n : Slice Std.U8} (mine : names n) (last : runs.Last)
    (s : OutputSection) (at_ : out.secs.val[last.id.val]? = some s) (called : s.name = n) :
    ∃ recent', runs.Recent.set recent n last = ok recent' ∧ Remembers names recent' out := by
  obtain ⟨p,spot,real⟩ := honest.spot n mine
  obtain ⟨k,slot,low⟩ := slot_exact p.1
  obtain ⟨recent',put,is⟩ := Straight.result (Array.update_spec recent k (p.1,p.2,last) (by simpa using low))
  refine ⟨recent',by unfold runs.Recent.set; simp only [spot,slot,put,bind_ok,uncurry],fun m l theirs run => ?_⟩
  obtain ⟨q,spot',_⟩ := honest.spot m theirs
  obtain ⟨j,slot',low'⟩ := slot_exact q.1
  obtain ⟨e,seek,ev⟩ := Straight.result (Array.index_usize_spec recent' j (by simpa using low'))
  obtain ⟨f,seek',fv⟩ := Straight.result (Array.index_usize_spec recent j (by simpa using low'))
  have before : e = f → ∃ s, out.secs.val[l.id.val]? = some s ∧ s.name = m := fun same => h m l theirs (by
    unfold runs.Recent.get at run ⊢
    simp only [spot',slot',seek,seek',bind_ok,uncurry,same] at run ⊢
    exact run)
  by_cases jk : j = k
  · subst jk
    have ee : e = (p.1,p.2,last) := by rw [ev]; simp [is]
    unfold runs.Recent.get at run
    simp only [spot',slot',seek,bind_ok,uncurry,ee] at run
    split at run
    · split at run
      · rename_i a b
        have : l = last := by simpa using run.symm
        subst this
        exact ⟨s,at_,called.trans (honest.same n m p mine theirs spot (by rw [spot']; congr 1; exact Prod.ext a.symm b.symm))⟩
      · simp at run
    · simp at run
  · apply before
    rw [ev,fv]
    have : k.val ≠ j.val := fun h => jk (UScalar.eq_of_val_eq h).symm
    simp [is,List.getElem_set,this]

private theorem at_index (v : alloc.vec.Vec OutputSection) (i : OutputSectionId) (s : OutputSection) (h : v.val[i.val]? = some s) :
    ∃ j : Std.Usize, OutputSectionId.index i = ok j ∧ alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice OutputSection) v j = ok s := by
  obtain ⟨low,is⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨j,isJ,seek⟩ := OutputLookup.at_index v i low
  exact ⟨j,isJ,seek.trans (congrArg ok is)⟩

private theorem one_place {α β : Type} {f : α → β} {l : List α} (nodup : (l.map f).Nodup) {i j : Nat} {a b : α} (ha : l[i]? = some a) (hb : l[j]? = some b)
    (same : f a = f b) : i = j := by
  obtain ⟨li,ea⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨lj,eb⟩ := List.getElem?_eq_some_iff.mp hb
  exact (List.Nodup.getElem_inj_iff nodup (hi := by simpa using li) (hj := by simpa using lj)).mp (by simp [ea,eb,same])

private theorem inserts_nodup {α : Type} [DecidableEq α] (xs ks : List α) (h : ks.Nodup) : (xs.foldl OutputLookup.insert' ks).Nodup := by
  induction xs generalizing ks with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    unfold OutputLookup.insert'
    split
    · exact h
    · rename_i out_
      exact List.nodup_append.mpr ⟨h,by simp,fun a ha b hb e => out_ (by rw [← List.mem_singleton.mp hb,← e]; exact ha)⟩

/-- No two sections have one key. -/
theorem keys_nodup {r : Lookup} {out : OutSecs} {past : List Place} (st : Stands r out past) : (r.keys out).Nodup := by
  rw [st.order]; exact inserts_nodup _ _ List.nodup_nil

private theorem typed_plain {n : Slice Std.U8} (h : OutputLookup.statement n = false) (t : Std.U32) : OutputLookup.typed n t = t := by
  have out_ : n.val ∉ OutputLookup.statements := by simpa [OutputLookup.statement] using h
  unfold OutputLookup.typed
  rw [ite_eq_right (fun e => out_ (by rw [e]; decide)),ite_eq_right (fun e => out_ (by rw [e]; decide)),ite_eq_right (fun e => out_ (by rw [e]; decide))]

/-- GNU mode: the cache changes nothing. -/
theorem gnu_same (honest : Honest σ names) {out : OutSecs} {past : List Place} (st : Stands StoreGnu.gnu out past) (room : out.secs.val.length + 1 < 2^32)
    (x : Item) (fit : StoreGnu.gnu.Fit x) (mine : names x.called) {recent : runs.Recent} (rem : Remembers names recent out) :
    ∃ i recent' mid s, runs.gnu_section recent out x.called x.look x.kind = ok (i,recent',mid) ∧ StoreGnu.gnu.get out x = ok (i,mid) ∧
      Found StoreGnu.gnu out mid past x i s ∧ Remembers names recent' mid := by
  obtain ⟨i,mid,s,run,found⟩ := StoreGnu.gnu_rule.finds out past x st room fit
  have called : s.name = x.called := congrArg Prod.fst found.home
  have plain : out.get_default_sec x.called x.look x.kind = ok (i,mid) := by
    unfold OutSecs.get_default_sec
    simp only [st.mode,Bool.false_eq_true,↓reduceIte]
    exact run
  obtain ⟨recent',put,rem'⟩ := set_remembers honest (rem.grows found.grows) mine ⟨i,x.look,x.kind⟩ s found.here called
  obtain ⟨o,look⟩ := get_total honest recent mine
  unfold runs.gnu_section
  cases o with
  | none => exact ⟨i,recent',mid,s,by simp only [look,plain,put,bind_ok,uncurry],run,found,rem'⟩
  | some last =>
    obtain ⟨t,at_,name_⟩ := rem x.called last mine look
    obtain ⟨j,isJ,seek⟩ := at_index out.secs last.id t at_
    simp only [look,isJ,seek,OutputLookup.same_class_exact,OutputLookup.statement_run,bind_ok]
    have hit : OutputLookup.takes true x.called (OutputLookup.cls x.look (OutputLookup.typed x.called x.kind)) t = true → i = last.id ∧ mid = out := by
      intro takes
      have pick := OutputLookup.get_exact true out x.called x.look x.kind st.table room
      unfold OutputLookup.Picks at pick
      split at pick
      · rename_i k first
        obtain ⟨i',run',same⟩ := pick
        rw [show out.get_or_add true x.called x.look x.kind = ok (i,mid) from run] at run'
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (by simpa using run')
        obtain ⟨low,hit,_⟩ := List.findIdx?_eq_some_iff_getElem.mp first
        have key := ((OutputLookup.takes_iff _ _ _ _).mp hit).trans ((OutputLookup.takes_iff _ _ _ _).mp takes).symm
        exact ⟨UScalar.eq_of_val_eq (same.trans (one_place (keys_nodup st) (List.getElem?_eq_getElem low) at_ key)),rfl⟩
      · rename_i none_
        rw [List.findIdx?_eq_none_iff.mp none_ t (List.mem_of_getElem? at_)] at takes
        cases takes
    have named : OutputLookup.named x.called t = true := by simp [OutputLookup.named,name_]
    have hits : OutputLookup.takes true x.called (OutputLookup.cls x.look (OutputLookup.typed x.called x.kind)) t = true →
        (ok (last.id,recent,out) : Result (OutputSectionId × runs.Recent × OutSecs)) = ok (i,recent,mid) ∧ Remembers names recent mid := fun h => by
      obtain ⟨rfl,rfl⟩ := hit h
      exact ⟨rfl,rem⟩
    cases own : OutputLookup.statement x.called with
    | true =>
      obtain ⟨same,keep⟩ := hits (by simp [OutputLookup.takes,named,own])
      refine ⟨i,recent,mid,s,?_,run,found,keep⟩
      split
      · exact same
      · simp only [↓reduceIte]; exact same
    | false =>
      by_cases c : OutputLookup.cls t.flags t.sh_type = OutputLookup.cls x.look x.kind
      · obtain ⟨same,keep⟩ := hits (by simp [OutputLookup.takes,named,own,typed_plain own,c])
        exact ⟨i,recent,mid,s,by simp only [c,decide_true,↓reduceIte]; exact same,run,found,keep⟩
      · exact ⟨i,recent',mid,s,by simp only [c,decide_false,Bool.false_eq_true,↓reduceIte,plain,put,bind_ok,uncurry],run,found,rem'⟩

/-! # LLD mode -/

/-- Each hinted section exists and has the name of its hint. -/
def Hints (hinted : HintedSections) (out : OutSecs) : Prop :=
  ∀ (k : HintedName) n (i : OutputSectionId), HintedName.bytes k = ok n → hinted.val[k.val]? = some (some i) →
    ∃ s, out.secs.val[i.val]? = some s ∧ s.name = n

theorem Hints.grows {hinted : HintedSections} {out out' : OutSecs} (h : Hints hinted out) (g : Grows out out') : Hints hinted out' := by
  intro k n i a b
  obtain ⟨s,at_,called⟩ := h k n i a b
  obtain ⟨s',at',same⟩ := g _ s at_
  exact ⟨s',at',same.trans called⟩

theorem new_hints (out : OutSecs) : ∃ hinted, HintedSections.new = ok hinted ∧ Hints hinted out := by
  refine ⟨_,rfl,fun k n i _ h => ?_⟩
  have mem := List.mem_of_getElem? h
  simp [Array.repeat] at mem

/-- A section with the input's name and type is the one that the lookup gives. -/
private theorem lld_hit {out mid : OutSecs} {past : List Place} (st : Stands StoreLld.lld out past) (room : out.secs.val.length + 1 < 2^32)
    {x : Item} {i id : OutputSectionId} (run : StoreLld.lld.get out x = ok (i,mid)) {t : OutputSection} (at_ : out.secs.val[id.val]? = some t)
    (called : t.name = x.called) (type_ : t.sh_type = x.seen) : i = id ∧ mid = out := by
  rcases StoreLld.get_lld out x.called x.look x.seen st.table st.mode room with ⟨i',s,v,b,here,run',is⟩ | ⟨b,_⟩
  · rw [show out.get_sec_for x.called x.look x.seen true = ok (i,mid) from run] at run'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (by simpa using run')
    obtain ⟨low,first,_⟩ := OutputLookup.bound_low st.table b
    obtain ⟨_,same⟩ := List.getElem?_eq_some_iff.mp here
    have named : s.name = x.called := by rw [same] at first; simpa [OutputLookup.named] using first
    have place := one_place (keys_nodup st) here at_ (named.trans called.symm)
    have ids : i = id := UScalar.eq_of_val_eq place
    subst ids
    rw [here] at at_; cases at_
    refine ⟨rfl,?_⟩
    have : v = out.secs := by
      apply (alloc.vec.Vec.eq_iff _ _).mpr
      rw [is,show StoreLld.merged t x.seen = t by unfold StoreLld.merged; rw [ite_eq_left type_]]
      obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp here
      rw [← e]; simp
    rw [this]
  · have f := st.table.first x.called
    rw [b,Option.map_none,eq_comm,List.findIdx?_eq_none_iff] at f
    have := f t (List.mem_of_getElem? at_)
    simp [OutputLookup.named,called] at this

/-- LLD mode: the two caches change nothing. -/
theorem lld_same (honest : Honest σ names) {out : OutSecs} {past : List Place} (st : Stands StoreLld.lld out past) (room : out.secs.val.length + 1 < 2^32)
    (x : Item) (fit : StoreLld.lld.Fit x) (mine : names x.called) {hinted : HintedSections} {recent : runs.Recent} (hints : Hints hinted out) (rem : Remembers names recent out) :
    ∃ i hinted' recent' mid s, runs.lld_section (hinted,recent) out x.called x.look x.seen = ok (i,hinted',recent',mid) ∧
      StoreLld.lld.get out x = ok (i,mid) ∧ Found StoreLld.lld out mid past x i s ∧ Hints hinted' mid ∧ Remembers names recent' mid := by
  obtain ⟨i,mid,s,run,found⟩ := StoreLld.lld_rule.finds out past x st room fit
  have called : s.name = x.called := found.home
  have plain : out.get_sec_for x.called x.look x.seen true = ok (i,mid) := run
  obtain ⟨h,hint,known⟩ := honest.hint x.called mine
  unfold runs.lld_section
  cases h with
  | none =>
    obtain ⟨recent',put,rem'⟩ := set_remembers honest (rem.grows found.grows) mine ⟨i,x.look,x.seen⟩ s found.here called
    obtain ⟨o,look⟩ := get_total honest recent mine
    have miss : (do
        let (id, outsecs1) ← out.get_sec_for x.called x.look x.seen true
        let recent1 ← runs.Recent.set recent x.called { id, flags := x.look, sh_type := x.seen }
        ok (id, hinted, recent1, outsecs1)) = ok (i,hinted,recent',mid) := by simp only [plain,put,bind_ok,uncurry]
    cases o with
    | none => exact ⟨i,hinted,recent',mid,s,by simp only [hint,look,bind_ok,uncurry]; exact miss,run,found,hints.grows found.grows,rem'⟩
    | some last =>
      obtain ⟨t,at_,name_⟩ := rem x.called last mine look
      obtain ⟨j,isJ,seek⟩ := at_index out.secs last.id t at_
      by_cases c : t.sh_type = x.seen
      · obtain ⟨rfl,rfl⟩ := lld_hit st room run at_ name_ c
        exact ⟨_,hinted,recent,_,s,by simp only [hint,look,isJ,seek,bind_ok,uncurry,c,↓reduceIte],run,found,hints,rem⟩
      · exact ⟨i,hinted,recent',mid,s,by simp only [hint,look,isJ,seek,bind_ok,uncurry,c,↓reduceIte]; exact miss,run,found,hints.grows found.grows,rem'⟩
  | some k =>
    obtain ⟨low,isN⟩ := known k rfl
    have inside : k.val < hinted.length := by simpa using low
    obtain ⟨o,isO,ov⟩ := Straight.result (Array.index_usize_spec hinted k inside)
    have at_ : hinted.val[k.val]? = some o := by rw [ov]; exact List.getElem?_eq_getElem _
    obtain ⟨hinted',put,hv⟩ := Straight.result (Array.update_spec hinted k (some i) inside)
    have stored : Hints hinted' mid := by
      intro q m j isM h
      rw [hv,Array.set_val_eq,List.getElem?_set] at h
      split at h
      · rename_i same
        cases (UScalar.eq_of_val_eq same : k = q)
        rw [isN] at isM
        have e : x.called = m := by simpa using isM
        rw [← Option.some.inj (Option.some.inj h),← e]; exact ⟨s,found.here,called⟩
      · exact hints.grows found.grows q m j isM h
    have miss : hinted.hit out k x.seen = ok none →
        HintedSections.section hinted out k x.look x.seen = ok (i,hinted',mid) := fun none_ => by
      unfold HintedSections.section
      simp only [none_,isN,plain,HintedName.index,put,bind_ok,uncurry]
    cases o with
    | none =>
      have none_ : hinted.hit out k x.seen = ok none := by
        unfold HintedSections.hit
        simp only [HintedName.index,isO,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual]
      exact ⟨i,hinted',recent,mid,s,by simp only [hint,bind_ok,miss none_,uncurry],run,found,stored,rem.grows found.grows⟩
    | some id =>
      obtain ⟨t,here,name_⟩ := hints k x.called id isN at_
      obtain ⟨j,isJ,seek⟩ := at_index out.secs id t here
      have found_ : hinted.hit out k x.seen = ok (if t.sh_type = x.seen then some id else none) := by
        unfold HintedSections.hit
        simp only [HintedName.index,isO,bind_ok,core.option.Try.branch,isJ,seek,core.bool.Bool.then_some,decide_eq_true_eq]
      by_cases c : t.sh_type = x.seen
      · obtain ⟨rfl,rfl⟩ := lld_hit st room run here name_ c
        rw [ite_eq_left c] at found_
        refine ⟨_,hinted,recent,_,s,?_,run,found,hints,rem⟩
        simp only [hint,bind_ok,uncurry]
        unfold HintedSections.section
        simp only [found_,bind_ok,uncurry]
      · rw [ite_eq_right c] at found_
        exact ⟨i,hinted',recent,mid,s,by simp only [hint,bind_ok,miss found_,uncurry],run,found,stored,rem.grows found.grows⟩

#print axioms new_remembers
#print axioms gnu_same
#print axioms new_hints
#print axioms lld_same
end RunLookup
