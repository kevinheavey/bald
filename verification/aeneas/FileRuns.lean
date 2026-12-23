import RunMembers
import ChunkPlaces

/-! `ChunkLookup::place` packs each file as `RunMembers.Files` asks. So the parallel and the serial binner agree. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_chunks (Chunk)
open bald_layout_bin_chunks.lookup (ChunkLookup)
open bald_layout_bin_serial
open ChunkOwners (Ask Joins Plain)
open ChunkPlaces (Entry Placed Together Covers inside)
open OutputLookup (insert')
open StoreInput StoreLink RunMembers
namespace FileRuns

/-- The input that a section of a file is for the binner. -/
structure Reads (lld : Bool) (e : Entry) (x : Item) : Prop where
  called : x.called = e.ask.name
  look : x.look = e.ask.flags
  flags : x.flags.bv &&& spread.bv = e.wx.bv &&& spread.bv
  seen : x.seen = e.ask.kind
  /-- LLD mode gives `.ctors` the type of `.init_array` before the file packs its sections. -/
  empty : e.ask.kind = 8#u32 → x.kind = 8#u32
  kind : lld = false → x.kind = e.ask.kind
  item : x.item = e.item

/-- A run, as if it were one section. -/
def whole (c : Chunk) : Entry := ⟨ChunkTable.ask c,⟨c.align.val,c.size.val⟩,0,0,c.wx⟩

/-- The file's lookup agrees with the one of the link: two sections share a run or its followers if they share an output section. -/
structure Fits (r : Lookup) (look : ChunkLookup) (key : Ask → r.Key) : Prop where
  is : ∀ {e x}, Reads r.lld e x → r.key x = key e.ask
  together : ∀ {a b}, Together look a b → key a = key b
  apart : ∀ {a b}, a.rank = b.rank → key a = key b → Together look a b
  kind : ∀ {e x e' x'}, Reads r.lld e x → Reads r.lld e' x' → e.ask.name = e'.ask.name → e.ask.kind = e'.ask.kind → r.kind x = r.kind x'
  full : ∀ {e x}, Reads r.lld e x → r.kind x = 8#u32 → e.ask.kind = 8#u32

/-- The runs of a file with their sections. -/
def runs (cs : List Chunk) (log : List Entry) (run : Chunk → Item) (item : Entry → Item) : List (Item × List Item) :=
  cs.zipIdx.map fun p => (run p.1,(inside log p.2).map item)

variable {r : Lookup} {look : ChunkLookup} {key : Ask → r.Key} {cs : List Chunk} {log : List Entry} {head : Nat → Nat}
  {run : Chunk → Item} {item : Entry → Item}

private theorem mem_runs {p : Item × List Item} : p ∈ runs cs log run item ↔ ∃ (i : Nat) (c : Chunk), cs[i]? = some c ∧ (run c,(inside log i).map item) = p := by
  unfold runs
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨c,i⟩,m,rfl⟩; exact ⟨i,c,List.mem_zipIdx_iff_getElem?.mp m,rfl⟩
  · rintro ⟨i,c,h,rfl⟩; exact ⟨(c,i),List.mem_zipIdx_iff_getElem?.mpr h,rfl⟩

private theorem in_run {e : Entry} {i : Nat} : e ∈ inside log i ↔ e ∈ log ∧ e.run = i := by simp [inside]

/-- A run and its sections share a first run. -/
theorem joins (p : Placed look cs log head fun _ => False) {e : Entry} (m : e ∈ log) {c : Chunk} (h : cs[e.run]? = some c) : Joins look c e.ask := by
  obtain ⟨b,hb,_,jb⟩ := (p.owned e m).2
  obtain ⟨_,_,b',hb',_,jc⟩ := p.heads _ c h
  cases hb.symm.trans hb'
  obtain ⟨n,k,f⟩ := ChunkPlaces.joined jc jb
  exact ⟨n,k,f.imp (fun f => n ▸ f) id⟩

private theorem holds (p : Placed look cs log head fun _ => False) {i : Nat} {c : Chunk} (h : cs[i]? = some c) :
    ChunkRuns.Holds c ((inside log i).map (·.item)) :=
  (p.filled i c h).elim (·.1) (·.1.elim)

/-- No run is empty. -/
theorem member (p : Placed look cs log head fun _ => False) {i : Nat} {c : Chunk} (h : cs[i]? = some c) : ∃ e ∈ log, e.run = i := by
  obtain ⟨x,xs,is,_⟩ := (holds p h).align
  have : x ∈ (inside log i).map (·.item) := by rw [is]; simp
  obtain ⟨e,m,_⟩ := List.mem_map.mp this
  exact ⟨e,in_run.mp m⟩

variable (p : Placed look cs log head fun _ => False) (fits : Fits r look key) (reads : ∀ e ∈ log, Reads r.lld e (item e))
  (carries : ∀ c ∈ cs, Reads r.lld (whole c) (run c)) (kinds : ∀ c ∈ cs, (run c).kind = c.sh_type)
include p fits reads carries

omit p reads in
private theorem key_run {c : Chunk} {q : Ask} (m : c ∈ cs) (j : Joins look c q) : key q = r.key (run c) :=
  (fits.together (ChunkPlaces.joined j (ChunkTable.joins_self look c))).trans (fits.is (carries c m)).symm

include kinds in
private theorem files_run : Runs r (runs cs log run item) := by
  have bit : ∀ {a : Std.U64} {b : Nat}, (a.bv &&& spread.bv).getLsbD b = true ↔ a.bv.getLsbD b = true ∧ spread.bv.getLsbD b = true := by
    intro a b; rw [BitVec.getLsbD_and,Bool.and_eq_true]
  -- A section with the key of a run is in the runs, too.
  have found : ∀ {c : Chunk} (_ : c ∈ cs) {e : Entry} (_ : e ∈ log) (_ : Joins look c e.ask),
      ∃ q ∈ runs cs log run item, ∃ m ∈ q.2, m = item e ∧ r.key m = r.key (run c) := by
    intro c mc e me j
    obtain ⟨d,hd⟩ : ∃ d, cs[e.run]? = some d := ⟨_,List.getElem?_eq_getElem (p.owned e me).1⟩
    exact ⟨_,mem_runs.mpr ⟨_,d,hd,rfl⟩,item e,List.mem_map_of_mem (in_run.mpr ⟨me,rfl⟩),rfl,
      (fits.is (reads e me)).trans (key_run fits carries mc j)⟩
  refine ⟨?_,?_,?_⟩
  · intro q mq
    obtain ⟨i,c,h,rfl⟩ := mem_runs.mp mq
    have mc := List.mem_of_getElem? h
    have hold := holds p h
    have carry := carries c mc
    have size : (run c).align.val = c.align.val ∧ (run c).room.val = c.size.val := by
      have := carry.item; exact ⟨congrArg RunPacking.Item.align this,congrArg RunPacking.Item.room this⟩
    have items : ((inside log i).map item).map Item.item = (inside log i).map (·.item) := by
      rw [List.map_map]; exact List.map_congr_left fun e m => (reads e (in_run.mp m).1).item
    refine ⟨by rw [items]; exact hold.run,?_,by rw [items]; exact size.2.trans hold.size,?_,?_,?_⟩
    · obtain ⟨x,xs,is,al⟩ := hold.align
      have := congrArg (fun l => l.head?.map RunPacking.Item.align) (items.trans is)
      simp only [List.head?_map,List.head?_cons,Option.map_map,Option.map_some] at this ⊢
      rw [size.1,al,← this]; rfl
    · intro m mm
      obtain ⟨e,mr,rfl⟩ := List.mem_map.mp mm
      obtain ⟨me,rfl⟩ := in_run.mp mr
      exact (fits.is (reads e me)).trans (key_run fits carries mc (joins p me h))
    · intro zero m mm
      obtain ⟨e,mr,rfl⟩ := List.mem_map.mp mm
      obtain ⟨me,rfl⟩ := in_run.mp mr
      exact (reads e me).empty ((p.marks.given e me c h).2 ((kinds c mc).symm.trans zero))
    · intro m mm b hb
      obtain ⟨e,mr,rfl⟩ := List.mem_map.mp mm
      obtain ⟨me,rfl⟩ := in_run.mp mr
      rw [(reads e me).flags,bit] at hb
      rw [carry.flags]
      exact bit.mpr ⟨(p.marks.given e me c h).1 b hb.1,hb.2⟩
  · intro q mq ne
    obtain ⟨i,c,h,rfl⟩ := mem_runs.mp mq
    have mc := List.mem_of_getElem? h
    by_cases empty : c.sh_type = 8#u32
    · obtain ⟨e,me,rfl⟩ := member p h
      obtain ⟨q,mq,m,mm,rfl,k⟩ := found mc me (joins p me h)
      refine ⟨q,mq,_,mm,k,fun z => ne ?_⟩
      rw [← z]
      exact fits.kind (carries c mc) (reads e me) (joins p me h).1 (empty.trans ((p.marks.given e me c h).2 empty).symm)
    · obtain ⟨e,me,j,s⟩ := p.marks.stored i c h empty
      obtain ⟨q,mq,m,mm,rfl,k⟩ := found mc me j
      exact ⟨q,mq,_,mm,k,fun z => s (fits.full (reads e me) z)⟩
  · intro q mq b hb
    obtain ⟨i,c,h,rfl⟩ := mem_runs.mp mq
    have mc := List.mem_of_getElem? h
    rw [(carries c mc).flags,bit] at hb
    obtain ⟨e,me,j,s⟩ := p.marks.asked i c h b hb.1
    obtain ⟨q,mq,m,mm,rfl,k⟩ := found mc me j
    exact ⟨q,mq,_,mm,k,by rw [(reads e me).flags]; exact bit.mpr ⟨s,hb.2⟩⟩

include kinds in
/-- The runs of a file keep the order of its keys, and of the sections of each key. -/
theorem file_exact (ranks : ∀ e ∈ log, e.ask.rank = none) : Files r (runs cs log run item) (log.map item) := by
  have members : (runs cs log run item).flatMap (·.2) = (List.range cs.length).flatMap fun i => (inside log i).map item := by
    unfold runs
    rw [List.flatMap_map,List.range_eq_range',← List.zipIdx_map_snd 0 cs,List.flatMap_map]
  refine ⟨files_run p fits reads carries kinds,fun ks => ?_,fun k => ?_⟩
  · -- Each run brings one key, and the runs bring theirs as the sections do.
    have runs_ : ∀ (l : List (Chunk × Nat)) (ks : List r.Key), (∀ q ∈ l, cs[q.2]? = some q.1) →
        ((l.flatMap fun q => (inside log q.2).map item).map r.key).foldl insert' ks =
          (l.map fun q => key (ChunkTable.ask q.1)).foldl insert' ks := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons q l ih =>
        intro ks at_
        have h := at_ q (by simp)
        rw [List.flatMap_cons,List.map_append,List.foldl_append,List.map_cons,List.foldl_cons,
          insert_run (key (ChunkTable.ask q.1)) (((inside log q.2).map item).map r.key) ks,ih _ fun x m => at_ x (by simp [m])]
        · obtain ⟨e,me,is⟩ := member p h
          have : e ∈ inside log q.2 := in_run.mpr ⟨me,is⟩
          intro z
          rw [List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp z)] at this
          cases this
        · intro x mx
          obtain ⟨m,mm,rfl⟩ := List.mem_map.mp mx
          obtain ⟨e,me,rfl⟩ := List.mem_map.mp mm
          obtain ⟨me,is⟩ := in_run.mp me
          rw [fits.is (reads e me)]
          exact fits.together (ChunkPlaces.joined (joins p me (is ▸ h)) (ChunkTable.joins_self look q.1))
    have mine : (runs cs log run item).flatMap (·.2) = cs.zipIdx.flatMap fun q => (inside log q.2).map item := by
      unfold runs; rw [List.flatMap_map]
    rw [mine,runs_ _ _ fun q m => List.mem_zipIdx_iff_getElem?.mp m]
    have seen := p.marks.seen r.Key inferInstance key fun _ _ => fits.together
    have chunks : (cs.zipIdx.map fun q => key (ChunkTable.ask q.1)) = cs.map fun c => key (ChunkTable.ask c) := by
      conv => rhs; rw [← List.zipIdx_map_fst 0 cs,List.map_map]
      rfl
    have inputs : (log.map item).map r.key = log.map (key ·.ask) := by
      rw [List.map_map]; exact List.map_congr_left fun e m => fits.is (reads e m)
    rw [chunks,inputs,inserts_from,seen,← inserts_from]
  · rw [members]
    have sorted : (log.filter fun e => decide (r.key (item e) = k)).Pairwise fun a b => a.run ≤ b.run := by
      refine List.Pairwise.imp_of_mem ?_ ((ChunkPlaces.in_order p).sublist List.filter_sublist)
      intro a b ma mb o
      obtain ⟨ma,ka⟩ := List.mem_filter.mp ma
      obtain ⟨mb,kb⟩ := List.mem_filter.mp mb
      refine o (fits.apart ((ranks a ma).trans (ranks b mb).symm) ?_)
      rw [← fits.is (reads a ma),← fits.is (reads b mb)]
      exact (of_decide_eq_true ka).trans (of_decide_eq_true kb).symm
    have all := ChunkPlaces.grouped Entry.run cs.length _ sorted
    have within : (log.filter fun e => decide (r.key (item e) = k)).filter (fun e => decide (e.run < cs.length)) =
        log.filter fun e => decide (r.key (item e) = k) :=
      List.filter_eq_self.mpr fun e m => by simpa using (p.owned e (List.mem_filter.mp m).1).1
    rw [within] at all
    rw [List.filter_map,show ((fun x => decide (r.key x = k)) ∘ item) = fun e => decide (r.key (item e) = k) from rfl,← all,
      List.map_flatMap,List.filter_flatMap]
    congr 1
    funext i
    rw [List.filter_map]
    congr 1
    unfold inside
    rw [List.filter_filter,List.filter_filter]
    exact List.filter_congr fun e _ => by simp [Bool.and_comm]

omit p fits reads carries

/-! ## The two modes -/

/-- The section adds these flags to its output section. -/
def Takes (lld : Bool) (e : Entry) : Prop := e.wx.bv = e.ask.flags.bv &&& ((gain lld).bv ||| 16#64)

private theorem statement_same (n : Slice Std.U8) :
    bald_layout_bin_chunks.bald_layout_section_init.default_statement n = ok (OutputLookup.statement n) :=
  (show _ = bald_layout_section_init.default_statement n from rfl).trans (OutputLookup.statement_run n)

private theorem typed_plain {n : Slice Std.U8} (h : OutputLookup.statement n = false) (t : Std.U32) : OutputLookup.typed n t = t := by
  have no : ∀ w ∈ OutputLookup.statements, n.val ≠ w := fun w m e => by
    simp only [OutputLookup.statement,decide_eq_false_iff_not] at h; exact h (e ▸ m)
  unfold OutputLookup.typed
  rw [ite_eq_right (no _ (by decide)),ite_eq_right (no _ (by decide)),ite_eq_right (no _ (by decide))]

private theorem class_same (f g : Std.U64) (t u : Std.U32) : ChunkTypes.together false f t g u = true ↔ OutputLookup.cls f t = OutputLookup.cls g u := by
  have number : ∀ (a b : Std.U32), a = b ↔ a.val = b.val := fun a b => ⟨congrArg _,fun h => UScalar.eq_of_val_eq h⟩
  unfold ChunkTypes.together OutputLookup.cls
  rw [OutputLookup.Class.mk.injEq,Bool.false_or,decide_eq_true_eq,decide_eq_decide,decide_eq_decide]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [UScalar.eq_equiv_bv_eq,UScalar.eq_equiv_bv_eq]
    exact OutputLookup.mask_bits f.bv g.bv
  · rw [number,number]; rfl
  · rw [number,number]; rfl

theorem gnu_fits {look : ChunkLookup} (mode : look.lld = false) (script : look.default_script = true) :
    Fits StoreGnu.gnu look fun q => OutputLookup.key true q.name (OutputLookup.cls q.flags (OutputLookup.typed q.name q.kind)) := by
  have plain : ∀ n, Plain look n ↔ OutputLookup.statement n = true := fun n => by
    unfold Plain; rw [statement_same]; simp [script]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e x h
    show OutputLookup.key true x.called _ = _
    rw [h.called,h.look,h.kind rfl]
  · rintro a b ⟨n,_,c⟩
    unfold OutputLookup.key
    rw [← n]
    cases st : OutputLookup.statement a.name with
    | true => rfl
    | false =>
      have := c.resolve_left (by rw [plain,st]; simp)
      rw [mode,class_same] at this
      rw [typed_plain st,typed_plain st,this]
  · intro a b k h
    unfold OutputLookup.key at h
    obtain ⟨n,c⟩ := Prod.mk.inj h
    refine ⟨n,k,?_⟩
    rw [plain]
    cases st : OutputLookup.statement a.name with
    | true => exact .inl rfl
    | false =>
      rw [← n,st,typed_plain st,typed_plain st] at c
      rw [mode,class_same]
      exact .inr (by simpa using c)
  · intro e x e' x' h h' n k
    show OutputLookup.typed x.called x.kind = OutputLookup.typed x'.called x'.kind
    rw [h.called,h'.called,h.kind rfl,h'.kind rfl,n,k]
  · intro e x h z
    rw [← h.kind rfl]; exact StoreGnu.typed_empty z

theorem lld_fits {look : ChunkLookup} (mode : look.lld = true) : Fits StoreLld.lld look fun q => q.name := by
  refine ⟨fun h => h.called,fun h => h.1,fun k n => ⟨n,k,.inr (by rw [mode]; rfl)⟩,fun h h' _ k => ?_,fun h z => h.seen.symm.trans z⟩
  exact h.seen.trans (k.trans h'.seen.symm)

private theorem ors {a b : BitVec 64} (h : ∀ i, a.getLsbD i = true → b.getLsbD i = true) : a ||| b = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_or]
  cases c : a.getLsbD i with
  | true => rw [h i c]; rfl
  | false => simp

/-- A run has the flags of its first section, and only flags that its sections add. -/
private theorem run_flags (p : Placed look cs log head fun _ => False) {lld : Bool} (takes : ∀ e ∈ log, Takes lld e) {i : Nat} {c : Chunk}
    (h : cs[i]? = some c) : c.first_flags.bv &&& spread.bv ||| c.wx.bv &&& spread.bv = c.wx.bv &&& spread.bv ∧
      c.wx.bv &&& ~~~48#64 = (c.wx.bv &&& (gain lld).bv) &&& ~~~48#64 := by
  have within : spread.bv &&& ((gain lld).bv ||| 16#64) = spread.bv := by cases lld <;> decide
  constructor
  · refine ors fun b hb => ?_
    obtain ⟨e,me,f,covers⟩ := p.marks.first i c h
    rw [BitVec.getLsbD_and,Bool.and_eq_true] at hb ⊢
    refine ⟨covers b ?_,hb.2⟩
    have two := hb.2
    rw [← within,BitVec.getLsbD_and,Bool.and_eq_true] at two
    rw [takes e me,BitVec.getLsbD_and,f,hb.1,two.2]; rfl
  · have bounded : c.wx.bv &&& ((gain lld).bv ||| 16#64) = c.wx.bv := by
      apply BitVec.eq_of_getLsbD_eq
      intro b _
      rw [BitVec.getLsbD_and]
      cases x : c.wx.bv.getLsbD b with
      | false => rfl
      | true =>
        obtain ⟨e,me,_,eb⟩ := p.marks.asked i c h b x
        rw [takes e me,BitVec.getLsbD_and,Bool.and_eq_true] at eb
        rw [eb.2]; rfl
    have cut : ((gain lld).bv ||| 16#64) &&& ~~~48#64 = (gain lld).bv &&& ~~~48#64 := by cases lld <;> decide
    conv => lhs; rw [← bounded]
    rw [BitVec.and_assoc,cut,BitVec.and_assoc]

/-- The runs of a file have what `gnu_runs` asks for. -/
theorem gnu_ready (p : Placed look cs log head fun _ => False) (mode : look.lld = false)
    (takes : ∀ e ∈ log, Takes false e) (local_ : ∀ e ∈ log, e.ask.flags.val &&& 16777216 = 0) {c : Chunk} (m : c ∈ cs) {x : Item}
    (carries : Reads false (whole c) x) (flags : x.flags = c.wx) : StoreGnu.gnu.Fit x ∧ RunLoop.Trim false x := by
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨one,two⟩ := run_flags p takes h
  have look_ : x.look = c.first_flags := carries.look
  refine ⟨⟨?_,by rw [look_,flags]; exact one,?_⟩,by unfold RunLoop.Trim; rw [flags]; exact two⟩
  · obtain ⟨e,me,f,_⟩ := p.marks.first i c h
    rw [look_,← f]; exact local_ e me
  · cases st : OutputLookup.statement x.called with
    | true => exact .inl rfl
    | false =>
      refine .inr (ors fun b hb => ?_)
      rw [look_]
      rw [flags,BitVec.getLsbD_and,Bool.and_eq_true] at hb
      obtain ⟨e,me,j,eb⟩ := p.marks.asked i c h b hb.1
      rw [takes e me,BitVec.getLsbD_and,Bool.and_eq_true] at eb
      have called : x.called = c.name := carries.called
      have := j.2.2.resolve_left (by unfold Plain; rw [statement_same,← j.1,← called,st]; simp)
      rw [mode,class_same] at this
      have same := (UScalar.eq_equiv_bv_eq _ _).mp (OutputLookup.Class.mk.inj this).1
      have at_ := congrArg (·.getLsbD b) (show c.first_flags.bv &&& 2164260866#64 = e.ask.flags.bv &&& 2164260866#64 from same)
      have wide : (2164260866#64).getLsbD b = true := by
        have : 2#64 = 2#64 &&& 2164260866#64 := by decide
        have t := hb.2
        rw [this,BitVec.getLsbD_and,Bool.and_eq_true] at t; exact t.2
      simp only [BitVec.getLsbD_and,wide,Bool.and_true] at at_
      rw [BitVec.getLsbD_and,at_,eb.1,hb.2]; rfl

/-- The runs of a file have what `lld_runs` asks for. -/
theorem lld_ready (p : Placed look cs log head fun _ => False) (takes : ∀ e ∈ log, Takes true e) {c : Chunk} (m : c ∈ cs) {x : Item}
    (carries : Reads true (whole c) x) (flags : x.flags = c.wx) : StoreLld.lld.Fit x ∧ RunLoop.Trim true x := by
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨one,two⟩ := run_flags p takes h
  have look_ : x.look = c.first_flags := carries.look
  exact ⟨⟨fun z => carries.empty (carries.seen.symm.trans z),by rw [look_,flags]; exact one⟩,by unfold RunLoop.Trim; rw [flags]; exact two⟩

#print axioms file_exact
#print axioms gnu_fits
#print axioms lld_fits
#print axioms gnu_ready
#print axioms lld_ready
end FileRuns
