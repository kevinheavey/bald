import FrameCies
import FrameParse
import FrameRetained

/-! `FrameParse` for a section with any number of CIEs, in any order with their FDEs, such as that of a C++ file: functions with an
exception table have another CIE than the rest. -/
open Aeneas Aeneas.Std Result ControlFlow bald_eh_frame_collect
open FrameGather (isFde)
open FrameParse (record thin thin64 Takes Verdict pushed)
namespace FrameMixed
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {I O C K : Type}

/-- A record of the section: a CIE with its key, or an FDE with the place of its CIE, what the CIE says and whether it stays. -/
inductive Part (K : Type)
  | cie (start stop : Std.Usize) (c : CachedCie) (key : K)
  | fde (start stop : Std.Usize) (owner : Std.U32) (c : CachedCie) (stays : Bool)

/-- What the collector gets of one. -/
def Part.out : Part K → List Rec
  | .cie a b c _ => [record a b c.key c.encoding (if c.relative then .RelativeCie else .Cie)]
  | .fde a b _ c k => if k then [record a b c.key c.encoding .Fde] else []

def Part.keys : Part K → List K
  | .cie _ _ _ k => [k]
  | .fde .. => []

def Part.gone : Part K → Bool
  | .fde _ _ _ _ k => !k
  | _ => false

/-- How many FDEs the observer sees. -/
def Part.seen : Part K → Nat
  | .fde _ _ _ _ true => 1
  | _ => 0

def Part.relative : Part K → Bool
  | .cie _ _ c _ => c.relative
  | _ => false

/-- What the walk notes: whether a CIE was converted. The rest stays. -/
def Marks (relative : Bool) (before after : Found) : Prop :=
  after.unsorted = before.unsorted ∧ after.relative = (before.relative || relative) ∧ after.opaque = before.opaque

theorem Marks.trans {a b c : Found} {r s : Bool} (x : Marks r a b) (y : Marks s b c) : Marks (r || s) a c :=
  ⟨y.1.trans x.1,by rw [y.2.1,x.2.1,Bool.or_assoc],y.2.2.trans x.2.2⟩

/-- The rest of a section. `met` has the CIEs before it. `none` at the end means that the collector refuses a CIE. -/
inductive Rest (inst : walk.Input I K) (input : I) (data : Slice Std.U8) (fmt : walk.Format) (p : bald_eh_frame_policy.Policy)
    (shown : walk.Fde → Prop) : bald_eh_frame_read.Records → Std.Usize → Std.Usize → bald_eh_frame_collect.bald_eh_frame_runs.live.Last → List (Std.U32 × CachedCie) →
      List (Part K) → Option (Std.Usize × Std.Usize) → Prop
  | done {e e' at_ row live met} : walk.step e = ok (.Ok none,e') → Rest inst input data fmt p shown e at_ row live met [] (some (at_,row))
  | cie {e e' at_ row live met s next c key ps r} : walk.step e = ok (.Ok (some s),e') → s.id.val = 0 → s.start.val ≤ s.end.val →
      s.end.val < 2^32-16 → s.end.val ≤ data.val.length →
      bald_eh_frame_collect.bald_eh_frame_runs.relocs.inside inst.bald_eh_frame_runsrelocsOffsetsInst input row s.start s.end = ok next →
      inst.prefetch input next = ok () → c.key.val = met.length → (∀ m ∈ met, m.1 ≠ UScalar.cast .U32 s.start) →
      (∀ b : Slice Std.U8, b.val = (data.val.drop s.start.val).take (s.end.val-s.start.val) → ∀ found, ∃ found',
        walk.pointers b fmt p found = ok (.Ok (c.encoding,c.relative),found') ∧ Marks c.relative found found') →
      inst.key input s.start s.end row next = ok (.Ok key) →
      Rest inst input data fmt p shown e' s.end next live (met ++ [(UScalar.cast .U32 s.start,c)]) ps r →
      Rest inst input data fmt p shown e at_ row live met (.cie s.start s.end c key :: ps) r
  /-- Its header has an encoding that the collector doesn't read. -/
  | refused {e e' at_ row live met s next} : walk.step e = ok (.Ok (some s),e') → s.id.val = 0 → s.start.val ≤ s.end.val →
      s.end.val < 2^32-16 → s.end.val ≤ data.val.length →
      bald_eh_frame_collect.bald_eh_frame_runs.relocs.inside inst.bald_eh_frame_runsrelocsOffsetsInst input row s.start s.end = ok next →
      inst.prefetch input next = ok () →
      (∀ b : Slice Std.U8, b.val = (data.val.drop s.start.val).take (s.end.val-s.start.val) → ∀ found, ∃ err found',
        walk.pointers b fmt p found = ok (.Err err,found')) →
      Rest inst input data fmt p shown e at_ row live met [] none
  | fde {e e' at_ row live met s next off c k live' ps r} : walk.step e = ok (.Ok (some s),e') → 0 < s.id.val →
      off.val+s.id.val = s.start.val+4 → (off,c) ∈ met → s.start.val+8 ≤ s.end.val → s.end.val < 2^32-16 →
      bald_eh_frame_collect.bald_eh_frame_runs.relocs.inside inst.bald_eh_frame_runsrelocsOffsetsInst input row s.start s.end = ok next →
      inst.prefetch input next = ok () → Verdict inst input data fmt p c shown s.start row next live k live' →
      Rest inst input data fmt p shown e' s.end next live' met ps r →
      Rest inst input data fmt p shown e at_ row live met (.fde s.start s.end off c k :: ps) r

/-- What the tables of the walk say about the CIEs that it met. -/
structure Knows (met : List (Std.U32 × CachedCie)) (out : List Rec) (keys : Nat) (table : std.collections.hash.map.HashMap Std.U32 RecordIndex)
    (near : bald_eh_frame_collect.bald_eh_frame_runs.cies.Near CachedCie) : Prop where
  near : near.first = met.head? ∧ near.last = met.getLast?
  once : ∀ o c c', (o,c) ∈ met → (o,c') ∈ met → c = c'
  size : keys = met.length
  bound : ∀ r ∈ out, r.payload.val < met.length
  named : ∀ m ∈ met, m.2.key.val < met.length
  table : ∀ o : Std.U32, ∃ i, std.collections.hash.map.search (core.borrow.Borrow.Blanket Std.U32) core.cmp.EqU32 o table.entries = ok i ∧
    match i with
    | none => ∀ c, (o,c) ∉ met
    | some i => ∃ c r, (o,c) ∈ met ∧ out[i.val]? = some r ∧ r.payload = c.key ∧ r.pc_enc = c.encoding ∧
        r.kind = if c.relative then .RelativeCie else .Cie

theorem Knows.grows {met out keys table near} (k : Knows met out keys table near) (more : List Rec)
    (inside : ∀ r ∈ more, r.payload.val < met.length) : Knows met (out ++ more) keys table near :=
  { k with
    bound := fun r m => (List.mem_append.mp m).elim (k.bound r) (inside r)
    table := fun o => by
      obtain ⟨i,run,is⟩ := k.table o
      refine ⟨i,run,?_⟩
      cases i with
      | none => exact is
      | some i =>
        obtain ⟨c,r,a,b,rest⟩ := is
        exact ⟨c,r,a,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp b).1]; exact b,rest⟩ }

/-- The tables find each CIE. -/
theorem finds {met keys table near} {out : alloc.vec.Vec Rec} (k : Knows met out.val keys table near) {off : Std.U32} {c : CachedCie} (m : (off,c) ∈ met) :
    walk.cie_at near (alloc.vec.Vec.deref out) table off = ok (some c) := by
  obtain ⟨i,run,is⟩ := k.table off
  cases i with
  | none => exact absurd m (is c)
  | some i =>
  obtain ⟨c',r,m',there,a,b,kind⟩ := is
  obtain rfl := k.once _ _ _ m m'
  have look : walk.LocalCies.Insts.Bald_eh_frame_runsCiesTableCachedCie.find ⟨alloc.vec.Vec.deref out,table⟩ off = ok (some c) := by
    have at_ : Slice.index_usize (alloc.vec.Vec.deref out) (UScalar.cast .Usize i) = ok r := by
      have : (UScalar.cast .Usize i : Std.Usize).val = i.val := by simp
      simp [Slice.index_usize,this,alloc.vec.Vec.deref,there]
    obtain ⟨x,y,z,w,v⟩ := r
    simp only at a b kind
    subst a b kind
    obtain ⟨n,enc,rel⟩ := c
    simp only [walk.LocalCies.Insts.Bald_eh_frame_runsCiesTableCachedCie.find,std.collections.hash.map.HashMap.get,run,bind_ok,
      core.option.Try.branch,lift,at_]
    cases rel <;> simp [RecKind.Insts.CoreCmpPartialEqRecKind.eq,Discriminant.read_discriminant,RecKind.read_discriminant]
  have := FrameCies.find_exact CachedCie.Insts.CoreMarkerCopy
    (⟨walk.LocalCies.Insts.Bald_eh_frame_runsCiesTableCachedCie.find⟩ : _root_.bald_eh_frame_runs.cies.Table walk.LocalCies CachedCie) ⟨alloc.vec.Vec.deref out,table⟩
    (near := ⟨near.first,near.last⟩) k.near k.once off
    ⟨_,look,fun c' => ⟨fun h => by cases h; exact m,fun h => congrArg some (k.once _ _ _ m h)⟩⟩
  obtain ⟨r,found,is⟩ := this
  obtain rfl := (is c).mpr m
  exact found

variable {inst : walk.Input I K} {watch : walk.Observer O C} {ctx : C} {input : I} {data : Slice Std.U8} {fmt : walk.Format}
  {p : bald_eh_frame_policy.Policy} {shown : walk.Fde → Prop} {Held : Nat → O → Prop}

theorem search_cons (o k : Std.U32) (v : RecordIndex) (es : List (Std.U32 × RecordIndex)) :
    std.collections.hash.map.search (core.borrow.Borrow.Blanket Std.U32) core.cmp.EqU32 o ((k,v) :: es) =
      if k = o then ok (some v) else std.collections.hash.map.search (core.borrow.Borrow.Blanket Std.U32) core.cmp.EqU32 o es := by
  by_cases same : k = o
  · simp [std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,same]
  · simp [std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,same,Ne.symm same]

/-- Up to the CIE, the walk only does sums that fit. -/
theorem header_at {e e' : bald_eh_frame_read.Records} {s : walk.Span} {row next at_ : Std.Usize} {live : bald_eh_frame_collect.bald_eh_frame_runs.live.Last} {c : CachedCie} {key : K}
    {met : List (Std.U32 × CachedCie)} (read : walk.step e = ok (.Ok (some s),e')) (zero : s.id.val = 0) (order : s.start.val ≤ s.end.val)
    (small : s.end.val < 2^32-16) (within : s.end.val ≤ data.val.length)
    (rows : bald_eh_frame_collect.bald_eh_frame_runs.relocs.inside inst.bald_eh_frame_runsrelocsOffsetsInst input row s.start s.end = ok next)
    (fetch : inst.prefetch input next = ok ()) (number : c.key.val = met.length) (fresh : ∀ m ∈ met, m.1 ≠ UScalar.cast .U32 s.start)
    (reads : ∀ b : Slice Std.U8, b.val = (data.val.drop s.start.val).take (s.end.val-s.start.val) → ∀ found, ∃ found',
      walk.pointers b fmt p found = ok (.Ok (c.encoding,c.relative),found') ∧ Marks c.relative found found')
    (keyed : inst.key input s.start s.end row next = ok (.Ok key)) (o : O) (found : Found) (out : alloc.vec.Vec Rec) (keys : alloc.vec.Vec K)
    (table : std.collections.hash.map.HashMap Std.U32 RecordIndex) (near : bald_eh_frame_collect.bald_eh_frame_runs.cies.Near CachedCie)
    (knows : Knows met out.val keys.val.length table near) (dropped : Bool) (room : out.val.length < 4294967295) (room' : keys.val.length < 4294967295) :
    ∃ found' out' keys' table' near', walk.records_loop.body inst watch input ctx fmt.elf32 fmt.big_endian fmt.first_global p.lld p.pic p.header p.implied
        data o found at_ out keys table near row live dropped e =
          ok (cont (o,found',s.end,out',keys',table',near',next,live,dropped,e')) ∧
      out'.val = out.val ++ (Part.cie s.start s.end c key).out ∧ keys'.val = keys.val ++ [key] ∧ Marks c.relative found found' ∧
      Knows (met ++ [(UScalar.cast .U32 s.start,c)]) out'.val keys'.val.length table' near' := by
  obtain ⟨elf32,big,glob⟩ := fmt
  obtain ⟨lld,pic,header,implied⟩ := p
  obtain ⟨start,stop,id⟩ := s
  simp only at zero order small within rows fetch reads keyed fresh ⊢
  obtain rfl : id = 0#u64 := UScalar.eq_of_val_eq (by simpa using zero)
  obtain ⟨into,is⟩ := thin (v := start) (by omega)
  obtain ⟨size_,sub,wrap,size⟩ := Straight.minusSize stop start (by omega)
  obtain ⟨len,len_is⟩ := thin (v := size_) (by omega)
  have zero64 : core.convert.num.TryFromU32U64.try_from 0#u64 = ok (.Ok 0#u32) := by
    obtain ⟨a,_⟩ := thin64 (v := 0#u64) (by simp)
    rw [a]; rfl
  obtain ⟨b,cut,bytes⟩ : ∃ b, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨start,stop⟩ = ok b ∧
      b.val = (data.val.drop start.val).take (stop.val-start.val) := by
    obtain ⟨b,run,is,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨start,stop⟩ data (by simpa using order) (by simpa using within))
    exact ⟨b,run,by simpa [List.slice] using is⟩
  obtain ⟨found',tells,marks⟩ := reads b bytes found
  obtain ⟨keys',push,ks⟩ := pushed keys key room'
  obtain ⟨num,num_is⟩ := thin (v := alloc.vec.Vec.len keys) (by simp; omega)
  obtain ⟨idx,idx_is⟩ := thin (v := alloc.vec.Vec.len out) (by simp; omega)
  obtain ⟨n,enc,rel⟩ := c
  have same_key : (UScalar.cast .U32 (alloc.vec.Vec.len keys) : Std.U32) = n := by
    refine UScalar.eq_of_val_eq ?_
    rw [num_is]; simp only at number; simp [number,knows.size]
  rw [same_key] at num
  obtain ⟨out',push',rs⟩ := pushed out (record start stop n enc (if rel then .RelativeCie else .Cie)) room
  have same : (⟨UScalar.cast .U32 start,UScalar.cast .U32 size_,n,enc,if rel then .RelativeCie else .Cie⟩ : Rec) =
      record start stop n enc (if rel then .RelativeCie else .Cie) := by
    refine Rec.mk.injEq .. ▸ ⟨rfl,UScalar.eq_of_val_eq ?_,rfl,rfl,rfl⟩
    rw [len_is,UScalar.ofNatCore_val_eq,size,Nat.mod_eq_of_lt (by omega)]
  have kind : (if rel = true then ok RecKind.RelativeCie else ok RecKind.Cie) = ok (if rel then RecKind.RelativeCie else RecKind.Cie) := by
    cases rel <;> rfl
  obtain ⟨old,look,_⟩ := knows.table (UScalar.cast .U32 start)
  have insert : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      table (UScalar.cast .U32 start) (UScalar.cast .U32 (alloc.vec.Vec.len out)) =
        ok (old,⟨(UScalar.cast .U32 start,UScalar.cast .U32 (alloc.vec.Vec.len out)) :: table.entries⟩) := by
    simp only [std.collections.hash.map.HashMap.insert,look,bind_ok]
  have adds : bald_eh_frame_collect.bald_eh_frame_runs.cies.Near.add CachedCie.Insts.CoreMarkerCopy near (UScalar.cast .U32 start) ⟨n,enc,rel⟩ =
      ok ⟨some (near.first.getD (UScalar.cast .U32 start,⟨n,enc,rel⟩)),some (UScalar.cast .U32 start,⟨n,enc,rel⟩)⟩ := by
    obtain ⟨f,l⟩ := near
    cases f <;> simp [bald_eh_frame_collect.bald_eh_frame_runs.cies.Near.add]
  have near' : some (near.first.getD (UScalar.cast .U32 start,⟨n,enc,rel⟩)) = (met ++ [(UScalar.cast .U32 start,(⟨n,enc,rel⟩ : CachedCie))]).head? ∧
      some (UScalar.cast .U32 start,(⟨n,enc,rel⟩ : CachedCie)) = (met ++ [(UScalar.cast .U32 start,(⟨n,enc,rel⟩ : CachedCie))]).getLast? := by
    rw [knows.near.1]
    exact ⟨by cases met <;> simp,by rw [List.getLast?_append]; rfl⟩
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro sub wrap) @pure_
  refine ⟨found',out',keys',⟨(UScalar.cast .U32 start,UScalar.cast .U32 (alloc.vec.Vec.len out)) :: table.entries⟩,
    ⟨some (near.first.getD (UScalar.cast .U32 start,⟨n,enc,rel⟩)),some (UScalar.cast .U32 start,⟨n,enc,rel⟩)⟩,?_,by simpa [Part.out] using rs,ks,marks,?_⟩
  · unfold walk.records_loop.body
    simp only [read,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,into,core.result.Result.map_err,both,len,
      zero64,rows,fetch,ite_true,cut,tells,keyed,num,push,idx,kind,same,push',insert,adds]
  · have long : keys'.val.length = met.length+1 := by rw [ks]; simp [knows.size]
    refine ⟨near',fun o c c' m m' => ?_,by simp [long],fun r m => ?_,fun m h => ?_,fun o => ?_⟩
    · simp only [List.mem_append,List.mem_singleton,Prod.mk.injEq] at m m'
      rcases m with m | ⟨rfl,rfl⟩ <;> rcases m' with m' | ⟨a,b⟩
      · exact knows.once _ _ _ m m'
      · exact absurd a (fresh _ m)
      · exact absurd rfl (fresh _ m')
      · exact b.symm
    · rw [rs] at m
      simp only [List.mem_append,List.mem_singleton,List.length_append,List.length_singleton] at m ⊢
      rcases m with m | rfl
      · have := knows.bound r m; omega
      · simp only at number; simp only [record]; omega
    · simp only [List.mem_append,List.mem_singleton,List.length_append,List.length_singleton] at h ⊢
      rcases h with h | rfl
      · have := knows.named m h; omega
      · simp only at number ⊢; omega
    · by_cases here : (UScalar.cast .U32 start : Std.U32) = o
      · subst here
        refine ⟨_,(search_cons _ _ _ _).trans (ite_eq_left rfl),⟨n,enc,rel⟩,record start stop n enc (if rel then .RelativeCie else .Cie),by simp,?_,rfl,rfl,rfl⟩
        have : (UScalar.cast .U32 (alloc.vec.Vec.len out) : Std.U32).val = out.val.length := by rw [idx_is]; simp
        rw [rs,this]; simp
      · obtain ⟨i,run,is⟩ := knows.table o
        refine ⟨i,(search_cons _ _ _ _).trans ((ite_eq_right here).trans run),?_⟩
        cases i with
        | none => intro c m; simp only [List.mem_append,List.mem_singleton,Prod.mk.injEq] at m; exact m.elim (is c) fun h => here h.1.symm
        | some i =>
          obtain ⟨c,r,a,b,rest⟩ := is
          exact ⟨c,r,List.mem_append_left _ a,by rw [rs,List.getElem?_append_left (List.getElem?_eq_some_iff.mp b).1]; exact b,rest⟩

/-- A CIE that the collector doesn't read ends the walk. -/
theorem refused_at {e e' : bald_eh_frame_read.Records} {s : walk.Span} {row next at_ : Std.Usize} {live : bald_eh_frame_collect.bald_eh_frame_runs.live.Last}
    (read : walk.step e = ok (.Ok (some s),e')) (zero : s.id.val = 0) (order : s.start.val ≤ s.end.val)
    (small : s.end.val < 2^32-16) (within : s.end.val ≤ data.val.length)
    (rows : bald_eh_frame_collect.bald_eh_frame_runs.relocs.inside inst.bald_eh_frame_runsrelocsOffsetsInst input row s.start s.end = ok next)
    (fetch : inst.prefetch input next = ok ())
    (reads : ∀ b : Slice Std.U8, b.val = (data.val.drop s.start.val).take (s.end.val-s.start.val) → ∀ found, ∃ err found',
      walk.pointers b fmt p found = ok (.Err err,found')) (o : O) (found : Found) (out : alloc.vec.Vec Rec) (keys : alloc.vec.Vec K)
    (table : std.collections.hash.map.HashMap Std.U32 RecordIndex) (near : bald_eh_frame_collect.bald_eh_frame_runs.cies.Near CachedCie) (dropped : Bool) :
    ∃ err found', walk.records_loop.body inst watch input ctx fmt.elf32 fmt.big_endian fmt.first_global p.lld p.pic p.header p.implied
        data o found at_ out keys table near row live dropped e = ok (done (.Err err,o,found')) := by
  obtain ⟨elf32,big,glob⟩ := fmt
  obtain ⟨lld,pic,header,implied⟩ := p
  obtain ⟨start,stop,id⟩ := s
  simp only at zero order small within rows fetch reads ⊢
  obtain rfl : id = 0#u64 := UScalar.eq_of_val_eq (by simpa using zero)
  obtain ⟨into,_⟩ := thin (v := start) (by omega)
  obtain ⟨size_,sub,wrap,size⟩ := Straight.minusSize stop start (by omega)
  obtain ⟨len,_⟩ := thin (v := size_) (by omega)
  have zero64 : core.convert.num.TryFromU32U64.try_from 0#u64 = ok (.Ok 0#u32) := by
    obtain ⟨a,_⟩ := thin64 (v := 0#u64) (by simp)
    rw [a]; rfl
  obtain ⟨b,cut,bytes⟩ : ∃ b, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨start,stop⟩ = ok b ∧
      b.val = (data.val.drop start.val).take (stop.val-start.val) := by
    obtain ⟨b,run,is,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨start,stop⟩ data (by simpa using order) (by simpa using within))
    exact ⟨b,run,by simpa [List.slice] using is⟩
  obtain ⟨err,found',tells⟩ := reads b bytes found
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro sub wrap) @pure_
  unfold walk.records_loop.body
  simp only [read,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,into,core.result.Result.map_err,both,len,
    zero64,rows,fetch,ite_true,cut,tells,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  exact ⟨err,found',by simp only [bind_tc_ok,bind_ok,core.convert.FromSame.from]⟩

/-- `rs'` has the records of `rs` in order, without the CIEs whose number is not `live`. The others are numbered anew. -/
inductive Picks (live : Nat → Bool) : List Rec → List Rec → Prop
  | nil : Picks live [] []
  | drop {r rs rs'} : isFde r = false → live r.payload.val = false → Picks live rs rs' → Picks live (r :: rs) rs'
  | keep {r r' rs rs'} : live r.payload.val = true → r'.in_off = r.in_off ∧ r'.len = r.len ∧ r'.pc_enc = r.pc_enc ∧ r'.kind = r.kind →
      r'.payload.val = FrameCies.before live 0 r.payload.val → Picks live rs rs' → Picks live (r :: rs) (r' :: rs')

/-- What the walk returns of `rs` and `ks`, if FDEs went: nothing if no FDE is left, and else every FDE and the CIEs that the link needs. -/
def Left (gone : Bool) (rs : List Rec) (ks : List K) (rs' : List Rec) (ks' : List K) : Prop :=
  if gone = true ∧ ∀ r ∈ rs, isFde r = false then rs' = [] ∧ ks' = []
  else ∃ live, Picks live rs rs' ∧ ks' = FrameCies.survivors live 0 ks

theorem before_all : ∀ n a, FrameCies.before (fun _ => true) a n = n
  | 0, _ => rfl
  | n+1, a => by simp [FrameCies.before,before_all n (a+1)]; omega

theorem survivors_all {α : Type} : ∀ (xs : List α) a, FrameCies.survivors (fun _ => true) a xs = xs
  | [], _ => rfl
  | x :: xs, a => by simp [FrameCies.survivors,survivors_all xs (a+1)]

theorem picks_all : ∀ rs : List Rec, Picks (fun _ => true) rs rs
  | [] => .nil
  | _ :: rs => .keep rfl ⟨rfl,rfl,rfl,rfl⟩ (before_all _ _).symm (picks_all rs)

theorem left_all {gone : Bool} {rs : List Rec} {ks : List K} (some_ : ¬(gone = true ∧ ∀ r ∈ rs, isFde r = false)) : Left gone rs ks rs ks := by
  rw [Left,ite_eq_right some_]
  exact ⟨_,picks_all rs,(survivors_all ks 0).symm⟩

theorem pruned (rs : alloc.vec.Vec Rec) (ks : alloc.vec.Vec K) (small : ks.val.length < 2^32) (inside : ∀ r ∈ rs.val, r.payload.val < ks.val.length) :
    ∃ rs' ks', walk.prune rs ks p = ok (rs',ks') ∧ Left true rs.val ks.val rs'.val ks'.val := by
  have all := core.slice.iter.IteratorSliceIter.all_eq P.Insts.CoreOpsFunctionFnMutTupleShared0RecBool Rec.is_cie (fun r => !isFde r)
    (fun r => by simp only [P.Insts.CoreOpsFunctionFnMutTupleShared0RecBool.call_mut,FrameGather.is_cie_exact,bind_ok]) (alloc.vec.Vec.deref rs) 0
  have start : core.slice.Slice.iter (alloc.vec.Vec.deref rs) = ok ⟨alloc.vec.Vec.deref rs,0⟩ := rfl
  have here : (alloc.vec.Vec.deref rs).val = rs.val := by simp [alloc.vec.Vec.deref]
  simp only [walk.prune,start,all,bind_ok,uncurry_apply_pair,here,List.drop_zero]
  have same : rs.val.all (fun r => !isFde r) = true ↔ ∀ r ∈ rs.val, isFde r = false := by simp
  by_cases none_ : ∀ r ∈ rs.val, isFde r = false
  · simp only [same.mpr none_,ite_true]
    exact ⟨alloc.vec.Vec.new Rec,alloc.vec.Vec.new K,by simp [alloc.vec.Vec.clear],by rw [Left,ite_eq_left ⟨rfl,none_⟩]; exact ⟨rfl,rfl⟩⟩
  · simp only [Bool.eq_false_of_ne_true (mt same.mp none_),Bool.false_eq_true,ite_false]
    have stay : Left true rs.val ks.val rs.val ks.val := left_all fun h => none_ h.2
    obtain ⟨rs',ks',new,run,a,b,_,c,d,e⟩ := FrameRetained.retained rs ks small inside
    have cut : Left true rs.val ks.val rs'.val ks'.val := by
      rw [Left,ite_eq_right fun h => none_ h.2]
      refine ⟨_,?_,d⟩
      rw [a]
      have go : ∀ l : List Rec, (∀ r ∈ l, r ∈ rs.val) → Picks (FrameCies.named (FrameRetained.owners rs.val)) l
          ((l.filter fun r => FrameRetain.stays new r).map (FrameRetain.moved new)) := by
        intro l
        induction l with
        | nil => exact fun _ => .nil
        | cons r l ih =>
          intro sub
          have m := sub r List.mem_cons_self
          have rest := ih fun r m => sub r (List.mem_cons_of_mem _ m)
          by_cases used : FrameRetained.Used rs.val r
          · rw [List.filter_cons,ite_eq_left ((b r m).mpr used),List.map_cons]
            exact .keep ((e r m).mpr used) ⟨rfl,rfl,rfl,rfl⟩ (c r m used) rest
          · rw [List.filter_cons,ite_eq_right (mt (b r m).mp used)]
            refine .drop ?_ (Bool.eq_false_of_ne_true (mt (e r m).mp used)) rest
            cases f : isFde r with
            | false => rfl
            | true => exact absurd ⟨r,m,f,rfl⟩ used
      exact go rs.val fun _ m => m
    cases p.lld <;> simp only [Bool.false_eq_true,ite_true,ite_false]
    · split
      · exact ⟨rs',ks',run,cut⟩
      · exact ⟨rs,ks,rfl,stay⟩
    · exact ⟨rs,ks,rfl,stay⟩

/-- **What the collector gets of a section with any CIEs**: in order each CIE and each FDE that stays, with the number of its CIE. If FDEs went,
GNU's pruning follows. If it can't read a CIE, the link fails. -/
theorem walked (seen : Takes watch ctx shown Held) : ∀ {e : bald_eh_frame_read.Records} {row at_ : Std.Usize}
    {live : bald_eh_frame_collect.bald_eh_frame_runs.live.Last} {met : List (Std.U32 × CachedCie)} {ps : List (Part K)} {r : Option (Std.Usize × Std.Usize)},
    Rest inst input data fmt p shown e at_ row live met ps r →
    (∀ last rows, r = some (last,rows) → bald_eh_frame_collect.bald_eh_frame_runs.relocs.ordered_after inst.bald_eh_frame_runsrelocsOffsetsInst input rows last = ok true) →
    ∀ (o : O) (found : Found) (out : alloc.vec.Vec Rec) (keys : alloc.vec.Vec K) (table : std.collections.hash.map.HashMap Std.U32 RecordIndex)
      (near : bald_eh_frame_collect.bald_eh_frame_runs.cies.Near CachedCie) (dropped : Bool), Knows met out.val keys.val.length table near →
      out.val.length+ps.length < 4294967295 → keys.val.length+ps.length < 4294967295 →
      ∀ n, n ≤ out.val.length → Held n o → ∃ w o' found', walk.records_loop inst watch input ctx o fmt.elf32 fmt.big_endian fmt.first_global
        p.lld p.pic p.header p.implied found data at_ out keys table near row live dropped e = ok (w,o',found') ∧
      match r with
      | none => ∃ err, w = .Err err
      | some (_,rows) => ∃ w', w = .Ok (some w') ∧ w'.rows = rows ∧ Marks (ps.any Part.relative) found found' ∧ Held (n+(ps.map Part.seen).sum) o' ∧
          Left (dropped || ps.any Part.gone) (out.val ++ ps.flatMap Part.out) (keys.val ++ ps.flatMap Part.keys) w'.records.val w'.keys.val := by
  intro e row at_ live met ps r rest
  induction rest with
  | @done e e' at_ row live met read =>
    intro order o found out keys table near dropped knows _ _ n _ held
    have order := order _ _ rfl
    obtain ⟨b,empty_⟩ : ∃ b, alloc.vec.Vec.is_empty out = ok b := ⟨_,rfl⟩
    simp only [List.flatMap_nil,List.append_nil,List.any_nil,Bool.or_false,List.map_nil,List.sum_nil,Nat.add_zero]
    cases dropped with
    | false =>
      have last : ∃ f, walk.records_loop.body inst watch input ctx fmt.elf32 fmt.big_endian fmt.first_global p.lld p.pic p.header p.implied
          data o found at_ out keys table near row live false e = ok (done (.Ok (some ⟨out,keys,row⟩),o,f)) ∧ Marks false found f := by
        simp only [walk.records_loop.body,read,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,order,ite_true,empty_,Bool.false_eq_true,ite_false]
        exact ⟨_,rfl,rfl,by simp,rfl⟩
      obtain ⟨f,last,same⟩ := last
      exact ⟨_,o,f,LoopRounds.last last,_,rfl,rfl,same,held,left_all (by simp)⟩
    | true =>
      obtain ⟨rs,ks,run,left⟩ := pruned (p := p) out keys (by omega) (by rw [knows.size]; exact knows.bound)
      have last : ∃ f, walk.records_loop.body inst watch input ctx fmt.elf32 fmt.big_endian fmt.first_global p.lld p.pic p.header p.implied
          data o found at_ out keys table near row live true e = ok (done (.Ok (some ⟨rs,ks,row⟩),o,f)) ∧ Marks false found f := by
        simp only [walk.records_loop.body,read,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,order,ite_true,empty_,run]
        exact ⟨_,rfl,rfl,by simp,rfl⟩
      obtain ⟨f,last,same⟩ := last
      exact ⟨_,o,f,LoopRounds.last last,_,rfl,rfl,same,held,left⟩
  | @refused e e' at_ row live met s next read zero order small within inside fetch reads =>
    intro _ o found out keys table near dropped _ _ _ n _ held
    obtain ⟨err,found',run⟩ := refused_at (at_ := at_) read zero order small within inside fetch reads o found out keys table near dropped
    exact ⟨_,o,found',LoopRounds.last run,err,rfl⟩
  | @cie e e' at_ row live met s next c key ps r read zero order small within inside fetch number fresh reads keyed _ ih =>
    intro ends o found out keys table near dropped knows room room' n upto held
    simp only [List.length_cons] at room room'
    obtain ⟨found',out',keys',table',near',run,rs,ks,marks,knows'⟩ := header_at (at_ := at_) read zero order small within inside fetch number fresh reads
      keyed o found out keys table near knows dropped (by omega) (by omega)
    have one : out'.val.length = out.val.length+1 := by rw [rs]; simp [Part.out]
    have two : keys'.val.length = keys.val.length+1 := by rw [ks]; simp
    obtain ⟨w,o2,found2,rest,is⟩ := ih ends o found' out' keys' table' near' dropped knows' (by omega) (by omega) n (by omega) held
    refine ⟨w,o2,found2,(LoopRounds.more run).trans rest,?_⟩
    cases r with
    | none => exact is
    | some lr =>
      obtain ⟨w',ok_,rows_,marks',held',left⟩ := is
      refine ⟨w',ok_,rows_,marks.trans marks',by simpa [Part.seen] using held',?_⟩
      rw [rs,ks,List.append_assoc,List.append_assoc] at left
      exact left
  | @fde e e' at_ row live met s next off c k live' ps r read some_ back member order small inside fetch verdict _ ih =>
    intro ends o found out keys table near dropped knows room room' n upto held
    simp only [List.length_cons] at room room'
    have start := (thin (v := s.start) (by omega)).2
    have id := (thin64 (v := s.id) (by omega)).2
    obtain ⟨wide,owner,meets⟩ := FrameCies.owner_exact (UScalar.cast .U32 s.start) (UScalar.cast .U32 s.id)
    have wide_ : (UScalar.cast .U64 off : Std.U64).val = off.val := by simp
    obtain rfl := (meets (UScalar.cast .U64 off)).mpr (by omega)
    have back_ : core.convert.num.TryFromU32U64.try_from (UScalar.cast .U64 off) = ok (.Ok off) := by
      obtain ⟨a,b⟩ := thin64 (v := (UScalar.cast .U64 off : Std.U64)) (by rw [wide_]; exact off.hBounds)
      rw [a]; exact congrArg (fun x => ok (core.result.Result.Ok x)) (UScalar.eq_of_val_eq (b.trans wide_))
    obtain ⟨o',found',out',run,is_,same,held'⟩ := FrameParse.round_at (at_ := at_) read ⟨some_,by omega⟩ order small inside fetch verdict seen (n := n) (by omega)
      o held found out keys table near owner back_ (finds knows member) dropped (by omega)
    have grown : out'.val.length = out.val.length+(if k then 1 else 0) := by rw [is_]; cases k <;> simp
    have knows' : Knows met out'.val keys.val.length table near := by
      rw [is_]
      refine knows.grows _ fun r m => ?_
      cases k with
      | false => simp at m
      | true => simp only [ite_true,List.mem_singleton] at m; subst m; exact knows.named _ member
    obtain ⟨w,o2,found2,rest,is⟩ := ih ends o' found' out' keys table near (dropped || !k) knows' (by cases k <;> simp at grown <;> omega) (by omega) _
      (by cases k <;> simp at grown ⊢ <;> omega) held'
    refine ⟨w,o2,found2,(LoopRounds.more run).trans rest,?_⟩
    cases r with
    | none => exact is
    | some lr =>
      obtain ⟨w',ok_,rows_,marks',held2,left⟩ := is
      refine ⟨w',ok_,rows_,?_,?_,?_⟩
      · exact Marks.trans (r := false) ⟨same.1,by simp [same.2.1],same.2.2⟩ marks'
      · have : n+((Part.fde (K := K) s.start s.end off c k :: ps).map Part.seen).sum = (n+if k then 1 else 0)+(ps.map Part.seen).sum := by
          cases k <;> simp [Part.seen]; omega
        rw [this]; exact held2
      · rw [is_,List.append_assoc,Bool.or_assoc] at left
        exact left

/-- The parts name each other: a CIE has its number, and an FDE names an earlier CIE by its place. `met` has the CIEs before the parts. -/
def Owned : List (Std.U32 × CachedCie × K) → List (Part K) → Prop
  | _, [] => True
  | met, .cie a _ c k :: ps => c.key.val = met.length ∧ (∀ m ∈ met, m.1 ≠ UScalar.cast .U32 a) ∧ Owned (met ++ [(UScalar.cast .U32 a,c,k)]) ps
  | met, .fde _ _ o c _ :: ps => (∃ k, met[c.key.val]? = some (o,c,k)) ∧ Owned met ps

theorem owned {e : bald_eh_frame_read.Records} {row at_ : Std.Usize} {live : bald_eh_frame_collect.bald_eh_frame_runs.live.Last}
    {met : List (Std.U32 × CachedCie)} {ps : List (Part K)} {r : Option (Std.Usize × Std.Usize)} (rest : Rest inst input data fmt p shown e at_ row live met ps r) :
    ∀ all : List (Std.U32 × CachedCie × K), (all.map fun m => (m.1,m.2.1)) = met → (∀ (i : Nat) m, all[i]? = some m → m.2.1.key.val = i) → Owned all ps := by
  induction rest with
  | done => intro _ _ _; trivial
  | refused => intro _ _ _; trivial
  | @cie e e' at_ row live met s next c key ps r _ _ _ _ _ _ _ number fresh _ _ _ ih =>
    rintro all rfl numbers
    simp only [List.length_map] at number
    refine ⟨number,fun m there => fresh (m.1,m.2.1) (List.mem_map_of_mem there),ih _ (by simp) fun i m at_ => ?_⟩
    rcases Nat.lt_trichotomy i all.length with lt | rfl | gt
    · rw [List.getElem?_append_left lt] at at_; exact numbers i m at_
    · simp at at_; subst at_; exact number
    · rw [List.getElem?_eq_none (by simp; omega)] at at_; cases at_
  | @fde e e' at_ row live met s next off c k live' ps r _ _ _ member _ _ _ _ _ _ ih =>
    rintro all rfl numbers
    refine ⟨?_,ih all rfl numbers⟩
    obtain ⟨m,there,is⟩ := List.mem_map.mp member
    obtain ⟨i,low,rfl⟩ := List.getElem_of_mem there
    have at_ := List.getElem?_eq_getElem low
    simp only [Prod.mk.injEq] at is
    refine ⟨all[i].2.2,?_⟩
    rw [← is.2,numbers i _ at_,at_,← is.1]

#print axioms walked
#print axioms owned
end FrameMixed
