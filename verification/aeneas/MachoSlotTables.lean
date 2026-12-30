import MachoSlotRequests
import MachoTableReads

/-! What a reader finds in the file for Bald's rows, in the tables for older systems. See clanker-docs/macho-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_macho_finish_dyld LinkBytes
open MachoSlotRows MachoSlotRequests
open CoreLink (At)
open MachoLink (View Pointer)
open MachoLink.Image (Draft)
open MachoLink.Bald (Requests)
open MachoOpcodeReads (Fits address)
open MachoOpcodeBindReads (Sound Weak wanted shared spell)
open SharedTypes.bald_macho_opcodes (Rebase Bind WeakBind)
namespace MachoSlotTables

set_option linter.unusedSimpArgs false

/-- Both translations of the encoders are the same. -/
theorem rebases_same (v : alloc.vec.Vec Rebase) : bald_macho_finish_dyld.bald_macho_dyld.encode_rebase_for_width v .Bits64 =
    _root_.bald_macho_dyld.encode_rebase_for_width v .Bits64 := by with_unfolding_all rfl
theorem binds_same (v : Slice Bind) : bald_macho_finish_dyld.bald_macho_dyld.encode_bind v = _root_.bald_macho_dyld.encode_bind v := by with_unfolding_all rfl
theorem weak_same (v : alloc.vec.Vec WeakBind) (s : Slice (Slice Std.U8)) : bald_macho_finish_dyld.bald_macho_dyld.encode_weak_bind v s =
    _root_.bald_macho_dyld.encode_weak_bind v s := by with_unfolding_all rfl

/-- The file holds a table. The header leaves out an empty one. -/
def Kept (file : ByteArray) : Option MachoLink.Table → List Std.U8 → Prop
  | none, data => data = []
  | some t, data => At file t.offset (bytes data) ∧ t.size = data.length

/-- What the load commands say of the segments for data. There are few enough for the opcodes. -/
structure Shows (s : SlotSegments) (v : View) : Prop where
  few : s.text.val+1+s.data.val.length ≤ 16
  segments : ∀ (k : Nat) d, s.data.val[k]? = some d → ∃ g, v.segments[s.text.val+1+k]? = some g ∧ g.region.address = d.vmaddr.val ∧ g.region.size = d.vmsize.val
  ends : ∀ d ∈ s.data.val, d.vmaddr.val+d.vmsize.val < 2^64

/-- All eight bytes of a pointer are in its segment. -/
def Whole (s : SlotSegments) (seg off : Nat) : Prop :=
  s.text.val < seg ∧ ∃ d, s.data.val[seg-(s.text.val+1)]? = some d ∧ off+8 ≤ d.vmsize.val

theorem Whole.shown {s : SlotSegments} {v : View} (shows : Shows s v) {seg : bald_macho_ids.OutputSegmentId} {off : Std.U64} (h : Whole s seg.val off.val) :
    seg.val ≤ 15 ∧ Fits v seg.val off.val ∧ off.val+8 ≤ Std.U64.max ∧ address v seg.val off.val = placeOf s seg off := by
  obtain ⟨past,d,at_,room⟩ := h
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have few := shows.few
  have ends := shows.ends d (List.mem_of_getElem? at_)
  obtain ⟨g,there,start,size⟩ := shows.segments _ d at_
  rw [show s.text.val+1+(seg.val-(s.text.val+1)) = seg.val by omega] at there
  refine ⟨by omega,⟨g,there,by omega⟩,?_,?_⟩
  · have : Std.U64.max = 2^64-1 := by simp [Std.U64.max,Std.U64.numBits]
    omega
  · unfold address placeOf spot
    rw [there,ite_eq_left past,at_]
    simp only [Option.map_some,Option.getD_some,Option.bind_some,show off.val < d.vmsize.val by omega,ite_true,start]

/-! ## Rebases -/

private theorem mapped {α β : Type} {f : α → CoreLink.Result β} : ∀ {l : List α} {m : List β}, l.mapM f = .ok m → ∀ y ∈ m, ∃ x ∈ l, f x = .ok y
  | [], m, h, y, there => by cases h; cases there
  | a :: l, m, h, y, there => by
    rw [List.mapM_cons] at h
    obtain ⟨b,one,h⟩ := CoreLink.bind_ok.mp h
    obtain ⟨m',rest,h⟩ := CoreLink.bind_ok.mp h
    cases h
    rcases List.mem_cons.mp there with rfl | there
    · exact ⟨a,List.mem_cons_self,one⟩
    · obtain ⟨x,m,is⟩ := mapped rest y there
      exact ⟨x,List.mem_cons_of_mem _ m,is⟩

/-- A reader takes what the file holds at each place. -/
theorem slides {file : ByteArray} {v : View} {t : MachoLink.Table} {ps : Array Pointer} {now : Nat → Int} (read : MachoLink.Image.rebases file v t = .ok ps)
    (holds : ∀ p ∈ ps.toList, ∀ q, v.position p.address 8 = some q → CoreLink.field file q 8 = .ok (now p.address%2^64).toNat) :
    ps.toList = (ps.toList.map (·.address)).map (Requests.slide now) := by
  rw [List.map_map]
  refine (List.map_id _).symm.trans (List.map_congr_left fun p m => ?_)
  unfold MachoLink.Image.rebases at read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨found,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨l,all,read⟩ := CoreLink.bind_ok.mp read
  cases read
  obtain ⟨z,_,is⟩ := mapped all p (by simpa using m)
  split at is
  · rename_i q at_
    obtain ⟨w,word,is⟩ := CoreLink.bind_ok.mp is
    cases is
    have := holds _ m q at_
    have e : (now z%2^64).toNat = w := Except.ok.inj (this.symm.trans word)
    simp only [Function.comp_apply,Requests.slide,e,id]
  · cases is

/-! ## All three tables -/

theorem spell_is (l : List Std.U8) : spell l = textOf l := rfl

theorem owner_is {n : Int} (known : -3 ≤ n) : MachoOpcodeBindReads.owner n = match MachoLink.Image.origin n with | .ok o => o | .error _ => .self := by
  match n with
  | .ofNat 0 => rfl
  | .ofNat (_+1) => rfl
  | .negSucc 0 => rfl
  | .negSucc 1 => rfl
  | .negSucc 2 => rfl
  | .negSucc (_+3) => omega

/-- The tables fit into memory, for any order of their rows. -/
structure Small (rs : List Rebase) (bs : List Bind) (ws : List WeakBind) (strong : List (Slice Std.U8)) : Prop where
  rebases : ∀ first rest, (first :: rest).Perm rs → (MachoOpcodeRebase.stream 8 first rest).size+8 ≤ Std.Usize.max
  binds : (MachoOpcodeBinds.stream bs).size+8 ≤ Std.Usize.max
  weak : ∀ l s, l.Perm ws → (∀ x ∈ s, x ∈ strong.map (·.val)) → s.Nodup → (MachoOpcodeWeak.stream l s).size+8 ≤ Std.Usize.max

/-- What Bald's rows have to be, so that the opcodes can say it. -/
structure Said (s : SlotSegments) (rs : List Rebase) (bs : List Bind) (ws : List WeakBind) (strong : List (Slice Std.U8)) : Prop where
  rebases : ∀ r ∈ rs, Whole s r.seg.val r.seg_off.val
  binds : ∀ r ∈ bs, Whole s r.seg.val r.seg_off.val ∧ -3 ≤ r.dylib_ordinal.val ∧ 0#u8 ∉ r.name.val
  weak : ∀ r ∈ ws, Whole s r.seg.val r.seg_off.val ∧ 0#u8 ∉ r.name.val
  strong : ∀ x ∈ strong, 0#u8 ∉ x.val

/-- The file holds the finished tables, and at each rebased pointer what `now` says. -/
structure Filed (file : ByteArray) (d : Draft) (v : View) (s : SlotSegments) (now : Nat → Int) (r b w : List Std.U8) : Prop where
  read : MachoLink.Image.tables file d = .ok v
  chains : d.sources.chains = none
  lazy : d.sources.lazy = none
  rebase : Kept file d.sources.rebase r
  bind : Kept file d.sources.bind b
  weak : Kept file d.sources.weak w
  shows : Shows s d.view
  now : ∀ d' ∈ s.data.val, ∀ z, d'.vmaddr.val ≤ z → z+8 ≤ d'.vmaddr.val+d'.vmsize.val → ∀ q, d.view.position z 8 = some q →
    CoreLink.field file q 8 = .ok (now z%2^64).toNat

private theorem labelled {α : Type} {what : String} {r : CoreLink.Result α} {y : α} (h : CoreLink.label what r = .ok y) : r = .ok y := by
  cases r with
  | ok _ => exact h
  | error _ => cases h

/-- **A reader finds Bald's rows, and no others.** -/
theorem classic_read {file : ByteArray} {d : Draft} {v : View} {s : SlotSegments} {now : Nat → Int} {rs : alloc.vec.Vec Rebase} {bs : Slice Bind}
    {ws : alloc.vec.Vec WeakBind} {strong : Slice (Slice Std.U8)} {r b w : alloc.vec.Vec Std.U8}
    (e1 : bald_macho_finish_dyld.bald_macho_dyld.encode_rebase_for_width rs .Bits64 = ok (.Ok r))
    (e2 : bald_macho_finish_dyld.bald_macho_dyld.encode_bind bs = ok (.Ok b))
    (e3 : bald_macho_finish_dyld.bald_macho_dyld.encode_weak_bind ws strong = ok (.Ok w))
    (small : Small rs.val bs.val ws.val strong.val) (said : Said s rs.val bs.val ws.val strong.val) (filed : Filed file d v s now r.val b.val w.val)
    (stored : ∀ r ∈ rs.val, ∃ q, d.view.position (placeOf s r.seg r.seg_off) 8 = some q ∧ q+8 ≤ file.size) :
    v.pointers.toList.Perm (rs.val.map (slidePointer s now)++bs.val.map (bindPointer s)++ws.val.map (weakPointer s)) ∧
      ∀ n, n ∈ v.strong ↔ ∃ x ∈ strong.val, textOf x.val = n := by
  rw [rebases_same] at e1
  rw [binds_same] at e2
  rw [weak_same] at e3
  have shows := filed.shows
  obtain ⟨read,chains,lazy,k1,k2,k3,_,holds⟩ := filed
  unfold MachoLink.Image.tables at read
  simp only [chains,lazy] at read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨chained,h0,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨rebased,h1,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨bound,h2,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨weak,h3,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨lazies,h4,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  cases read
  cases labelled h0
  cases labelled h4
  replace h1 := labelled h1
  replace h2 := labelled h2
  replace h3 := labelled h3
  have wide (x) (m : x ∈ rs.val) := (said.rebases x m).shown shows
  have one : rebased.toList.Perm (rs.val.map (slidePointer s now)) := by
    cases t : d.sources.rebase with
    | none =>
      rw [t] at h1 k1
      cases h1
      rcases MachoTableReads.rebases_written e1 small.rebases (fun x m => ⟨(wide x m).1,(wide x m).2.2.1⟩) with ⟨none_,_⟩ | ⟨x,xs,n,_,wrote⟩
      · simp [none_]
      · have := congrArg ByteArray.size wrote
        rw [show r.val = [] from k1] at this
        simp [MachoOpcodeRebase.stream,MachoOpcodeWrite.op_size] at this
    | some t =>
      rename_i t'
      rw [t] at h1 k1
      obtain ⟨ps,read,perm⟩ := MachoTableReads.rebases_right e1 small.rebases k1.1 k1.2 (fun x m => ⟨(wide x m).1,(wide x m).2.1,(wide x m).2.2.1⟩)
        (fun x m => by rw [(wide x m).2.2.2]; exact stored x m)
      cases Except.ok.inj (read.symm.trans h1)
      have places : (rebased.toList.map fun p => p.address).Perm (rs.val.map fun x => placeOf s x.seg x.seg_off) :=
        perm.trans (List.Perm.of_eq (List.map_congr_left fun x m => (wide x m).2.2.2))
      rw [slides (now := now) read fun p m q at_ => ?_]
      · have := places.map (Requests.slide now)
        simp only [List.map_map] at this ⊢; exact this
      · obtain ⟨x,m',is⟩ := List.mem_map.mp (places.subset (List.mem_map_of_mem (f := (·.address)) m))
        obtain ⟨past,g,there,room⟩ := said.rebases x m'
        have is : g.vmaddr.val+x.seg_off.val = p.address := by
          rw [← is]
          unfold placeOf spot
          rw [ite_eq_left past,there]
          simp [show x.seg_off.val < g.vmsize.val by omega]
        exact holds g (List.mem_of_getElem? there) _ (by omega) (by omega) q at_
  have sound (x) (m : x ∈ bs.val) : Sound d.view x := by
    obtain ⟨whole,known,clean⟩ := said.binds x m
    obtain ⟨a,b,c,_⟩ := whole.shown shows
    exact ⟨a,known,clean,b,by have : Std.U64.max = 2^64-1 := by simp [Std.U64.max,Std.U64.numBits]
                              omega⟩
  have two : bound = (bs.val.map (bindPointer s),[]) := by
    cases t : d.sources.bind with
    | none =>
      rw [t] at h2 k2
      cases h2
      rcases MachoTableReads.binds_written e2 small.binds (fun x m => ⟨(sound x m).few,by have := (sound x m).known; omega⟩) with ⟨none_,_⟩ | ⟨n,wrote⟩
      · simp [none_]
      · have := congrArg ByteArray.size wrote
        rw [show b.val = [] from k2] at this
        simp [MachoOpcodeBinds.stream,MachoOpcodeWrite.op_size] at this
    | some t =>
      rw [t] at h2 k2
      have := MachoTableReads.binds_right e2 small.binds k2.1 k2.2 sound
      rw [← Except.ok.inj (this.symm.trans h2)]
      refine Prod.ext (List.map_congr_left fun x m => ?_) rfl
      simp only [wanted,bindPointer,((said.binds x m).1.shown shows).2.2.2,owner_is (said.binds x m).2.1,spell_is,originOf]
      rfl
  have sound' (x) (m : x ∈ ws.val) : Weak d.view x := by
    obtain ⟨whole,clean⟩ := said.weak x m
    obtain ⟨a,b,c,_⟩ := whole.shown shows
    exact ⟨a,clean,b,by have : Std.U64.max = 2^64-1 := by simp [Std.U64.max,Std.U64.numBits]
                        omega⟩
  have three : weak.1.Perm (ws.val.map (weakPointer s)) ∧ ∀ n, n ∈ weak.2 ↔ ∃ x ∈ strong.val, textOf x.val = n := by
    cases t : d.sources.weak with
    | none =>
      rw [t] at h3 k3
      cases h3
      rcases MachoTableReads.weak_written e3 small.weak (fun x m => (sound' x m).few) with ⟨none_,none',_⟩ | ⟨l,s,n,_,_,_,wrote⟩
      · simp [none_,none']
      · have := congrArg ByteArray.size wrote
        rw [show w.val = [] from k3] at this
        simp [MachoOpcodeWeak.stream,MachoOpcodeWrite.op_size] at this
    | some t =>
      rw [t] at h3 k3
      obtain ⟨ps,names,read,perm,listed⟩ := MachoTableReads.weak_right e3 small.weak k3.1 k3.2 sound' said.strong
      cases Except.ok.inj (read.symm.trans h3)
      refine ⟨perm.trans (List.Perm.of_eq (List.map_congr_left fun x m => ?_)),listed⟩
      simp only [shared,weakPointer,((said.weak x m).1.shown shows).2.2.2,spell_is]
  refine ⟨?_,three.2⟩
  subst two
  simpa using (one.append_right _).append three.1
#print axioms classic_read
end MachoSlotTables
