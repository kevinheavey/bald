import ImportTable

/-! What Bald's import writers promise. A table that is laid out apart is
written without an error, and the loader reads its imports from it. -/
open Aeneas Aeneas.Std Result bald_pe_import ImportWrites
open PeBytes (raw)
open PeStore (part store)
open PeParts
namespace ImportTables
open ImportTable
set_option linter.unusedSimpArgs false

/-- The size of a table that is not too large for memory. -/
theorem size_ok (t : Idata) : ∃ r, planned_size t = ok r ∧
    match r with
    | .Ok n => n.val = t.size.val
    | .Err _ => 2^32 ≤ t.size.val := by
  obtain ⟨top,is⟩ : ∃ n : Std.Usize, n.val = 2^32-1 := ⟨Usize.ofNat (2^32-1) (by scalar_tac),by simp⟩
  obtain ⟨r,run,post⟩ := PeParts.usize_of t.size top
  unfold planned_size
  simp only [run,bind_ok]
  cases r with
  | Ok v => exact ⟨_,rfl,post⟩
  | Err e => exact ⟨.Err (.Size t.size),by
    simp only [core.result.Result.map_err,
      planned_size.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFault.call_once,bind_tc_ok],by simp only at post ⊢; rw [is] at post; exact Nat.lt_iff_add_one_le.mp post⟩

/-- The machine whose entries have the plan's width. -/
def Fits (machine : PeLink.Machine) (t : Idata) : Prop :=
  (machine.width = 4 ∧ t.entry = .Pe32) ∨ (machine.width = 8 ∧ t.entry = .Pe32Plus)

theorem Fits.wide {machine : PeLink.Machine} {t : Idata} (h : Fits machine t) :
    (machine.width = 4 ∨ machine.width = 8) ∧ ∃ w : Std.U64, t.entry_width = ok w ∧ w.val = machine.width := by
  rcases h with ⟨h,e⟩ | ⟨h,e⟩
  · refine ⟨.inl h,4#u64,?_,h.symm⟩
    unfold Idata.entry_width; rw [e]; rfl
  · refine ⟨.inr h,8#u64,?_,h.symm⟩
    unfold Idata.entry_width; rw [e]; rfl

private theorem dropped (w rva iatRva : Nat) (t : Idata) :
    written false (table w rva iatRva t) = written false (parts w rva iatRva t.dlls.val) := by
  simp [table,written,nullPart]

/-- No plan makes the writers of new tables panic. -/
theorem write_total (t : Idata) (rva iatRva : Std.U64) :
    (∃ r, write_inner t rva = ok r) ∧ ∃ r, write_apart t rva iatRva = ok r := by
  obtain ⟨w,isw,hw⟩ := width_is t
  obtain ⟨r,run,_⟩ := size_ok t
  unfold write_inner write_apart
  simp only [run,bind_ok]
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    exact ⟨⟨_,rfl⟩,_,rfl⟩
  | Ok n =>
  obtain ⟨k,isk⟩ : ∃ k, UScalar.cast .Usize t.iat_size = k := ⟨_,rfl⟩
  obtain ⟨v,make,zero⟩ := empty n
  obtain ⟨x,make',zero'⟩ := empty k
  have len : (raw v.val).length = n.val := by rw [zero]; simp
  have lenx : (raw x.val).length = k.val := by rw [zero']; simp
  obtain ⟨r1,s1,go1,_⟩ := writes_run (fresh_takes n) t w rva rva v len false (by simp) hw isw
  obtain ⟨r2,s2,go2,_⟩ := writes_run (apart_takes n k) t w rva iatRva ⟨v,x⟩ ⟨len,lenx⟩ false (by simp) hw isw
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,make,make',isk,lift,go1,go2,uncurry_apply_pair]
  constructor
  · cases r1 <;> simp only [bind_ok,PeBytes.fails] <;> exact ⟨_,rfl⟩
  · cases r2 <;> simp only [bind_ok,PeBytes.fails] <;> exact ⟨_,rfl⟩

/-- A new table that is mapped at `rva`. -/
theorem write_reads (t : Idata) (rva : Std.U64) (machine : PeLink.Machine) (fit : Fits machine t)
    (placed : Placed t.size.val t.size.val machine.width rva rva t)
    (apart : (table machine.width rva rva t).Pairwise Clear) :
    ∃ buf, write_inner t rva = ok (.Ok buf) ∧ buf.val.length = t.size.val ∧
      ∀ m : PeLink.Tables.Memory, m.Holds rva.val (raw buf.val) → Reads m machine rva rva t := by
  obtain ⟨hw,w,isw,same⟩ := fit.wide
  obtain ⟨r,run,size⟩ := size_ok t
  unfold write_inner
  simp only [run,bind_ok]
  cases r with
  | Err e => have := placed.below; simp only at size; omega
  | Ok n =>
  simp only at size
  obtain ⟨v,make,zero⟩ := empty n
  have len : (raw v.val).length = n.val := by rw [zero]; simp
  rw [← size,← same] at placed
  obtain ⟨r,s,go,post⟩ := writes_run (fresh_takes n) t w rva rva v len false (by simp) (by omega) isw
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,make,go,uncurry_apply_pair]
  cases r with
  | Err e => exact absurd placed.room post
  | Ok u =>
  obtain ⟨are,len',_⟩ := post
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  rw [← dropped] at are
  refine ⟨s,rfl,by rw [← size,← PeBytes.raw_length]; exact len',fun m h => reads hw (by rw [← same]; exact placed) ?_⟩
  have fits : ∀ p ∈ table machine.width rva rva t, p.off+p.bytes.length ≤ (raw v.val).length := fun p hp => by
    have := placed.fits p (by rw [same]; exact hp); rw [ite_self] at this; omega
  intro p hp
  have kept := all_there fits apart false (fun _ => by rw [len]; exact zero) filler_zero p hp
  rw [← same] at kept
  rw [ite_self,← kept,← are]
  exact holds_part h (by have := fits p hp; rw [len',← len]; exact this)

/-- A new table and, apart from it, its address tables. -/
theorem write_apart_reads (t : Idata) (rva iatRva : Std.U64) (machine : PeLink.Machine) (fit : Fits machine t)
    (placed : Placed t.size.val t.iat_size.val machine.width rva iatRva t)
    (apart : ((table machine.width rva iatRva t).filter (!·.iat)).Pairwise Clear)
    (slots_apart : ((table machine.width rva iatRva t).filter (·.iat)).Pairwise Clear) :
    ∃ out, write_apart t rva iatRva = ok (.Ok out) ∧ out.table.val.length = t.size.val ∧
      out.iat.val.length = t.iat_size.val ∧
      ∀ m : PeLink.Tables.Memory, m.Holds rva.val (raw out.table.val) → m.Holds iatRva.val (raw out.iat.val) →
        Reads m machine rva iatRva t := by
  obtain ⟨hw,w,isw,same⟩ := fit.wide
  obtain ⟨r,run,size⟩ := size_ok t
  unfold write_apart
  simp only [run,bind_ok]
  cases r with
  | Err e => have := placed.below; simp only at size; omega
  | Ok n =>
  simp only at size
  obtain ⟨k,isk⟩ : ∃ k, UScalar.cast .Usize t.iat_size = k := ⟨_,rfl⟩
  have size' : k.val = t.iat_size.val := by rw [← isk]; exact same_size _ (by have := placed.slots_below; omega)
  obtain ⟨v,make,zero⟩ := empty n
  obtain ⟨x,make',zero'⟩ := empty k
  have len : (raw v.val).length = n.val := by rw [zero]; simp
  have lenx : (raw x.val).length = k.val := by rw [zero']; simp
  rw [← size,← size',← same] at placed
  obtain ⟨r,s,go,post⟩ := writes_run (apart_takes n k) t w rva iatRva ⟨v,x⟩ ⟨len,lenx⟩ false (by simp) (by omega) isw
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,make,make',isk,lift,go,uncurry_apply_pair]
  cases r with
  | Err e => exact absurd placed.room post
  | Ok u =>
  obtain ⟨are,⟨len',lenx'⟩,_⟩ := post
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  rw [← dropped,run_either] at are
  have are1 := congrArg Prod.fst are
  have are2 := congrArg Prod.snd are
  simp only at are1 are2 len' lenx'
  have swap (f : Part → Bool) : (written false (table w rva iatRva t)).filter f =
      written false ((table w rva iatRva t).filter f) := by
    simp only [written,List.filter_filter]; congr 1; funext p; exact Bool.and_comm ..
  rw [swap] at are1 are2
  refine ⟨s,rfl,by rw [← size,← PeBytes.raw_length]; exact len',by rw [← size',← PeBytes.raw_length]; exact lenx',
    fun m h hs => reads hw (by rw [← same]; exact placed) ?_⟩
  rw [← same] at apart slots_apart ⊢
  intro p hp
  have fit := placed.fits p hp
  cases which : p.iat with
  | false =>
    have fits : ∀ p ∈ (table w rva iatRva t).filter (!·.iat), p.off+p.bytes.length ≤ (raw v.val).length := fun p hp => by
      have ⟨hp,not⟩ := List.mem_filter.mp hp
      have := placed.fits p hp
      rw [ite_eq_right (by simpa using not)] at this; omega
    have kept := all_there fits apart false (fun _ => by rw [len]; exact zero)
      (fun p hp => filler_zero p (List.mem_filter.mp hp).1) p (List.mem_filter.mpr ⟨hp,by simp [which]⟩)
    simp only [which,Bool.false_eq_true,ite_false] at fit ⊢
    rw [← kept,← are1]
    exact holds_part h (by rw [len']; exact fit)
  | true =>
    have fits : ∀ p ∈ (table w rva iatRva t).filter (·.iat), p.off+p.bytes.length ≤ (raw x.val).length := fun p hp => by
      have ⟨hp,not⟩ := List.mem_filter.mp hp
      have := placed.fits p hp
      rw [ite_eq_left not] at this; omega
    have kept := all_there fits slots_apart false (fun _ => by rw [lenx]; exact zero')
      (fun p hp => filler_zero p (List.mem_filter.mp hp).1) p (List.mem_filter.mpr ⟨hp,which⟩)
    simp only [which,ite_true] at fit ⊢
    rw [← kept,← are2]
    exact holds_part hs (by rw [lenx']; exact fit)

/-- The empty row goes first, and then each library. -/
theorem overlay_run {S σ : Type} {I : Sink S} {view : S → σ} {step : σ → Bool → Nat → List UInt8 → σ}
    {good : σ → Prop} {n : Std.Usize} (T : Takes I view step good n n) (t : Idata) (w rva : Std.U64) (s : S)
    (hs : good (view s)) (hw : w.val = 4 ∨ w.val = 8) (isw : t.entry_width = ok w) :
    Did view step good
      (t.dir_off.val+20*t.dlls.val.length+20 ≤ n.val ∧ ∀ d ∈ t.dlls.val, Room n n w rva rva d)
      (t.dlls.val ≠ [] → t.dir_off.val+20*t.dlls.val.length+20 ≤ n.val ∧ ∀ d ∈ t.dlls.val, Room n n w rva rva d)
      (visit_overlay I t rva n s) s (if t.dlls.val = [] then [] else table w rva rva t) := by
  unfold visit_overlay
  have small := planned_small n
  by_cases none : t.dlls.val = []
  · have : alloc.vec.Vec.is_empty t.dlls = ok true := by simp [alloc.vec.Vec.is_empty,none]
    simp only [this,bind_ok,ite_true]
    exact ⟨_,_,rfl,by simp [none,run],hs,fun h => absurd none h⟩
  have : alloc.vec.Vec.is_empty t.dlls = ok false := by simp [alloc.vec.Vec.is_empty,none]
  simp only [this,bind_ok,Bool.false_eq_true,ite_false]
  obtain ⟨r1,run1,post1⟩ := ImportStore.bytes_ok 0#u64 (alloc.vec.Vec.len t.dlls) 20#u64 (by decide)
  have post1' : match r1 with
      | .Ok v => v.val = t.dlls.val.length*20
      | .Err _ => 2^64 ≤ t.dlls.val.length*20 := by cases r1 <;> exact post1
  simp only [run1,bind_ok]
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    exact ⟨_,_,rfl,fun h => by have := h.1; simp only at post1'; omega⟩
  | Ok a =>
  obtain ⟨r2,run2,post2⟩ := ImportStore.add_ok t.dir_off a
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run2]
  simp only at post1'
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    exact ⟨_,_,rfl,fun h => by have := h.1; simp only at post2; omega⟩
  | Ok b =>
  obtain ⟨r3,run3,post3⟩ := ImportStore.range_ok b 20#usize n (toStr "null descriptor")
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run3]
  simp only at post2
  cases r3 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    exact ⟨_,_,rfl,fun h => by have := h.1; change n.val < b.val+20 at post3; omega⟩
  | Ok k =>
  obtain ⟨isk,room⟩ := post3
  replace room : b.val+20 ≤ n.val := room
  obtain ⟨s1,put1,v1,g1⟩ := T.put s (.Zero k 20#usize) false hs (by
    change k.val+(List.replicate 20 0).length ≤ _; simp; omega)
  obtain ⟨r,s2,go,post⟩ := writes_run T t w rva rva s1 g1 true (fun _ => rfl) hw isw
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,put1,go]
  refine ⟨r,s2,rfl,?_⟩
  cases r with
  | Err e => exact fun h => post h.2
  | Ok u =>
    obtain ⟨v2,g2,c2⟩ := post
    have end_ : t.dir_off.val+20*t.dlls.val.length+20 ≤ n.val := by omega
    refine ⟨?_,g2,fun _ => ⟨end_,c2 rfl⟩⟩
    have all : written true (parts w rva rva t.dlls.val) = parts w rva rva t.dlls.val := by simp [written]
    rw [v2,v1,all,ite_eq_right none]
    change run step (step (view s) false k.val (List.replicate 20 0)) _ = run step (step (view s) false _ (List.replicate 20 0)) _
    rw [show k.val = t.dir_off.val+20*t.dlls.val.length by omega]; rfl

/-- Imports that join a section which already has entries. A failure leaves
the section as it was, and other parts of it never change. -/
theorem write_into_reads (t : Idata) (rva : Std.U64) (buf : Slice Std.U8) (machine : PeLink.Machine)
    (fit : Fits machine t) :
    ∃ r out, write_into_inner t rva buf = ok (r,out) ∧ out.val.length = buf.val.length ∧
      match r with
      | .Err _ => out = buf ∧ (t.size.val ≤ buf.val.length → ¬ Placed t.size.val t.size.val machine.width rva rva t)
      | .Ok _ => t.size.val ≤ buf.val.length ∧
          (∀ k n, (∀ p ∈ table machine.width rva rva t, p.off+p.bytes.length ≤ k ∨ k+n ≤ p.off) →
            part (raw out.val) k n = part (raw buf.val) k n) ∧
          (t.dlls.val ≠ [] → Placed t.size.val t.size.val machine.width rva rva t →
            (table machine.width rva rva t).Pairwise Clear →
            ∀ m : PeLink.Tables.Memory, m.Holds rva.val (raw out.val) → Reads m machine rva rva t) := by
  obtain ⟨hw,w,isw,same⟩ := fit.wide
  obtain ⟨r,run_,size⟩ := size_ok t
  unfold write_into_inner
  simp only [run_,bind_ok]
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    exact ⟨_,_,rfl,rfl,rfl,fun _ h => by have := h.below; simp only at size; omega⟩
  | Ok n =>
  simp only at size
  by_cases short : Slice.len buf < n
  · have : buf.val.length < n.val := by simpa using short
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,short,ite_true]
    exact ⟨_,_,rfl,rfl,rfl,fun h => by omega⟩
  have long : n.val ≤ buf.val.length := by have : ¬ buf.val.length < n.val := by simpa using short
                                           omega
  obtain ⟨r,s,go,post⟩ := overlay_run (rehearsal_takes n n) t w rva () trivial (by omega) isw
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,short,ite_false,go,uncurry_apply_pair]
  cases r with
  | Err e =>
    simp only [PeBytes.fails,bind_ok]
    refine ⟨_,_,rfl,rfl,rfl,fun _ h => post ?_⟩
    rw [← size,← same] at h
    have null := h.fits (nullPart t) (by simp [table])
    simp only [nullPart,Bool.false_eq_true,ite_false,List.length_replicate] at null
    exact ⟨null,h.room⟩
  | Ok u =>
  obtain ⟨_,_,room⟩ := post
  obtain ⟨r,out,go',post⟩ := overlay_run (n := n) (slice_takes n buf.val.length long) t w rva buf (PeBytes.raw_length _)
    (by omega) isw
  simp only [bind_ok,go']
  refine ⟨r,out,rfl,?_⟩
  cases r with
  | Err e =>
    by_cases none : t.dlls.val = []
    · have : alloc.vec.Vec.is_empty t.dlls = ok true := by simp [alloc.vec.Vec.is_empty,none]
      simp [visit_overlay,this] at go'
    · exact absurd (room none) post
  | Ok u' =>
  obtain ⟨are,len,_⟩ := post
  have len' : (raw buf.val).length = buf.val.length := PeBytes.raw_length _
  refine ⟨by rw [← PeBytes.raw_length]; exact len,by omega,fun k c away => ?_,fun some placed apart m h => ?_⟩
  · by_cases none : t.dlls.val = []
    · rw [ite_eq_left none] at are
      rw [show raw out.val = raw buf.val from are]
    · rw [ite_eq_right none] at are
      rw [← same] at away
      rw [show raw out.val = _ from are]
      refine run_kept (fun p hp => ?_) k c away
      have := room_fits (room none).1 (room none).2 p hp
      change _ ≤ (raw buf.val).length
      omega
  · rw [ite_eq_right some] at are
    refine reads hw placed (fun p hp => ?_)
    rw [← same] at placed apart hp
    have fits : ∀ p ∈ table w rva rva t, p.off+p.bytes.length ≤ (raw buf.val).length := fun p hp => by
      have := placed.fits p hp; rw [ite_self] at this; omega
    have kept := run_part fits apart p hp
    rw [ite_self,← kept,← show raw out.val = _ from are]
    exact holds_part h (by rw [show (raw out.val).length = _ from len,← len']; exact fits p hp)

/-! A plan with an import by name and one by number meets the conditions. -/

private def text (b : Std.U8) : bstr.bstring.BString := ⟨alloc.vec.Vec.from [b] (by scalar_tac)⟩

private def named : ImportPlan := ⟨text 102#u8,7#u16,false,88#u64⟩
private def numbered : ImportPlan := ⟨text 102#u8,9#u16,true,0#u64⟩

private def library : DllPlan :=
  ⟨0#u64,text 98#u8,40#u64,64#u64,92#u64,alloc.vec.Vec.from [named,numbered] (by scalar_tac)⟩

private def sample : Idata :=
  ⟨96#u64,0#u64,40#u64,64#u64,24#u64,⟨[]⟩,.Pe32Plus,alloc.vec.Vec.from [library] (by scalar_tac),false⟩

example : Placed 96 96 8 0x1000 0x1000 sample ∧ (table 8 0x1000 0x1000 sample).Pairwise Clear := by
  have one : sample.dlls.val = [library] := alloc.vec.Vec.from_val ..
  have two : library.imports.val = [named,numbered] := alloc.vec.Vec.from_val ..
  have b : library.name.bytes.val = [98#u8] := alloc.vec.Vec.from_val ..
  have f : named.name.bytes.val = [102#u8] := alloc.vec.Vec.from_val ..
  have g : numbered.name.bytes.val = [102#u8] := alloc.vec.Vec.from_val ..
  refine ⟨⟨by decide,by decide,by decide,by decide,?_,?_,?_⟩,?_⟩
  · intro k d h
    rw [one] at h
    cases k <;> simp at h
    subst h; rfl
  · simp [one,two,b,f,g,PeParts.Clean]
  · simp only [table,nullPart,parts,one,two,b,f,dllParts,rowParts,importParts,entryParts,nameParts,endParts,
      List.flatMap_cons,List.flatMap_nil,List.zipIdx_cons,List.zipIdx_nil]
    simp [sample,library,named,numbered,PeBytes.raw_length]
  · simp only [table,nullPart,parts,one,two,b,f,dllParts,rowParts,importParts,entryParts,nameParts,endParts,
      List.flatMap_cons,List.flatMap_nil,List.zipIdx_cons,List.zipIdx_nil]
    simp [sample,library,named,numbered,Clear,PeBytes.raw_length]

#print axioms write_total
#print axioms write_reads
#print axioms write_apart_reads
#print axioms write_into_reads

end ImportTables
