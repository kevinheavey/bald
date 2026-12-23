import DelayRead

/-! Bald's delay imports are what the loader and the delay load helper read. -/
open Aeneas Aeneas.Std Result bald_pe_delay_import
open PeBytes (raw)
open PeStore (part store)
open PeLink.Tables (leBytes Memory)
open PeParts DelayStore DelayCode DelayWrites DelayRead
namespace DelayTables
set_option linter.unusedSimpArgs false

/-- Parts are inside a buffer of `n` bytes and do not overlap. -/
structure Laid (n : Nat) (ps : List Part) : Prop where
  fits : Fit n ps
  apart : ps.Pairwise Clear

/-- What delay imports need from their plan and their place in the image:
rows follow each other, parts do not overlap, the image ends below 2 GiB,
and names have no zero byte. The three sizes are those of the read-only
data, of the slots and of the code. -/
structure Placed (machine : Machine) (places : write.Places) (dlls : List Dll) (size slots code : Nat) : Prop where
  above : 0 < places.data.val
  below : places.data.val+size < 2^31
  code_below : places.text.val+code < 2^31
  rows : ∀ (k : Nat) (d : Dll), dlls[k]? = some d → d.descriptor.val = 32*k
  clean : ∀ d ∈ dlls, Clean d.name.bytes.val ∧ ∀ i ∈ d.imports.val, i.by_ordinal = false → Clean i.name.bytes.val
  tables : Laid size (dlls.flatMap (tableParts machine places) ++ blank machine dlls)
  stubs : Laid slots (dlls.flatMap fun d => d.imports.val.zipIdx.flatMap (stubParts machine places d.iat.val))
  codes : Laid code (dlls.flatMap (codeParts machine places))

/-- The writers of the three buffers finish on any plan and buffer, with an
error or not, and keep the size of the buffer. -/
theorem write_total (machine : Machine) (places : write.Places) (dlls : Slice Dll) (buf : Slice Std.U8) :
    (∃ r out, write.tables buf dlls places machine = ok (r,out) ∧ out.val.length = buf.val.length) ∧
    (∃ r out, write.slots buf dlls places machine = ok (r,out) ∧ out.val.length = buf.val.length) ∧
    ((∀ d ∈ dlls.val, Low places d) → ∃ r out, write.code buf dlls places machine = ok (r,out) ∧
      out.val.length = buf.val.length) := by
  refine ⟨?_,?_,fun low_ => ?_⟩
  · obtain ⟨r,out,go,len,_⟩ := tables_runs buf dlls places machine; exact ⟨r,out,go,len⟩
  · obtain ⟨r,out,go,len,_⟩ := slots_runs buf dlls places machine; exact ⟨r,out,go,len⟩
  · obtain ⟨r,out,go,len,_⟩ := code_runs buf dlls places machine low_; exact ⟨r,out,go,len⟩

private theorem in_memory {m : Memory} {rva n : Nat} {l : List UInt8} {ps : List Part} (len : l.length = n) (laid : Laid n ps)
    (h : m.Holds rva (run into l ps)) : Loaded m rva ps := by
  subst len
  intro p hp
  have := holds_part h (k := p.off) (n := p.bytes.length) (by rw [run_length laid.fits]; exact laid.fits p hp)
  rwa [run_part laid.fits laid.apart p hp] at this

private theorem blank_zero {machine : Machine} {dlls : List Dll} : ∀ p ∈ blank machine dlls, ∃ k n, p = zeros k n := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨_,_,rfl⟩
  obtain ⟨d,_,hp⟩ := List.mem_flatMap.mp hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨_,_,rfl⟩
  · obtain ⟨i,_,hp⟩ := List.mem_flatMap.mp hp
    unfold blankName at hp
    split at hp
    · cases hp
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨_,_,rfl⟩

private theorem table_plain {machine : Machine} {places : write.Places} {dlls : List Dll} :
    ∀ p ∈ dlls.flatMap (tableParts machine places), p.filler = false := by
  intro p hp
  simp only [List.mem_flatMap,tableParts,rowParts,List.mem_append,List.mem_cons,lookupParts,unloadParts,stubParts] at hp
  obtain ⟨d,_,(h | h) | rfl | ⟨q,_,h | h⟩ | h⟩ := hp
  · simp only [List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  · split at h
    · cases h
    · rw [List.mem_singleton.mp h]; rfl
  · rfl
  · split at h
    · cases h
    · rw [List.mem_singleton.mp h]; rfl
  · rcases h with rfl | h
    · rfl
    · cases h
  · split at h
    · cases h
    · obtain ⟨q,_,h⟩ := List.mem_flatMap.mp h
      rw [List.mem_singleton.mp h]; rfl

private theorem plain_run {machine : Machine} {places : write.Places} {dlls : List Dll} :
    written false (dlls.flatMap (tableParts machine places) ++ blank machine dlls) = dlls.flatMap (tableParts machine places) := by
  have a := table_plain (machine := machine) (places := places) (dlls := dlls)
  have b : ∀ p ∈ blank machine dlls, p.filler = true := fun p hp => by obtain ⟨_,_,rfl⟩ := blank_zero p hp; rfl
  rw [written_append,written,written,List.filter_eq_self.mpr (by simpa using a),List.filter_eq_nil_iff.mpr (by simpa using b),
    List.append_nil]

/-- What the loader and the helper find in memory. -/
structure Found (m : Memory) (machine : Machine) (places : write.Places) (dlls : List Dll) : Prop where
  /-- The directory names each library with its imports, the place for its
  handle, its slots, and the thunk that each slot points at. -/
  imports : m.delayImports (reference machine) places.base.val places.data.val = .ok (dlls.map (libraryOf machine places))
  /-- The copy that restores the slots says the same. -/
  copies : ∀ d ∈ dlls, ∀ first, d.unload = some first →
    Memory.rows (m.pointer (width machine) places.base.val) (width machine) (places.data.val+first.val) d.imports.val.length =
      .ok (stubsOf places d)
  /-- Each thunk passes on its own slot and jumps to its library's resolver. -/
  thunks : ∀ d ∈ dlls, ∀ k i, d.imports.val[k]? = some i →
    m.Holds (places.text.val+i.thunk.val) (thunkBytes machine places.base.val (places.text.val+i.thunk.val)
      (places.writable.val+d.iat.val+k*width machine) (places.text.val+d.resolver.val)) ∧
    ThunkFits machine places.base.val (places.text.val+i.thunk.val)
      (places.writable.val+d.iat.val+k*width machine) (places.text.val+d.resolver.val)
  /-- Each resolver passes on its library's row and calls the helper. -/
  resolvers : ∀ d ∈ dlls,
    m.Holds (places.text.val+d.resolver.val) (resolverBytes machine places.base.val (places.text.val+d.resolver.val)
      (places.data.val+d.descriptor.val) places.helper.val) ∧
    ResolverFits machine places.base.val (places.text.val+d.resolver.val) (places.data.val+d.descriptor.val) places.helper.val

/-- Delay imports written to zeros, and code written over any filler, are
read back once the image is in memory. -/
theorem write_reads {machine : Machine} {places : write.Places} {dlls : Slice Dll} {a b c x y z : Slice Std.U8} {m : Memory}
    (placed : Placed machine places dlls.val a.val.length b.val.length c.val.length)
    (zero : raw a.val = List.replicate a.val.length 0)
    (tables : write.tables a dlls places machine = ok (.Ok (),x))
    (slots : write.slots b dlls places machine = ok (.Ok (),y))
    (code : write.code c dlls places machine = ok (.Ok (),z))
    (hx : m.Holds places.data.val (raw x.val)) (hy : m.Holds places.writable.val (raw y.val))
    (hz : m.Holds places.text.val (raw z.val)) : Found m machine places dlls.val := by
  have get {r : Result (Ran × Slice Std.U8)} {buf out : Slice Std.U8} {ps : List Part} {p : Prop} (h : Runs r buf ps p)
      (is : r = ok (.Ok (),out)) : raw out.val = run into (raw buf.val) ps ∧ p := by
    obtain ⟨r',out',go,_,post⟩ := h
    obtain ⟨rfl,rfl⟩ : r' = .Ok () ∧ out' = out := by
      rw [is] at go; simp only [ok.injEq,Prod.mk.injEq] at go; exact ⟨go.1.symm,go.2.symm⟩
    exact ⟨(post rfl).1,(post rfl).2.2⟩
  have below := placed.below
  have code_below := placed.code_below
  have low_ : ∀ d ∈ dlls.val, Low places d := by
    intro d hd
    have each (p) (hp : p ∈ codeParts machine places d) := placed.codes.fits p (List.mem_flatMap.mpr ⟨d,hd,hp⟩)
    refine ⟨?_,fun i hi => ?_⟩
    · have := each _ (List.mem_cons_self ..)
      simp only [at_] at this; omega
    · obtain ⟨k,at_k⟩ := List.mem_iff_getElem?.mp hi
      have := each _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(i,k),List.mem_zipIdx_iff_getElem?.mpr at_k,List.mem_singleton.mpr rfl⟩))
      simp only [at_] at this; omega
  obtain ⟨arex,factx⟩ := get (tables_runs a dlls places machine) tables
  obtain ⟨arey,facty⟩ := get (slots_runs b dlls places machine) slots
  obtain ⟨arez,factz⟩ := get (code_runs c dlls places machine low_) code
  have lena : (raw a.val).length = a.val.length := PeBytes.raw_length _
  have inx : Loaded m places.data.val (dlls.val.flatMap (tableParts machine places) ++ blank machine dlls.val) := by
    intro p hp
    have fits := placed.tables.fits
    rw [← lena] at fits
    have there := all_there fits placed.tables.apart false (fun _ => by rw [lena]; exact zero) (fun q hq f => by
      rcases List.mem_append.mp hq with hq | hq
      · rw [table_plain q hq] at f; cases f
      · obtain ⟨_,_,rfl⟩ := blank_zero q hq; simp [zeros]) p hp
    rw [plain_run,← arex] at there
    have len : (raw x.val).length = (raw a.val).length := by
      rw [arex]; exact run_length fun q hq => fits q (List.mem_append_left _ hq)
    have := holds_part hx (k := p.off) (n := p.bytes.length) (by rw [len]; exact fits p hp)
    rwa [there] at this
  have iny := in_memory (PeBytes.raw_length b.val) placed.stubs (arey ▸ hy)
  have inz := in_memory (PeBytes.raw_length c.val) placed.codes (arez ▸ hz)
  have table (d) (hd : d ∈ dlls.val) : Loaded m places.data.val (tableParts machine places d) := fun p hp =>
    inx p (List.mem_append_left _ (List.mem_flatMap.mpr ⟨d,hd,hp⟩))
  have empty (d) (hd : d ∈ dlls.val) : Loaded m places.data.val (blankLibrary machine d) := fun p hp =>
    inx p (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨d,hd,hp⟩)))
  have codes (d) (hd : d ∈ dlls.val) : Loaded m places.text.val (codeParts machine places d) := fun p hp =>
    inz p (List.mem_flatMap.mpr ⟨d,hd,hp⟩)
  have sane (d) (hd : d ∈ dlls.val) : Sane places d := by
    refine ⟨placed.above,(placed.clean d hd).1,fun i hi ord => ⟨(placed.clean d hd).2 i hi ord,?_⟩⟩
    have := placed.tables.fits (zeros i.hint_name_off.val 2) (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨d,hd,List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hi,by simp [blankName,ord]⟩)⟩)))
    simp only [zeros,List.length_replicate] at this; omega
  refine ⟨?_,?_,?_,?_⟩
  · have stop := inx (zeros (32*dlls.val.length) 32) (List.mem_append_right _ List.mem_cons_self)
    simp only [zeros] at stop
    have fits := PeLink.Tables.Memory.holds_fits stop (by simp)
    unfold PeLink.Tables.Memory.delayImports
    rw [same_width]
    refine PeLink.Tables.Memory.list_ok (by simp at fits ⊢; omega) ?_ ?_
    · intro k hk
      have hk' : k < dlls.val.length := by simpa using hk
      have at_k := List.getElem?_eq_getElem hk'
      have hd := List.mem_of_getElem? at_k
      have := row_read (table _ hd) (empty _ hd) (fun p hp => iny p (List.mem_flatMap.mpr ⟨_,hd,hp⟩)) (factx _ hd) (facty _ hd) (sane _ hd)
      rw [placed.rows k _ at_k] at this
      rw [this]; simp
    · rw [List.length_map]
      rw [show List.replicate 32 (0 : UInt8) = leBytes 4 0 ++ leBytes 4 0 ++ List.replicate 24 0 by decide] at stop
      simp only [PeLink.Tables.Memory.holds_append,List.length_append,PeLink.Tables.leBytes_length] at stop
      have e0 := PeLink.Tables.Memory.number_leBytes stop.1.1 (by decide)
      have e1 := PeLink.Tables.Memory.number_leBytes stop.1.2 (by decide)
      simp [PeLink.Tables.Memory.delayRow,e0,e1,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · intro d hd first un
    refine stubs_read (d := d) (fun p hp => table d hd p ?_) (facty d hd)
    refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
    simp only [unloadParts,un]; exact hp
  · intro d hd k i at_k
    have mem : (i,k) ∈ d.imports.val.zipIdx := List.mem_zipIdx_iff_getElem?.mpr at_k
    exact ⟨codes d hd _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,mem,List.mem_singleton.mpr rfl⟩)),(factz d hd).thunks _ mem⟩
  · intro d hd
    exact ⟨codes d hd _ List.mem_cons_self,(factz d hd).resolver⟩

/-! A library with a named import, an ordinal and a copy of its slots meets
the conditions. -/

private def text (b : Std.U8) : bstr.bstring.BString := ⟨alloc.vec.Vec.from [b] (by scalar_tac)⟩

private def sample : Dll := {
  descriptor := 0#u64, module := 0#u64, iat := 8#u64, int := 64#u64, unload := some 96#u64, resolver := 0#u64,
  «name» := text 100#u8, name_off := 92#u64,
  imports := alloc.vec.Vec.from [⟨text 102#u8,5#u16,false,88#u64,120#u64⟩,⟨text 103#u8,7#u16,true,0#u64,132#u64⟩]
    (by scalar_tac)}

private def places : write.Places := ⟨0x1000#u64,0x2000#u64,0x3000#u64,0x4000#u64,0x140000000#u64,0x5000#u64⟩

example : Placed .Amd64 places [sample] 120 24 144 := by
  have t (b : Std.U8) : (text b).bytes.val = [b] := alloc.vec.Vec.from_val ..
  have is : sample.imports.val = [⟨text 102#u8,5#u16,false,88#u64,120#u64⟩,⟨text 103#u8,7#u16,true,0#u64,132#u64⟩] :=
    alloc.vec.Vec.from_val ..
  have n : sample.name.bytes.val = [100#u8] := t _
  have resolver (a b c : Nat) : (resolverBytes .Amd64 a b c 0x5000).length = 119 := by
    unfold resolverBytes
    rw [set_length (by rw [set_length (by simp [x86.RESOLVER])]; simp [x86.RESOLVER]),set_length (by simp [x86.RESOLVER])]
    simp [x86.RESOLVER]
  refine ⟨by decide,by decide,by decide,?_,by simp [n,is,t,Clean],⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro (_ | k) d h
    · cases h; rfl
    · simp at h
  · simp [Fit,tableParts,rowParts,lookupParts,unloadParts,stubParts,blank,blankLibrary,blankName,zeros,at_,is,n,t,width]
    simp [sample,Clear,or_imp,forall_and]
  · simp [tableParts,rowParts,lookupParts,unloadParts,stubParts,blank,blankLibrary,blankName,zeros,at_,is,n,t,width,Clear]
    simp [sample,Clear,or_imp,forall_and]
  · simp [Fit,stubParts,at_,is,width]; simp [sample,Clear,or_imp,forall_and]
  · simp [stubParts,at_,is,width,Clear]
  · simp [Fit,codeParts,thunkParts,at_,is,thunkBytes,places,resolver]; simp [sample,Clear,or_imp,forall_and]
  · simp [codeParts,thunkParts,at_,is,thunkBytes,places,resolver,Clear]; simp [sample,Clear,or_imp,forall_and]

#print axioms write_total
#print axioms write_reads

end DelayTables
