import MachoCutFind

/-! What a relocation says: its fields, the section that it names, and the address there. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open Stub (field unsigned)
open MachoInput (Inside num recordOf num_field cut_ok slice_ok zero_is type_same)
open bald_macho_types (RelocationInfo)
namespace MachoCut
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## Fields -/

theorem shifted {x i : Std.U32} {n : Std.I32} (small : 0 ≤ n.val ∧ n.toNat < 32) (h : x >>> n = ok i ∨ lift (Std.U32.wrapping_shr x (IScalar.hcast .U32 n)) = ok i) : i.val = x.val / 2^n.toNat := by
  rcases h with h | h
  · rw [Straight.shr _ _ small] at h
    cases same h
    exact Nat.shiftRight_eq_div_pow _ _
  · rw [Straight.shrU32 _ _ small] at h
    cases same h
    exact Nat.shiftRight_eq_div_pow _ _

theorem low_bits {x m : Std.U32} {k : Nat} (hm : m.val = 2^k-1) : (x &&& m).val = x.val % 2^k := by
  rw [UScalar.val_and,hm,Nat.and_two_pow_sub_one_eq_mod]

/-- One bit of a relocation. -/
theorem bit_is {x i : Std.U32} {k : Nat} (h : i.val = x.val / 2^k) : ((i &&& 1#u32) != 0#u32) = (x.val/2^k % 2 == 1) := by
  have v : (i &&& 1#u32).val = x.val/2^k % 2 := by rw [low_bits (k := 1) (by rfl),h]; rfl
  rw [Bool.eq_iff_iff,bne_iff_ne,beq_iff_eq]
  constructor
  · intro no
    have : (i &&& 1#u32).val ≠ 0 := fun e => no (UScalar.eq_of_val_eq e)
    omega
  · intro yes e
    rw [e] at v
    simp at v
    omega

theorem external_ok {r : RelocationInfo} {b} (h : r.is_extern = ok b) : b = (recordOf r).external := by
  unfold bald_macho_types.RelocationInfo.is_extern at h
  peel h with i shift
  peel h with i1 mask
  cases same mask
  rw [← same h]
  have v : i.val = r.r_info.val / 2^27 := shifted (n := 27#i32) (by decide) (by first | exact .inl shift | exact .inr shift)
  exact bit_is v

theorem pcrel_ok {r : RelocationInfo} {b} (h : r.pcrel = ok b) : b = (recordOf r).pcrel := by
  unfold bald_macho_types.RelocationInfo.pcrel at h
  peel h with i shift
  peel h with i1 mask
  cases same mask
  rw [← same h]
  have v : i.val = r.r_info.val / 2^24 := shifted (n := 24#i32) (by decide) (by first | exact .inl shift | exact .inr shift)
  exact bit_is v

theorem byte_cast {x : Std.U32} (small : x.val < 256) : (UScalar.cast .U8 x : Std.U8).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small

theorem type_ok {r : RelocationInfo} {i} (h : r.r_type = ok i) : i.val = (recordOf r).code := by
  unfold bald_macho_types.RelocationInfo.r_type at h
  peel h with i shift
  peel h with i1 mask
  cases same mask
  rw [← same h]
  have v : i.val = r.r_info.val / 2^28 := shifted (n := 28#i32) (by decide) (by first | exact .inl shift | exact .inr shift)
  have m : (i &&& 15#u32).val = i.val % 2^4 := low_bits (by rfl)
  have := r.r_info.hBounds
  rw [byte_cast (by omega),m,v]
  show _ = r.r_info.val/2^28
  simp only [UScalarTy.numBits] at this
  omega

theorem length_ok {r : RelocationInfo} {i} (h : r.length = ok i) : i.val = (recordOf r).length := by
  unfold bald_macho_types.RelocationInfo.length at h
  peel h with i shift
  peel h with i1 mask
  cases same mask
  rw [← same h]
  have v : i.val = r.r_info.val / 2^25 := shifted (n := 25#i32) (by decide) (by first | exact .inl shift | exact .inr shift)
  have m : (i &&& 3#u32).val = i.val % 2^2 := low_bits (by rfl)
  rw [byte_cast (by omega),m,v]
  rfl

theorem symbolnum_ok {r : RelocationInfo} {i} (h : r.symbolnum = ok i) : i.val = (recordOf r).number := by
  unfold bald_macho_types.RelocationInfo.symbolnum at h
  rw [← same h]
  exact low_bits (k := 24) (by simp)

/-! ## The section that a relocation names -/

/-- The architecture that a processor type stands for. -/
def IsArch (cputype : Std.I32) (arch : MachoLink.Arch) : Prop := (cputype = bald_macho_types.CPU_TYPE_X86_64 ∧ arch = .x64) ∨ (cputype = bald_macho_types.CPU_TYPE_ARM64 ∧ arch ≠ .x64)

theorem processors : bald_macho_types.CPU_TYPE_ARM64 ≠ bald_macho_types.CPU_TYPE_X86_64 ∧ bald_macho_types.CPU_TYPE_ARM64 ≠ bald_macho_types.CPU_TYPE_ARM ∧
    bald_macho_types.CPU_TYPE_X86_64 ≠ bald_macho_types.CPU_TYPE_ARM := by
  unfold bald_macho_types.CPU_TYPE_ARM64 bald_macho_types.CPU_TYPE_X86_64 bald_macho_types.CPU_TYPE_ARM
  decide

theorem addend_is : bald_macho_types.ARM64_RELOC_ADDEND.val = MachoLink.Reloc.ADDEND := by unfold bald_macho_types.ARM64_RELOC_ADDEND; rfl

theorem IsArch.same {cputype arch} (is : IsArch cputype arch) : cputype = bald_macho_types.CPU_TYPE_X86_64 ↔ arch = .x64 := by
  rcases is with ⟨rfl,rfl⟩ | ⟨rfl,no⟩
  · simp
  · exact ⟨fun e => absurd e processors.1,fun e => absurd e no⟩

theorem named_ok {cputype : Std.I32} {arch} (is : IsArch cputype arch) {r : RelocationInfo} {o} (h : named_section cputype r = ok o) :
    (o = none ∧ MachoLink.Bald.names arch (recordOf r) = false) ∨ MachoLink.Bald.names arch (recordOf r) = true ∧
      ((o = some none ∧ (recordOf r).number = 0) ∨ ∃ t, o = some (some t) ∧ (recordOf r).number = t.val+1) := by
  unfold named_section at h
  peel h with b ext
  have ext := external_ok ext
  rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
  · cases same h
    exact .inl ⟨rfl,by simp [MachoLink.Bald.names,← ext,yes]⟩
  have ext : (recordOf r).external = false := by rw [← ext]; simpa using no
  have go {o} (h : (do
        let i ← bald_macho_types.RelocationInfo.symbolnum r
        let o ← bald_macho_ids.InputSectionId.from_macho_ordinal i
        let o1 ← core.option.Option.map P.Insts.CoreOpsFunctionFnOnceTupleInputSectionIdUsize o (bald_macho_ids.InputSectionId.index)
        ok (some o1)) = ok o) : (o = some none ∧ (recordOf r).number = 0) ∨ ∃ t, o = some (some t) ∧ (recordOf r).number = t.val+1 := by
    peel h with i number
    have number := symbolnum_ok number
    peel h with o1 before
    unfold bald_macho_ids.InputSectionId.from_macho_ordinal at before
    peel before with o2 less
    have spec := U32.checked_sub_bv_spec i 1#u32
    rw [same less] at spec
    cases o2 with
    | none =>
      cases same before
      peel h with o3 map_
      cases same map_
      cases same h
      simp at spec
      exact .inl ⟨rfl,by omega⟩
    | some x =>
      dsimp only at before
      peel before with y is
      cases same before
      peel h with o3 map_
      have map_ : (do let z ← bald_macho_ids.InputSectionId.index y; ok (some z)) = ok o3 := map_
      peel map_ with z cast_
      cases same map_
      cases same h
      simp at spec
      refine .inr ⟨z,rfl,?_⟩
      have : z.val = x.val := by
        cases same cast_
        cases same is
        exact widened x
      omega
  rcases tested h with ⟨arm,h⟩ | ⟨x64,h⟩
  · have arm : cputype ≠ bald_macho_types.CPU_TYPE_X86_64 := by simpa using arm
    have arch_ : arch ≠ .x64 := mt is.same.mpr arm
    peel h with i code
    have code := type_ok code
    rcases tested h with ⟨add,h⟩ | ⟨plain,h⟩
    · cases same h
      refine .inl ⟨rfl,?_⟩
      have : (recordOf r).code = MachoLink.Reloc.ADDEND := by rw [← code,add,addend_is]
      simp [MachoLink.Bald.names,ext,this,arch_]
    · refine .inr ⟨?_,go h⟩
      have : (recordOf r).code ≠ MachoLink.Reloc.ADDEND := by
        rw [← code]
        exact fun e => plain (UScalar.eq_of_val_eq (e.trans addend_is.symm))
      simp [MachoLink.Bald.names,ext,this]
  · have x64 : cputype = bald_macho_types.CPU_TYPE_X86_64 := by rwa [bne_iff_ne,ne_eq,not_not] at x64
    have arch_ : arch = .x64 := is.same.mp x64
    exact .inr ⟨by simp [MachoLink.Bald.names,ext,arch_],go h⟩

/-- The piece of a relocation is looked up in the section that it names. -/
theorem named_piece_ok {cputype : Std.I32} {arch} (is : IsArch cputype arch) {r : RelocationInfo} {pieces : Slice (alloc.vec.Vec Cell)} (some_ : ∀ v ∈ pieces.val, v.val ≠ []) {o}
    (h : named_piece cputype r pieces = ok o) :
    (o = none ∧ ∀ ps, MachoLink.Bald.names arch (recordOf r) = true → (recordOf r).number ≠ 0 → pieces.val[(recordOf r).number-1]? = some ps → False) ∨
      ∃ t, o = some t ∧ MachoLink.Bald.names arch (recordOf r) = true ∧ (recordOf r).number = t.val+1 ∧ t.val < pieces.val.length := by
  unfold named_piece at h
  rcases tested h with ⟨e,_⟩ | ⟨_,h⟩
  · exfalso
    rcases is with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact processors.2.2 e
    · exact processors.2.1 e
  peel h with o1 named
  peel h with cf go
  rcases named_ok is named with ⟨rfl,plain⟩ | ⟨names_,⟨rfl,zero⟩ | ⟨t,rfl,number⟩⟩ <;> cases same go
  · cases same h
    exact .inl ⟨rfl,fun _ yes => by rw [plain] at yes; cases yes⟩
  · dsimp only at h
    peel h with cf go
    cases same go
    cases same h
    exact .inl ⟨rfl,fun _ _ no => absurd zero no⟩
  · dsimp only at h
    peel h with cf go
    cases same go
    dsimp only at h
    peel h with o2 get
    have get := got get
    peel h with cf go
    cases o2 with
    | none =>
      cases same go
      cases same h
      refine .inl ⟨rfl,fun ps _ _ e => ?_⟩
      rw [number,Nat.add_sub_cancel,get] at e
      cases e
    | some v =>
      cases same go
      dsimp only at h
      peel h with b empty
      have full := some_ v (List.mem_of_getElem? get)
      have : b = false := by
        rw [← same empty]
        simpa using full
      subst this
      cases same h
      exact .inr ⟨t,rfl,names_,number,(List.getElem?_eq_some_iff.mp get).1⟩

/-! ## Where a relocation points -/

theorem rewritten_is {s : MachoSection} {o} (h : s.rewritten = ok o) : o = (s.extras.bind (·.rewritten)).map (·.slice) := by
  unfold MachoSection.rewritten at h
  peel h with e own
  cases same own
  peel h with cf go
  cases e : s.extras with
  | none =>
    rw [e] at go
    cases same go
    exact (same h).symm
  | some x =>
    rw [e] at go
    cases same go
    dsimp only at h
    show o = x.rewritten.map (·.slice)
    cases e2 : x.rewritten with
    | none => rw [e2] at h; exact (same h).symm
    | some v =>
      rw [e2] at h
      unfold core.option.Option.as_deref at h
      peel h with w is
      cases same is
      rw [← same h,deref_is]; rfl

theorem contents_ok {d : Slice Std.U8} {s : MachoSection} (inside : Inside d.val s) {c} (h : contents d s = ok c) : bytes c.val = MachoInput.contents d.val s := by
  unfold contents at h
  peel h with o own
  have own := rewritten_is own
  unfold MachoInput.contents
  cases e : s.extras.bind (·.rewritten) with
  | some w =>
    rw [e] at own
    subst own
    cases same h
    rfl
  | none =>
    rw [e] at own
    subst own
    dsimp only [Option.map] at h ⊢
    peel h with b zero
    have zero := zero_is zero
    rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
    · cases same h
      rw [← zero,yes]
      simp; rfl
    · have no : MachoLink.Read.zeroFilled s.flags.val = false := by rw [← zero]; simpa using no
      have fits : s.offset.val + s.size.val ≤ d.val.length := by
        rcases inside with yes | fits
        · rw [no] at yes; cases yes
        · exact fits
      rw [no]
      rcases tested h with ⟨nothing,h⟩ | ⟨_,h⟩
      · cases same h
        have : s.size.val = 0 := by rw [nothing]; rfl
        rw [this]
        simp [Stub.field]; rfl
      · peel h with i start
        peel h with i1 start1
        peel h with i2 size
        cases same start
        cases same start1
        peel h with i3 stop
        have long := d.property
        have size_ : i2.val = s.size.val := by
          cases same size
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (m := Std.Usize.max) (by omega) (by simp only [Std.Usize.max,Std.Usize.numBits_def]; have := Nat.two_pow_pos UScalarTy.Usize.numBits; omega))
        have offset_ := widened s.offset
        have stop_ : i3.val = s.offset.val + s.size.val := by
          rw [← offset_,← size_]
          sum stop under d.len
        obtain ⟨_,_,eq⟩ := cut_ok h
        rw [eq,stop_,offset_,Nat.add_sub_cancel_left]
        rfl

theorem slice_there {d : Slice Std.U8} {p n : Std.Usize} (fits : p.val + n.val ≤ d.val.length) {o} (h : bald_binary_read.slice d p n = ok o) :
    ∃ s, o = some s ∧ s.val = field d.val p.val n.val := by
  suffices there : ∃ s, o = some s by
    obtain ⟨s,rfl⟩ := there
    exact ⟨s,rfl,(slice_ok h).2⟩
  have long := d.property
  unfold bald_binary_read.slice at h
  peel h with e stop
  have : ∃ z, e = some z := by
    unfold bald_binary_read.range_end at stop
    peel stop with e1 total
    have spec := Std.Usize.checked_add_bv_spec p n
    rw [same total] at spec
    cases e1 with
    | none => simp only at spec; have : Std.Usize.max < p.val + n.val := spec; omega
    | some z =>
      have v : z.val = p.val + n.val := spec.2.1
      simp only [core.option.Option.filter] at stop
      peel stop with b test
      have test : ok (decide (z.val ≤ d.val.length)) = ok b := test
      cases same test
      rw [← same stop,ite_eq_left (by simpa using by omega)]
      exact ⟨z,rfl⟩
  obtain ⟨z,rfl⟩ := this
  peel h with cf go
  cases same go
  dsimp only at h
  peel h with s cut
  exact ⟨s,(same h).symm⟩

theorem read64_there {d : Slice Std.U8} {p : Std.Usize} (fits : p.val + 8 ≤ d.val.length) {o} (h : bald_binary_read.read_u64_le d p = ok o) :
    ∃ x, o = some x ∧ x.val = num d.val p.val 8 := by
  unfold bald_binary_read.read_u64_le at h
  peel h with o1 cut
  obtain ⟨s,rfl,eq⟩ := slice_there (by simpa using fits) cut
  obtain ⟨a,copy,same_⟩ := Stub.array (n := 8#usize) s (by rw [eq]; exact MachoInput.field_length (by simpa using fits))
  simp only [copy,Std.bind_ok,core.result.Result.ok,core.option.Try.branch,lift] at h
  exact ⟨_,(same h).symm,by rw [Stub.word64,same_,eq]; rfl⟩

theorem read32_there {d : Slice Std.U8} {p : Std.Usize} (fits : p.val + 4 ≤ d.val.length) {o} (h : bald_binary_read.read_i32_le d p = ok o) :
    ∃ x, o = some x ∧ x.val = (BitVec.ofNat 32 (num d.val p.val 4)).toInt := by
  unfold bald_binary_read.read_i32_le at h
  peel h with o1 cut
  obtain ⟨s,rfl,eq⟩ := slice_there (by simpa using fits) cut
  obtain ⟨a,copy,same_⟩ := Stub.array (n := 4#usize) s (by rw [eq]; exact MachoInput.field_length (by simpa using fits))
  simp only [copy,Std.bind_ok,core.result.Result.ok,core.option.Try.branch,lift] at h
  refine ⟨_,(same h).symm,?_⟩
  have bits : (core.num.I32.from_le_bytes a).bv = BitVec.ofNat 32 (num d.val p.val 4) := by
    have w := Stub.word32 a
    rw [same_,eq] at w
    have same_bits : (core.num.I32.from_le_bytes a).bv = (core.num.U32.from_le_bytes a).bv := rfl
    rw [same_bits]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    have := (core.num.U32.from_le_bytes a).hBounds
    have w : (core.num.U32.from_le_bytes a).bv.toNat = num d.val p.val 4 := w
    rw [← w]
    exact (Nat.mod_eq_of_lt (core.num.U32.from_le_bytes a).bv.isLt).symm
  rw [← bits]; rfl

theorem place_cast {a : Std.I32} (low : 0 ≤ a.val) : (IScalar.hcast .Usize a : Std.Usize).val = a.val.toNat := by
  have high := a.hBounds
  rw [IScalar.hcast_val_eq,Int.emod_eq_of_lt low]
  simp only [IScalarTy.numBits,UScalarTy.numBits] at high ⊢
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega

theorem wide {a b c : Std.I128} (h : a + b = ok c ∨ lift (Std.I128.wrapping_add a b) = ok c) (low : -2^100 ≤ a.val + b.val) (high : a.val + b.val < 2^100) : c.val = a.val + b.val := by
  rcases h with h | h
  · have total := IScalar.add_equiv a b
    rw [h] at total
    exact total.2.1
  · rw [← same h,I128.wrapping_add_val_eq]
    exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

theorem past_ok {code : Std.U8} {o} (h : past_field code = ok o) :
    (∃ x, o = some x ∧ ∃ past : Nat, x.val = past ∧ (code.val,past) ∈ [(1,4),(2,4),(6,5),(7,6),(8,8)]) ∨ (o = none ∧ ∀ past, (code.val,past) ∉ [(1,4),(2,4),(6,5),(7,6),(8,8)]) := by
  unfold past_field at h
  split at h <;> cases same h
  · exact .inl ⟨_,rfl,4,rfl,by decide⟩
  · exact .inl ⟨_,rfl,4,rfl,by decide⟩
  · exact .inl ⟨_,rfl,5,rfl,by decide⟩
  · exact .inl ⟨_,rfl,6,rfl,by decide⟩
  · exact .inl ⟨_,rfl,8,rfl,by decide⟩
  · rename_i n1 n2 n3 n4 n5
    refine .inr ⟨rfl,fun past m => ?_⟩
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
    rcases m with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
    · exact n1 (UScalar.eq_of_val_eq e)
    · exact n2 (UScalar.eq_of_val_eq e)
    · exact n3 (UScalar.eq_of_val_eq e)
    · exact n4 (UScalar.eq_of_val_eq e)
    · exact n5 (UScalar.eq_of_val_eq e)

/-- An x86-64 distance tells an address only in the relocations that have one. -/
theorem distance_says {cputype : Std.I32} {arch} (is : IsArch cputype arch) {d : Slice Std.U8} {s : MachoSection} {r : RelocationInfo} {v} (h : x86_pcrel_target cputype d s r = ok (some v)) :
    ∃ past, arch = .x64 ∧ (recordOf r).pcrel = true ∧ (recordOf r).length = 2 ∧ ((recordOf r).code,past) ∈ [(1,4),(2,4),(6,5),(7,6),(8,8)] := by
  unfold x86_pcrel_target at h
  rcases tested h with ⟨_,h⟩ | ⟨x64,h⟩
  · cases same h
  have x64 : cputype = bald_macho_types.CPU_TYPE_X86_64 := by rwa [bne_iff_ne,ne_eq,not_not] at x64
  peel h with b flat
  have flat := pcrel_ok flat
  rcases tested h with ⟨yes,h⟩ | ⟨_,h⟩
  case inr => cases same h
  peel h with n long
  have long := length_ok long
  rcases tested h with ⟨_,h⟩ | ⟨two_,h⟩
  · cases same h
  have two_ : n = 2#u8 := by rwa [bne_iff_ne,ne_eq,not_not] at two_
  peel h with c code
  have code := type_ok code
  peel h with o past
  peel h with cf go
  rcases past_ok past with ⟨x,rfl,past,_,m⟩ | ⟨rfl,_⟩ <;> cases same go
  · exact ⟨past,is.same.mp x64,by rw [← flat,yes],by rw [← long,two_]; rfl,by rw [← code]; exact m⟩
  · cases same h

theorem distance_is {cputype : Std.I32} {arch} (is : IsArch cputype arch) {d : Slice Std.U8} {s : MachoSection} (inside : Inside d.val s) {r : RelocationInfo} (low : 0 ≤ r.r_address.val) {past u : Nat}
    (x64 : arch = .x64) (pcrel : (recordOf r).pcrel = true) (length : (recordOf r).length = 2) (code : ((recordOf r).code,past) ∈ [(1,4),(2,4),(6,5),(7,6),(8,8)])
    (at_ : CoreLink.field (MachoInput.contents d.val s) (recordOf r).offset 4 = .ok u) (pos : 0 ≤ (s.addr.val+(recordOf r).offset+past+(BitVec.ofNat 32 u).toInt : Int))
    (high : (s.addr.val+(recordOf r).offset+past+(BitVec.ofNat 32 u).toInt : Int) < 2^64) {o} (h : x86_pcrel_target cputype d s r = ok o) :
    ∃ w, o = some w ∧ (w.val : Int) = s.addr.val+(recordOf r).offset+past+(BitVec.ofNat 32 u).toInt := by
  unfold x86_pcrel_target at h
  rcases tested h with ⟨no,h⟩ | ⟨_,h⟩
  · exact absurd (is.same.mpr x64) (by simpa using no)
  peel h with b flat
  have flat := pcrel_ok flat
  rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
  case inr => exact absurd (flat.trans pcrel) no
  peel h with n long
  have long := length_ok long
  rcases tested h with ⟨no,h⟩ | ⟨_,h⟩
  · exact absurd (UScalar.eq_of_val_eq (long.trans length) : n = 2#u8) (by simpa using no)
  peel h with c code_
  have code_ := type_ok code_
  peel h with o1 past_
  peel h with cf go
  rcases past_ok past_ with ⟨x,rfl,past1,x_,m⟩ | ⟨rfl,none_⟩ <;> cases same go
  swap
  · exact absurd code (by rw [← code_]; exact none_ past)
  have past1_ : past1 = past ∧ past ≤ 8 := by
    rw [code_] at m
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m code
    omega
  obtain ⟨rfl,small⟩ := past1_
  dsimp only at h
  rcases tested h with ⟨neg,h⟩ | ⟨_,h⟩
  · have neg : r.r_address.val < 0 := neg
    omega
  peel h with a cast_
  have a_ : a.val = (recordOf r).offset := by rw [← same cast_]; exact place_cast low
  peel h with c1 read_
  have read_ := contents_ok inside read_
  have fits : a.val + 4 ≤ c1.val.length := by
    rw [← read_] at at_
    unfold CoreLink.field at at_
    split at at_
    · rename_i fits; rw [a_]; simpa using fits
    · cases at_
  peel h with o2 word
  obtain ⟨y,rfl,y_⟩ := read32_there fits word
  rw [← read_] at at_
  rw [a_,← MachoInput.field_num at_] at y_
  peel h with cf go
  cases same go
  dsimp only at h
  peel h with i2 e2
  peel h with i3 e3
  peel h with i4 e4
  peel h with i5 e5
  peel h with i6 e6
  peel h with i7 e7
  have v2 : i2.val = s.addr.val := by rw [← same e2]; exact core.convert.num.FromI128U64.from_val_eq _
  have v3 : i3.val = a.val := by
    have := UScalar.hcast_inBounds_spec .I128 a (by scalar_tac)
    rw [e3] at this
    simpa only [WP.spec_ok] using this
  have v6 : i6.val = y.val := by rw [← same e6]; exact core.convert.num.FromI128I32.from_val_eq _
  have b1 := s.addr.hBounds
  have b2 := r.r_address.hBounds
  have b3 : (recordOf r).offset < 2^31 := by
    show r.r_address.val.toNat < 2^31
    simp only [IScalarTy.numBits] at b2
    omega
  have b4 := (BitVec.ofNat 32 u).isLt
  have b5 := BitVec.toInt_lt (x := BitVec.ofNat 32 u)
  have b6 := BitVec.le_toInt (BitVec.ofNat 32 u)
  simp only [UScalarTy.numBits] at b1
  have v4 := wide (by first | exact .inl e4 | exact .inr e4) (by rw [v2,v3]; omega) (by rw [v2,v3]; omega)
  have v5 := wide (by first | exact .inl e5 | exact .inr e5) (by rw [v4,v2,v3,x_]; omega) (by rw [v4,v2,v3,x_]; omega)
  have v7 := wide (by first | exact .inl e7 | exact .inr e7) (by rw [v5,v4,v2,v3,x_,v6,y_]; omega) (by rw [v5,v4,v2,v3,x_,v6,y_]; omega)
  rw [v5,v4,v2,v3,x_,v6,y_,a_] at v7
  peel h with r1 try_
  have spec := core.convert.num.TryFromU64I128.try_from.step_spec i7
  rw [try_] at spec
  simp only [WP.spec_ok] at spec
  have cap : (U64.max : Int) = 2^64-1 := by first | scalar_tac | (simp [U64.max,U64.numBits]) | (unfold U64.max; rfl)
  obtain ⟨w,rfl,w_⟩ := spec.1 ⟨by omega,by omega⟩
  cases same h
  exact ⟨w,rfl,by rw [w_,v7]⟩

theorem address_ok {cputype : Std.I32} {arch} (is : IsArch cputype arch) {d : Slice Std.U8} {s : MachoSection} (inside : Inside d.val s) {r : RelocationInfo} (low : 0 ≤ r.r_address.val) {v : Int}
    (tells : MachoLink.Bald.Tells arch (MachoInput.sectionOf d.val s) (recordOf r) v) (pos : 0 ≤ v) (high : v < 2^64) {o} (h : target_address cputype d s r = ok o) :
    ∃ w, o = some w ∧ (w.val : Int) = v := by
  unfold target_address at h
  peel h with o1 first
  cases tells with
  | distance x64 pcrel length code at_ =>
    obtain ⟨w,rfl,w_⟩ := distance_is is inside low x64 pcrel length code at_ pos high first
    cases same h
    exact ⟨w,rfl,w_⟩
  | pointer code length at_ =>
    have : o1 = none := by
      cases o1 with
      | none => rfl
      | some v =>
        obtain ⟨_,_,_,_,m⟩ := distance_says is first
        rw [code] at m
        simp at m
    subst this
    dsimp only at h
    peel h with c1 read_
    have read_ := contents_ok inside read_
    peel h with a cast_
    have a_ : a.val = (recordOf r).offset := by rw [← same cast_]; exact place_cast low
    have at_ : CoreLink.field (MachoInput.contents d.val s) (recordOf r).offset 8 = .ok _ := at_
    rw [← read_] at at_
    have fits : a.val + 8 ≤ c1.val.length := by
      unfold CoreLink.field at at_
      split at at_
      · rename_i fits; rw [a_]; simpa using fits
      · cases at_
    obtain ⟨y,rfl,y_⟩ := read64_there fits h
    refine ⟨y,rfl,?_⟩
    rw [a_,← MachoInput.field_num at_] at y_
    rw [y_]

#print axioms address_ok

end MachoCut
