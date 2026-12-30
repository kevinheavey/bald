import UnwindLinkExample

/-! What Bald writes for the small link, step by step. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write
open UnwindLinkExample
open bald_macho_input (MachoObject)
open bald_macho_types (RelocationInfo)
namespace UnwindLinkRun
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
theorem ties_one {α : Type} (a : α) : (core.slice.Slice.ties [a]).val = [a] := List.perm_singleton.mp (core.slice.Slice.ties [a]).property

theorem persons : personalities inputs = ok (.Ok (vec [4104#u32])) := by
  forward [inputs,vec,slice,imports,ties_one]
  exact Slice.eq_iff .. |>.mpr (by simp [Slice.set_opt])

/-! ## Compact records -/
def mainBytes : List Std.U8 := mainData.slice 19 83
def workBytes : List Std.U8 := workData.slice 10 42
def mainSelf : CuResolver := { out_secs := outs, placements := places, objects := inputs.objects, object_index := 0#u32, bytes := slice mainBytes, relocations := ⟨[(0#i64,reloc 0#i32 100663297#u32),(32#i64,reloc 32#i32 100663297#u32)]⟩, base := 4294967296#u64 }
def workSelf : CuResolver := { out_secs := outs, placements := places, objects := inputs.objects, object_index := 1#u32, bytes := slice workBytes, relocations := ⟨[(0#i64,reloc 0#i32 100663297#u32),(16#i64,reloc 16#i32 234881025#u32),(24#i64,reloc 24#i32 100663298#u32)]⟩, base := 4294967296#u64 }
theorem wider (x : Std.I32) : (core.convert.num.FromI64I32.from x).val = x.val := by simp
theorem to64 {x : Std.I32} {y : Std.I64} (h : x.val = y.val) : core.convert.num.FromI64I32.from x = y := by apply IScalar.eq_of_val_eq; rw [wider,h]
theorem f0 : core.convert.num.FromI64I32.from 0#i32 = 0#i64 := to64 rfl
theorem f16 : core.convert.num.FromI64I32.from 16#i32 = 16#i64 := to64 rfl
theorem f24 : core.convert.num.FromI64I32.from 24#i32 = 24#i64 := to64 rfl
theorem f32 : core.convert.num.FromI64I32.from 32#i32 = 32#i64 := to64 rfl
theorem mainMap : by_offset main1.relocs.deref = ok mainSelf.relocations := by
  forward [main1,sect,vec,slice,reloc,f0,f32,mainSelf]
theorem workMap : by_offset work2.relocs.deref = ok workSelf.relocations := by
  forward [work2,sect,vec,slice,reloc,f0,f16,f24,workSelf]
theorem mainHas : MachoObject.section_bytes mainObject main1 = ok (slice mainBytes) :=
  bytes_ok rfl (by decide +kernel) (by forward [main1,sect,bald_macho_types.SECTION_TYPE]) (by simp [mainObject,object]; decide +kernel) _ (by simp only [mainObject,object,slice_val]; rfl)
theorem workHas : MachoObject.section_bytes workObject work2 = ok (slice workBytes) :=
  bytes_ok rfl (by decide +kernel) (by forward [work2,sect,bald_macho_types.SECTION_TYPE]) (by simp [workObject,object]; decide +kernel) _ (by simp only [workObject,object,slice_val]; rfl)
theorem g {x : Std.Usize} {y : Std.I64} (small : x.val < 2^31) (h : (x.val : Int) = y.val) : UScalar.hcast .I64 x = y := by
  apply IScalar.eq_of_val_eq
  simp only [UScalar.hcast_val_eq,IScalarTy.I64_numBits_eq]
  rw [Int.bmod_eq_of_le (by omega) (by omega),h]
theorem at0 : CuResolver.relocation mainSelf 0#usize = ok (some (reloc 0#i32 100663297#u32)) := by forward [mainSelf,g (x := 0#usize) (y := 0#i64) (by simp) (by simp)]
theorem at32 : CuResolver.relocation mainSelf 32#usize = ok (some (reloc 32#i32 100663297#u32)) := by forward [mainSelf,g (x := 32#usize) (y := 32#i64) (by simp) (by simp)]
theorem at16 : CuResolver.relocation mainSelf 16#usize = ok none := by forward [mainSelf,g (x := 16#usize) (y := 16#i64) (by simp) (by simp)]
theorem at24 : CuResolver.relocation mainSelf 24#usize = ok none := by forward [mainSelf,g (x := 24#usize) (y := 24#i64) (by simp) (by simp)]
theorem at48 : CuResolver.relocation mainSelf 48#usize = ok none := by forward [mainSelf,g (x := 48#usize) (y := 48#i64) (by simp) (by simp)]
theorem at56 : CuResolver.relocation mainSelf 56#usize = ok none := by forward [mainSelf,g (x := 56#usize) (y := 56#i64) (by simp) (by simp)]
theorem work0_ : CuResolver.relocation workSelf 0#usize = ok (some (reloc 0#i32 100663297#u32)) := by forward [workSelf,g (x := 0#usize) (y := 0#i64) (by simp) (by simp)]
theorem work16 : CuResolver.relocation workSelf 16#usize = ok (some (reloc 16#i32 234881025#u32)) := by forward [workSelf,g (x := 16#usize) (y := 16#i64) (by simp) (by simp)]
theorem work24 : CuResolver.relocation workSelf 24#usize = ok (some (reloc 24#i32 100663298#u32)) := by forward [workSelf,g (x := 24#usize) (y := 24#i64) (by simp) (by simp)]

theorem there (o k : Std.U32) (i : Std.Usize) (same : i.val = o.val) {l : Slice (Option bald_macho_core.Placement)} (row : bald_ragged_table.RaggedTable.get places.entries i = ok (some l)) (p) (at_ : l.val[k.val]?.join = p) :
    bald_macho_core.MachoPlacements.get places ⟨o,k⟩ = ok p := (get_run same row).trans (congrArg ok at_)
theorem place00 : bald_macho_core.MachoPlacements.get places ⟨0#u32,0#u32⟩ = ok (some ⟨0#u32,0#u64⟩) := there 0#u32 0#u32 0#usize (by simp) mainRow _ (by simp [mainPlaces])
theorem place10 : bald_macho_core.MachoPlacements.get places ⟨1#u32,0#u32⟩ = ok (some ⟨0#u32,19#u64⟩) := there 1#u32 0#u32 1#usize (by simp) workRow _ (by simp [workPlaces])
theorem place11 : bald_macho_core.MachoPlacements.get places ⟨1#u32,1#u32⟩ = ok (some ⟨3#u32,0#u64⟩) := there 1#u32 1#u32 1#usize (by simp) workRow _ (by simp [workPlaces])
theorem extern_ {r : RelocationInfo} {b : Bool} (h : decide (UnwindFields.external r) = b) : RelocationInfo.is_extern r = ok b := by
  obtain ⟨b',run,is⟩ := UnwindFields.extern_is r
  rw [run,← h]; congr 1; rw [Bool.eq_iff_iff,is,decide_eq_true_iff]
theorem number_ {r : RelocationInfo} {n : Std.U32} (h : UnwindFields.number r = n.val) : RelocationInfo.symbolnum r = ok n := by
  obtain ⟨n',run,is⟩ := UnwindFields.number_is r
  rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (is.trans h))
/-- The bits of the records. -/
theorem bits : RelocationInfo.is_extern (reloc 0#i32 100663297#u32) = ok false ∧ RelocationInfo.symbolnum (reloc 0#i32 100663297#u32) = ok 1#u32 ∧
    RelocationInfo.is_extern (reloc 32#i32 100663297#u32) = ok false ∧ RelocationInfo.symbolnum (reloc 32#i32 100663297#u32) = ok 1#u32 ∧
    RelocationInfo.is_extern (reloc 24#i32 100663298#u32) = ok false ∧ RelocationInfo.symbolnum (reloc 24#i32 100663298#u32) = ok 2#u32 ∧
    RelocationInfo.is_extern (reloc 16#i32 234881025#u32) = ok true ∧ RelocationInfo.symbolnum (reloc 16#i32 234881025#u32) = ok 1#u32 :=
  ⟨extern_ (by decide +kernel),number_ (by decide +kernel),extern_ (by decide +kernel),number_ (by decide +kernel),extern_ (by decide +kernel),number_ (by decide +kernel),extern_ (by decide +kernel),number_ (by decide +kernel)⟩
theorem resolve0 : CuResolver.resolve mainSelf 0#usize = ok (some 1192#u64) := by
  unfold CuResolver.resolve
  simp only [at0]
  forward [bits,mainSelf,inputs,mainObject,object,slice,vec,mainBytes,mainData,List.slice,outs,out0,out,place00,main0,sect]
theorem fields : inputs.arch = .X86_64 ∧ inputs.unwind_sec = 4#u32 ∧ inputs.out_secs = outs ∧ inputs.placements = places ∧ inputs.objects = slice [mainObject,workObject] ∧ inputs.imports = imports ∧
    inputs.object_names = names ∧ inputs.personality_indices = ⟨[(.Name 4#u32,0#u32)]⟩ ∧ inputs.base = 4294967296#u64 ∧ inputs.folds = some (fun _ => false) ∧
    inputs.room = .Placed (slice [true,true,true,true,true,true]) ⟨[]⟩ ∧ inputs.fde_offsets = slice [(⟨4294968488#u64,24#u32,16#u64⟩ : bald_macho_unwind.Fde),⟨4294968504#u64,64#u32,3#u64⟩,⟨4294968507#u64,128#u32,6#u64⟩] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
attribute [local simp] bits fields mainObject workObject object slice vec outs out0 out3 out place00 place10 place11 main0 main1 main2 work0 work1 work2 work3 sect symbol
theorem resolve32 : CuResolver.resolve mainSelf 32#usize = ok (some 1208#u64) := by
  unfold CuResolver.resolve
  simp only [at32]
  forward [mainSelf,mainBytes,mainData,List.slice]
theorem none24 : CuResolver.resolve mainSelf 24#usize = ok none := by unfold CuResolver.resolve; simp only [at24]; forward [mainSelf]
theorem none56 : CuResolver.resolve mainSelf 56#usize = ok none := by unfold CuResolver.resolve; simp only [at56]; forward [mainSelf]
theorem work0a : CuResolver.resolve workSelf 0#usize = ok (some 1211#u64) := by unfold CuResolver.resolve; simp only [work0_]; forward [workSelf,workBytes,workData,List.slice]
theorem work24a : CuResolver.resolve workSelf 24#usize = ok (some 1408#u64) := by unfold CuResolver.resolve; simp only [work24]; forward [workSelf,workBytes,workData,List.slice]
theorem atom0 : CuResolver.atom mainSelf 0#usize = ok (some 0#u32) := by unfold CuResolver.atom; simp only [at0]; forward [mainSelf]
theorem atom32 : CuResolver.atom mainSelf 32#usize = ok (some 0#u32) := by unfold CuResolver.atom; simp only [at32]; forward [mainSelf]
theorem atomW : CuResolver.atom workSelf 0#usize = ok (some 0#u32) := by unfold CuResolver.atom; simp only [work0_]; forward [workSelf]
theorem global24 (a b) : CuResolver.global mainSelf 24#usize a b = ok (.Ok none) := by unfold CuResolver.global; simp only [at24]; forward [mainSelf]
theorem global56 (a b) : CuResolver.global mainSelf 56#usize a b = ok (.Ok none) := by unfold CuResolver.global; simp only [at56]; forward [mainSelf]
theorem fills0 : CuResolver.fills mainSelf 0#usize 1208#u64 = ok none := by unfold CuResolver.fills; simp only [atom0]; forward [mainSelf]
theorem fills32 : CuResolver.fills mainSelf 32#usize 1211#u64 = ok (some ⟨0#u32,0#u32⟩) := by unfold CuResolver.fills; simp only [atom32]; forward [mainSelf]
theorem fillsW : CuResolver.fills workSelf 0#usize 1217#u64 = ok (some ⟨1#u32,0#u32⟩) := by unfold CuResolver.fills; simp only [atomW]; forward [workSelf]
variable {σ : Type} [Foreign σ]
theorem ext_bit : (1#u8 &&& bald_macho_types.N_EXT != 0#u8) = true := by simp only [bald_macho_types.N_EXT]; decide +kernel
theorem mask : bald_macho_types.UNWIND_PERSONALITY_MASK >>> bald_macho_types.UNWIND_PERSONALITY_SHIFT = ok 3#u32 := by simp only [bald_macho_types.UNWIND_PERSONALITY_MASK,bald_macho_types.UNWIND_PERSONALITY_SHIFT]; rfl
theorem mask' : Std.U32.wrapping_shr bald_macho_types.UNWIND_PERSONALITY_MASK bald_macho_types.UNWIND_PERSONALITY_SHIFT = 3#u32 := by decide +kernel
theorem person0 (a b ps) : CuResolver.personality (σ := σ) mainSelf 0#usize a b ps = ok (.Ok 0#u32,ps) := by
  unfold CuResolver.personality; forward [at16]
theorem person32 (a b ps) : CuResolver.personality (σ := σ) mainSelf 32#usize a b ps = ok (.Ok 0#u32,ps) := by
  unfold CuResolver.personality; forward [at48]
theorem personW (ps) : CuResolver.personality (σ := σ) workSelf 0#usize ⟨[(.Name 4#u32,0#u32)]⟩ names ps = ok (.Ok 1#u32,ps) := by
  unfold CuResolver.personality; forward [work16]; forward [workSelf,names,ext_bit,mask,mask']
theorem lsda0 (a b) : CuResolver.lsda mainSelf 0#usize a b = ok (.Ok none) := by unfold CuResolver.lsda; forward [none24,global24]
theorem lsda32 (a b) : CuResolver.lsda mainSelf 32#usize a b = ok (.Ok none) := by unfold CuResolver.lsda; forward [none56,global56]
theorem lsdaW (a b) : CuResolver.lsda workSelf 0#usize a b = ok (.Ok (some 1408#u32)) := by unfold CuResolver.lsda; forward [work24a]
theorem room0 : UnwindInfoInputs.room_end inputs ⟨0#u32,0#u32⟩ = ok (some 4294968507#u64) := by unfold UnwindInfoInputs.room_end; forward []
theorem roomW : UnwindInfoInputs.room_end inputs ⟨1#u32,0#u32⟩ = ok none := by unfold UnwindInfoInputs.room_end; forward []
theorem end0 : CuResolver.boundary mainSelf inputs 0#usize 1208#u32 = ok 1208#u32 := by unfold CuResolver.boundary; forward [fills0]
theorem end32 : CuResolver.boundary mainSelf inputs 32#usize 1211#u32 = ok 1211#u32 := by unfold CuResolver.boundary; forward [fills32,room0,show mainSelf.base = 4294967296#u64 from rfl]
theorem endW : CuResolver.boundary workSelf inputs 0#usize 1217#u32 = ok 1217#u32 := by unfold CuResolver.boundary; forward [fillsW,roomW]
theorem rules : RULES = 268435455#u32 := by decide +kernel
theorem shift_ : bald_macho_types.UNWIND_PERSONALITY_SHIFT = 28#u32 := by decide +kernel
theorem table_ : bald_macho_types.UNWIND_HAS_LSDA = 1073741824#u32 := by decide +kernel
theorem mode_ : bald_macho_types.UNWIND_MODE_MASK = 251658240#u32 := by decide +kernel
theorem dwarf_ : bald_macho_types.UNWIND_X86_64_MODE_DWARF = 67108864#u32 := by decide +kernel
theorem offset_ : bald_macho_types.UNWIND_DWARF_OFFSET_MASK = 16777215#u32 := by decide +kernel
theorem by28 : (0#u32 <<< 28#u32 : Result Std.U32) = ok 0#u32 ∧ (1#u32 <<< 28#u32 : Result Std.U32) = ok 268435456#u32 := ⟨rfl,rfl⟩
theorem link0 : linked 16777216#u32 0#u32 false = ok 16777216#u32 := by unfold linked; simp only [rules,shift_,table_,by28,lift,bind_ok,Bool.false_eq_true,ite_true,ite_false]; exact congrArg ok (by decide +kernel)
theorem link32 : linked 67108864#u32 0#u32 false = ok 67108864#u32 := by unfold linked; simp only [rules,shift_,table_,by28,lift,bind_ok,Bool.false_eq_true,ite_true,ite_false]; exact congrArg ok (by decide +kernel)
theorem linkW : linked 1090519040#u32 1#u32 true = ok 1358954496#u32 := by unfold linked; simp only [rules,shift_,table_,by28,lift,bind_ok,Bool.false_eq_true,ite_true,ite_false]; exact congrArg ok (by decide +kernel)
theorem mode : dwarf_mode .X86_64 = ok 67108864#u32 := by unfold dwarf_mode; simp only [dwarf_]
theorem defer : deferred 67108864#u32 64#u32 = ok 67108928#u32 := by unfold deferred dwarf_offset_hint; simp only [offset_,lift,bind_ok]; rw [ite_eq_left (by decide +kernel)]; simp only [bind_ok]; exact congrArg ok (by decide +kernel)
def fr (n : Std.Usize) : Frames := ⟨inputs.fde_offsets,n⟩
theorem code0 (n) : CuResolver.encoding mainSelf .X86_64 16777216#u32 0#u32 false 1192#u64 (fr n) = ok (.Ok 16777216#u32,fr n) := by unfold CuResolver.encoding; simp only [link0,link32,linkW,mode,mode_,rules]; forward [defer]
theorem code32 : CuResolver.encoding mainSelf .X86_64 67108864#u32 0#u32 false 1208#u64 (fr 0#usize) = ok (.Ok 67108928#u32,fr 2#usize) := by unfold CuResolver.encoding; simp only [link0,link32,linkW,mode,mode_,rules]; forward [defer,mainSelf,fr]
theorem codeW : CuResolver.encoding workSelf .X86_64 1090519040#u32 1#u32 true 1211#u64 (fr 0#usize) = ok (.Ok 1358954496#u32,fr 0#usize) := by unfold CuResolver.encoding; simp only [link0,link32,linkW,mode,mode_,rules]; forward [defer]
def pair (a b : bald_macho_unwind_table.UnwindEntry) : Array bald_macho_unwind_table.UnwindEntry 2#usize := Array.make 2#usize [a,b]
theorem entry0 (ps) : CuResolver.entry (σ := σ) mainSelf inputs 0#usize (fr 0#usize) ps = ok (.Ok (some (pair ⟨1192#u32,16777216#u32,none⟩ ⟨1208#u32,0#u32,none⟩)),fr 0#usize,ps) := by
  have folded : CuResolver.is_folded mainSelf inputs.folds 0#usize = ok false := by unfold CuResolver.is_folded; forward [atom0]
  have length : bald_binary_read.read_u32_le mainSelf.bytes 8#usize = ok (some 16#u32) := by forward [mainSelf,mainBytes,mainData,List.slice]
  have code : bald_binary_read.read_u32_le mainSelf.bytes 12#usize = ok (some 16777216#u32) := by forward [mainSelf,mainBytes,mainData,List.slice]
  unfold CuResolver.entry
  simp only [folded,resolve0]
  forward [length,code,person0,lsda0,code0,end0,pair]
theorem entry32 (ps) : CuResolver.entry (σ := σ) mainSelf inputs 32#usize (fr 0#usize) ps = ok (.Ok (some (pair ⟨1208#u32,67108928#u32,none⟩ ⟨1211#u32,0#u32,none⟩)),fr 2#usize,ps) := by
  have folded : CuResolver.is_folded mainSelf inputs.folds 32#usize = ok false := by unfold CuResolver.is_folded; forward [atom32]
  have length : bald_binary_read.read_u32_le mainSelf.bytes 40#usize = ok (some 3#u32) := by forward [mainSelf,mainBytes,mainData,List.slice]
  have code : bald_binary_read.read_u32_le mainSelf.bytes 44#usize = ok (some 67108864#u32) := by forward [mainSelf,mainBytes,mainData,List.slice]
  unfold CuResolver.entry
  simp only [folded,resolve32]
  forward [length,code,person32,lsda32,code32,end32,pair]
theorem entryW (ps) : CuResolver.entry (σ := σ) workSelf inputs 0#usize (fr 0#usize) ps = ok (.Ok (some (pair ⟨1211#u32,1358954496#u32,some 1408#u32⟩ ⟨1217#u32,0#u32,none⟩)),fr 0#usize,ps) := by
  have folded : CuResolver.is_folded workSelf inputs.folds 0#usize = ok false := by unfold CuResolver.is_folded; forward [atomW]
  have length : bald_binary_read.read_u32_le workSelf.bytes 8#usize = ok (some 6#u32) := by forward [workSelf,workBytes,workData,List.slice]
  have code : bald_binary_read.read_u32_le workSelf.bytes 12#usize = ok (some 1090519040#u32) := by forward [workSelf,workBytes,workData,List.slice]
  unfold CuResolver.entry
  simp only [folded,work0a]
  forward [length,code,personW,lsdaW,codeW,endW,pair]

/-! ## Objects -/
def items (l : List bald_macho_unwind_table.UnwindEntry) (h : l.length ≤ 1000 := by decide +kernel) : alloc.vec.Vec bald_macho_unwind_table.UnwindEntry := vec l h
def found (l : List bald_macho_unwind_table.UnwindEntry) (z : Std.U32) (n : Std.Usize) (h : l.length ≤ 1000 := by decide +kernel) : Found := ⟨items l h,z,fr n,⟨none,none⟩⟩
theorem record : RECORD = 32#usize := by decide +kernel
/-- One record of a section. -/
theorem turn_ {self : CuResolver} {a n b at_ at' : Std.Usize} {f f' : Found} (next : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a,b⟩ = ok (some a,⟨n,b⟩))
    (add : CuResolver.add (σ := σ) self inputs at_ f = ok (.Ok (),f')) (sum : at'.val = at_.val+32) :
    section_entries_loop.body (σ := σ) inputs inputs.arch inputs.unwind_sec inputs.base inputs.folds inputs.compressed inputs.room self.relocations self.out_secs self.placements self.objects self.object_index self.bytes self.base ⟨a,b⟩ f at_ =
      ok (.cont (⟨n,b⟩,f',at')) := by
  unfold section_entries_loop.body
  obtain ⟨z,plus,wrap,z_⟩ := Straight.plusSize at_ 32#usize (by show at_.val+32 ≤ _; have := at'.hBounds; scalar_tac)
  obtain rfl : z = at' := UScalar.eq_of_val_eq (z_.trans sum.symm)
  rw [next]
  simp only [bind_ok]
  change (do
    let (r1,found1) ← CuResolver.add self inputs at_ f
    _) = _
  rw [add,record]
  forward [plus,wrap]
theorem add0 : CuResolver.add (σ := σ) mainSelf inputs 0#usize (found [] 0#u32 0#usize) = ok (.Ok (),found [⟨1192#u32,16777216#u32,none⟩,⟨1208#u32,0#u32,none⟩] 1208#u32 0#usize) := by
  unfold CuResolver.add; forward [found,entry0,items,pair]
theorem add32 : CuResolver.add (σ := σ) mainSelf inputs 32#usize (found [⟨1192#u32,16777216#u32,none⟩,⟨1208#u32,0#u32,none⟩] 1208#u32 0#usize) =
    ok (.Ok (),found [⟨1192#u32,16777216#u32,none⟩,⟨1208#u32,67108928#u32,none⟩,⟨1211#u32,0#u32,none⟩] 1211#u32 2#usize) := by
  unfold CuResolver.add; forward [found,entry32,items,pair]
theorem addW : CuResolver.add (σ := σ) workSelf inputs 0#usize (found [] 0#u32 0#usize) = ok (.Ok (),found [⟨1211#u32,1358954496#u32,some 1408#u32⟩,⟨1217#u32,0#u32,none⟩] 1217#u32 0#usize) := by
  unfold CuResolver.add; forward [found,entryW,items,pair]

theorem size_try {x : Std.U64} {n : Std.Usize} (h : n.val = x.val) : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from x = ok (.Ok n) := by
  obtain ⟨r,conv,small,big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec x)
  rw [conv]
  obtain ⟨v,rfl,is⟩ := small (by rw [← h]; have := n.hBounds; scalar_tac)
  exact congrArg (ok ∘ core.result.Result.Ok) (UScalar.eq_of_val_eq (is.trans h.symm))
theorem divided {a n : Std.Usize} (h : n.val = a.val/32) : (a / RECORD : Result Std.Usize) = ok n := by
  rw [record]
  obtain ⟨z,run,is⟩ := Straight.result (Std.Usize.div_spec a (y := 32#usize) (by decide +kernel))
  rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (by rw [h]; simpa using is))
theorem next0 : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨0#usize,2#usize⟩ = ok (some 0#usize,⟨1#usize,2#usize⟩) := by forward []
theorem next1 : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨1#usize,2#usize⟩ = ok (some 1#usize,⟨2#usize,2#usize⟩) := by forward []
theorem next2 : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨2#usize,2#usize⟩ = ok (none,⟨2#usize,2#usize⟩) := by forward []
theorem nextW : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨0#usize,1#usize⟩ = ok (some 0#usize,⟨1#usize,1#usize⟩) := by forward []
theorem stopW : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨1#usize,1#usize⟩ = ok (none,⟨1#usize,1#usize⟩) := by forward []
theorem up0 : (32#usize : Std.Usize).val = (0#usize : Std.Usize).val+32 := by simp
theorem up32 : (64#usize : Std.Usize).val = (32#usize : Std.Usize).val+32 := by simp
theorem mainSection : section_entries (σ := σ) inputs 0#usize main1 (found [] 0#u32 0#usize) = ok (.Ok (),found [⟨1192#u32,16777216#u32,none⟩,⟨1208#u32,67108928#u32,none⟩,⟨1211#u32,0#u32,none⟩] 1211#u32 2#usize) := by
  unfold section_entries
  have object : Slice.index_usize inputs.objects 0#usize = ok mainObject := by forward []
  have id : bald_macho_ids.ObjectId.from_usize_unchecked 0#usize = ok 0#u32 := by forward []
  have size : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from main1.size = ok (.Ok 64#usize) := size_try rfl
  have two : (64#usize / RECORD : Result Std.Usize) = ok 2#usize := divided rfl
  simp only [mainMap,object,id,mainHas,size,two,bind_ok]
  change section_entries_loop inputs ⟨0#usize,2#usize⟩ inputs.arch inputs.unwind_sec inputs.base inputs.folds inputs.compressed inputs.room (found [] 0#u32 0#usize) mainSelf.relocations mainSelf.out_secs mainSelf.placements
    mainSelf.objects mainSelf.object_index mainSelf.bytes mainSelf.base 0#usize = _
  unfold section_entries_loop
  rw [LoopRounds.more (turn_ next0 add0 up0),
    LoopRounds.more (turn_ next1 add32 up32)]
  refine LoopRounds.last ?_
  simp only [uncurry]
  unfold section_entries_loop.body
  rw [next2]
  forward []
theorem workSection : section_entries (σ := σ) inputs 1#usize work2 (found [] 0#u32 0#usize) = ok (.Ok (),found [⟨1211#u32,1358954496#u32,some 1408#u32⟩,⟨1217#u32,0#u32,none⟩] 1217#u32 0#usize) := by
  unfold section_entries
  have object : Slice.index_usize inputs.objects 1#usize = ok workObject := by forward []
  have id : bald_macho_ids.ObjectId.from_usize_unchecked 1#usize = ok 1#u32 := by forward [U32.rMax]
  have size : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from work2.size = ok (.Ok 32#usize) := size_try rfl
  have one : (32#usize / RECORD : Result Std.Usize) = ok 1#usize := divided rfl
  simp only [workMap,object,id,workHas,size,one,bind_ok]
  change section_entries_loop inputs ⟨0#usize,1#usize⟩ inputs.arch inputs.unwind_sec inputs.base inputs.folds inputs.compressed inputs.room (found [] 0#u32 0#usize) workSelf.relocations workSelf.out_secs workSelf.placements
    workSelf.objects workSelf.object_index workSelf.bytes workSelf.base 0#usize = _
  unfold section_entries_loop
  rw [LoopRounds.more (turn_ nextW addW up0)]
  refine LoopRounds.last ?_
  simp only [uncurry]
  unfold section_entries_loop.body
  rw [stopW]
  forward []

/-- Sections of an object that have none of these records. -/
theorem skip_ {o : Std.Usize} {it it' : core.slice.iter.Iter bald_macho_input.MachoSection} {sec : bald_macho_input.MachoSection} {f : Found} (next : core.slice.iter.IteratorSliceIter.next it = ok (some sec,it'))
    (not : bald_macho_input.MachoSection.is_section sec .CompactUnwind = ok false) :
    object_entries_loop.body (σ := σ) inputs inputs.arch inputs.unwind_sec inputs.base inputs.folds inputs.compressed inputs.room o it f = ok (.cont (it',f)) := by
  unfold object_entries_loop.body
  rw [next]; simp only [bind_ok,not,Bool.false_eq_true,ite_false,uncurry]
theorem take_ {o : Std.Usize} {it it' : core.slice.iter.Iter bald_macho_input.MachoSection} {sec : bald_macho_input.MachoSection} {f f' : Found} (next : core.slice.iter.IteratorSliceIter.next it = ok (some sec,it'))
    (yes : bald_macho_input.MachoSection.is_section sec .CompactUnwind = ok true) (run : section_entries (σ := σ) inputs o sec f = ok (.Ok (),f')) :
    object_entries_loop.body (σ := σ) inputs inputs.arch inputs.unwind_sec inputs.base inputs.folds inputs.compressed inputs.room o it f = ok (.cont (it',f')) := by
  unfold object_entries_loop.body
  rw [next]; simp only [bind_ok,uncurry,yes,ite_true]
  change (do
    let (r1,found1) ← section_entries inputs o sec f
    _) = _
  rw [run]; forward []
theorem stop_ {o : Std.Usize} {it it' : core.slice.iter.Iter bald_macho_input.MachoSection} {f : Found} (next : core.slice.iter.IteratorSliceIter.next it = ok (none,it')) :
    object_entries_loop.body (σ := σ) inputs inputs.arch inputs.unwind_sec inputs.base inputs.folds inputs.compressed inputs.room o it f = ok (.done (.Ok (f.entries,f.end_off))) := by
  unfold object_entries_loop.body
  rw [next]; forward []
theorem item_ {l : List bald_macho_input.MachoSection} {h} {i : Nat} {x} (at_ : l[i]? = some x) : core.slice.iter.IteratorSliceIter.next ⟨slice l h,i⟩ = ok (some x,⟨slice l h,i+1⟩) :=
  (LoopRounds.item _ i x _ (by rw [slice_val]; obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp at_; exact List.drop_eq_getElem_cons lt)).1
theorem kinds : (bald_macho_input.MachoSection.is_section main0 .CompactUnwind = ok false ∧ bald_macho_input.MachoSection.is_section main1 .CompactUnwind = ok true ∧ bald_macho_input.MachoSection.is_section main2 .CompactUnwind = ok false) ∧
    bald_macho_input.MachoSection.is_section work0 .CompactUnwind = ok false ∧ bald_macho_input.MachoSection.is_section work1 .CompactUnwind = ok false ∧ bald_macho_input.MachoSection.is_section work2 .CompactUnwind = ok true ∧
    bald_macho_input.MachoSection.is_section work3 .CompactUnwind = ok false := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> forward [] <;> decide +kernel
theorem mainEntries : object_entries (σ := σ) inputs 0#usize = ok (.Ok (items [⟨1192#u32,16777216#u32,none⟩,⟨1208#u32,67108928#u32,none⟩,⟨1211#u32,0#u32,none⟩],1211#u32)) := by
  unfold object_entries
  have object : Slice.index_usize inputs.objects 0#usize = ok mainObject := by forward []
  have fresh : bald_macho_input.PointerSymbols.Insts.CoreDefaultDefault.default = ok ⟨none,none⟩ := by forward []
  have iter : alloc.vec.IntoIteratorSharedVec.into_iter mainObject.sections = ok ⟨slice [main0,main1,main2],0⟩ := rfl
  simp only [object,fresh,iter,bind_ok]
  change object_entries_loop inputs ⟨slice [main0,main1,main2],0⟩ inputs.arch inputs.unwind_sec inputs.base inputs.folds inputs.compressed inputs.room 0#usize (found [] 0#u32 0#usize) = _
  unfold object_entries_loop
  rw [LoopRounds.more (skip_ (item_ rfl) kinds.1.1),LoopRounds.more (take_ (item_ rfl) kinds.1.2.1 mainSection),LoopRounds.more (skip_ (item_ rfl) kinds.1.2.2)]
  exact LoopRounds.last (stop_ (LoopRounds.noItem _ _ (by rw [slice_val]; rfl)))
theorem workEntries : object_entries (σ := σ) inputs 1#usize = ok (.Ok (items [⟨1211#u32,1358954496#u32,some 1408#u32⟩,⟨1217#u32,0#u32,none⟩],1217#u32)) := by
  unfold object_entries
  have object : Slice.index_usize inputs.objects 1#usize = ok workObject := by forward []
  have fresh : bald_macho_input.PointerSymbols.Insts.CoreDefaultDefault.default = ok ⟨none,none⟩ := by forward []
  have iter : alloc.vec.IntoIteratorSharedVec.into_iter workObject.sections = ok ⟨slice [work0,work1,work2,work3],0⟩ := rfl
  simp only [object,fresh,iter,bind_ok]
  change object_entries_loop inputs ⟨slice [work0,work1,work2,work3],0⟩ inputs.arch inputs.unwind_sec inputs.base inputs.folds inputs.compressed inputs.room 1#usize (found [] 0#u32 0#usize) = _
  unfold object_entries_loop
  rw [LoopRounds.more (skip_ (item_ rfl) kinds.2.1),LoopRounds.more (skip_ (item_ rfl) kinds.2.2.1),LoopRounds.more (take_ (item_ rfl) kinds.2.2.2.1 workSection),LoopRounds.more (skip_ (item_ rfl) kinds.2.2.2.2)]
  exact LoopRounds.last (stop_ (LoopRounds.noItem _ _ (by rw [slice_val]; rfl)))

/-! ## The whole table -/
abbrev Item := bald_macho_unwind_table.UnwindEntry
instance : DecidableEq Item := fun x y => decidable_of_iff (x.func_off = y.func_off ∧ x.encoding = y.encoding ∧ x.lsda_off = y.lsda_off)
  ⟨fun ⟨p,q,r⟩ => by cases x; cases y; simp_all,fun h => by subst h; exact ⟨rfl,rfl,rfl⟩⟩
def a : Item := ⟨1192#u32,16777216#u32,none⟩
def b : Item := ⟨1208#u32,67108928#u32,none⟩
def c : Item := ⟨1211#u32,1358954496#u32,some 1408#u32⟩
def d : Item := ⟨1211#u32,0#u32,none⟩
def e : Item := ⟨1217#u32,0#u32,none⟩
/-- `collect` into a result, if no item is an error. -/
theorem fine_ok {S α E : Type} {inst : rayon.iter.ParallelIterator S (core.result.Result α E)} {i : S} {xs : List α} (h : ParLaws.Gives inst i (xs.map .Ok)) (room : xs.length ≤ Std.Usize.max) :
    ∃ v, rayon.iter.ParallelIterator.collect.default inst (core.result.Result.Insts.RayonIterFromParallelIteratorResult E (alloc.vec.Vec.Insts.RayonIterFromParallelIterator α)) i = ok (.Ok v) ∧ v.val = xs := by
  obtain ⟨r,drive,all⟩ := h
  have none_ : ((xs.map .Ok : List (core.result.Result α E)).filterMap fun | .Err e => some e | .Ok _ => none) = [] := by simp
  have some_ : ((xs.map .Ok : List (core.result.Result α E)).filterMap fun | .Ok x => some x | .Err _ => none) = xs := by simp
  obtain ⟨r',step,items_⟩ := ParLaws.mapRuns_ok (fun (_ : Nat) (xs : List (core.result.Result α E)) => ok (xs.filterMap fun | .Ok x => some x | .Err _ => none))
    (fun _ xs ys out h => by cases ParFold.same h; exact ⟨_,_,rfl,rfl,by simp⟩) r.runs 0 xs (by rw [show r.runs.items = _ from all]; exact congrArg ok some_)
  obtain ⟨v,run,is⟩ := ParLaws.vec_ok room
  refine ⟨v,?_,is⟩
  unfold rayon.iter.ParallelIterator.collect.default
  simp only [drive,bind_ok,core.result.Result.Insts.RayonIterFromParallelIteratorResult,all]
  have cut : bald_par.Items.mapRuns (fun (_ : Nat) (xs : List (core.result.Result α E)) => ok (xs.filterMap fun | .Ok x => some x | .Err _ => none)) r = ok ⟨r.par,r'⟩ := by
    unfold bald_par.Items.mapRuns; exact Straight.pass step _
  have made : bald_par.vec (bald_par.Items.all ⟨r.par,r'⟩) = ok v := by rw [show bald_par.Items.all ⟨r.par,r'⟩ = xs from items_]; exact run
  split
  · next h =>
    simp [List.filterMap_map,Function.comp_def] at h
  · refine (Straight.pass cut _).trans ?_
    exact (Straight.pass made fun all => ok (core.result.Result.Ok all)).trans rfl
theorem gathered (par : bald_par.Par) : all_entries (σ := σ) par inputs = ok (.Ok (items [a,b,c,e],1217#u32)) := by
  have main_ : all_entries.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared3MachoObjectResultPairVecUnwindEntryU32Error.call (σ := σ) inputs (0#usize,mainObject) = ok (.Ok (items [a,b,d],1211#u32)) := mainEntries
  have work_ : all_entries.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared3MachoObjectResultPairVecUnwindEntryU32Error.call (σ := σ) inputs (1#usize,workObject) = ok (.Ok (items [c,e],1217#u32)) := workEntries
  have numbers : bald_par.numbered 0 inputs.objects.val = ok [(0#usize,mainObject),(1#usize,workObject)] := by
    have list : inputs.objects.val = [mainObject,workObject] := Slice.from_val _ _
    rw [list]
    obtain ⟨i,run,is⟩ := ParLaws.index_ok (n := 0) (Nat.zero_le _)
    obtain ⟨j,run',is'⟩ := ParLaws.index_ok (n := 1) (by scalar_tac)
    obtain rfl : i = 0#usize := UScalar.eq_of_val_eq is
    obtain rfl : j = 1#usize := UScalar.eq_of_val_eq is'
    simp [bald_par.numbered,run,run']
  obtain ⟨v,run,is⟩ := fine_ok (xs := [(items [a,b,d],1211#u32),(items [c,e],1217#u32)]) (ParLaws.gives_map (F := all_entries.closure) all_entries.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared3MachoObjectResultPairVecUnwindEntryU32Error inputs
    (ParLaws.gives_enumerate (ParLaws.gives_iter par inputs.objects) numbers) (by
      have last : bald_par.each (all_entries.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared3MachoObjectResultPairVecUnwindEntryU32Error.call (σ := σ) inputs) [(1#usize,workObject)] = ok [.Ok (items [c,e],1217#u32)] :=
        (Straight.pass work_ _).trans ((Straight.pass (x := []) rfl _).trans rfl)
      exact (Straight.pass main_ _).trans ((Straight.pass last _).trans rfl))) (by simp; scalar_tac)
  obtain rfl : v = vec [(items [a,b,d],1211#u32),(items [c,e],1217#u32)] := by
    apply alloc.vec.Vec.ext; rw [is]; exact (Slice.from_val _ _).symm
  unfold all_entries
  rw [show bald_par.Par.iter _ par inputs.objects = ok ⟨par,inputs.objects⟩ from rfl]
  simp only [bind_ok]
  rw [show rayon.iter.IndexedParallelIterator.enumerate.default _ _ = ok _ from rfl]
  simp only [bind_ok]
  rw [show rayon.iter.ParallelIterator.map.default _ _ _ inputs = ok _ from rfl]
  simp only [bind_ok]
  refine (Straight.pass run _).trans ?_
  forward [items,a,b,c,d,e]

theorem sorted_ (par : bald_par.Par) : sort_entries par (items [a,b,c,e]) = ok (items [a,b,c,e]) := by
  obtain ⟨l,run,sorted⟩ := UnwindSort.sorted_run par (items [a,b,c,e])
  rw [run]
  refine congrArg ok (alloc.vec.Vec.ext _ _ ?_)
  have own : (items [a,b,c,e]).val = [a,b,c,e] := Slice.from_val _ _
  rw [own] at sorted ⊢
  have there : ∀ i ∈ [a,b,c,e], i ∈ l.val := fun i mem => by
    have same : ∀ i ∈ [a,b,c,e], [a,b,c,e].find? (UnwindMerge.key · = UnwindMerge.key i) = some i := by decide +kernel
    exact List.mem_of_find?_eq_some ((sorted.leads (UnwindMerge.key i)).trans (same i mem))
  have apart_ : [a,b,c,e].Nodup := List.Nodup.of_map UnwindMerge.key (by decide +kernel)
  have perm : l.val.Perm [a,b,c,e] := ((List.subperm_of_subset apart_ there).perm_of_length_le sorted.few).symm
  have one : ∀ i ∈ [a,b,c,e], ∀ j ∈ [a,b,c,e], UnwindMerge.key i ≤ UnwindMerge.key j → UnwindMerge.key j ≤ UnwindMerge.key i → i = j := by decide +kernel
  exact perm.eq_of_pairwise (le := fun a b => UnwindMerge.key a ≤ UnwindMerge.key b) (fun i j hi hj => one i (perm.mem_iff.mp hi) j hj) sorted.ordered (by decide +kernel)
theorem code_ : (2147484672#u32 &&& (bald_macho_types.S_ATTR_PURE_INSTRUCTIONS ||| bald_macho_types.S_ATTR_SOME_INSTRUCTIONS) != 0#u32) = true := by decide +kernel
theorem completed (par : bald_par.Par) : complete_entries par inputs (items [a,b,c,e]) 1217#u32 = ok (items [a,b,c],1217#u32) := by
  unfold complete_entries
  simp only [sorted_]
  forward [items,a,b,c,e,code_]
/-- The table that the image has. -/
def table_bytes : List Std.U8 := [1#u8,0#u8,0#u8,0#u8,28#u8,0#u8,0#u8,0#u8,3#u8,0#u8,0#u8,0#u8,40#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,44#u8,0#u8,0#u8,0#u8,2#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,64#u8,0#u8,0#u8,4#u8,0#u8,0#u8,0#u8,81#u8,8#u8,16#u8,0#u8,0#u8,168#u8,4#u8,0#u8,0#u8,76#u8,0#u8,0#u8,0#u8,68#u8,0#u8,0#u8,0#u8,193#u8,4#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,76#u8,0#u8,0#u8,0#u8,187#u8,4#u8,0#u8,0#u8,128#u8,5#u8,0#u8,0#u8,3#u8,0#u8,0#u8,0#u8,12#u8,0#u8,3#u8,0#u8,24#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,1#u8,19#u8,0#u8,0#u8,2#u8]
theorem encodings_ : bald_macho_unwind_table.plan.ENCODINGS = 256#usize := by simp only [bald_macho_unwind_table.plan.ENCODINGS]
theorem order_ : [16777216#u32,67108928#u32,1358954496#u32].mergeSort (fun a b => decide (a.val ≤ b.val)) = [16777216#u32,67108928#u32,1358954496#u32] := List.mergeSort_of_pairwise (by decide +kernel)
theorem count_ : core.num.U32.saturating_add 0#u32 1#u32 = 1#u32 := UScalar.eq_of_val_eq (by simp [core.num.U32.saturating_add,UScalar.saturating_add,U32.max_eq]; rfl)
theorem ranked {x : Std.U32} {r : Std.U64} (is : (18446744065119617024#u64 ||| core.convert.num.FromU64U32.from x : Std.U64) = r) : bald_macho_unwind_table.plan.rank x 1#u32 = ok r := by
  have top : core.num.U32.MAX = 4294967295#u32 := UScalar.eq_of_val_eq (by simp [core.num.U32.MAX,U32.rMax])
  obtain ⟨z,less,wrap,z_⟩ := Straight.minus32 4294967295#u32 1#u32 (by simp)
  obtain rfl : z = 4294967294#u32 := UScalar.eq_of_val_eq (by rw [z_]; simp)
  have up : (core.convert.num.FromU64U32.from 4294967294#u32 <<< 32#i32 : Result Std.U64) = ok 18446744065119617024#u64 := by rfl
  have up' : Std.U64.wrapping_shl (core.convert.num.FromU64U32.from 4294967294#u32) (IScalar.hcast .U32 32#i32) = 18446744065119617024#u64 := by decide +kernel
  unfold bald_macho_unwind_table.plan.rank
  simp only [top,less,wrap,bind_ok,lift,up,up',is]
theorem rank_a : bald_macho_unwind_table.plan.rank 16777216#u32 1#u32 = ok 18446744065136394240#u64 := ranked (by decide +kernel)
theorem rank_b : bald_macho_unwind_table.plan.rank 67108928#u32 1#u32 = ok 18446744065186725952#u64 := ranked (by decide +kernel)
theorem rank_c : bald_macho_unwind_table.plan.rank 1358954496#u32 1#u32 = ok 18446744066478571520#u64 := ranked (by decide +kernel)
theorem order_ranks : [18446744065136394240#u64,18446744065186725952#u64,18446744066478571520#u64].mergeSort (fun a b => decide (a.val ≤ b.val)) = [18446744065136394240#u64,18446744065186725952#u64,18446744066478571520#u64] := List.mergeSort_of_pairwise (by decide +kernel)
theorem limit_ : bald_macho_unwind_table.COMMON_ENCODINGS = 127#usize := by simp only [bald_macho_unwind_table.COMMON_ENCODINGS]
theorem low_ : (UScalar.cast .U32 18446744065136394240#u64 = 16777216#u32 ∧ UScalar.cast .U32 18446744065186725952#u64 = 67108928#u32) ∧ UScalar.cast .U32 18446744066478571520#u64 = 1358954496#u32 := by decide +kernel

/-! The table of a page's encodings, by their hashes -/
abbrev Slots := Array Std.U16 512#usize
@[irreducible] def slots0 : Slots := Array.repeat 512#usize 0#u16
@[irreducible] def slots1 : Slots := slots0.set 354#usize 1#u16
@[irreducible] def slots2 : Slots := slots1.set 163#usize 2#u16
@[irreducible] def slots3 : Slots := slots2.set 2#usize 3#u16
theorem find_is {S : Slots} {k : Slice Std.U32} {e w : Std.U32} {h : Std.Usize} {r} (mul : core.num.U32.wrapping_mul e 2654435761#u32 = w) (is : h.val = w.val/2^23)
    (body : bald_macho_unwind_table.plan.find_loop.body 512#usize S k e ⟨0#usize,512#usize⟩ h = ok (.done r)) : bald_macho_unwind_table.plan.find S k e = ok r := by
  have shift : w >>> 23#i32 = ok ⟨w.bv >>> 23⟩ := Straight.shr w 23#i32 (by decide)
  have shift' : Std.U32.wrapping_shr w (IScalar.hcast .U32 23#i32) = ⟨w.bv >>> 23⟩ := Straight.shrU32 w 23#i32 (by decide)
  have place : UScalar.cast .Usize (⟨w.bv >>> 23⟩ : Std.U32) = h := UScalar.eq_of_val_eq (by
    rw [wide,is,← Nat.shiftRight_eq_div_pow]; exact BitVec.toNat_ushiftRight _ _)
  unfold bald_macho_unwind_table.plan.find
  simp only [mul,shift,shift',place,bind_ok,lift,UnwindPlan.slots_value]
  unfold bald_macho_unwind_table.plan.find_loop
  exact LoopRounds.last body
theorem first_ : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨0#usize,512#usize⟩ = ok (some 0#usize,⟨1#usize,512#usize⟩) := by
  obtain ⟨n,is,run⟩ := LoopRounds.number 0#usize 512#usize (by simp)
  rw [run,show n = 1#usize from UScalar.eq_of_val_eq is]
/-- An encoding that is not there yet: its slot is free. -/
theorem miss {S : Slots} {k : Slice Std.U32} {e w : Std.U32} {h : Std.Usize} (mul : core.num.U32.wrapping_mul e 2654435761#u32 = w) (is : h.val = w.val/2^23) (free : Array.index_usize S h = ok 0#u16) :
    bald_macho_unwind_table.plan.find S k e = ok (.Err h) := by
  refine find_is mul is ?_
  unfold bald_macho_unwind_table.plan.find_loop.body
  rw [first_]
  simp only [bind_ok,uncurry,free,lift]
  rw [ite_eq_left (UScalar.eq_of_val_eq (by simp))]
/-- One that is there. -/
theorem hit {S : Slots} {k : Slice Std.U32} {e w : Std.U32} {h n : Std.Usize} {m : Std.U16} (mul : core.num.U32.wrapping_mul e 2654435761#u32 = w) (is : h.val = w.val/2^23) (there : Array.index_usize S h = ok m)
    (number : m.val = n.val+1) (known : Slice.index_usize k n = ok e) : bald_macho_unwind_table.plan.find S k e = ok (.Ok n) := by
  refine find_is mul is ?_
  unfold bald_macho_unwind_table.plan.find_loop.body
  rw [first_]
  simp only [bind_ok,uncurry,there,lift]
  have wide : (core.convert.num.FromUsizeU16.from m).val = m.val := by simp
  have lt : n.val < k.val.length := (List.getElem?_eq_some_iff.mp (UnwindFields.at_slice known)).1
  rw [ite_eq_right (by intro h; have := congrArg UScalar.val h; rw [wide] at this; simp at this; omega),ite_eq_left (by show (_ : Nat) ≤ _; rw [wide,number]; simpa using lt)]
  obtain ⟨z,sub,wrap,z_⟩ := Straight.minusSize (core.convert.num.FromUsizeU16.from m) 1#usize (by rw [wide,number]; simp)
  obtain rfl : z = n := UScalar.eq_of_val_eq (by have := z_; simp only [wide,number] at this; simp at this; omega)
  simp only [sub,wrap,bind_ok,known,ite_true]

theorem set_other {S : Slots} {i j : Std.Usize} {v : Std.U16} (ne : i.val ≠ j.val) : Array.index_usize (S.set i v) j = Array.index_usize S j := by
  simp [Array.index_usize,ne]
theorem set_own {S : Slots} {i : Std.Usize} {v : Std.U16} (lt : i.val < 512) : Array.index_usize (S.set i v) i = ok v := by
  simp [Array.index_usize,lt]
theorem update_ {S : Slots} {i : Std.Usize} {v : Std.U16} (lt : i.val < 512) : Array.update S i v = ok (S.set i v) := by
  simp [Array.update,lt]; rfl
theorem empty_ {i : Std.Usize} (lt : i.val < 512) : Array.index_usize slots0 i = ok 0#u16 := by
  have : slots0.val[i.val]? = some 0#u16 := by
    unfold slots0
    change (List.replicate 512 0#u16)[i.val]? = _
    rw [List.getElem?_replicate,ite_eq_left lt]
  unfold Array.index_usize
  rw [show slots0[i]? = _ from this]
theorem free_a : Array.index_usize slots0 354#usize = ok 0#u16 := empty_ (by simp)
theorem free_b : Array.index_usize slots1 163#usize = ok 0#u16 := by unfold slots1; rw [set_other (by simp)]; exact empty_ (by simp)
theorem free_c : Array.index_usize slots2 2#usize = ok 0#u16 := by unfold slots2 slots1; rw [set_other (by simp),set_other (by simp)]; exact empty_ (by simp)
theorem has_a : Array.index_usize slots3 354#usize = ok 1#u16 := by unfold slots3 slots2 slots1; rw [set_other (by simp),set_other (by simp)]; exact set_own (by simp)
theorem has_b : Array.index_usize slots3 163#usize = ok 2#u16 := by unfold slots3 slots2; rw [set_other (by simp)]; exact set_own (by simp)
theorem has_c : Array.index_usize slots3 2#usize = ok 3#u16 := by unfold slots3; exact set_own (by simp)
def words (l : List Std.U32) (h : l.length ≤ 1000 := by decide +kernel) : alloc.vec.Vec Std.U32 := vec l h
theorem words_val (l h) : (words l h).val = l := Slice.from_val _ _
theorem hash_a : core.num.U32.wrapping_mul 16777216#u32 2654435761#u32 = 2969567232#u32 := by decide +kernel
theorem hash_b : core.num.U32.wrapping_mul 67108928#u32 2654435761#u32 = 1373531200#u32 := by decide +kernel
theorem hash_c : core.num.U32.wrapping_mul 1358954496#u32 2654435761#u32 = 16777216#u32 := by decide +kernel
/-- Taking an encoding in. -/
theorem learn {S T : Slots} {it it' : core.slice.iter.Iter Std.U32} {k k' : alloc.vec.Vec Std.U32} {e : Std.U32} {h : Std.Usize} {n m : Std.U16} (next : core.slice.iter.IteratorSliceIter.next it = ok (some e,it'))
    (find : bald_macho_unwind_table.plan.find S k.deref e = ok (.Err h)) (count : n.val = k.val.length) (more_ : m.val = n.val+1) (put : Array.update S h m = ok T) (push : alloc.vec.Vec.push k e = ok k') :
    bald_macho_unwind_table.plan.pages_loop0.body it k S = ok (.cont (it',k',T)) := by
  unfold bald_macho_unwind_table.plan.pages_loop0.body
  have count : UScalar.cast .U16 k.len = n := UScalar.eq_of_val_eq (by
    have len : k.len.val = k.val.length := by simp
    have small : n.val < 2^16 := n.hBounds
    rw [UScalar.cast_val_eq,len,← count]; exact Nat.mod_eq_of_lt small)
  have more : n + 1#u16 = ok m := by
    obtain ⟨z,run,is⟩ := Straight.result (Std.U16.add_spec (x := n) (y := 1#u16) (by have a : m.val < 2^16 := m.hBounds; rw [Std.U16.max_eq]; show n.val+1 ≤ _; omega))
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (is.trans more_.symm))
  have more' : Std.U16.wrapping_add n 1#u16 = m := by
    refine UScalar.eq_of_val_eq ?_
    have a : m.val < 2^16 := m.hBounds
    rw [Std.U16.wrapping_add_val_eq,more_]
    have one : (1#u16 : Std.U16).val = 1 := rfl
    rw [one]
    exact Nat.mod_eq_of_lt (by simp only [UScalar.size,UScalarTy.numBits]; omega)
  rw [next]; simp only [bind_ok,uncurry,find,lift,count,more,more',put,push]
theorem learned : bald_macho_unwind_table.plan.pages_loop0 ⟨slice [16777216#u32,67108928#u32,1358954496#u32],0⟩ (words []) slots0 = ok (words [16777216#u32,67108928#u32,1358954496#u32],slots3) := by
  unfold bald_macho_unwind_table.plan.pages_loop0
  rw [LoopRounds.more (learn (LoopRounds.item _ 0 _ _ (slice_val _ _)).1 (miss hash_a (by simp) free_a) (n := 0#u16) (m := 1#u16) (T := slots1) (k' := words [16777216#u32]) (by rw [words_val]; rfl) (by simp) (by unfold slots1; exact update_ (by simp)) (by forward [words])),
    LoopRounds.more (learn (LoopRounds.item _ 1 _ _ (by rw [slice_val]; rfl)).1 (miss hash_b (by simp) free_b) (n := 1#u16) (m := 2#u16) (T := slots2) (k' := words [16777216#u32,67108928#u32]) (by rw [words_val]; rfl) (by simp) (by unfold slots2; exact update_ (by simp)) (by forward [words])),
    LoopRounds.more (learn (LoopRounds.item _ 2 _ _ (by rw [slice_val]; rfl)).1 (miss hash_c (by simp) free_c) (n := 2#u16) (m := 3#u16) (T := slots3) (k' := words [16777216#u32,67108928#u32,1358954496#u32]) (by rw [words_val]; rfl) (by simp) (by unfold slots3; exact update_ (by simp)) (by forward [words]))]
  refine LoopRounds.last ?_
  simp only [uncurry]
  unfold bald_macho_unwind_table.plan.pages_loop0.body
  rw [LoopRounds.noItem _ _ (by rw [slice_val]; rfl)]
  simp only [bind_ok,uncurry]
def places_ (l : List Std.U8) (h : l.length ≤ 1000 := by decide +kernel) : alloc.vec.Vec Std.U8 := vec l h
theorem places_val (l h) : (places_ l h).val = l := Slice.from_val _ _
theorem mask_ : bald_macho_unwind_table.plan.OFFSET_MASK = 16777215#u32 := by simp only [bald_macho_unwind_table.plan.OFFSET_MASK]
/-- An entry whose encoding the page has. -/
theorem note {S : Slots} {it it' : core.slice.iter.Iter Item} {k : alloc.vec.Vec Std.U32} {x : Item} {n : Std.Usize} {f z : Std.U32} {l l' : alloc.vec.Vec Std.U8} {w w' : Std.Usize}
    (next : core.slice.iter.IteratorSliceIter.next it = ok (some x,it')) (near_ : x.func_off.val = f.val+z.val) (small : z.val < 16777215)
    (find : bald_macho_unwind_table.plan.find S k.deref x.encoding = ok (.Ok n)) (room : w.val = w'.val+1) {v : Std.U8} (v_ : v.val = n.val) (push_ : l'.val = l.val ++ [v]) :
    bald_macho_unwind_table.plan.fill_loop.body f it k S l w = ok (.cont (it',k,S,l',w')) := by
  obtain ⟨q,near,near',q_⟩ := Straight.minus32 x.func_off f (by omega)
  obtain rfl : z = q := UScalar.eq_of_val_eq (by omega)
  have cast_ : UScalar.cast .U8 n = v := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,← v_]; exact Nat.mod_eq_of_lt v.hBounds)
  have push : alloc.vec.Vec.push l (UScalar.cast .U8 n) = ok l' := by
    have len := congrArg List.length push_
    have top := l'.property
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    obtain ⟨q,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec l v (by omega))
    rw [cast_,run]; exact congrArg ok (alloc.vec.Vec.ext _ _ (is.trans push_.symm))
  obtain ⟨q,less,less',q_⟩ := Straight.minusSize w 1#usize (by show 1 ≤ w.val; omega)
  obtain rfl : q = w' := UScalar.eq_of_val_eq (by have : (1#usize : Std.Usize).val = 1 := rfl; omega)
  unfold bald_macho_unwind_table.plan.fill_loop.body
  rw [next]; simp only [bind_ok,uncurry,near,near',lift,mask_]
  rw [ite_eq_right (by intro h; have : 16777215 ≤ z.val := h; omega)]
  simp only [find,bind_ok]
  rw [ite_eq_right (by intro h; have : w.val < 1 := h; omega)]
  simp only [less,less',bind_ok,lift,push]
theorem entry_at (i : Nat) (x) (at_ : [a,b,c][i]? = some x) : core.slice.iter.IteratorSliceIter.next ⟨slice [a,b,c],i⟩ = ok (some x,⟨slice [a,b,c],i+1⟩) :=
  (LoopRounds.item _ i x _ (by rw [slice_val]; obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp at_; exact List.drop_eq_getElem_cons lt)).1
theorem known_ (i : Std.Usize) (e) (at_ : [16777216#u32,67108928#u32,1358954496#u32][i.val]? = some e) : Slice.index_usize (words [16777216#u32,67108928#u32,1358954496#u32]).deref i = ok e := by
  have : (words [16777216#u32,67108928#u32,1358954496#u32]).deref.val[i.val]? = some e := by
    show (words [16777216#u32,67108928#u32,1358954496#u32]).val[i.val]? = _
    rw [words_val]; exact at_
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq,this]
theorem filled : bald_macho_unwind_table.plan.fill_loop ⟨slice [a,b,c],0⟩ (words [16777216#u32,67108928#u32,1358954496#u32]) slots3 1192#u32 (places_ []) 1021#usize = ok (places_ [0#u8,1#u8,2#u8],words [16777216#u32,67108928#u32,1358954496#u32]) := by
  unfold bald_macho_unwind_table.plan.fill_loop
  rw [LoopRounds.more (note (entry_at 0 a rfl) (z := 0#u32) (by rfl) (by simp) (hit hash_a (by simp) has_a (n := 0#usize) (by simp) (known_ _ _ rfl)) (w' := 1020#usize) (by simp) (l' := places_ [0#u8]) (v := 0#u8) (by simp) (by rw [places_val,places_val]; rfl)),
    LoopRounds.more (note (entry_at 1 b rfl) (z := 16#u32) (by rfl) (by simp) (hit hash_b (by simp) has_b (n := 1#usize) (by simp) (known_ _ _ rfl)) (w' := 1019#usize) (by simp) (l' := places_ [0#u8,1#u8]) (v := 1#u8) (by simp) (by rw [places_val,places_val]; rfl)),
    LoopRounds.more (note (entry_at 2 c rfl) (z := 19#u32) (by rfl) (by simp) (hit hash_c (by simp) has_c (n := 2#usize) (by simp) (known_ _ _ rfl)) (w' := 1018#usize) (by simp) (l' := places_ [0#u8,1#u8,2#u8]) (v := 2#u8) (by simp) (by rw [places_val,places_val]; rfl))]
  refine LoopRounds.last ?_
  simp only [uncurry]
  unfold bald_macho_unwind_table.plan.fill_loop.body
  rw [LoopRounds.noItem _ _ (by rw [slice_val]; rfl)]
  simp only [bind_ok,uncurry]
theorem fill_ : bald_macho_unwind_table.plan.fill (slice [a,b,c]) (words [16777216#u32,67108928#u32,1358954496#u32]) slots3 = ok (places_ [0#u8,1#u8,2#u8],words [16777216#u32,67108928#u32,1358954496#u32]) := by
  unfold bald_macho_unwind_table.plan.fill
  have first : Slice.index_usize (slice [a,b,c]) 0#usize = ok a := by forward []
  have iter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter (slice [a,b,c]) = ok ⟨slice [a,b,c],0⟩ := rfl
  have none_ : ∀ n, alloc.vec.Vec.with_capacity Std.U8 n = places_ [] := fun n => alloc.vec.Vec.ext _ _ (by rw [places_val]; simp only [alloc.vec.Vec.with_capacity,RunForward.vec_new]; exact Slice.from_val _ _)
  simp only [first,UnwindPlan.words_value,bind_ok,lift,iter,none_]
  exact filled
def one_page : alloc.vec.Vec bald_macho_unwind_table.write.Page := vec [.Compressed (words []) (places_ [0#u8,1#u8,2#u8])]
theorem paged : bald_macho_unwind_table.plan.pages (slice [a,b,c]) (slice [16777216#u32,67108928#u32,1358954496#u32]) = ok one_page := by
  unfold bald_macho_unwind_table.plan.pages
  have iter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter (slice [16777216#u32,67108928#u32,1358954496#u32]) = ok ⟨slice [16777216#u32,67108928#u32,1358954496#u32],0⟩ := rfl
  have zeros : (Array.repeat 512#usize 0#u16 : Slots) = slots0 := by unfold slots0; rfl
  have none_ : alloc.vec.Vec.with_capacity Std.U32 bald_macho_unwind_table.plan.ENCODINGS = words [] := by unfold words; exact alloc.vec.Vec.ext _ _ (by rw [UnwindLinkExample.vec_val]; simp only [alloc.vec.Vec.with_capacity,RunForward.vec_new]; exact Slice.from_val _ _)
  simp only [iter,zeros,none_,bind_ok,learned]
  unfold bald_macho_unwind_table.plan.pages_loop1
  have round_ : bald_macho_unwind_table.plan.pages_loop1.body (slice [16777216#u32,67108928#u32,1358954496#u32]) slots3 (words [16777216#u32,67108928#u32,1358954496#u32]) (alloc.vec.Vec.new _) (slice [a,b,c]) = ok (.cont (words [16777216#u32,67108928#u32,1358954496#u32],one_page,slice [])) := by
    unfold bald_macho_unwind_table.plan.pages_loop1.body
    simp only [fill_]
    forward [one_page,words,places_]
  simp only [uncurry]
  rw [LoopRounds.more round_]
  refine LoopRounds.last ?_
  simp only [uncurry]
  unfold bald_macho_unwind_table.plan.pages_loop1.body
  forward []
theorem paged_ (h h') : bald_macho_unwind_table.plan.pages (Slice.from [⟨1192#u32,16777216#u32,none⟩,⟨1208#u32,67108928#u32,none⟩,⟨1211#u32,1358954496#u32,some 1408#u32⟩] h) (Slice.from [16777216#u32,67108928#u32,1358954496#u32] h') = ok one_page := paged
theorem raw_same {l m : List Std.U8} (h : UnwindBytes.raw l = UnwindBytes.raw m) : l = m := by
  refine List.map_injective_iff.mpr (fun x y e => ?_) h
  have : x.bv = y.bv := by simpa using congrArg UInt8.toBitVec e
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat this)
theorem written_ : bald_macho_unwind_table.write.write (slice [a,b,c]) (slice [16777216#u32,67108928#u32,1358954496#u32]) one_page.deref (slice [4104#u32]) 1217#u32 = ok (.Ok (vec table_bytes)) := by
  have made_ : UnwindTable.made [a,b,c] [16777216#u32,67108928#u32,1358954496#u32] [.Compressed (words []) (places_ [0#u8,1#u8,2#u8])] [4104#u32] 1217#u32 = UnwindBytes.raw table_bytes := by decide +kernel
  obtain ⟨r,run,is⟩ := UnwindTable.table_written (slice [a,b,c]) (slice [16777216#u32,67108928#u32,1358954496#u32]) one_page.deref (slice [4104#u32]) 1217#u32 (by
    rw [slice_val,slice_val,show one_page.deref.val = [.Compressed (words []) (places_ [0#u8,1#u8,2#u8])] from Slice.from_val _ _]
    simp only [UnwindTable.Divides]
    refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
    simp only [MachoLink.Tables.Unwinding.Group.Fits,UnwindTable.group,UnwindTable.view]
    decide +kernel) (by rw [slice_val]; decide) (by rw [slice_val]; decide)
  have page : one_page.deref.val = [.Compressed (words []) (places_ [0#u8,1#u8,2#u8])] := Slice.from_val _ _
  rw [slice_val,slice_val,slice_val,page,made_] at is
  rcases is with ⟨_,out,rfl,out_⟩ | ⟨big,_⟩
  · rw [run]; refine congrArg (ok ∘ core.result.Result.Ok) (alloc.vec.Vec.ext _ _ ?_)
    rw [UnwindLinkExample.vec_val]; exact raw_same out_
  · exact absurd big (by decide +kernel)
theorem written' (h h' h0 h1 h2 h3) : bald_macho_unwind_table.write.write (Slice.from [⟨1192#u32,16777216#u32,none⟩,⟨1208#u32,67108928#u32,none⟩,⟨1211#u32,1358954496#u32,some 1408#u32⟩] h) (Slice.from [16777216#u32,67108928#u32,1358954496#u32] h')
    (Slice.from [.Compressed ⟨Slice.from [] h0⟩ ⟨Slice.from [0#u8,1#u8,2#u8] h1⟩] h2) (Slice.from [4104#u32] h3) 1217#u32 = ok (.Ok (vec table_bytes)) := written_
theorem encoded : bald_macho_unwind_table.encode_compressed (items [a,b,c]).deref (vec [4104#u32]).deref 1217#u32 true = ok (.Ok (vec table_bytes)) := by
  forward [paged_,written',one_page,words,places_,items,a,b,c,mode_,dwarf_,encodings_,order_,count_,rank_a,rank_b,rank_c,order_ranks,limit_,low_]

/-- **Bald writes the table that the image has.** -/
theorem ran (par : bald_par.Par) : unwind_info (σ := σ) par inputs = ok (.Ok (vec table_bytes)) := by
  unfold unwind_info
  have room : check_reserve inputs (vec table_bytes).len = ok (.Ok ()) := by forward [out4]; decide +kernel
  simp only [persons,gathered,completed,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,uncurry]
  rw [show inputs.compressed = true from rfl]
  have x64 : bald_macho_core.Arch64.Insts.CoreCmpPartialEqArch64.eq inputs.arch .X86_64 = ok true := by forward []
  simp only [ite_true,x64,bind_ok,encoded,room]
#print axioms ran
end UnwindLinkRun
