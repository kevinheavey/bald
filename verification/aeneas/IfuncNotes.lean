import ScanLoop
import ImportSlots
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! What the scan notes for a reference to an IFUNC that the image defines: the IFUNC needs a slot, and if its address is taken, a PLT entry with that address. -/
namespace Scan.Loop
open Scan.Forms Scan.Static bald_reloc_scan_loop bald_reloc_records
open bald_got_key (GotTarget)
open bald_reloc_scan_loop.demands (Demands)
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem past_ {α β γ : Type} {m : Result α} {x : α} (run : m = ok x) {f : α → Result β} {g : γ → β} {P : γ → Prop} (h : ∃ l, f x = ok (g l) ∧ P l) :
    ∃ l, (m >>= f) = ok (g l) ∧ P l := by
  obtain ⟨l,r,p⟩ := h
  exact ⟨l,(Straight.pass run f).trans r,p⟩

/-- Every global that the file names is in the tables. -/
structure Listed (cx : FileCx) : Prop where
  known : ∀ g ∈ cx.globals.val, g.val < cx.global_flags.val.length
  named : ∀ g ∈ cx.globals.val, g.val < cx.common.resolution.globals.val.length

/-- The number of noted calls. -/
def called (out : Demands) : Nat := (out.gnu_hidden_calls.map fun v => v.val.length).getD 0

/-- The number of IFUNCs that need a PLT entry with their address. -/
def stubs (out : Demands) : Nat := (out.canonical_ifuncs.map fun v => v.val.length).getD 0

/-- The types of a field with the address of its symbol, or a distance to it. -/
def direct : List Nat := [1,2,10,11,12,13,14,15,24,25]

/-- A relocation in a loaded section that needs a PLT entry with the address of the IFUNC: one of these types, except that a word of writable data in a
program at fixed addresses gets the result in GNU mode. Such a program also gives a called IFUNC this entry in GNU mode. -/
def stubbed (lld pic writes : Bool) (t : Nat) : Bool :=
  (decide (t ∈ direct) || !lld && !pic && t == 4) && !(!lld && !pic && t == 1 && writes)

theorem stub_exact (abi : Std.U32) (kind : Std.U32) (lld pic writes : Bool) :
    bald_reloc_ifunc_address.Reference.needs_stub ⟨62#u16,abi,kind,lld,pic,decide (kind.val = 1),writes⟩ = ok (stubbed lld pic writes kind.val) := by
  have is_ : bald_reloc_ifunc_address.is_direct 62#u16 kind = ok (decide (kind.val ∈ direct)) := by
    unfold bald_reloc_ifunc_address.is_direct
    simp only [bald_elf_types.EM_ARM,bald_elf_types.EM_PPC64,bald_elf_types.EM_PPC,bald_elf_types.EM_386,bald_elf_types.EM_RISCV,bald_elf_types.EM_SPARCV9,bald_elf_types.EM_AARCH64,bald_elf_types.EM_X86_64,
      show ¬(62#u16 : Std.U16) = 40#u16 by decide,show ¬(62#u16 : Std.U16) = 21#u16 by decide,show ¬(62#u16 : Std.U16) = 20#u16 by decide,show ¬(62#u16 : Std.U16) = 3#u16 by decide,
      show ¬(62#u16 : Std.U16) = 243#u16 by decide,show ¬(62#u16 : Std.U16) = 43#u16 by decide,show ¬(62#u16 : Std.U16) = 183#u16 by decide,ite_false,ite_true]
    split
    all_goals first
      | rfl
      | (rename_i a b c d e f g h i j
         have no (n : Std.U32) (h : kind = n → False) : kind.val ≠ n.val := fun e => h (UScalar.eq_of_val_eq e)
         have : kind.val ∉ direct := by
           simp only [direct,List.mem_cons,List.not_mem_nil,or_false,not_or]
           exact ⟨no 1#u32 (by assumption),no 2#u32 (by assumption),no 10#u32 (by assumption),no 11#u32 (by assumption),no 12#u32 (by assumption),no 13#u32 (by assumption),
             no 14#u32 (by assumption),no 15#u32 (by assumption),no 24#u32 (by assumption),no 25#u32 (by assumption)⟩
         rw [decide_eq_false this])
  have four : (kind = 4#u32) ↔ kind.val = 4 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have one : (kind = 1#u32) ↔ kind.val = 1 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  unfold bald_reloc_ifunc_address.Reference.needs_stub
  refine (Straight.pass (x := pic && !decide (kind.val = 1)) (by cases pic <;> simp) _).trans ?_
  refine (Straight.pass is_ _).trans ?_
  refine (Straight.pass (x := decide (kind.val ∈ direct)) (by cases decide (kind.val ∈ direct) <;> rfl) _).trans ?_
  simp only [bind_ok,bind_tc_ok,bald_elf_types.EM_PPC64,bald_elf_types.EM_X86_64,bald_elf_types.EM_RISCV,bald_elf_types.R_X86_64_PLT32,bald_elf_types.R_X86_64_64,
    show ¬(62#u16 : Std.U16) = 21#u16 by decide,show ((62#u16 : Std.U16) != 243#u16) = true by decide,four,one,ite_false,ite_true,stubbed]
  cases decide (kind.val ∈ direct) <;> cases lld <;> cases pic <;> cases writes <;> by_cases f : kind.val = 4 <;> by_cases o : kind.val = 1 <;> simp [f,o]

/-- The IFUNC that a relocation of a loaded section notes. -/
theorem collected (z : Site) (loaded : z.alloc = true) (machine : z.cx.obj.e_machine.val = 62) (word : Bool)
    {g : Option bald_input_types.GlobalId} (gidx : Site.gidx z = ok g)
    {t : bald_input_types.InputSymbolId} (key : Site.target z = ok t) {o : Option GotTarget} (is_ : ifunc_target z.cx.obj z.cx.global_flags g t = ok o) :
    collected_ifunc z word = ok (if !z.cx.common.lld && z.cx.common.pic && word && decide (z.rela.r_addend = 0#i64) then none else o) := by
  have machine : z.cx.obj.e_machine = 62#u16 := UScalar.eq_of_val_eq machine
  have direct : direct_ifunc_word z = ok (decide (z.rela.r_addend = 0#i64)) := by
    unfold direct_ifunc_word
    by_cases h : z.rela.r_addend = 0#i64
    · simp only [h,lift,bind_ok,bind_tc_ok,ite_true,machine]
      unfold bald_reloc_ifunc_address.gnu_direct_word
      exact (Straight.pass (x := (true,true)) rfl _).trans (by simp only [uncurry,ite_true]; simp)
    · simp only [h,lift,bind_ok,bind_tc_ok,ite_false,decide_false]
  unfold collected_ifunc
  simp only [gidx,key,is_,bind_ok,bind_tc_ok]
  cases o with
  | none =>
    simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok,ite_self]
  | some o =>
    simp only [core.option.Try.branch,loaded,direct,bind_ok,bind_tc_ok,ite_true]
    cases z.cx.common.lld <;> cases z.cx.common.pic <;> cases word <;> by_cases h : z.rela.r_addend = 0#i64 <;> simp [h]

/-- What the scan notes about IFUNCs for one relocation of a loaded section: `o` is the IFUNC of the image that it names, if any. -/
theorem ifunc_noted (x : X86) (c : Std.U8) (z : Site) (loaded : z.alloc = true) (machine : z.cx.obj.e_machine.val = 62) (word : Bool)
    (isWord : X86.Insts.Bald_reloc_scan_loopRelocScanU8.absolute x c = ok word) (one : word = decide ((row z.rela).code = 1))
    {g : Option bald_input_types.GlobalId} (gidx : Site.gidx z = ok g) {f : Std.U8}
    (flags_ : core.option.Option.map_or scan_tls_call.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8 g 0#u8 z.cx.global_flags = ok f)
    {t : bald_input_types.InputSymbolId} (key : Site.target z = ok t) {o : Option GotTarget} (is_ : ifunc_target z.cx.obj z.cx.global_flags g t = ok o)
    {head : bald_elf_abi.Shdr} (at_ : z.cx.obj.sections.val[z.shndx.val]? = some head) {named : List GotTarget}
    (names : named = if word && (g.isSome && f &&& 17#u8 == 17#u8 || !z.cx.common.lld && z.cx.common.pic && decide (z.rela.r_addend = 0#i64)) then [] else o.toList)
    (a : Demands) (room : a.ifunc_targets.val.length < Std.Usize.max) (room' : ((a.canonical_ifuncs.map fun v => v.val.length).getD 0) < Std.Usize.max) :
    ∃ b, scan_ifunc (target (σ := σ)) x c z a = ok (.Ok (),b) ∧ b = {a with ifunc_targets := b.ifunc_targets, canonical_ifuncs := b.canonical_ifuncs} ∧
      b.ifunc_targets.val = a.ifunc_targets.val ++ named ∧
        (b.canonical_ifuncs.map (·.val)).getD [] = (a.canonical_ifuncs.map (·.val)).getD [] ++
          if stubbed z.cx.common.lld z.cx.common.pic (head.sh_flags &&& 1#u64 != 0#u64) (row z.rela).code then named else [] := by
  have machine_ : z.cx.obj.e_machine = 62#u16 := UScalar.eq_of_val_eq machine
  obtain ⟨n,rn,vn⟩ := code z.rela
  have lt : z.shndx.val < z.cx.obj.sections.val.length := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨h,rh,vh⟩ := Straight.result (Slice.index_usize_spec z.cx.obj.sections z.shndx lt)
  have : h = head := by rw [vh]; exact Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans at_)
  subst this
  have writes : bald_elf_types.SHF_WRITE = ok 1#u64 := by simp only [bald_elf_types.SHF_WRITE]; rw [Straight.shl _ _ (by decide)]; rfl
  have collect := collected z loaded machine word gidx key is_
  have stub := stub_exact (z.cx.obj.e_flags &&& 3#u32) n z.cx.common.lld z.cx.common.pic (h.sh_flags &&& 1#u64 != 0#u64)
  rw [show decide (n.val = 1) = word by rw [one,vn],← machine_] at stub
  have kind : X86.Insts.Bald_reloc_scan_loopRelocScanU8.IFUNC = ok .Collect := by simp only [RelocScan.IFUNC.default]
  have all_ : X86.Insts.Bald_reloc_scan_loopRelocScanU8.collect_ifunc x c = ok true := by simp only [RelocScan.collect_ifunc.default]
  have both (c : Slice Std.U8) (id : bald_input_types.GlobalId) : scan_ifunc.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdBool.call_once (target (σ := σ)) c id = (do
      let f ← Slice.index_usize c (UScalar.cast .Usize id)
      ok (decide (f &&& 17#u8 = 17#u8))) := by
    simp only [scan_ifunc.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdBool.call_once,bald_input_types.GlobalId.index,GF_IFUNC,GF_INTERPOSABLE,
      show (1#u8 <<< 4#i32 : Result Std.U8) = ok 16#u8 by rw [Straight.shl _ _ (by decide)]; rfl,show (1#u8 <<< 0#i32 : Result Std.U8) = ok 1#u8 by rw [Straight.shl _ _ (by decide)]; rfl,
      show (16#u8 ||| 1#u8 : Std.U8) = 17#u8 by decide,lift,bind_ok,bind_tc_ok]
  have preempted : core.option.Option.is_some_and (scan_ifunc.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdBool (target (σ := σ))) g z.cx.global_flags =
      ok (g.isSome && f &&& 17#u8 == 17#u8) := by
    cases g with
    | none => rfl
    | some g =>
      simp only [core.option.Option.map_or,scan_tls_call.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8.call_once,bald_input_types.GlobalId.index,bind_ok,bind_tc_ok] at flags_
      change scan_ifunc.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdBool.call_once (target (σ := σ)) z.cx.global_flags g = _
      rw [both,flags_]
      simp only [bind_ok,bind_tc_ok,Option.isSome_some,Bool.true_and,beq_eq_decide]
  have quiet : ∃ b, (ok (.Ok (),a) : Result (core.result.Result Unit anyhow.Error × Demands)) = ok (.Ok (),b) ∧ b = {a with ifunc_targets := b.ifunc_targets, canonical_ifuncs := b.canonical_ifuncs} ∧
      b.ifunc_targets.val = a.ifunc_targets.val ++ [] ∧ (b.canonical_ifuncs.map (·.val)).getD [] = (a.canonical_ifuncs.map (·.val)).getD [] ++
        if stubbed z.cx.common.lld z.cx.common.pic (h.sh_flags &&& 1#u64 != 0#u64) (row z.rela).code then [] else [] := ⟨a,rfl,rfl,by simp,by simp⟩
  have noted (o' : GotTarget) : ∃ b, (do
      let v ← alloc.vec.Vec.push a.ifunc_targets o'
      if z.alloc then do
        let i1 ← bald_elf_abi.Rela.rtype z.rela
        let s ← Slice.index_usize z.cx.obj.sections z.shndx
        let i2 ← bald_elf_types.SHF_WRITE
        let i3 ← lift (s.sh_flags &&& i2)
        let b4 ← bald_reloc_ifunc_address.Reference.needs_stub ⟨z.cx.obj.e_machine,z.cx.obj.e_flags &&& 3#u32,i1,z.cx.common.lld,z.cx.common.pic,word,i3 != 0#u64⟩
        if b4 then do
          let (v1, get_or_insert_with_back) ← core.option.Option.get_or_insert_with (P.Insts.CoreOpsFunctionFnOnceTupleBox (alloc.vec.Vec.Insts.CoreDefaultDefault GotTarget))
            a.canonical_ifuncs (Box.Insts.CoreDefaultDefault.default (alloc.vec.Vec.Insts.CoreDefaultDefault GotTarget))
          let v2 ← alloc.vec.Vec.push v1 o'
          let o2 := get_or_insert_with_back v2
          ok (core.result.Result.Ok (),{ a with ifunc_targets := v, canonical_ifuncs := o2 })
        else ok (core.result.Result.Ok (),{ a with ifunc_targets := v })
      else ok (core.result.Result.Ok (),{ a with ifunc_targets := v }) : Result (core.result.Result Unit anyhow.Error × Demands)) = ok (.Ok (),b) ∧
        b = {a with ifunc_targets := b.ifunc_targets, canonical_ifuncs := b.canonical_ifuncs} ∧ b.ifunc_targets.val = a.ifunc_targets.val ++ [o'] ∧
          (b.canonical_ifuncs.map (·.val)).getD [] = (a.canonical_ifuncs.map (·.val)).getD [] ++
            if stubbed z.cx.common.lld z.cx.common.pic (h.sh_flags &&& 1#u64 != 0#u64) (row z.rela).code then [o'] else [] := by
    obtain ⟨v,push,isv⟩ := Straight.result (alloc.vec.Vec.push_spec a.ifunc_targets o' (by omega))
    simp only [push,loaded,rn,rh,writes,stub,vn,lift,bind_ok,bind_tc_ok,ite_true]
    cases stubbed z.cx.common.lld z.cx.common.pic (h.sh_flags &&& 1#u64 != 0#u64) (row z.rela).code
    · exact ⟨_,rfl,rfl,by simpa using isv,by simp⟩
    · simp only [ite_true]
      cases kept : a.canonical_ifuncs with
      | none =>
        obtain ⟨w,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.new GotTarget) o' (by simp; scalar_tac))
        exact ⟨{a with ifunc_targets := v, canonical_ifuncs := some w},by simp only [core.option.Option.get_or_insert_with,P.Insts.CoreOpsFunctionFnOnceTupleBox.call_once,
          Box.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,uncurry,push,bind_ok,bind_tc_ok],rfl,by simpa using isv,by simp [is,kept]⟩
      | some old =>
        obtain ⟨w,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec old o' (by simpa [kept] using room'))
        exact ⟨{a with ifunc_targets := v, canonical_ifuncs := some w},by simp only [core.option.Option.get_or_insert_with,uncurry,push,bind_ok,bind_tc_ok],rfl,by simpa using isv,by simp [is,kept]⟩
  subst names
  unfold scan_ifunc
  refine past_ (g := fun b : Demands => ((.Ok (),b) : core.result.Result Unit anyhow.Error × Demands)) (x := z.cx.obj.e_flags &&& 3#u32) rfl ?_
  refine past_ (g := fun b : Demands => ((.Ok (),b) : core.result.Result Unit anyhow.Error × Demands)) all_ ?_
  simp only [ite_true]
  refine past_ (g := fun b : Demands => ((.Ok (),b) : core.result.Result Unit anyhow.Error × Demands)) (x := true) (by rw [machine_]; rfl) ?_
  simp only [ite_true]
  refine past_ (g := fun b : Demands => ((.Ok (),b) : core.result.Result Unit anyhow.Error × Demands)) isWord ?_
  cases word
  · simp only [Bool.false_eq_true,ite_false,Bool.false_and]
    refine past_ (g := fun b : Demands => ((.Ok (),b) : core.result.Result Unit anyhow.Error × Demands)) kind ?_
    refine past_ (g := fun b : Demands => ((.Ok (),b) : core.result.Result Unit anyhow.Error × Demands)) collect ?_
    simp only [Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false]
    cases o with
    | none => exact quiet
    | some o' => exact noted o'
  · simp only [ite_true]
    refine past_ (g := fun b : Demands => ((.Ok (),b) : core.result.Result Unit anyhow.Error × Demands)) gidx ?_
    refine past_ (g := fun b : Demands => ((.Ok (),b) : core.result.Result Unit anyhow.Error × Demands)) preempted ?_
    cases (g.isSome && f &&& 17#u8 == 17#u8)
    · simp only [Bool.false_eq_true,ite_false,Bool.false_or,Bool.true_and]
      refine past_ (g := fun b : Demands => ((.Ok (),b) : core.result.Result Unit anyhow.Error × Demands)) kind ?_
      refine past_ (g := fun b : Demands => ((.Ok (),b) : core.result.Result Unit anyhow.Error × Demands)) collect ?_
      simp only [Bool.and_true]
      cases (!z.cx.common.lld && z.cx.common.pic && decide (z.rela.r_addend = 0#i64))
      · simp only [Bool.false_eq_true,ite_false]
        cases o with
        | none => exact quiet
        | some o' => exact noted o'
      · exact quiet
    · exact quiet

/-- The global with this number in the file. -/
def globalAt (cx : FileCx) (n : Nat) : Option bald_input_types.GlobalId :=
  if cx.obj.first_global.val ≤ n then cx.globals.val[n - cx.obj.first_global.val]? else none

/-- The IFUNC of the image that a relocation names. -/
def ifuncAt (cx : FileCx) (r : bald_elf_abi.Rela) : Option GotTarget := match globalAt cx (row r).symbol with
  | some g => if (cx.global_flags.val[g.val]?.getD 0#u8) &&& 16#u8 = 0#u8 then none else some (.Global g)
  | none => match cx.obj.symbols.val[(row r).symbol]? with
    | some x => if x.st_info &&& 15#u8 = 10#u8 then some (.Local cx.file ⟨BitVec.ofNat 32 (row r).symbol⟩) else none
    | none => none

/-- Another module can define the IFUNC, so a word names it. -/
def preempted (cx : FileCx) (r : bald_elf_abi.Rela) : Bool := match globalAt cx (row r).symbol with
  | some g => (cx.global_flags.val[g.val]?.getD 0#u8) &&& 17#u8 == 17#u8
  | none => false

/-- The IFUNCs that a relocation of a loaded section notes: each needs a slot with the result, unless the loader writes the result into the field itself. -/
def ifuncsOf (cx : FileCx) (r : bald_elf_abi.Rela) : List GotTarget :=
  if decide ((row r).code = 1) && (preempted cx r || !cx.common.lld && cx.common.pic && decide (r.r_addend = 0#i64)) then [] else (ifuncAt cx r).toList

/-- Those of them that need a PLT entry with their address. -/
def stubsOf (cx : FileCx) (head : bald_elf_abi.Shdr) (r : bald_elf_abi.Rela) : List GotTarget :=
  if stubbed cx.common.lld cx.common.pic (head.sh_flags &&& 1#u64 != 0#u64) (row r).code then ifuncsOf cx r else []

theorem global_exact (cx : FileCx) (si : Std.Usize) : FileCx.global cx si = ok (globalAt cx si.val) := by
  unfold FileCx.global globalAt
  simp only [lift,bind_ok,bind_tc_ok]
  have h := Usize.checked_sub_bv_spec si cx.obj.first_global
  cases e : Usize.checked_sub si cx.obj.first_global with
  | none =>
    rw [e] at h
    have : ¬cx.obj.first_global.val ≤ si.val := by scalar_tac
    simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok,this,ite_false]
  | some v =>
    rw [e] at h
    have : cx.obj.first_global.val ≤ si.val ∧ v.val = si.val - cx.obj.first_global.val := by constructor <;> scalar_tac
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_input_types.GlobalId) cx.globals v = ok cx.globals.val[v.val]? := rfl
    simp only [core.option.Try.branch,get,bind_ok,bind_tc_ok,this.1,this.2,ite_true,core.option.Option.copied]

/-- The same for a row of the table of a loaded section. -/
theorem ifunc_row (x : X86) (c : Std.U8) (cx : FileCx) (listed_ : Listed cx) (machine : cx.obj.e_machine.val = 62) (shndx : Std.Usize) (rows : Relocations) (i : Std.Usize) (r : bald_elf_abi.Rela)
    (isWord : X86.Insts.Bald_reloc_scan_loopRelocScanU8.absolute x c = ok (decide ((row r).code = 1))) {head : bald_elf_abi.Shdr} (at_ : cx.obj.sections.val[shndx.val]? = some head)
    (a : Demands) (room : a.ifunc_targets.val.length < Std.Usize.max) (room' : stubs a < Std.Usize.max) :
    ∃ b, scan_ifunc (target (σ := σ)) x c ⟨cx,shndx,rows,i,r,true⟩ a = ok (.Ok (),b) ∧ b = {a with ifunc_targets := b.ifunc_targets, canonical_ifuncs := b.canonical_ifuncs} ∧
      b.ifunc_targets.val = a.ifunc_targets.val ++ ifuncsOf cx r ∧
        (b.canonical_ifuncs.map (·.val)).getD [] = (a.canonical_ifuncs.map (·.val)).getD [] ++ stubsOf cx head r := by
  obtain ⟨u,ru,vu⟩ := symbol r
  have cast : (UScalar.cast .Usize u : Std.Usize).val = (row r).symbol := by
    rw [UScalar.cast_val_eq,← vu]
    exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)
  let z : Site := ⟨cx,shndx,rows,i,r,true⟩
  have rg := global_exact cx (UScalar.cast .Usize u)
  rw [cast] at rg
  have gidx : Site.gidx z = ok (globalAt cx (row r).symbol) := by
    simp only [Site.gidx,Site.si,z,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok,rg]
  have key : Site.target z = ok ⟨cx.file,u⟩ := by
    simp only [Site.target,z,ru,bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,bind_ok,bind_tc_ok]
  obtain ⟨g,rg',mem⟩ := listed cx (UScalar.cast .Usize u)
  have same : g = globalAt cx (row r).symbol := by have := rg'.symm.trans rg; simpa using this
  subst same
  have flag (g : bald_input_types.GlobalId) (e : globalAt cx (row r).symbol = some g) : ∃ f, cx.global_flags.val[g.val]? = some f ∧ Slice.index_usize cx.global_flags (UScalar.cast .Usize g) = ok f := by
    have at_ : (UScalar.cast .Usize g : Std.Usize).val = g.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := g.hBounds; have : g.val < 2^32 := this; scalar_tac)
    have lt := listed_.known g (mem g e)
    exact ⟨_,List.getElem?_eq_getElem lt,by simp [Slice.index_usize,at_,List.getElem?_eq_getElem lt]⟩
  have own : ifunc_target cx.obj cx.global_flags (globalAt cx (row r).symbol) ⟨cx.file,u⟩ = ok (ifuncAt cx r) := by
    have sixteen : GF_IFUNC = ok 16#u8 := by simp only [GF_IFUNC]; rw [Straight.shl _ _ (by decide)]; rfl
    unfold ifunc_target ifuncAt
    cases e : globalAt cx (row r).symbol with
    | some g =>
      obtain ⟨f,fa,fr⟩ := flag g e
      simp only [bald_input_types.GlobalId.index,fr,sixteen,fa,Option.getD_some,lift,bind_ok,bind_tc_ok]
      by_cases h : f &&& 16#u8 = 0#u8
      · simp [h,core.bool.Bool.then]
      · simp [h,core.bool.Bool.then,ifunc_target.closure.Insts.CoreOpsFunctionFnOnceTupleGotTarget.call_once,GotTarget.global]
    | none =>
      have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Sym) cx.obj.symbols (UScalar.cast .Usize u) = ok cx.obj.symbols.val[(row r).symbol]? := by
        rw [← cast]; rfl
      have number : (⟨BitVec.ofNat 32 (row r).symbol⟩ : Std.U32) = u := by
        apply UScalar.eq_of_val_eq
        rw [← vu]
        exact Nat.mod_eq_of_lt (by have := u.hBounds; exact this)
      simp only [bald_input_types.SymbolId.index,get,bind_ok,bind_tc_ok]
      cases s : cx.obj.symbols.val[(row r).symbol]? with
      | none => simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
      | some y =>
        simp only [core.option.Try.branch,bald_elf_abi.Sym.sym_type,bald_elf_types.STT_GNU_IFUNC,bind_ok,bind_tc_ok,number]
        by_cases h : y.st_info &&& 15#u8 = 10#u8
        · simp [h,core.bool.Bool.then,ifunc_target.closure_1.Insts.CoreOpsFunctionFnOnceTupleGotTarget.call_once,GotTarget.local]
        · simp [h,core.bool.Bool.then]
  obtain ⟨f,fr,pre⟩ : ∃ f, core.option.Option.map_or scan_tls_call.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8 (globalAt cx (row r).symbol) 0#u8 cx.global_flags = ok f ∧
      ((globalAt cx (row r).symbol).isSome && f &&& 17#u8 == 17#u8) = preempted cx r := by
    unfold preempted
    cases e : globalAt cx (row r).symbol with
    | none => exact ⟨0#u8,rfl,rfl⟩
    | some g =>
      obtain ⟨f,fa,fr⟩ := flag g e
      exact ⟨f,by simp only [core.option.Option.map_or,scan_tls_call.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8.call_once,bald_input_types.GlobalId.index,fr,bind_ok,bind_tc_ok],
        by simp only [fa,Option.getD_some,Option.isSome_some,Bool.true_and]⟩
  exact ifunc_noted x c z rfl machine _ isWord rfl gidx fr key own at_ (by rw [pre]; rfl) a room room'

#print axioms stub_exact
#print axioms ifunc_row
#print axioms ifunc_noted
end Scan.Loop
