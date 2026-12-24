import SlotNeeds
import ScanSite
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! What a whole relocation notes if it needs a GOT slot: the use of the symbol (`full_need`, see `ImportNeeds`), then the slot. -/
namespace Scan.Slots
open Scan.Forms Scan.Static
open bald_got_key (GotEntry GotTarget)
open bald_reloc_scan_loop.demands (Demands)
variable {σ : Type} [Foreign σ] [Calls σ]
variable {m : X86} {s : Full} {g : bald_input_types.GlobalId}

/-- The full path of a type with a slot. The notes for the symbol come first, and an error among them ends the scan. -/
theorem full_slot (l : Loaded m s g) (text : X86Section) (a : Demands) (id : bald_input_types.SectionRelocationId)
    (type_ : s.rtype.val ∈ (kept ++ relaxed) ++ offsets ++ 19 :: 20 :: descriptors) :
    (∀ e b, full_need s g text a id = ok (.Err e,b) → X86.full m s text a id = ok (.Err e,b)) ∧
      ∀ n b, full_need s g text a id = ok (.Ok n,b) → X86.full m s text a id = X86.record_got_need m s text b := by
  have no (n : Std.U32) (h : n.val ∉ (kept ++ relaxed) ++ offsets ++ 19 :: 20 :: descriptors) : s.rtype ≠ n := fun e => h (e ▸ type_)
  have shared : Full.shared s = ok s.cx.shared := rfl
  have reject : X86.reject_pie_absolute m s = ok (.Ok false) := by
    unfold X86.reject_pie_absolute
    split
    · split
      · rename_i h; exact absurd h (no _ (by decide))
      · rename_i h; exact absurd h (no _ (by decide))
      · rename_i h; exact absurd h (no _ (by decide))
      · rename_i h; exact absurd h (no _ (by decide))
      · simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · rfl
  have leaves : X86.leaves_image m s = ok false := by
    unfold X86.leaves_image
    split
    · split
      all_goals first
        | (rename_i h; exact absurd h (no _ (by decide)))
        | simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · rfl
  have weak : Full.settled_weak s text.executable = ok false := by
    unfold Full.settled_weak
    simp only [shared,bind_ok,bind_tc_ok,GF_UNDEFINED_WEAK,show (1#u8 <<< 5#i32 : Result Std.U8) = ok 32#u8 by rw [Straight.shl _ _ (by decide)]; rfl,lift]
    repeat' split
    all_goals first
      | rfl
      | (rename_i h; exact absurd h (no _ (by decide)))
  have pc : ¬s.rtype = bald_elf_types.R_X86_64_PC64 := no _ (by simp only [bald_elf_types.R_X86_64_PC64]; decide)
  constructor
  · intro e b need
    unfold X86.full
    simp only [shared,reject,leaves,weak,l.bound,pc,need,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,Bool.false_eq_true,
      ite_false,ite_true,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]
    split
    · split
      · rename_i h; exact absurd h (no _ (by decide))
      · rename_i h; exact absurd h (no _ (by decide))
      · simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · rfl
  · intro n b need
    unfold X86.full
    simp only [shared,reject,leaves,weak,l.bound,pc,need,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,Bool.false_eq_true,
      ite_false,ite_true,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]
    split
    · split
      · rename_i h; exact absurd h (no _ (by decide))
      · rename_i h; exact absurd h (no _ (by decide))
      · simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · rfl

/-- What the scan has read about the symbol of a relocation. -/
structure Reads (s : Full) : Prop where
  type_ : bald_elf_abi.Rela.rtype s.rela = ok s.rtype
  symbol : ∃ u, bald_elf_abi.Rela.sym s.rela = ok u ∧ UScalar.cast .Usize u = s.si
  global : bald_reloc_scan_loop.FileCx.global s.cx s.si = ok s.gidx
  flags : core.option.Option.map_or scan_tls_call.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8 s.gidx 0#u8 s.cx.global_flags = ok s.flags

/-- An executable rewrites a general-dynamic access to a variable of a library, so that it loads the offset from the thread pointer. The scan
asks for that slot and is done with the relocation of the call too. -/
theorem call_slot (l : Loaded m s g) (reads : Reads s) (y : bald_elf_abi.Rela) (text : X86Section) (out d : Demands) (site : bald_input_types.SectionRelocationId)
    (library : s.cx.shared = false) (wide : s.cx.obj.elf32 = false) (inside : (row s.rela).offset ≤ text.bytes.val.length)
    (room : text.bytes.val.length + 32 ≤ Std.Usize.max) (space : d.got.val.length < Std.Usize.max)
    (type_ : s.rtype.val = 19) (same : Call (nats text.bytes) s.cx.obj (row s.rela) (row y)) {n : Std.Usize}
    (need : full_need s g text out site = ok (.Ok n,d)) :
    ∃ v, v.val = d.got.val ++ [.TpOff (.Global g)] ∧ scan_tls_call s.cx s.rela text (some y) out site = ok (.Ok 1#usize,{d with got := v}) := by
  obtain ⟨v,push,isv⟩ := Straight.result (alloc.vec.Vec.push_spec d.got (GotEntry.TpOff (.Global g)) (by scalar_tac))
  refine ⟨v,by simpa using isv,?_⟩
  obtain ⟨u,ru,si⟩ := reads.symbol
  obtain ⟨form,c,access,at_,code_,addend,named⟩ := same
  obtain ⟨t',rt',vt⟩ := code s.rela
  have kind : (row s.rela).code = 19 := by
    have e : s.rtype = t' := by rw [reads.type_] at rt'; simpa using rt'
    rw [← vt,← e]; exact type_
  have is : gd (nats text.bytes) (row s.rela).offset = some (form,c) := by
    rcases access with h | h
    · exact h.2
    · rw [kind] at h; exact absurd h.1 (by decide)
  have gdn : bald_elf_types.R_X86_64_TLSGD = 19#u32 := by simp [bald_elf_types.R_X86_64_TLSGD]
  have ldn : bald_elf_types.R_X86_64_TLSLD = 20#u32 := by simp [bald_elf_types.R_X86_64_TLSLD]
  have t : s.rtype = 19#u32 := UScalar.eq_of_val_eq type_
  have whole : ({ cx := s.cx, rela := s.rela, rtype := 19#u32, si := s.si, gidx := s.gidx, flags := s.flags } : Full) = s := by rw [← t]
  have pushed : (do
      let gt ← Full.got_target s
      let v ← alloc.vec.Vec.push d.got (GotEntry.TpOff gt)
      ok (core.result.Result.Ok 1#usize,{d with got := v}) : Result (core.result.Result Std.Usize anyhow.Error × Demands)) =
        ok (.Ok 1#usize,{d with got := v}) := by simp only [l.target,push,bind_ok,bind_tc_ok]
  have form_ := tlsgd_exact text.bytes s.rela.r_offset inside room
  rw [show s.rela.r_offset.val = (row s.rela).offset from rfl,is] at form_
  have valid (i : Std.U64) (large indirect : Bool) (di : c.delta = i.val) (cs : c.codes = callees large indirect)
      (ad : c.addend = if large then 0 else 2^64-4) :=
    resolved s.cx.obj s.rela y i large indirect (by rw [← cs]; exact code_) (by rw [← di]; exact at_) (by rw [← ad]; exact addend) named
  unfold scan_tls_call
  simp only [ru,si,reads.global,reads.type_,reads.flags,t,bind_ok,bind_tc_ok,lift,whole,l.bound,need,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,gdn,ldn,ite_true,form_,Option.map_some,wide,Full.shared,library,
    core.option.Option.is_some,Option.isSome_some,Bool.false_eq_true,ite_false]
  have picks : c = largeCallee ∨ c = ⟨8,[2,4],2^64-4⟩ ∧ (after (nats text.bytes) (row s.rela).offset 15).take 4 = [0x66,0x66,0x48,0xe8] ∨
      c = ⟨8,[9,41],2^64-4⟩ ∧ (after (nats text.bytes) (row s.rela).offset 15).take 4 = [0x66,0x48,0xff,0x15] := by
    rcases Option.or_eq_some_iff.mp (Option.filter_eq_some_iff.mp is).1 with h | h
    · exact gd_callee h
    · exact gd_callee h.2
  obtain ⟨off,cast,at'⟩ := offset_exact text.bytes s.rela.r_offset inside
  obtain ⟨p7,r7,w7,v7⟩ := Straight.plusSize off 7#usize (by
    change off.val + 7 ≤ _
    have : off.val ≤ text.bytes.val.length := by rw [at']; exact inside
    omega)
  have place : p7.val = (row s.rela).offset + 7 := by rw [v7,at']; rfl
  rcases picks with rfl | ⟨rfl,seq⟩ | ⟨rfl,seq⟩
  · have v := valid 6#u64 true false rfl rfl rfl
    simp only [gdKind,ite_true,bind_ok,bind_tc_ok,core.option.Option.is_some_and]
    first | refine (Straight.pass (Straight.holds _ (by decide)) _).trans ?_ | skip
    refine (Straight.pass v _).trans ?_
    (try simp only [ite_true]); exact pushed
  · have v := valid 8#u64 false false rfl rfl rfl
    obtain ⟨long,last⟩ := seventh _ _ _ _ _ _ seq
    obtain ⟨b,rb,vb⟩ := Scan.Forms.single text.bytes p7 (by omega)
    rw [place,last] at vb
    have : b = 0xe8#u8 := UScalar.eq_of_val_eq vb
    subst this
    simp only [gdKind,largeCallee,Callee.mk.injEq,Nat.reduceEqDiff,false_and,ite_false,lift,bind_ok,bind_tc_ok,cast,r7,w7,rb]
    first | refine (Straight.pass (Straight.holds _ (by decide)) _).trans ?_ | skip
    have plain : (do
        let b : Bool ← (match (0xe8#u8 : Std.U8) with | 21#uscalar => ok true | _ => ok false)
        ok (d,8#u64,false,b) : Result (Demands × Std.U64 × Bool × Bool)) = ok (d,8#u64,false,false) := Straight.pass (x := false) rfl _
    refine (Straight.pass plain _).trans ?_
    refine (Straight.pass v _).trans ?_
    (try simp only [ite_true]); exact pushed
  · have v := valid 8#u64 false true rfl rfl rfl
    obtain ⟨long,last⟩ := seventh _ _ _ _ _ _ seq
    obtain ⟨b,rb,vb⟩ := Scan.Forms.single text.bytes p7 (by omega)
    rw [place,last] at vb
    have : b = 0x15#u8 := UScalar.eq_of_val_eq vb
    subst this
    simp only [gdKind,largeCallee,Callee.mk.injEq,Nat.reduceEqDiff,false_and,ite_false,lift,bind_ok,bind_tc_ok,cast,r7,w7,rb]
    first | refine (Straight.pass (Straight.holds _ (by decide)) _).trans ?_ | skip
    have through : (do
        let b : Bool ← (match (0x15#u8 : Std.U8) with | 21#uscalar => ok true | _ => ok false)
        ok (d,8#u64,false,b) : Result (Demands × Std.U64 × Bool × Bool)) = ok (d,8#u64,false,true) := Straight.pass (x := true) rfl _
    refine (Straight.pass through _).trans ?_
    refine (Straight.pass v _).trans ?_
    (try simp only [ite_true]); exact pushed

/-- `s` is what the scan reads about the symbol of the relocation at `z`. -/
structure Site_ (z : bald_reloc_scan_loop.Site) (s : Full) : Prop extends Reads s where
  file : s.cx = z.cx
  row : s.rela = z.rela

/-- One relocation of a type with a slot: it takes the full path, except for a call that an executable rewrites. -/
theorem site_full {z : bald_reloc_scan_loop.Site} (at_ : Site_ z s) (own : m.options.initial_exec = none) (c : Std.U8) (class_ : c &&& 12#u8 ≠ 0#u8)
    (call : kind c &&& bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_MASK ≠ bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_PLTCALL)
    (type_ : s.rtype.val ∈ (kept ++ relaxed) ++ offsets ++ 19 :: 20 :: descriptors)
    (small : z.shndx.val < 2^32 ∧ z.index.val < 2^32) (text : X86Section) (a : Demands) :
    ∃ id, (s.cx.shared = true ∨ s.rtype.val ∉ [19,20] → X86.site m c z text a = X86.full m s text a id) ∧
      (s.cx.shared = false → s.rtype.val ∈ [19,20] → ∀ i, z.index + 1#usize = ok i → Std.Usize.wrapping_add z.index 1#usize = i →
        X86.site m c z text a = do
          let o ← bald_reloc_records.Relocations.get z.relas i
          let o1 ← core.option.Option.as_ref o
          scan_tls_call s.cx s.rela text o1 a id) := by
  obtain ⟨u,ru,si⟩ := at_.symbol
  have no (n : Std.U32) (h : n.val ∉ (kept ++ relaxed) ++ offsets ++ 19 :: 20 :: descriptors) : s.rtype ≠ n := fun e => h (e ▸ type_)
  have rtype : bald_reloc_scan_loop.Site.rtype z = ok s.rtype := by rw [bald_reloc_scan_loop.Site.rtype,← at_.row]; exact at_.type_
  have si_ : bald_reloc_scan_loop.Site.si z = ok s.si := by
    simp only [bald_reloc_scan_loop.Site.si,← at_.row,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok,si]
  have gidx : bald_reloc_scan_loop.Site.gidx z = ok s.gidx := by
    simp only [bald_reloc_scan_loop.Site.gidx,si_,bind_ok,bind_tc_ok,← at_.file]
    exact at_.global
  have flags_ : bald_reloc_scan_loop.Site.flags z = ok s.flags := by
    simp only [bald_reloc_scan_loop.Site.flags,gidx,bind_ok,bind_tc_ok,← at_.file]
    exact at_.flags
  have shared : bald_reloc_scan_loop.Site.shared z = ok s.cx.shared := by simp only [bald_reloc_scan_loop.Site.shared,at_.file]
  have weak : weak_without_plt z text = ok false := by
    unfold weak_without_plt
    simp only [shared,rtype,bind_ok,bind_tc_ok]
    repeat' split
    all_goals first
      | rfl
      | (rename_i h; exact absurd h (no _ (by decide)))
      | simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  obtain ⟨id,rid⟩ := site_id z.shndx z.index small.1 small.2
  have rewrites : X86.rewrites_call m z = ok (!s.cx.shared && decide (s.rtype.val ∈ [19,20])) := by
    unfold X86.rewrites_call
    simp only [shared,rtype,own,core.option.Option.is_some_and,bind_ok,bind_tc_ok]
    cases s.cx.shared
    · simp only [Bool.false_eq_true,ite_false,Bool.not_false,Bool.true_and]
      split
      · rename_i h; rw [h]; rfl
      · rename_i h; rw [h]; rfl
      · rename_i x y
        have x : ¬s.rtype.val = 19 := fun e => x (UScalar.eq_of_val_eq e)
        have y : ¬s.rtype.val = 20 := fun e => y (UScalar.eq_of_val_eq e)
        simp [x,y]
    · simp
  have built : bald_reloc_scan_x86_64.full_site z = ok s := by
    simp only [bald_reloc_scan_x86_64.full_site,rtype,si_,gidx,flags_,bind_ok,bind_tc_ok,← at_.file,← at_.row]
  refine ⟨id,fun other => ?_,fun lib two i ri wi => ?_⟩
  · have off : (!s.cx.shared && decide (s.rtype.val ∈ [19,20])) = false := by
      rcases other with h | h
      · rw [h]; rfl
      · rw [decide_eq_false h,Bool.and_false]
    unfold X86.site
    simp only [(kind_exact c).1,(kind_exact c).2,lift,call,weak,shift.1,shift.2,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,
      show (8#u8 ||| 4#u8 : Std.U8) = 12#u8 from by decide,class_,rid,rewrites,off,built]
  · have on : (!s.cx.shared && decide (s.rtype.val ∈ [19,20])) = true := by rw [lib,decide_eq_true two]; rfl
    rw [at_.file] at on
    unfold X86.site
    simp only [(kind_exact c).1,(kind_exact c).2,lift,call,weak,shift.1,shift.2,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true,
      show (8#u8 ||| 4#u8 : Std.U8) = 12#u8 from by decide,class_,rid,rewrites,on,ri,wi,at_.file,at_.row]

/-- So a reference through the GOT to a symbol that the loader binds notes the use of the symbol and the slot with its address. -/
theorem site_address {z : bald_reloc_scan_loop.Site} (at_ : Site_ z s) (l : Loaded m s g) (c : Std.U8) (class_ : c &&& 12#u8 ≠ 0#u8)
    (call : kind c &&& bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_MASK ≠ bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_PLTCALL)
    (type_ : s.rtype.val ∈ kept ++ relaxed) (small : z.shndx.val < 2^32 ∧ z.index.val < 2^32) (text : X86Section) (a d : Demands) {n : Std.Usize}
    (need : ∀ id, full_need s g text a id = ok (.Ok n,d)) (space : d.got.val.length < Std.Usize.max) :
    ∃ v, v.val = d.got.val ++ [.Addr (.Global g)] ∧
      X86.site m c z text a = ok (.Ok 0#usize,{d with got := v, relaxable_got := d.relaxable_got || decide (s.rtype.val ∈ relaxed)}) := by
  have wider : s.rtype.val ∈ (kept ++ relaxed) ++ offsets ++ 19 :: 20 :: descriptors := List.mem_append_left _ (List.mem_append_left _ type_)
  obtain ⟨id,run,_⟩ := site_full at_ l.own c class_ call wider small text a
  obtain ⟨v,is,slot⟩ := address_slot l text d space type_
  refine ⟨v,is,?_⟩
  have away : s.rtype.val ∉ [19,20] := by
    have : ∀ n ∈ kept ++ relaxed, n ∉ [19,20] := by decide
    exact this _ type_
  rw [run (.inr away),(full_slot l text a id wider).2 n d (need id),slot]

#print axioms full_slot
#print axioms call_slot
#print axioms site_full
#print axioms site_address
end Scan.Slots
