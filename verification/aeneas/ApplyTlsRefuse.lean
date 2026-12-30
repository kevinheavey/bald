import ApplyTlsWritten
import ApplyTlsSlot
import ApplyDecide

/-! A distance or an offset that doesn't fit into 32 bits stops the link, also where the instruction uses the GOT or belongs to an access to a thread-local variable. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
open LinkReference.TlsLower
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ]
variable {s : Slice Std.U8} {i : ApplyInput (σ := σ)} {x g : Int}

theorem put_refused (speaks : Speaks σ) (s : Slice Std.U8) (i : ApplyInput (σ := σ)) {v : Std.I64} (h : Is v x) (far : ¬Small 32 (SystemLink.reduce .signed x)) (what : Str) : ∃ e, tls.put_i32 false s i v what = ok (.Err e,s) := by
  rw [← h.val] at far
  obtain ⟨e,tells⟩ := reported speaks i what
  exact ⟨e,by stops [tls.put_i32,check_i32,far,tells]⟩

/-- A use of the GOT that keeps its word. -/
theorem got_refused (speaks : Speaks σ) {slot : Std.U64} {target : bald_input_types.InputSymbolId} (known : Named i target) (has : bald_output_apply_routing.got_addr_offset i.obj i.resolution i.layout target = ok (.Ok slot))
    (kept : Relaxed s i false s) (v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add (UScalar.hcast .I64 (core.num.U64.wrapping_add i.layout.got_addr slot)) i.addend) i.place) x)
    (far : ¬Small 32 (SystemLink.reduce .signed x)) : Refused (got.apply false s i .GotPcRelative) := by
  obtain ⟨_,_,file,sym,new⟩ := known
  obtain ⟨_,_,_,a,b,c,d⟩ := kept
  rw [← v.val] at far
  obtain ⟨e,tells⟩ := reported speaks i (toStr "GOT out of range")
  exact ⟨e,s,by stops [got.apply,file,sym,new,a,picked,b,c,d,has,sap,check_i32,far,tells,uncurry]⟩

/-! ## Accesses that keep their word -/

theorem index_refused (speaks : Speaks σ) (entry : Holds i .Index g) (shared : i.layout.shared = true) (exec : tls.shared_initial_exec i = ok false)
    (far : ¬Small 32 (SystemLink.reduce .signed (g+i.addend.val-i.place.val))) : Refused (tls.apply false s i .GeneralDynamic) := by
  obtain ⟨w,found,is⟩ := entry
  obtain ⟨e,put⟩ := put_refused speaks s i (relative (a := i.addend) (p := i.place) is) far (toStr "GOT out of range")
  exact ⟨e,s,by stops [tls.apply,tls.apply_general_dynamic,shared,exec,found,put,uncurry]⟩

theorem module_refused (speaks : Speaks σ) {o : Std.U64} (shared : i.layout.shared = true) (found : bald_got_types.GotTable.offset_of i.layout.got .TlsLdIndex = ok (.Ok o))
    (small : i.layout.got_addr.val+o.val < 2^64) (at_ : i.layout.got_addr.val+o.val = g) (far : ¬Small 32 (SystemLink.reduce .signed (g+i.addend.val-i.place.val))) : Refused (tls.apply false s i .LocalDynamic) := by
  obtain ⟨w,add,add_w,is⟩ := Straight.plus64 i.layout.got_addr o (by scalar_tac)
  have here : Is (UScalar.hcast .I64 w) g := (Is.unsigned w).eq (by omega)
  obtain ⟨e,put⟩ := put_refused speaks s i ((here.add (Is.self i.addend)).sub (Is.self i.place)) far (toStr "GOT out of range")
  exact ⟨e,s,by stops [tls.apply,tls.apply_local_dynamic,shared,found,add,add_w,put,uncurry]⟩

theorem address_refused (speaks : Speaks σ) (entry : Holds i .Descriptor g) (shared : i.layout.shared = true) (exec : tls.shared_initial_exec i = ok false)
    (far : ¬Small 32 (SystemLink.reduce .signed (g+i.addend.val-i.place.val))) : Refused (tls.apply false s i .Descriptor) := by
  obtain ⟨w,found,is⟩ := entry
  obtain ⟨e,put⟩ := put_refused speaks s i (relative (a := i.addend) (p := i.place) is) far (toStr "GOT out of range")
  exact ⟨e,s,by stops [tls.apply,tls.apply_descriptor,shared,exec,found,put,uncurry]⟩

theorem offset_refused (speaks : Speaks σ) (entry : Holds i .TpOff g) (kept : i.layout.shared = true ∨ i.layout.shared = false ∧ tls.imported i = ok true) (back : i.addend = (-4)#i64)
    (far : ¬Small 32 (SystemLink.reduce .signed (g+i.addend.val-i.place.val))) : Refused (tls.apply false s i .GotTpOffset) := by
  obtain ⟨w,found,is⟩ := entry
  obtain ⟨e,put⟩ := put_refused speaks s i (relative (a := i.addend) (p := i.place) is) far (toStr "GOT out of range")
  have same : ((-4)#i64 != (-4)#i64) = false := by decide
  rw [back] at put
  refine ⟨e,s,?_⟩
  rcases kept with shared | ⟨static,bound⟩
  · stops [tls.apply,tls.apply_got_tp_offset,shared,back,same,found,put,uncurry]
  · stops [tls.apply,tls.apply_got_tp_offset,static,bound,back,same,found,put,uncurry]

/-- An offset in the block. -/
theorem block_refused (speaks : Speaks σ) {v : Std.I64} (found : tls.dtp_offset i = ok v) (h : Is v x) (far : ¬Small 32 (SystemLink.reduce .signed x)) : Refused (tls.apply false s i (.Offset .Dtp32)) := by
  obtain ⟨e,put⟩ := put_refused speaks s i h far (toStr "DTP offset out of range")
  exact ⟨e,s,by stops [tls.apply,tls.apply_offset,found,put,uncurry]⟩

/-! ## Accesses that Bald makes cheaper -/

theorem initial_refused (speaks : Speaks σ) {v : Std.I64} (static : i.layout.shared = false) (bound : tls.imported i = ok false) (value : tls.local_offset i = ok v) (is : Is v x) (far : ¬Small 32 (SystemLink.reduce .signed x)) {f : Form}
    (back : i.addend = (-4)#i64) (code : i.rtype.val = 22 ∨ i.rtype.val = 44 ∨ i.rtype.val = 50) (form : formOf i.rtype.val i.src.val i.rela.r_offset.val = some f) (fresh : Fresh s i f.back)
    (after : i.rela.r_offset.val+4 ≤ i.src.val.length) (room : i.off.val+4 ≤ s.val.length) (start : f.back ≤ i.off.val) : Refused (tls.apply false s i .GotTpOffset) := by
  obtain ⟨u,run,_⟩ := rewritten s i back code form fresh after room start
  obtain ⟨e,put⟩ := put_refused speaks u i is far (toStr "TP offset out of range")
  exact ⟨e,u,by stops [tls.apply,tls.apply_got_tp_offset,static,bound,run,value,put,uncurry]⟩

theorem descriptor_refused (speaks : Speaks σ) {v : Std.I64} (static : i.layout.shared = false) (bound : tls.imported i = ok false) (wide : i.obj.elf32 = false) (value : tls.local_offset i = ok v) (is : Is v x)
    (far : ¬Small 32 (SystemLink.reduce .signed x)) {f : Form} (exec : tls.shared_initial_exec i = ok false) (code : i.rtype.val = 34 ∨ i.rtype.val = 45)
    (form : formOf i.rtype.val i.src.val i.rela.r_offset.val = some f) (fresh : Fresh s i f.back)
    (after : i.rela.r_offset.val+4 ≤ i.src.val.length) (room : i.off.val+4 ≤ s.val.length) (start : f.back ≤ i.off.val) : Refused (tls.apply false s i .Descriptor) := by
  obtain ⟨u,_,bad,_⟩ := descriptor_put false s i (x := x) static bound wide value exec code form fresh after room start
  obtain ⟨what,run⟩ := bad (fun what => Classical.choose (put_refused speaks u i is far what)) u fun what => Classical.choose_spec (put_refused speaks u i is far what)
  exact ⟨_,u,run⟩

/-- An access that takes the offset from a word of the GOT. -/
theorem descriptor_slot_refused (speaks : Speaks σ) (through : Slotwise i) (entry : Holds i .RelaxedTpOff g)
    (scan : bald_reloc_scan.tlsdesc_relaxable i.src i.rela.r_offset (i.rtype = bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC) i.obj.elf32 = ok true)
    (start : 2 ≤ i.off.val) (room : i.off.val+4 ≤ s.val.length) (far : ¬Small 32 (SystemLink.reduce .signed (g-4-i.place.val))) : Refused (tls.apply false s i .Descriptor) := by
  obtain ⟨w,found,w_is⟩ := entry
  have v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_sub w 4#i64) i.place) (g-4-i.place.val) := (w_is.sub (Is.self 4#i64)).sub (Is.self i.place)
  obtain ⟨b,sub2,sub2_w,b_is⟩ := Straight.minusSize i.off 2#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at b_is
  obtain ⟨old,back,cut,_,set⟩ := index_mut s b (by omega)
  obtain ⟨e,put⟩ := put_refused speaks (back 139#u8) i v far (toStr "GOT TP offset out of range")
  refine ⟨e,back 139#u8,?_⟩
  rcases through with ⟨static,exec,bound⟩ | ⟨exec,b,bound⟩
  · stops [tls.apply,tls.apply_descriptor,static,bound,exec,scan,sub2,sub2_w,cut,found,put,uncurry]
  · cases sh : i.layout.shared <;> cases b <;> stops [tls.apply,tls.apply_descriptor,sh,bound,exec,scan,sub2,sub2_w,cut,found,put,uncurry]

theorem general_refused (speaks : Speaks σ) {v : Std.I64} (static : i.layout.shared = false) (bound : tls.imported i = ok false) (wide : i.obj.elf32 = false) (value : tls.local_offset i = ok v) (is : Is v x)
    (far : ¬Small 32 (SystemLink.reduce .signed x)) {f : Form} {c : Callee} (exec : tls.shared_initial_exec i = ok false)
    (form : (gdForm (ahead i.src.val i.rela.r_offset.val 4) (next i.src.val (i.rela.r_offset.val+4) 15)).or (gdForm (ahead i.src.val i.rela.r_offset.val 3) (next i.src.val (i.rela.r_offset.val+4) 15)) = some (f,c))
    (inside : i.rela.r_offset.val+12 ≤ i.src.val.length) (room : i.off.val+f.code.length ≤ s.val.length+f.back) (start : f.back ≤ i.off.val) : Refused (tls.apply false s i .GeneralDynamic) := by
  rw [← is.val] at far
  obtain ⟨e,tells⟩ := reported speaks i (toStr "TP offset out of range")
  rcases gd_form i.src i.rela.r_offset form inside with ⟨run,rfl,_⟩ | ⟨run,rfl,_⟩
  · change i.off.val+16 ≤ s.val.length+4 at room
    obtain ⟨t,_,_,write,_⟩ := gd_small s i.off false start (by omega) (IScalar.hcast .U32 v) is.word32
    have sum : 8#i64 + 4#i64 = ok 12#i64 := rfl
    have sum_w : Std.I64.wrapping_add 8#i64 4#i64 = 12#i64 := rfl
    exact ⟨e,t,by stops [tls.apply,tls.apply_general_dynamic,static,bound,wide,exec,run,write,sum,sum_w,tls.relaxed_offset,value,check_i32,far,tells,uncurry,Bool.and_false]⟩
  · change i.off.val+22 ≤ s.val.length+3 at room
    obtain ⟨t,_,_,write,_⟩ := gd_large s i.off false start (by omega) (IScalar.hcast .U32 v) is.word32
    have sum : 9#i64 + 4#i64 = ok 13#i64 := rfl
    have sum_w : Std.I64.wrapping_add 9#i64 4#i64 = 13#i64 := rfl
    exact ⟨e,t,by stops [tls.apply,tls.apply_general_dynamic,static,bound,wide,exec,run,write,sum,sum_w,tls.relaxed_offset,value,check_i32,far,tells,uncurry,Bool.and_false]⟩

/-- The same, if the offset comes from the GOT: the new field is 8 or 9 bytes further, and counts from its own end. -/
theorem general_slot_refused (speaks : Speaks σ) (through : Slotwise i) (entry : Holds i .RelaxedTpOff g) (wide : i.obj.elf32 = false) {f : Form} {c : Callee}
    (form : (gdForm (ahead i.src.val i.rela.r_offset.val 4) (next i.src.val (i.rela.r_offset.val+4) 15)).or (gdForm (ahead i.src.val i.rela.r_offset.val 3) (next i.src.val (i.rela.r_offset.val+4) 15)) = some (f,c))
    (inside : i.rela.r_offset.val+12 ≤ i.src.val.length) (room : i.off.val+f.code.length ≤ s.val.length+f.back) (start : f.back ≤ i.off.val)
    (far : ¬Small 32 (SystemLink.reduce .signed (g-i.place.val-(16-f.back : Int)))) : Refused (tls.apply false s i .GeneralDynamic) := by
  obtain ⟨w,found,w_is⟩ := entry
  rcases gd_form i.src i.rela.r_offset form inside with ⟨run,rfl,_⟩ | ⟨run,rfl,_⟩
  · change i.off.val+16 ≤ s.val.length+4 at room
    obtain ⟨e,tells⟩ := reported speaks i (toStr "GOT TP offset out of range")
    have v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_sub w i.place) 12#i64) (g-i.place.val-12) := (w_is.sub (Is.self i.place)).sub (Is.self 12#i64)
    change ¬Small 32 (SystemLink.reduce .signed (g-i.place.val-12)) at far
    rw [← v.val] at far
    obtain ⟨t,_,_,write,_⟩ := gd_small s i.off true start (by omega) _ v.word32
    have sum : 8#i64 + 4#i64 = ok 12#i64 := rfl
    have sum_w : Std.I64.wrapping_add 8#i64 4#i64 = 12#i64 := rfl
    refine ⟨e,t,?_⟩
    rcases through with ⟨static,exec,bound⟩ | ⟨exec,b,bound⟩
    · stops [tls.apply,tls.apply_general_dynamic,static,bound,wide,exec,run,write,sum,sum_w,tls.relaxed_offset,found,check_i32,far,tells,uncurry]
    · cases sh : i.layout.shared <;> cases b <;> stops [tls.apply,tls.apply_general_dynamic,sh,bound,wide,exec,run,write,sum,sum_w,tls.relaxed_offset,found,check_i32,far,tells,uncurry]
  · change i.off.val+22 ≤ s.val.length+3 at room
    obtain ⟨e,tells⟩ := reported speaks i (toStr "TP offset out of range")
    have v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_sub w i.place) 13#i64) (g-i.place.val-13) := (w_is.sub (Is.self i.place)).sub (Is.self 13#i64)
    change ¬Small 32 (SystemLink.reduce .signed (g-i.place.val-13)) at far
    rw [← v.val] at far
    obtain ⟨t,_,_,write,_⟩ := gd_large s i.off true start (by omega) _ v.word32
    have sum : 9#i64 + 4#i64 = ok 13#i64 := rfl
    have sum_w : Std.I64.wrapping_add 9#i64 4#i64 = 13#i64 := rfl
    refine ⟨e,t,?_⟩
    rcases through with ⟨static,exec,bound⟩ | ⟨exec,b,bound⟩
    · stops [tls.apply,tls.apply_general_dynamic,static,bound,wide,exec,run,write,sum,sum_w,tls.relaxed_offset,found,check_i32,far,tells,uncurry]
    · cases sh : i.layout.shared <;> cases b <;> stops [tls.apply,tls.apply_general_dynamic,sh,bound,wide,exec,run,write,sum,sum_w,tls.relaxed_offset,found,check_i32,far,tells,uncurry]

#print axioms put_refused
end Apply
