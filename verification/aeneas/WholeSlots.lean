import WholeSection
import ParseRun
import ApplyImage
import SectionRecords

/-! What `Steps.Held` says about words of the GOT follows from Bald's own table: if each entry holds what its key asks for (`Served`), then so does the word that a relocation uses. `Spots.Filled` says the same in
the words of the claim, and `GotFilled` proves it for the words that Bald writes. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
namespace Steps
open SystemLink SystemLink.Meaning
variable {σ : Type} [Foreign σ] [ForeignCalls σ]
variable {S : Section (σ := σ)}

/-- The word at offset `o` of the GOT. -/
def spot (S : Section (σ := σ)) (o : Std.U64) : Nat := (core.num.U64.wrapping_add S.layout.got_addr o).val

/-- Symbol `n` of the file names global `g`. -/
def Globally (S : Section (σ := σ)) (n : Std.U32) (g : bald_input_types.GlobalId) : Prop := S.obj.first_global.val ≤ n.val ∧
  ∃ s, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice bald_input_types.GlobalId)) S.resolution.file_globals (UScalar.cast .Usize S.job.section.file) = ok s ∧
    Slice.index_usize s (Std.Usize.wrapping_sub (UScalar.cast .Usize n) S.obj.first_global) = ok g

/-- Bald's table has entry `e` at offset `o`. -/
def Listed (S : Section (σ := σ)) (e : bald_got_key.GotEntry) (o : Std.U64) : Prop := bald_got_types.GotTable.offset_of S.layout.got e = ok (.Ok o)

/-- **Each entry of Bald's table does what it is for**, where `key` is the claim's name of a symbol. `file` is the claim's number of the file. -/
structure Served (S : Section (σ := σ)) (c : Case) (file : Nat) (key : bald_got_key.GotTarget → Key) : Prop where
  globals : ∀ n g, Globally S n g → key (.Global g) = c.link.key file n.val
  locals : ∀ n, n.val < S.obj.first_global.val → key (.Local S.job.section.file n) = c.link.key file n.val
  address : ∀ t o, Listed S (.Addr t) o → Stages.Spots.holds c .address (key t) (spot S o) = true
  /-- Bald also has the offsets for the addresses of global symbols in a list of their own. -/
  cached : ∀ g o, bald_got_types.GotTable.global_addr_offset S.layout.got g S.layout.got_addr_off_global = ok (some o) → Stages.Spots.holds c .address (key (.Global g)) (spot S o) = true
  /-- The words for the addresses of indirect functions. -/
  indirect : ∀ n a, bald_output_apply_routing.ifunc_address_slot S.obj S.resolution S.layout ⟨S.job.section.file,n⟩ = ok (.Ok (some a)) → Stages.Spots.holds c .address (c.link.key file n.val) a.val = true
  offset : ∀ t o, Listed S (.TpOff t) o → Stages.Spots.holds c .threadOffset (key t) (spot S o) = true
  general : ∀ t o, Listed S (.TlsIndex t) o → Stages.Spots.holds c .general (key t) (spot S o) = true
  module : ∀ o, Listed S .TlsLdIndex o → ∀ k, Stages.Spots.holds c .module k (spot S o) = true
  descriptor : ∀ t o, Listed S (.TlsDesc t) o → Stages.Spots.holds c .descriptor (key t) (spot S o) = true
  /-- The descriptor of the whole block has the start of the block. -/
  whole : ∀ t o, Listed S (.TlsDesc t) o → c.label (key t) = Case.moduleBase → ∀ e, c.view.sites[spot S o]? = some e → e.row = 0 ∧ e.addend = 0

section
variable {c : Case} {file : Nat} {key : bald_got_key.GotTarget → Key}

/-- Bald's target for a symbol is the claim's. -/
theorem Served.target (h : Served S c file key) {n : Std.U32} {t} (run : bald_reloc.got_target S.obj S.resolution ⟨S.job.section.file,n⟩ = ok (.Ok t)) : key t = c.link.key file n.val := by
  simp only [bald_reloc.got_target,bald_input_types.SymbolId.index,bald_input_types.FileId.index,bind_ok,bind_tc_ok] at run
  split at run
  · iterate 6 obtain ⟨_,_,run⟩ := ParseRun.bind_ok.mp run
    simp at run
  · obtain ⟨o,which,run⟩ := ParseRun.bind_ok.mp run
    obtain ⟨g,found,run⟩ := ParseRun.bind_ok.mp run
    cases ParseRun.same run
    split at which
    · rename_i late
      obtain ⟨s,one,which⟩ := ParseRun.bind_ok.mp which
      simp only [lift,bind_ok,bind_tc_ok] at which
      obtain ⟨g,two,which⟩ := ParseRun.bind_ok.mp which
      cases ParseRun.same which
      cases ParseRun.same found
      refine h.globals n g ⟨?_,s,one,two⟩
      have := (UScalar.le_equiv _ _).mp late
      rwa [Apply.number] at this
    · rename_i early
      cases ParseRun.same which
      cases ParseRun.same found
      refine h.locals n ?_
      by_contra no
      exact early ((UScalar.le_equiv _ _).mpr (by rw [Apply.number]; omega))

/-- The entry of the table for an access to a thread-local variable. -/
def entry_of : tls.TlsSlot → bald_got_key.GotTarget → bald_got_key.GotEntry
  | .Index, t => .TlsIndex t
  | .Descriptor, t => .TlsDesc t
  | .TpOff, t => .TpOff t
  | .RelaxedTpOff, t => .TpOff t

theorem entry_found (gnu : S.layout.lld = false) {r t k v b} {n : Std.U32} (sym : bald_elf_abi.Rela.sym r = ok n) {x : tls.TlsSlot} {w : Std.I64} (run : tls.tls_entry (Apply.input S r t n k v b) x = ok (.Ok w)) :
    ∃ g o, bald_reloc.got_target S.obj S.resolution ⟨S.job.section.file,n⟩ = ok (.Ok g) ∧ Listed S (entry_of x g) o ∧ w = UScalar.hcast .I64 (core.num.U64.wrapping_add S.layout.got_addr o) := by
  simp only [tls.tls_entry,Apply.input,sym,gnu,bald_input_types.InputSectionId.impl.file,bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,tls.tls_bias,lift,bind_ok,bind_tc_ok,
    ite_false,Bool.false_eq_true] at run
  obtain ⟨z,found,run⟩ := ParseRun.bind_ok.mp run
  cases z with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok] at run
    exact (ParseRun.residual run).elim
  | Ok g =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok] at run
    have plus (z : Std.U64) : U64.wrapping_add_signed z 0#i64 = z := by
      have same := UScalar.wrapping_add_signed_bv_eq z (0#i64 : Std.I64)
      exact (UScalar.eq_equiv_bv_eq _ _).mpr (same.trans (by simp))
    cases x <;> simp only [uncurry,bind_ok,bind_tc_ok] at run <;> obtain ⟨z,listed,run⟩ := ParseRun.bind_ok.mp run <;> (
      cases z with
      | Err e =>
        simp only [bind_ok,bind_tc_ok] at run
        exact (ParseRun.residual run).elim
      | Ok o =>
        simp only [bind_ok,bind_tc_ok,plus] at run
        cases core.result.Result.Ok.inj (ParseRun.same run)
        exact ⟨g,o,found,listed,rfl⟩)

omit [ForeignCalls σ] in
/-- An address in the lookup is the one of the word. -/
theorem spot_is {o : Std.U64} {a : Nat} (small : a < 2^64) (at_ : Apply.At (UScalar.hcast .I64 (core.num.U64.wrapping_add S.layout.got_addr o)) a) : a = spot S o := by
  have one := (Apply.Is.unsigned (core.num.U64.wrapping_add S.layout.got_addr o)).symm.trans (show _ = BitVec.ofInt 64 (a : Int) from at_)
  have lt := (core.num.U64.wrapping_add S.layout.got_addr o).hBounds
  have := congrArg BitVec.toNat one
  simp only [BitVec.toNat_ofInt] at this
  unfold spot
  simp only [UScalarTy.numBits] at lt
  omega

omit [ForeignCalls σ] in
/-- The number of a record's symbol. -/
theorem sym_of (S : Section (σ := σ)) {r : bald_elf_abi.Rela} {n : Std.U32} (num : (row r).symbol = n.val) : bald_elf_abi.Rela.sym r = ok n := by
  have low : r.r_info.val % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
  have num : r.r_info.val/2^32 = n.val := num
  obtain ⟨t,is⟩ : ∃ t : Std.U32, t.val = r.r_info.val % 2^32 := ⟨Std.U32.ofNatCore _ low,by simp⟩
  exact (record_of (S := {S with base := 0#usize}) rfl (r := {r with r_offset := 0#u64}) (t := t) (n := n) (k := 0#usize) (by rw [is]; change r.r_info.val = 2^32*n.val+_; omega) (by simp)).symbol

/-- **`Held.threads`**: the offsets of variables from the thread pointer. -/
theorem Served.threads (h : Served S c file key) (gnu : S.layout.lld = false) (n : Std.U32) (a : Nat) (word : ThreadWord S n a) : Stages.Spots.holds c .threadOffset (c.link.key file n.val) a = true := by
  obtain ⟨small,r,t,k,v,b,x,num,which,_,w,run,at_⟩ := word
  obtain ⟨g,o,target,listed,rfl⟩ := entry_found gnu (sym_of S num) run
  have := h.offset g o (by rcases which with rfl | rfl <;> exact listed)
  rw [h.target target,← spot_is small at_] at this
  exact this

/-- **`Held.filled`**: the other words for thread-local variables, in a library. -/
theorem Served.filled (h : Served S c file key) (gnu : S.layout.lld = false) (r : bald_elf_abi.Rela) (slot : Slot) (a : Nat) (stayed : Stayed S r slot a) (kind : [19,20,34,45].contains (row r).code = true) :
    Stages.Spots.holds c slot (c.link.key file (row r).symbol) a = true ∧
      (slot = .descriptor → c.label (c.link.key file (row r).symbol) = Case.moduleBase → ∀ e, c.view.sites[a]? = some e → e.row = 0 ∧ e.addend = 0) := by
  obtain ⟨small,_,t,n,k,v,b,m,lead,num,code,uses,is,finds⟩ := stayed
  have finds := finds (.from [] (by simp))
  simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at kind
  rw [code] at kind
  rw [num]
  rcases kind with e | e | e | e <;> rw [e] at uses finds <;> cases uses
  · obtain ⟨_,_,w,run,at_⟩ := finds
    obtain ⟨g,o,target,listed,rfl⟩ := entry_found gnu (sym_of S num) run
    have := h.general g o listed
    rw [h.target target,← spot_is small (is ▸ at_)] at this
    exact ⟨this,nofun⟩
  · obtain ⟨_,o,listed,fits,at_⟩ := finds
    have same : a = spot S o := by
      have fits : S.layout.got_addr.val+o.val < 2^64 := fits
      have at_ : S.layout.got_addr.val+o.val = m.slot .module := at_
      unfold spot
      rw [core.num.U64.wrapping_add_val_eq,← is,← at_]
      exact (Nat.mod_eq_of_lt (by rw [UScalar.size,UScalarTy.numBits]; exact fits)).symm
    exact ⟨same ▸ h.module o listed _,nofun⟩
  all_goals
    obtain ⟨_,_,w,run,at_⟩ := finds
    obtain ⟨g,o,target,listed,rfl⟩ := entry_found gnu (sym_of S num) run
    have one := h.descriptor g o listed
    have two := h.whole g o listed
    rw [h.target target,← spot_is small (is ▸ at_)] at one two
    exact ⟨one,fun _ => two⟩

/-- **`Held.words`**: the words for addresses. -/
theorem Served.words (h : Served S c file key) (gnu : S.layout.lld = false) (n : Std.U32) (a : Nat) (word : Word S n a) : Stages.Spots.holds c .address (c.link.key file n.val) a = true := by
  obtain ⟨small,r,t,k,v,b,target,o,named,run,at_⟩ := word
  rw [spot_is small at_]
  obtain rfl : target = ⟨S.job.section.file,n⟩ := by
    obtain ⟨f,m,file,sym,new⟩ := named
    cases ParseRun.same file
    cases ParseRun.same ((Apply.symbol_back n).symm.trans sym)
    exact (ParseRun.same new).symm
  simp only [Apply.input,bald_output_apply_routing.got_addr_offset,bald_input_types.SymbolId.index,bald_input_types.FileId.index,gnu,lift,bind_ok,bind_tc_ok,ite_false,ite_self,Bool.false_eq_true] at run
  rcases ParseRun.tested run with ⟨late,run⟩ | ⟨_,run⟩
  obtain ⟨gs,one,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨g,two,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨cache,three,run⟩ := ParseRun.bind_ok.mp run
  rcases cache with _ | z
  rotate_left
  · cases core.result.Result.Ok.inj (ParseRun.same run)
    have late : S.obj.first_global.val ≤ n.val := by have := (UScalar.le_equiv _ _).mp late; rwa [Apply.number] at this
    exact h.globals n g ⟨late,gs,one,two⟩ ▸ h.cached g o three
  all_goals
    obtain ⟨z,found,run⟩ := ParseRun.bind_ok.mp run
    obtain ⟨f,branch,run⟩ := ParseRun.bind_ok.mp run
    rcases ParseRun.branched.mp branch with ⟨w,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · exact (ParseRun.residual run).elim
    rcases w with _ | w
    · obtain ⟨z,target,run⟩ := ParseRun.bind_ok.mp run
      obtain ⟨f,branch,run⟩ := ParseRun.bind_ok.mp run
      rcases ParseRun.branched.mp branch with ⟨g,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      · exact h.target target ▸ h.address g o run
      · exact (ParseRun.residual run).elim
    · cases core.result.Result.Ok.inj (ParseRun.same run)
      have back : spot S (core.num.U64.wrapping_sub w S.layout.got_addr) = w.val := by
        have := w.hBounds
        have := S.layout.got_addr.hBounds
        simp only [spot,core.num.U64.wrapping_add_val_eq,core.num.U64.wrapping_sub_val_eq,UScalar.size,UScalarTy.numBits] at *
        omega
      rw [back]; exact h.indirect n w found

end
end Steps
