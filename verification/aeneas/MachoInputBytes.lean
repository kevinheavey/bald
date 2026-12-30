import ParseLoops
import LinkFields
import MachoAtoms
import MachoLinkBaldFile

/-! What Bald's reader of Mach-O objects takes from the file: numbers, records and parts of it, as the Lean linker reads them. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun
open Stub (field unsigned)
namespace MachoInput
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Take a step that returns a pair off a run. -/
macro "two " h:ident " with " x:ident y:ident e:ident : tactic =>
  `(tactic| (replace $h:ident := ParseRun.bind_ok.mp $h:ident; obtain ⟨⟨$x:ident,$y:ident⟩,$e:ident,$h:ident⟩ := $h:ident; try dsimp only at $h:ident))

/-- The same for three values. -/
macro "three " h:ident " with " x:ident y:ident z:ident e:ident : tactic =>
  `(tactic| (replace $h:ident := ParseRun.bind_ok.mp $h:ident; obtain ⟨⟨$x:ident,$y:ident,$z:ident⟩,$e:ident,$h:ident⟩ := $h:ident; try dsimp only at $h:ident))


/-- The number of `n` bytes at `p`. -/
def num (l : List Std.U8) (p n : Nat) : Nat := unsigned (field l p n)

theorem num_field {l : List Std.U8} {p n : Nat} (fits : p+n ≤ l.length) : CoreLink.field (bytes l) p n = .ok (num l p n) :=
  LinkFields.field_unsigned l p n fits

/-- A number that the Lean linker has read. -/
theorem field_num {l : List Std.U8} {p n v : Nat} (h : CoreLink.field (bytes l) p n = .ok v) : v = num l p n := by
  by_cases fits : p+n ≤ l.length
  · rw [num_field fits] at h; exact (Except.ok.inj h).symm
  · simp [CoreLink.field,fits] at h

theorem field_field (l : List Std.U8) (p N k n : Nat) (fits : k+n ≤ N) : field (field l p N) k n = field l (p+k) n := by
  simp only [field,List.drop_take,List.take_take,List.drop_drop]
  congr 1
  omega

theorem num_part (l : List Std.U8) (p N k n : Nat) (fits : k+n ≤ N) : num (field l p N) k n = num l (p+k) n := by
  rw [num,field_field _ _ _ _ _ fits,num]

theorem field_length {l : List Std.U8} {p n : Nat} (fits : p+n ≤ l.length) : (field l p n).length = n := by
  simp [field]; omega

/-- What `bytemuck` makes of the `n` bytes of a record. -/
structure Pod (σ : Type) [Foreign σ] [Calls σ] {T : Type} (pod : bytemuck.pod.Pod T) (n : Nat) (R : List Std.U8 → T → Prop) : Prop where
  size : ∀ m, core.mem.size_of (σ := σ) T = ok m → m.val = n
  read : ∀ (s : Slice Std.U8) x, s.val.length = n → bytemuck.pod_read_unaligned (σ := σ) (bytemuck.anybitpattern.AnyBitPattern.Blanket pod) s = ok x → R s.val x

open bald_macho_types

structure HeaderOf (l : List Std.U8) (h : MachHeader64) : Prop where
  magic : h.magic.val = num l 0 4
  cputype : h.cputype.bv.toNat = num l 4 4
  cpusubtype : h.cpusubtype.bv.toNat = num l 8 4
  filetype : h.filetype.val = num l 12 4
  ncmds : h.ncmds.val = num l 16 4
  sizeofcmds : h.sizeofcmds.val = num l 20 4
  flags : h.flags.val = num l 24 4

structure CommandOf (l : List Std.U8) (c : LoadCommand) : Prop where
  cmd : c.cmd.val = num l 0 4
  cmdsize : c.cmdsize.val = num l 4 4

structure SectionOf (l : List Std.U8) (s : Section64) : Prop where
  sectname : s.sectname.val = field l 0 16
  segname : s.segname.val = field l 16 16
  addr : s.addr.val = num l 32 8
  size : s.size.val = num l 40 8
  offset : s.offset.val = num l 48 4
  align : s.align.val = num l 52 4
  reloff : s.reloff.val = num l 56 4
  nreloc : s.nreloc.val = num l 60 4
  flags : s.flags.val = num l 64 4
  reserved1 : s.reserved1.val = num l 68 4

structure SymtabOf (l : List Std.U8) (t : SymtabCommand) : Prop where
  symoff : t.symoff.val = num l 8 4
  nsyms : t.nsyms.val = num l 12 4
  stroff : t.stroff.val = num l 16 4
  strsize : t.strsize.val = num l 20 4

structure RowOf (l : List Std.U8) (y : Nlist64) : Prop where
  n_strx : y.n_strx.val = num l 0 4
  n_type : y.n_type.val = num l 4 1
  n_sect : y.n_sect.val = num l 5 1
  n_desc : y.n_desc.val = num l 6 2
  n_value : y.n_value.val = num l 8 8

structure RelocOf (l : List Std.U8) (r : RelocationInfo) : Prop where
  r_address : r.r_address.bv.toNat = num l 0 4
  r_info : r.r_info.val = num l 4 4

/-- **What the proofs about this reader assume of rustc and `bytemuck`:** the records are laid out as `#[repr(C)]` says, on a little-endian machine. -/
structure Pods (σ : Type) [Foreign σ] [Calls σ] : Prop where
  header : Pod σ MachHeader64.Insts.BytemuckPodPod 32 HeaderOf
  command : Pod σ LoadCommand.Insts.BytemuckPodPod 8 CommandOf
  segment : Pod σ SegmentCommand64.Insts.BytemuckPodPod 72 fun l s => s.nsects.val = num l 64 4
  section_ : Pod σ Section64.Insts.BytemuckPodPod 80 SectionOf
  symtab : Pod σ SymtabCommand.Insts.BytemuckPodPod 24 SymtabOf
  dysymtab : Pod σ DysymtabCommand.Insts.BytemuckPodPod 80 fun l t => t.indirectsymoff.val = num l 56 4 ∧ t.nindirectsyms.val = num l 60 4
  row : Pod σ Nlist64.Insts.BytemuckPodPod 16 RowOf
  reloc : Pod σ RelocationInfo.Insts.BytemuckPodPod 8 RelocOf
  linked : Pod σ LinkeditDataCommand.Insts.BytemuckPodPod 16 fun l c => c.dataoff.val = num l 8 4 ∧ c.datasize.val = num l 12 4
  build : Pod σ BuildVersionCommand.Insts.BytemuckPodPod 24 fun l c => c.platform.val = num l 8 4 ∧ c.minos.val = num l 12 4
  word : Pod σ U32.Insts.BytemuckPodPod 4 fun l x => x.val = num l 0 4
  wide : Pod σ U64.Insts.BytemuckPodPod 8 fun l x => x.val = num l 0 8

/-! ## Checked reads -/

theorem cut_ok {d s : Slice Std.U8} {a z : Std.Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d ⟨a,z⟩ = ok s) :
    a.val ≤ z.val ∧ z.val ≤ d.val.length ∧ s.val = field d.val a.val (z.val - a.val) := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i le
    obtain rfl := same h
    exact ⟨le.1,le.2,by simp [field,List.slice]⟩
  · exact (failed h).elim

theorem range_ok {d : Slice Std.U8} {p n e : Std.Usize} (h : bald_binary_read.range_end d p n = ok (some e)) :
    e.val = p.val + n.val ∧ e.val ≤ d.val.length := by
  unfold bald_binary_read.range_end at h
  peel h with o total
  cases o with
  | none => simp [core.option.Option.filter] at h
  | some x =>
    simp only [core.option.Option.filter] at h
    peel h with b test
    have test : b = decide (x.val ≤ d.val.length) := by
      simpa [bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,eq_comm] using test
    subst test
    split at h
    · rename_i le
      cases same h
      exact ⟨added total,by simpa using le⟩
    · cases same h

theorem slice_ok {d s : Slice Std.U8} {p n : Std.Usize} (h : bald_binary_read.slice d p n = ok (some s)) :
    p.val + n.val ≤ d.val.length ∧ s.val = field d.val p.val n.val := by
  unfold bald_binary_read.slice at h
  peel h with o stop
  pick h with e is
  subst is
  peel h with t cut
  cases same h
  obtain ⟨sum,le⟩ := range_ok stop
  obtain ⟨_,_,eq⟩ := cut_ok cut
  exact ⟨by omega,by rw [eq,sum]; congr 1; omega⟩

theorem read_ok {T : Type} {pod : bytemuck.pod.Pod T} {n : Nat} {R} (p : Pod σ pod n R) {d : Slice Std.U8} {off : Std.Usize} {what : Str} {x : T}
    (h : bald_macho_read.read_at (σ := σ) pod d off what = ok (.Ok x)) : off.val + n ≤ d.val.length ∧ R (field d.val off.val n) x := by
  unfold bald_macho_read.read_at at h
  peel h with o got
  cases o with
  | none => simp [core.option.Option.Insts.AnyhowContextTNever.with_context] at h
  | some y =>
    obtain rfl : y = x := by simpa [core.option.Option.Insts.AnyhowContextTNever.with_context] using h
    unfold bald_binary_read.pod at got
    peel got with m size
    have size := p.size m size
    peel got with o cut
    pick got with s is
    subst is
    peel got with z run
    cases same got
    obtain ⟨fits,eq⟩ := slice_ok cut
    rw [size] at fits eq
    exact ⟨fits,eq ▸ p.read s _ (by rw [eq,field_length fits]) run⟩

theorem array_ok {N : Std.Usize} {d : Slice Std.U8} {off count e : Std.Usize} {what : Str}
    (h : bald_macho_read.array_bounds N d off count what = ok (.Ok e)) : e.val = off.val + count.val * N.val ∧ e.val ≤ d.val.length := by
  unfold bald_macho_read.array_bounds at h
  peel h with o got
  cases o with
  | none => simp [core.option.Option.Insts.AnyhowContextTNever.with_context] at h
  | some y =>
    obtain rfl : y = e := by simpa [core.option.Option.Insts.AnyhowContextTNever.with_context] using h
    unfold bald_binary_read.array_end at got
    peel got with o total
    pick got with b is
    subst is
    obtain ⟨sum,le⟩ := range_ok got
    have product := Usize.checked_mul_bv_spec count N
    rw [same total] at product
    exact ⟨by rw [sum,product.2.1],le⟩

end MachoInput
