import OutputProgramHeaders
import FileParts

/-! The rows of the program header table of a static x86-64 image. Every
LOAD of the layout has its row, PT_TLS and PT_GNU_EH_FRAME have theirs, and
no other row asks the kernel for anything. -/
open Aeneas Aeneas.Std Result
namespace HeaderRows
open bald_output_program_headers FileParts
set_option linter.unusedSimpArgs false

abbrev Phdr := bald_elf_abi.Phdr
abbrev Segment := bald_layout_placement.Segment
abbrev Section := bald_layout_merge_types.OutputSection

/-! ## The layout of a static image -/

/-- What layout settles for an x86-64 image without a script. -/
structure Usual (l : ElfHeaderLayout) : Prop where
  arch : l.arch = .X86_64
  script : l.script_phdrs = none
  /-- PT_PHDR describes the table, so a segment has to hold it. -/
  phdr : l.phdr = true → ∃ s ∈ l.segments.val, s.offset.val ≤ 64 ∧ 64 + 56 * l.phnum.val ≤ s.offset.val + s.filesz.val
  pgste : l.s390_pgste = false
  align : ∃ k < 47, l.load_align.val = 2 ^ k
  /-- Without a script, everything is loaded at its own address. -/
  loads : ∀ s ∈ l.segments.val, s.paddr = s.vaddr ∧ s.vaddr.val + s.memsz.val < 2 ^ 47 ∧ s.filesz.val ≤ s.memsz.val ∧
    s.offset.val < 2 ^ 47 ∧ ∃ k < 47, s.align.val = 0 ∨ s.align.val = 2 ^ k
  relro : ∀ r, l.relro = some r → r.offset.val < 2 ^ 47 ∧ r.addr.val + r.size.val < 2 ^ 47
  tls : ∀ t, l.tls = some t → t.paddr = t.vaddr
  /-- The sections that a row describes exist. -/
  present : ∀ id : Std.U32, l.gnu_property_sec = some id ∨ l.eh_hdr_sec = some id ∨ l.sframe_sec = some id →
    id.val < l.outsecs.val.length
  /-- Segments are in the order of their addresses. -/
  sorted : l.segments.val.Pairwise fun s t => s.vaddr.val ≤ t.vaddr.val
  small : l.segments.val.length + l.note_segments.val.length + l.outsecs.val.length < 2 ^ 31

/-- The same for a static executable. -/
structure Static (l : ElfHeaderLayout) : Prop extends Usual l where
  fixed : l.pie = false ∧ l.gnu_pie_executable = false
  dynamic : l.dynamic = none
  stack : l.stack_exec = false

variable {l : ElfHeaderLayout}

/-- The row of a segment that describes sections inside a LOAD. -/
theorem address (st : Usual l) (v : Std.U64) :
    load_address l.segments v = ok none ∨ load_address l.segments v = ok (some v) := by
  unfold load_address load_address_loop
  rw [iter,bind_ok]
  suffices h : ∃ c, loop (fun i => load_address_loop.body v i) ⟨l.segments,0⟩ = ok c ∧ (c = none ∨ c = some v) by
    obtain ⟨c,run,rfl | rfl⟩ := h
    · exact .inl run
    · exact .inr run
  refine sweep l.segments _ (fun i (_ : Unit) => i) (fun _ _ => True) _ ?_ ?_ () trivial
  · intro k s _ here _
    obtain ⟨load,top,_⟩ := st.loads s (List.mem_of_getElem? here)
    unfold load_address_loop.body
    simp only [next_some here,bind_ok,uncurry_apply_pair,lift]
    have wide : (core.cmp.impls.OrdU64.max s.memsz 1#u64).val = max s.memsz.val 1 := by simp
    obtain ⟨e,one,one',ve⟩ := Straight.plus64 s.vaddr (core.cmp.impls.OrdU64.max s.memsz 1#u64) (by rw [wide]; scalar_tac)
    by_cases low : s.vaddr.val ≤ v.val
    case neg => exact .inl ⟨(),by simp [low],trivial⟩
    by_cases high : v.val < e.val
    case neg => exact .inl ⟨(),by simp [low,one,one',high],trivial⟩
    obtain ⟨d,two,two',vd⟩ := Straight.minus64 v s.vaddr (by scalar_tac)
    obtain ⟨a,three,three',va⟩ := Straight.plus64 s.paddr d (by rw [load]; scalar_tac)
    refine .inr ⟨some a,by simp [low,one,one',high,two,two',three,three'],
      .inr (congrArg some (UScalar.eq_of_val_eq ?_))⟩
    rw [load] at va
    scalar_tac
  · intro _ _
    unfold load_address_loop.body
    simp only [next_none,bind_ok]
    exact ⟨_,rfl,.inl rfl⟩

/-- Room for more rows. -/
def Room (rows : alloc.vec.Vec Phdr) (n : Nat) : Prop := rows.val.length + n < 2 ^ 32

theorem append (rows : alloc.vec.Vec Phdr) (r : Phdr) (h : Room rows 1) :
    ∃ v, alloc.vec.Vec.push rows r = ok v ∧ v.val = rows.val ++ [r] := by
  have := Straight.result (alloc.vec.Vec.push_spec rows r (by unfold Room at h; scalar_tac))
  simpa using this

/-- A row that is loaded where it lies stays as it is. Another one can move there. -/
theorem push_some (st : Usual l) (rows : alloc.vec.Vec Phdr) (r : Phdr) (h : Room rows 1) :
    ∃ v p, push rows l (some r) = ok v ∧ v.val = rows.val ++ [{r with p_paddr := p}] ∧
      (r.p_paddr = r.p_vaddr → p = r.p_paddr) := by
  unfold push
  dsimp only
  rcases address st r.p_vaddr with run | run
  · obtain ⟨v,push,is⟩ := append rows {r with p_paddr := r.p_paddr} h
    exact ⟨v,_,by simp only [run,bind_ok]; exact push,is,fun _ => rfl⟩
  · obtain ⟨v,push,is⟩ := append rows {r with p_paddr := r.p_vaddr} h
    exact ⟨v,_,by simp only [run,bind_ok]; exact push,is,fun e => e.symm⟩

theorem push_none (rows : alloc.vec.Vec Phdr) : push rows l none = ok rows := rfl

/-! ## Rows without a meaning for the loader -/

/-- Kinds that neither load, relocate nor describe the program. A stack is not executable. -/
def Quiet (r : Phdr) : Prop :=
  r.p_type.val ≠ 1 ∧ r.p_type.val ≠ 2 ∧ r.p_type.val ≠ 3 ∧ r.p_type.val ≠ 7 ∧ r.p_type.val ≠ 0x6474e550 ∧
    (r.p_type.val = 0x6474e551 → r.p_flags.val = 6)

/-- A section that asks for memory of a NUMA node has a segment of its own. -/
def bound (paged : Bool) (x : Section) : Bool := paged && x.flags &&& bald_layout_mbind.FLAG != 0#u64 && x.size != 0#u64

/-- The page where the protected range starts has no earlier bytes that a program writes or runs. A thread-local section
without bytes in the file takes no memory there. -/
def Alone (l : ElfHeaderLayout) (r : RelroSegment) : Prop :=
  ∀ x ∈ l.outsecs.val, x.flags &&& 2#u64 ≠ 0#u64 → x.flags &&& 5#u64 ≠ 0#u64 → ¬(x.flags &&& 1024#u64 ≠ 0#u64 ∧ x.sh_type = 8#u32) →
    x.size ≠ 0#u64 → x.addr.val < r.addr.val → x.addr.val + x.size.val ≤ r.addr.val / l.load_align.val * l.load_align.val

/-- What these rows describe lies in the first `n` bytes of the file. Rows for sections without bytes there also name a place. -/
structure Fits (l : ElfHeaderLayout) (n : Nat) : Prop where
  table : 64 + 56 * l.phnum.val ≤ n
  sections : ∀ (id : Std.U32) x, l.gnu_property_sec = some id ∨ l.eh_hdr_sec = some id ∨ l.sframe_sec = some id →
    l.outsecs.val[id.val]? = some x → x.offset.val + x.size.val ≤ n
  nodes : ∀ x ∈ l.outsecs.val, bound l.paged x → x.sh_type.val ≠ 8 → x.offset.val + x.size.val ≤ n
  notes : ∀ x ∈ l.note_segments.val, x.offset.val + x.size.val ≤ n
  tls : ∀ t, l.tls = some t → t.offset.val + t.filesz.val ≤ n
  /-- The loader protects whole pages. No bytes that a program writes or runs share the first one, and the range starts
  in a segment. If it starts at bytes in the file, it says where they are. -/
  relro : ∀ r, l.relro = some r → Alone l r ∧
    (∃ s ∈ l.segments.val, s.vaddr.val ≤ r.addr.val ∧ r.addr.val < s.vaddr.val + s.memsz.val) ∧
    ∀ s ∈ l.segments.val, s.vaddr.val ≤ r.addr.val → r.addr.val < s.vaddr.val + s.filesz.val →
      r.offset.val + s.vaddr.val = s.offset.val + r.addr.val ∧ s.offset.val + s.filesz.val ≤ n

/-- A quiet row that stays inside the file. -/
def Held (l : ElfHeaderLayout) (r : Phdr) : Prop := Quiet r ∧ ∀ n, Fits l n → r.p_offset.val + r.p_filesz.val ≤ n

/-- `n` rows of this kind were added. -/
def Added (rows v : alloc.vec.Vec Phdr) (n : Nat) (P : Phdr → Prop) : Prop :=
  ∃ new, v.val = rows.val ++ new ∧ new.length = n ∧ ∀ r ∈ new, P r

theorem Added.none (rows : alloc.vec.Vec Phdr) (P) : Added rows rows 0 P := ⟨[],by simp,rfl,by simp⟩

theorem Added.trans {a b c : alloc.vec.Vec Phdr} {n m P} (x : Added a b n P) (y : Added b c m P) : Added a c (n+m) P := by
  obtain ⟨p,e,rfl,h⟩ := x
  obtain ⟨q,f,rfl,k⟩ := y
  exact ⟨p++q,by simp [f,e],by simp,fun r m => (List.mem_append.mp m).elim (h r) (k r)⟩

theorem Added.imp {a b : alloc.vec.Vec Phdr} {n} {P Q : Phdr → Prop} (x : Added a b n P) (h : ∀ r, P r → Q r) : Added a b n Q := by
  obtain ⟨new,is,size,all⟩ := x
  exact ⟨new,is,size,fun r m => h r (all r m)⟩

theorem Added.room {a b : alloc.vec.Vec Phdr} {n m P} (x : Added a b n P) (h : Room a (n+m)) : Room b m := by
  obtain ⟨p,e,rfl,_⟩ := x
  unfold Room at *
  rw [e,List.length_append]
  omega

def one {α} (o : Option α) : Nat := if o.isSome then 1 else 0

theorem push_quiet {P : Phdr → Prop} (st : Usual l) (rows : alloc.vec.Vec Phdr) (o : Option Phdr) (h : Room rows (one o))
    (q : ∀ r, o = some r → ∀ p, P {r with p_paddr := p}) :
    ∃ v, push rows l o = ok v ∧ Added rows v (one o) P := by
  cases o with
  | none => exact ⟨_,rfl,.none ..⟩
  | some r =>
    obtain ⟨v,p,run,is,_⟩ := push_some st rows r h
    exact ⟨v,run,[_],is,rfl,by simpa using q r rfl p⟩

theorem flagR : bald_elf_types.PF_R = ok 4#u32 := by unfold bald_elf_types.PF_R; rfl
theorem flagW : bald_elf_types.PF_W = ok 2#u32 := by unfold bald_elf_types.PF_W; rfl
theorem flagX : bald_elf_types.PF_X = ok 1#u32 := by unfold bald_elf_types.PF_X; rfl

theorem readonly (t : Std.U32) (o a s g : Std.U64) :
    readonly_phdr t o a s g = ok ⟨t,4#u32,o,a,a,s,s,g⟩ := by
  unfold readonly_phdr
  rw [flagR,bind_ok]

theorem described (t : Std.U32) (x : Section) (g : Std.U64) :
    section_phdr t x g = ok ⟨t,4#u32,x.offset,x.addr,x.addr,x.size,x.size,g⟩ := by
  unfold section_phdr bald_address_domains.FileOffset.get
  rw [bind_ok]
  exact readonly ..

theorem found {id : Std.U32} (h : id.val < l.outsecs.val.length) (s : Str) :
    «section» l id s = ok (.Ok l.outsecs.val[id.val]) := by
  have wide : (UScalar.cast .Usize id : Std.Usize).val = id.val := by simp
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Section) l.outsecs (UScalar.cast .Usize id) =
      ok (some l.outsecs.val[id.val]) := by
    simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,wide,h]
  unfold «section» bald_layout_merge_types.OutputSectionId.index
  simp only [bind_ok]
  erw [get]
  simp only [bind_ok]

theorem narrow (st : Usual l) : bald_elf_types.Arch.is_32bit l.arch = ok false := by rw [st.arch]; simp [bald_elf_types.Arch.is_32bit]

/-- The row of a kind with the place of a section. -/
def Shows (l : ElfHeaderLayout) (id : Std.U32) (kind flags : Nat) (align : Section → Nat) (r : Phdr) : Prop :=
  ∃ x, l.outsecs.val[id.val]? = some x ∧ r.p_type.val = kind ∧ r.p_flags.val = flags ∧ r.p_offset = x.offset ∧ r.p_vaddr = x.addr ∧
    r.p_filesz = x.size ∧ r.p_memsz = x.size ∧ r.p_align.val = align x

/-- The kinds of rows that nothing in the claim about a program is about. -/
def Other (r : Phdr) : Prop := 0x6474e554 ≤ r.p_type.val

theorem property (st : Usual l) : ∃ o, property_row l = ok (.Ok o) ∧ one o = one l.gnu_property_sec ∧
    ∀ r, o = some r → ∀ p, Held l {r with p_paddr := p} ∧ ∃ id, l.gnu_property_sec = some id ∧ Shows l id 0x6474e553 4 (fun _ => 8) {r with p_paddr := p} := by
  unfold property_row
  cases h : l.gnu_property_sec with
  | none => exact ⟨none,rfl,rfl,by simp⟩
  | some id =>
    have at_ := found (st.present id (.inl h)) (toStr "internal error: missing GNU property output section")
    simp only [narrow st,bind_ok,Bool.false_eq_true,ite_false]
    erw [at_]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,described]
    refine ⟨some _,rfl,rfl,?_⟩
    rintro r ⟨⟩ p
    exact ⟨⟨by simp [Quiet,bald_elf_types.PT_GNU_PROPERTY],fun n fits => fits.sections id _ (.inl h) (List.getElem?_eq_getElem _)⟩,
      id,rfl,_,List.getElem?_eq_getElem (st.present id (.inl h)),by simp [bald_elf_types.PT_GNU_PROPERTY],rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sframe (st : Usual l) : ∃ o, sframe_row l = ok (.Ok o) ∧ one o = one l.sframe_sec ∧
    ∀ r, o = some r → ∀ p, Held l {r with p_paddr := p} ∧ Other {r with p_paddr := p} := by
  unfold sframe_row
  cases h : l.sframe_sec with
  | none => exact ⟨none,rfl,rfl,by simp⟩
  | some id =>
    have at_ := found (st.present id (.inr (.inr h))) (toStr "internal error: missing SFrame output section")
    simp only
    erw [at_]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,described]
    refine ⟨some _,rfl,rfl,?_⟩
    rintro r ⟨⟩ p
    exact ⟨⟨by simp [Quiet,bald_elf_types.PT_GNU_SFRAME],fun n fits => fits.sections id _ (.inr (.inr h)) (List.getElem?_eq_getElem _)⟩,
      by simp [Other,bald_elf_types.PT_GNU_SFRAME]⟩

/-- PT_GNU_EH_FRAME describes the section with the index of the unwind records, which is read-only. -/
def indexRow (l : ElfHeaderLayout) (r : Phdr) : Prop :=
  ∃ (id : Std.U32) (x : Section), l.eh_hdr_sec = some id ∧ l.outsecs.val[id.val]? = some x ∧ r.p_type.val = 0x6474e550 ∧ r.p_offset = x.offset ∧
    r.p_vaddr = x.addr ∧ r.p_filesz = x.size ∧ r.p_memsz = x.size ∧ r.p_flags.val = 4

theorem index (st : Usual l) : ∃ o, eh_frame_row l = ok (.Ok o) ∧ one o = one l.eh_hdr_sec ∧
    ∀ r, o = some r → ∀ p, indexRow l {r with p_paddr := p} := by
  unfold eh_frame_row
  cases h : l.eh_hdr_sec with
  | none => exact ⟨none,rfl,rfl,by simp⟩
  | some id =>
    have at_ := found (st.present id (.inr (.inl h))) (toStr "internal error: missing EH-frame header output section")
    simp only
    erw [at_]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,described,lift]
    refine ⟨some _,rfl,rfl,?_⟩
    rintro r ⟨⟩ p
    exact ⟨id,_,h,List.getElem?_eq_getElem (st.present id (.inr (.inl h))),by simp [bald_elf_types.PT_GNU_EH_FRAME],rfl,rfl,rfl,rfl,rfl⟩

def threadRow (t : bald_layout_types.TlsInfo) : Phdr :=
  ⟨7#u32,4#u32,t.offset,t.vaddr,t.paddr,t.filesz,t.memsz,t.align⟩

theorem thread (l : ElfHeaderLayout) : tls_row l = ok (l.tls.map threadRow) := by
  unfold tls_row
  cases l.tls with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual]
  | some t => simp [core.option.Try.branch,flagR,threadRow,bald_elf_types.PT_TLS]

theorem push_thread (st : Usual l) (rows : alloc.vec.Vec Phdr) (h : Room rows (one l.tls)) :
    ∃ v, push rows l (l.tls.map threadRow) = ok v ∧ v.val = rows.val ++ l.tls.toList.map threadRow := by
  cases e : l.tls with
  | none => exact ⟨_,rfl,by simp⟩
  | some t =>
    rw [e] at h
    obtain ⟨v,p,run,is,keep⟩ := push_some st rows (threadRow t) h
    obtain rfl := keep (st.tls t e)
    exact ⟨v,run,by simpa using is⟩

/-! ## Rows that are pushed on their own -/

/-- PT_GNU_STACK with the permissions of the stack. -/
def stackRow (l : ElfHeaderLayout) (r : Phdr) : Prop :=
  r.p_type.val = 0x6474e551 ∧ r.p_flags.val = (if l.stack_exec then 7 else 6) ∧ r.p_offset.val = 0 ∧ r.p_vaddr.val = 0 ∧ r.p_filesz.val = 0 ∧
    l.gnu_stack = some r.p_memsz

theorem stacked (st : Usual l) (rows : alloc.vec.Vec Phdr) (h : Room rows (one l.gnu_stack)) :
    ∃ v, push_stack rows l = ok v ∧ Added rows v (one l.gnu_stack) (stackRow l) := by
  unfold push_stack
  cases e : l.gnu_stack with
  | none => exact ⟨_,rfl,.none ..⟩
  | some n =>
    rw [e] at h
    obtain ⟨g,align⟩ : ∃ g, gnu_stack_align l.arch l.lld = ok g := by
      cases mode : l.lld with
      | true => exact ⟨0#u64,by simp [gnu_stack_align]⟩
      | false => exact ⟨16#u64,by simp [gnu_stack_align,st.arch,bald_elf_types.Arch.is_sh4]⟩
    have both : (4#u32 ||| 2#u32 : Std.U32) = 6#u32 := by decide
    have all_ : (6#u32 ||| 1#u32 : Std.U32) = 7#u32 := by decide
    obtain ⟨v,run,is⟩ := append rows {(⟨bald_elf_types.PT_GNU_STACK,0#u32,0#u64,0#u64,0#u64,0#u64,0#u64,0#u64⟩ : Phdr) with
      p_flags := if l.stack_exec then 7#u32 else 6#u32, p_memsz := n, p_align := g} h
    refine ⟨v,?_,_,is,rfl,?_⟩
    · cases x : l.stack_exec <;> rw [x] at run <;>
        simp only [Bool.false_eq_true,ite_false,ite_true,flagR,flagW,flagX,bind_ok,align,blank,both,all_,lift] at run ⊢ <;> exact run
    · cases x : l.stack_exec <;> simp [stackRow,bald_elf_types.PT_GNU_STACK,x,e]

theorem stack (st : Static l) (rows : alloc.vec.Vec Phdr) (h : Room rows (one l.gnu_stack)) :
    ∃ v, push_stack rows l = ok v ∧ Added rows v (one l.gnu_stack) (Held l) := by
  obtain ⟨v,run,new,is,n,q⟩ := stacked st.toUsual rows h
  refine ⟨v,run,new,is,n,fun r m => ?_⟩
  obtain ⟨kind,flags,off,-,size,-⟩ := q r m
  rw [st.stack] at flags
  exact ⟨by simp [Quiet,kind] at flags ⊢; exact flags,fun n _ => by omega⟩

def markers (l : ElfHeaderLayout) : Nat := (if l.openbsd_nobtcfi then 1 else 0) + if l.openbsd_wxneeded then 1 else 0

theorem openbsd (rows : alloc.vec.Vec Phdr) (h : Room rows (markers l)) :
    ∃ v, push_openbsd rows l = ok v ∧ Added rows v (markers l) (fun r => Held l r ∧ Other r) := by
  have mark (rows : alloc.vec.Vec Phdr) (t : Std.U32) (h : Room rows 1)
      (q : Held l ⟨t,1#u32,0#u64,0#u64,0#u64,0#u64,0#u64,0#u64⟩ ∧ Other ⟨t,1#u32,0#u64,0#u64,0#u64,0#u64,0#u64,0#u64⟩) :
      ∃ v, (do let p ← blank t; let i ← bald_elf_types.PF_X; alloc.vec.Vec.push rows {p with p_flags := i}) = ok v ∧
        Added rows v 1 (fun r => Held l r ∧ Other r) := by
    obtain ⟨v,run,is⟩ := append rows ⟨t,1#u32,0#u64,0#u64,0#u64,0#u64,0#u64,0#u64⟩ h
    exact ⟨v,by simp only [blank,bind_ok,flagX]; exact run,_,is,rfl,by simpa using q⟩
  have q1 : Held l ⟨bald_elf_types.PT_OPENBSD_NOBTCFI,1#u32,0#u64,0#u64,0#u64,0#u64,0#u64,0#u64⟩ ∧
      Other ⟨bald_elf_types.PT_OPENBSD_NOBTCFI,1#u32,0#u64,0#u64,0#u64,0#u64,0#u64,0#u64⟩ := by
    simp [Held,Quiet,Other,bald_elf_types.PT_OPENBSD_NOBTCFI]
  have q2 : Held l ⟨bald_elf_types.PT_OPENBSD_WXNEEDED,1#u32,0#u64,0#u64,0#u64,0#u64,0#u64,0#u64⟩ ∧
      Other ⟨bald_elf_types.PT_OPENBSD_WXNEEDED,1#u32,0#u64,0#u64,0#u64,0#u64,0#u64,0#u64⟩ := by
    simp [Held,Quiet,Other,bald_elf_types.PT_OPENBSD_WXNEEDED]
  unfold push_openbsd markers at *
  cases a : l.openbsd_nobtcfi <;> cases b : l.openbsd_wxneeded <;>
    simp only [a,b,Bool.false_eq_true,ite_false,ite_true,bind_ok] at h ⊢
  · exact ⟨_,rfl,.none ..⟩
  · exact mark _ _ h q2
  · obtain ⟨v,run,add⟩ := mark rows _ h q1
    exact ⟨v,by simp only [run,bind_ok],add⟩
  · obtain ⟨v,run,add⟩ := mark rows _ (by unfold Room at *; omega) q1
    obtain ⟨w,run',add'⟩ := mark v _ (add.room h) q2
    exact ⟨w,by simp only [run,bind_ok]; exact run',add.trans add'⟩

/-- The row of a run of notes. -/
def noteRow (x : bald_layout_records.NoteSegment) (r : Phdr) : Prop :=
  r.p_type.val = 4 ∧ r.p_flags.val = 4 ∧ r.p_offset = x.offset ∧ r.p_vaddr = x.address ∧ r.p_filesz = x.size ∧ r.p_memsz = x.size ∧ r.p_align = x.align

theorem noted (st : Usual l) (rows : alloc.vec.Vec Phdr) (h : Room rows l.note_segments.val.length) :
    ∃ v, push_notes rows l = ok v ∧ ∃ new, v.val = rows.val ++ new ∧ List.Forall₂ noteRow l.note_segments.val new ∧ ∀ r ∈ new, Held l r := by
  unfold push_notes push_notes_loop
  rw [iter,bind_ok]
  refine sweep l.note_segments _ (fun i v => (i,v))
    (fun k v => ∃ new, v.val = rows.val ++ new ∧ List.Forall₂ noteRow (l.note_segments.val.take k) new ∧ ∀ r ∈ new, Held l r) _ ?_ ?_ rows ⟨[],by simp,by simp,by simp⟩
  · rintro k x v here ⟨new,is,all,held⟩
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have count := all.length_eq
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)] at count
    obtain ⟨w,run,more⟩ := push_quiet (P := fun r => Held l r ∧ noteRow x r) st v
      (some ⟨bald_elf_types.PT_NOTE,4#u32,x.offset,x.address,x.address,x.size,x.size,x.align⟩)
      (by unfold Room at *; rw [is,List.length_append]; simp only [one,Option.isSome_some,ite_true]; omega)
      (by rintro r ⟨⟩ p; exact ⟨⟨by simp [Quiet,bald_elf_types.PT_NOTE],fun n fits => fits.notes x (List.mem_of_getElem? here)⟩,
        by simp [bald_elf_types.PT_NOTE],rfl,rfl,rfl,rfl,rfl,rfl⟩)
    obtain ⟨last,is',size,good⟩ := more
    obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp size
    refine .inl ⟨w,?_,new ++ [r],by rw [is',is,List.append_assoc],?_,?_⟩
    · unfold push_notes_loop.body
      simp only [next_some here,bind_ok,uncurry_apply_pair,bald_address_domains.FileOffset.get,readonly]
      change Std.bind (push v l (some ⟨bald_elf_types.PT_NOTE,4#u32,x.offset,x.address,x.address,x.size,x.size,x.align⟩)) (fun w => ok (ControlFlow.cont (_,w))) = _
      rw [run,bind_ok]
    · rw [List.take_add_one,here]
      exact List.rel_append all (.cons (good r (by simp)).2 .nil)
    · intro q m
      rcases List.mem_append.mp m with m|m
      · exact held q m
      · exact (good q m).1
  · rintro v ⟨new,is,all,held⟩
    unfold push_notes_loop.body
    simp only [next_none,bind_ok]
    exact ⟨_,rfl,new,is,by rwa [List.take_length] at all,held⟩

theorem notes (st : Usual l) (rows : alloc.vec.Vec Phdr) (h : Room rows l.note_segments.val.length) :
    ∃ v, push_notes rows l = ok v ∧ Added rows v l.note_segments.val.length (Held l) := by
  obtain ⟨v,run,new,is,all,held⟩ := noted st rows h
  exact ⟨v,run,new,is,all.length_eq.symm,held⟩

theorem bind_row (x : Section) (mem : x ∈ l.outsecs.val) : ∃ o, bald_layout_mbind.segment x l.paged = ok o ∧
    one o = (if bound l.paged x then 1 else 0) ∧ ∀ r, o = some r → ∀ p, Held l {r with p_paddr := p} ∧ Other {r with p_paddr := p} := by
  have own := fun n (fits : Fits l n) => fits.nodes x mem
  revert own
  unfold bald_layout_mbind.segment bound
  cases l.paged with
  | false => exact fun _ => ⟨none,by simp,by simp [one],by simp⟩
  | true =>
    intro own
    simp only [lift,bind_ok,ite_true,Bool.true_and]
    by_cases a : x.flags &&& bald_layout_mbind.FLAG = 0#u64
    · exact ⟨none,by simp only [a,ite_true],by simp [one,a],by simp⟩
    by_cases b : x.size = 0#u64
    · exact ⟨none,by simp only [a,b,ite_true,ite_false],by simp [one,b],by simp⟩
    have low : (core.convert.num.FromU32U16.from x.mbind_node).val < 2 ^ 16 := by
      have := x.mbind_node.bv.isLt
      change (x.mbind_node.bv.setWidth 32).toNat < _
      rw [BitVec.toNat_setWidth]
      exact Nat.lt_of_le_of_lt (Nat.mod_le ..) this
    have base : bald_layout_mbind.SEGMENT_BASE.val = 0x6474e555 := by simp [bald_layout_mbind.SEGMENT_BASE]
    obtain ⟨t,one_,one',vt⟩ := Straight.plus32 bald_layout_mbind.SEGMENT_BASE (core.convert.num.FromU32U16.from x.mbind_node)
      (by rw [base]; scalar_tac)
    have quiet (r : Phdr) (h : r.p_type = t) : Quiet r := by
      unfold Quiet
      rw [h,vt,base]
      omega
    have w : bald_elf_types.SHF_WRITE = ok 1#u64 := by unfold bald_elf_types.SHF_WRITE; rfl
    have e : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by unfold bald_elf_types.SHF_EXECINSTR; rfl
    have h : bald_elf_types.SHF_TLS = ok 1024#u64 := by unfold bald_elf_types.SHF_TLS; rfl
    simp only [a,b,ite_false,one_,one',bind_ok,w,e,h,flagR,flagW,flagX,bald_address_domains.FileOffset.get,
      bald_address_domains.Lma.get]
    have pick {α β} (c : Prop) [Decidable c] (m n : α) (f : α → Result β) (P : β → Prop) (h : ∀ x, ∃ o, f x = ok o ∧ P o) :
        ∃ o, Std.bind (if c then ok m else ok n) f = ok o ∧ P o := by
      by_cases c_ : c
      · simpa [c_] using h m
      · simpa [c_] using h n
    refine pick _ _ _ _ _ fun w => pick _ _ _ _ _ fun e => ?_
    have own := fun n fits => own n fits (by simp [a,b])
    have done (r : Phdr) (h : r.p_type = t)
        (place : (x.sh_type.val = 8 ∧ r.p_offset.val + r.p_filesz.val = 0) ∨ (x.sh_type.val ≠ 8 ∧ r.p_offset = x.offset ∧ r.p_filesz = x.size)) :
        one (some r) = (if (x.flags &&& bald_layout_mbind.FLAG != 0#u64 && x.size != 0#u64) then 1 else 0) ∧
        ∀ q, some r = some q → ∀ p, Held l {q with p_paddr := p} ∧ Other {q with p_paddr := p} :=
      ⟨by simp [one,a,b],by rintro q ⟨⟩ p; refine ⟨?_,by unfold Other; rw [h,vt,base]; omega⟩; exact ⟨quiet _ h,fun n fits => by
        rcases place with ⟨_,none_⟩ | ⟨bits,off,size⟩
        · exact none_.trans_le (Nat.zero_le _)
        · simp only [off,size]
          exact own n fits bits⟩⟩
    have kind : (x.sh_type = bald_elf_types.SHT_NOBITS) ↔ x.sh_type.val = 8 := by
      rw [UScalar.eq_equiv]; simp [bald_elf_types.SHT_NOBITS]
    by_cases z : x.sh_type = bald_elf_types.SHT_NOBITS
    · simp only [z,ite_true]
      erw [bind_ok,bind_ok]
      by_cases u : (x.flags &&& 1024#u64 != 0#u64) = true
      · simp only [u,ite_true]
        exact ⟨_,rfl,done _ rfl (.inl ⟨kind.mp z,rfl⟩)⟩
      · simp only [u,ite_false]
        exact ⟨_,rfl,done _ rfl (.inl ⟨kind.mp z,rfl⟩)⟩
    · simp only [z,ite_false]
      erw [bind_ok,bind_ok]
      exact ⟨_,rfl,done _ rfl (.inr ⟨mt kind.mpr z,rfl,rfl⟩)⟩

def nodes (l : ElfHeaderLayout) : Nat := (l.outsecs.val.filter (bound l.paged)).length

theorem mbind (st : Usual l) (rows : alloc.vec.Vec Phdr) (h : Room rows (nodes l)) :
    ∃ v, push_mbind rows l = ok v ∧ Added rows v (nodes l) (fun r => Held l r ∧ Other r) := by
  unfold push_mbind push_mbind_loop
  rw [iter,bind_ok]
  refine sweep l.outsecs _ (fun i v => (i,v))
    (fun k v => Added rows v ((l.outsecs.val.take k).filter (bound l.paged)).length (fun r => Held l r ∧ Other r)) _ ?_ ?_ rows (by simpa using .none ..)
  · intro k x v here add
    obtain ⟨o,row,size,quiet⟩ := bind_row x (List.mem_of_getElem? here)
    have next : ((l.outsecs.val.take (k+1)).filter (bound l.paged)).length =
        ((l.outsecs.val.take k).filter (bound l.paged)).length + one o := by
      rw [List.take_add_one,here,List.filter_append,List.length_append,size]
      cases e : bound l.paged x <;> simp [e]
    have le : ((l.outsecs.val.take (k+1)).filter (bound l.paged)).length ≤ nodes l :=
      ((List.take_sublist ..).filter _).length_le
    obtain ⟨w,run,more⟩ := push_quiet (P := fun r => Held l r ∧ Other r) st v o (add.room (by unfold Room at *; omega)) quiet
    refine .inl ⟨w,?_,next ▸ add.trans more⟩
    unfold push_mbind_loop.body
    simp only [next_some here,bind_ok,uncurry_apply_pair]
    change Std.bind (bald_layout_mbind.segment x l.paged) (fun o => Std.bind (push v l o) (fun w => ok (ControlFlow.cont (_,w)))) = _
    rw [row,bind_ok,run,bind_ok]
  · intro v add
    unfold push_mbind_loop.body
    simp only [next_none,bind_ok]
    exact ⟨_,rfl,by rwa [List.take_length] at add⟩

/-! ## PT_GNU_RELRO -/

theorem flags64 : bald_elf_types.SHF_ALLOC = ok 2#u64 ∧ bald_elf_types.SHF_WRITE = ok 1#u64 ∧
    bald_elf_types.SHF_EXECINSTR = ok 4#u64 ∧ bald_elf_types.SHF_TLS = ok 1024#u64 := by
  unfold bald_elf_types.SHF_ALLOC bald_elf_types.SHF_WRITE bald_elf_types.SHF_EXECINSTR bald_elf_types.SHF_TLS
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem shares (xs : Slice Section) (below start : Std.U64) : ∃ b, shares_relro_page xs below start = ok b := by
  unfold shares_relro_page shares_relro_page_loop
  rw [iter,bind_ok]
  suffices h : ∃ c, loop (fun i => shares_relro_page_loop.body below start i) ⟨xs,0⟩ = ok c ∧ True from h.imp fun _ => And.left
  refine sweep xs _ (fun i (_ : Unit) => i) (fun _ _ => True) _ ?_ ?_ () trivial
  · intro k x _ here _
    unfold shares_relro_page_loop.body
    simp only [next_some here,bind_ok,uncurry_apply_pair,lift,flags64,bald_layout_merge_types.OutputSection.is_nobits]
    repeat' split
    all_goals first
      | exact .inl ⟨(),rfl,trivial⟩
      | exact .inr ⟨_,rfl,trivial⟩
  · intro _ _
    unfold shares_relro_page_loop.body
    simp only [next_none,bind_ok]
    exact ⟨_,rfl,trivial⟩

theorem shares_none (xs : Slice Section) (below start : Std.U64)
    (none_ : ∀ x ∈ xs.val, x.flags &&& 2#u64 ≠ 0#u64 → x.flags &&& 5#u64 ≠ 0#u64 → ¬(x.flags &&& 1024#u64 ≠ 0#u64 ∧ x.sh_type = 8#u32) →
      x.size ≠ 0#u64 → x.addr.val < start.val → x.addr.val + x.size.val ≤ below.val) : shares_relro_page xs below start = ok false := by
  unfold shares_relro_page shares_relro_page_loop
  rw [iter,bind_ok]
  suffices h : ∃ c, loop (fun i => shares_relro_page_loop.body below start i) ⟨xs,0⟩ = ok c ∧ c = false by
    obtain ⟨c,run,rfl⟩ := h
    exact run
  refine sweep xs _ (fun i (_ : Unit) => i) (fun _ _ => True) _ ?_ ?_ () trivial
  · intro k x _ here _
    refine .inl ⟨(),?_,trivial⟩
    have own := none_ x (List.mem_of_getElem? here)
    have five : (1#u64 ||| 4#u64 : Std.U64) = 5#u64 := by decide
    have sum (h : x.addr.val + x.size.val ≤ below.val) : ¬ core.num.U64.saturating_add x.addr x.size > below := by
      have := saturates x.addr x.size (by scalar_tac)
      intro bad
      have : below.val < (core.num.U64.saturating_add x.addr x.size).val := bad
      omega
    unfold shares_relro_page_loop.body
    simp only [next_some here,bind_ok,uncurry_apply_pair,lift,flags64,bald_layout_merge_types.OutputSection.is_nobits,five,
      bald_elf_types.SHT_NOBITS]
    by_cases a : x.flags &&& 2#u64 = 0#u64
    · simp [a]
    by_cases b : x.flags &&& 5#u64 = 0#u64
    · simp [a,b]
    by_cases s : x.size = 0#u64
    · by_cases c : x.flags &&& 1024#u64 = 0#u64 <;> by_cases d : x.sh_type = 8#u32 <;> simp [a,b,c,d,s]
    by_cases lt : x.addr < start
    case neg => by_cases c : x.flags &&& 1024#u64 = 0#u64 <;> by_cases d : x.sh_type = 8#u32 <;> simp [a,b,c,d,s,lt]
    by_cases t : x.flags &&& 1024#u64 ≠ 0#u64 ∧ x.sh_type = 8#u32
    · simp [a,b,t.1,t.2]
    have far := sum (own a b t s lt)
    by_cases c : x.flags &&& 1024#u64 = 0#u64
    · simp only [a,b,c,s,lt,far,bne_iff_ne,ne_eq,not_true,not_false_eq_true,ite_true,ite_false]
    · have d : ¬ x.sh_type = 8#u32 := fun d => t ⟨c,d⟩
      simp [a,b,c,d,s,lt,far]
  · intro _ _
    unfold shares_relro_page_loop.body
    simp only [next_none,bind_ok]
    exact ⟨_,rfl,rfl⟩

/-- Rounding down to a power of two. -/
theorem down (x : Std.U64) (a m : Std.U64) (k : Nat) (h : a.val = 2 ^ k) (is : m.val = a.val - 1) :
    (x &&& ~~~m).val = x.val / a.val * a.val := by
  have small : k < 64 := by
    have := a.hBounds
    rw [h] at this
    exact (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp this
  have mask : m.bv = BitVec.ofNat 64 (2 ^ k - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    change m.val = _
    rw [is,h,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.pow_lt_pow_right (by decide) small))]
  have shape : x.bv &&& ~~~m.bv = (x.bv >>> k) <<< k := by
    rw [mask]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_ofNat,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
      Nat.testBit_two_pow_sub_one,hi,decide_true,Bool.true_and]
    by_cases le : i < k
    · simp [le]
    · simp [le,show k + (i - k) = i by omega]
  change (x.bv &&& ~~~m.bv).toNat = _
  rw [shape,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,h]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) x.bv.isLt)

theorem protect (st : Usual l) (r : RelroSegment) (h : l.relro = some r) : ∃ q, relro_off_shared_page l.outsecs r l.load_align = ok q := by
  obtain ⟨k,small,page⟩ := st.align
  obtain ⟨lo,hi⟩ := st.relro r h
  have top : l.load_align.val < 2 ^ 47 := page ▸ Nat.pow_lt_pow_right (by decide) small
  have pos : 0 < l.load_align.val := page ▸ Nat.two_pow_pos k
  have wide : core.cmp.impls.OrdU64.max l.load_align 1#u64 = l.load_align :=
    UScalar.eq_of_val_eq (by simp; omega)
  obtain ⟨m,one_,one',vm⟩ := Straight.minus64 l.load_align 1#u64 (by scalar_tac)
  have floor := down r.addr l.load_align m k page (by simpa using vm)
  have near := Nat.div_add_mod r.addr.val l.load_align.val
  have rest := Nat.mod_lt r.addr.val pos
  rw [Nat.mul_comm] at near
  unfold relro_off_shared_page
  simp only [lift,bind_ok,wide,one_,one']
  split
  · exact ⟨_,rfl⟩
  split
  · exact ⟨_,rfl⟩
  obtain ⟨b,run⟩ := shares l.outsecs (r.addr &&& ~~~m) r.addr
  simp only [run,bind_ok]
  cases b with
  | false => exact ⟨_,rfl⟩
  | true =>
    simp only [ite_true]
    have e : (core.num.U64.saturating_add r.addr r.size).val = r.addr.val + r.size.val := saturates _ _ (by omega)
    have b : (core.num.U64.saturating_add (r.addr &&& ~~~m) l.load_align).val = r.addr.val / l.load_align.val * l.load_align.val + l.load_align.val := by
      rw [saturates _ _ (by rw [floor]; omega),floor]
    generalize core.num.U64.saturating_add r.addr r.size = e' at *
    generalize core.num.U64.saturating_add (r.addr &&& ~~~m) l.load_align = b' at *
    have s : (core.cmp.impls.OrdU64.min b' e').val = min b'.val e'.val := by simp
    generalize core.cmp.impls.OrdU64.min b' e' = s' at *
    obtain ⟨d,two,two',vd⟩ := Straight.minus64 s' r.addr (by scalar_tac)
    obtain ⟨o,three,three',vo⟩ := Straight.plus64 r.offset d (by scalar_tac)
    obtain ⟨z,four,four',vz⟩ := Straight.minus64 e' s' (by scalar_tac)
    exact ⟨_,by simp only [two,two',three,three',four,four',bind_ok]; rfl⟩

/-- A range that has its first page for itself stays as it is. -/
theorem protect_whole (st : Usual l) (r : RelroSegment) (alone : Alone l r) :
    relro_off_shared_page l.outsecs r l.load_align = ok r := by
  obtain ⟨k,small,page⟩ := st.align
  have pos : 0 < l.load_align.val := page ▸ Nat.two_pow_pos k
  have wide : core.cmp.impls.OrdU64.max l.load_align 1#u64 = l.load_align := UScalar.eq_of_val_eq (by simp; omega)
  obtain ⟨m,one_,one',vm⟩ := Straight.minus64 l.load_align 1#u64 (by scalar_tac)
  have floor := down r.addr l.load_align m k page (by simpa using vm)
  unfold relro_off_shared_page
  simp only [lift,bind_ok,wide,one_,one']
  split
  · rfl
  split
  · rfl
  rw [shares_none l.outsecs (r.addr &&& ~~~m) r.addr (by rw [floor]; exact alone)]
  simp only [bind_ok,Bool.false_eq_true,ite_false]

/-- The row of a protected range that shares its first page with nothing else. The file holds as much of it as of its LOAD. -/
def relroRow (l : ElfHeaderLayout) (q : RelroSegment) (r : Phdr) : Prop :=
  r.p_type.val = 0x6474e552 ∧ r.p_flags.val = 4 ∧ r.p_vaddr = q.addr ∧ r.p_memsz = q.size ∧ r.p_align.val = 1 ∧
    (r.p_filesz.val ≠ 0 → r.p_offset = q.offset) ∧
    ((∃ s ∈ l.segments.val, s.vaddr.val ≤ q.addr.val ∧ q.addr.val < s.vaddr.val + s.memsz.val) →
      ∃ s ∈ l.segments.val, s.vaddr.val ≤ q.addr.val ∧ q.addr.val < s.vaddr.val + s.memsz.val ∧
        r.p_filesz.val = min q.size.val (s.vaddr.val + s.filesz.val - q.addr.val))

theorem relro (st : Usual l) : ∃ o, relro_row l = ok o ∧ one o = one l.relro ∧
    ∀ r, o = some r → ∀ p, Held l {r with p_paddr := p} ∧ (r.p_type.val = 0x6474e552 ∧
      ∀ q, l.relro = some q → Alone l q → relroRow l q {r with p_paddr := p}) := by
  unfold relro_row
  cases h : l.relro with
  | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],rfl,by simp⟩
  | some r =>
    obtain ⟨q,run⟩ := protect st r h
    have done : ∃ c, relro_row_loop ⟨l.segments,0⟩ q.addr q.size
        ⟨bald_elf_types.PT_GNU_RELRO,4#u32,q.offset,q.addr,q.addr,q.size,q.size,1#u64⟩ = ok c ∧
        (∃ n, c = ⟨bald_elf_types.PT_GNU_RELRO,4#u32,q.offset,q.addr,q.addr,n,q.size,1#u64⟩) ∧
        ((∃ s ∈ l.segments.val, s.vaddr.val ≤ q.addr.val ∧ q.addr.val < s.vaddr.val + s.memsz.val ∧
            c.p_filesz.val = min q.size.val (s.vaddr.val + s.filesz.val - q.addr.val)) ∨
          ∀ s ∈ l.segments.val, ¬(s.vaddr.val ≤ q.addr.val ∧ q.addr.val < s.vaddr.val + s.memsz.val)) := by
      unfold relro_row_loop
      refine sweep l.segments _ (fun i (_ : Unit) => i)
        (fun k _ => ∀ s ∈ l.segments.val.take k, ¬(s.vaddr.val ≤ q.addr.val ∧ q.addr.val < s.vaddr.val + s.memsz.val)) _ ?_ ?_ () (by simp)
      · intro k s _ here before
        have mem := List.mem_of_getElem? here
        obtain ⟨_,top,le,_⟩ := st.loads s mem
        obtain ⟨a,one_,one',va⟩ := Straight.plus64 s.vaddr s.memsz (by scalar_tac)
        obtain ⟨b,two,two',vb⟩ := Straight.plus64 s.vaddr s.filesz (by scalar_tac)
        have next (no : ¬(s.vaddr.val ≤ q.addr.val ∧ q.addr.val < s.vaddr.val + s.memsz.val)) :
            ∀ x ∈ l.segments.val.take (k+1), ¬(x.vaddr.val ≤ q.addr.val ∧ q.addr.val < x.vaddr.val + x.memsz.val) := by
          intro x m
          rw [List.take_add_one,here,List.mem_append] at m
          rcases m with m | m
          · exact before x m
          · obtain rfl : x = s := by simpa using m
            exact no
        unfold relro_row_loop.body
        simp only [next_some here,bind_ok,uncurry_apply_pair,lift,one_,one',two,two']
        by_cases low : s.vaddr.val ≤ q.addr.val
        case neg => exact .inl ⟨(),by simp [low],next fun h => low h.1⟩
        by_cases high : q.addr.val < a.val
        case neg => exact .inl ⟨(),by simp [low,high],next fun h => high (by omega)⟩
        have cut : (core.num.U64.saturating_sub b q.addr).val = b.val - q.addr.val := by
          change (BitVec.ofNat 64 (b.val - q.addr.val)).toNat = _
          rw [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) b.bv.isLt)
        have least : (core.cmp.impls.OrdU64.min q.size (core.num.U64.saturating_sub b q.addr)).val = min q.size.val (b.val - q.addr.val) := by
          rw [← cut]; simp
        exact .inr ⟨_,by simp only [show s.vaddr ≤ q.addr from low,show q.addr < a from high,ite_true]; rfl,⟨_,rfl⟩,
          .inl ⟨s,mem,low,by omega,by rw [← vb]; exact least⟩⟩
      · intro _ none_
        unfold relro_row_loop.body
        simp only [next_none,bind_ok]
        exact ⟨_,rfl,⟨_,rfl⟩,.inr (by rwa [List.take_length] at none_)⟩
    obtain ⟨c,sweep_,⟨m,rfl⟩,found_⟩ := done
    refine ⟨some (if m = 0#u64 then ⟨bald_elf_types.PT_GNU_RELRO,4#u32,0#u64,q.addr,q.addr,m,q.size,1#u64⟩
      else ⟨bald_elf_types.PT_GNU_RELRO,4#u32,q.offset,q.addr,q.addr,m,q.size,1#u64⟩),?_,rfl,?_⟩
    · simp only [core.option.Try.branch,bind_ok,run,readonly,iter]
      erw [sweep_]
      simp only [bind_ok]
      split <;> rfl
    · rintro o ⟨⟩ p
      have none_ : m = 0#u64 ↔ m.val = 0 := by rw [UScalar.eq_equiv]; rfl
      refine ⟨⟨?_,fun n fits => ?_⟩,?_,fun x is alone => ?_⟩
      · split <;> simp [Quiet,bald_elf_types.PT_GNU_RELRO]
      · split
        · rename_i z
          simp only [none_.mp z]; exact Nat.zero_le _
        · rename_i some_
          obtain ⟨alone,held,all⟩ := fits.relro r h
          obtain rfl : r = q := by simpa using (protect_whole st r alone).symm.trans run
          rcases found_ with ⟨s,mem,low,high,size⟩|no
          · simp only at size ⊢
            have : m.val ≠ 0 := fun z => some_ (none_.mpr z)
            obtain ⟨place,inside⟩ := all s mem low (by omega)
            omega
          · obtain ⟨s,mem,c⟩ := held
            exact absurd c (no s mem)
      · split <;> simp [bald_elf_types.PT_GNU_RELRO]
      · obtain rfl : r = x := by simpa using is
        obtain rfl : r = q := by simpa using (protect_whole st r alone).symm.trans run
        refine ⟨by split <;> simp [bald_elf_types.PT_GNU_RELRO],by split <;> rfl,by split <;> rfl,by split <;> rfl,by split <;> rfl,?_,?_⟩
        · split
          · rename_i z; exact fun k => absurd (none_.mp z) k
          · exact fun _ => rfl
        · rintro ⟨s,mem,c⟩
          rcases found_ with ⟨t,mt,low,high,size⟩|no
          · exact ⟨t,mt,low,high,by split <;> exact size⟩
          · exact absurd c (no s mem)

/-! ## PT_LOAD -/

/-- An earlier segment whose bytes in the file share the first page of `s`. -/
def Shares (s : Segment) (page : Nat) (t : Segment) : Prop :=
  t.filesz.val ≠ 0 ∧ t.vaddr.val < s.vaddr.val ∧ s.vaddr.val / page * page < t.vaddr.val + t.filesz.val

instance (s page t) : Decidable (Shares s page t) := by unfold Shares; infer_instance

/-- Where a segment without bytes in the file starts there: at the place that
the last such segment gives the page, and else at the lowest one that fits its address. -/
def hollow (segments : List Segment) (s : Segment) (page align : Nat) : Nat :=
  match (segments.filter fun t => decide (Shares s page t)).getLast? with
  | some t => t.offset.val + (s.vaddr.val - t.vaddr.val)
  | none => s.vaddr.val % align

theorem empty (st : Usual l) (s : Segment) (mem : s ∈ l.segments.val) (p a : Std.U64) (k : Nat) (h : p.val = 2 ^ k)
    (pos' : 0 < a.val) :
    ∃ o, empty_load_offset l.segments s p a = ok o ∧ o.val = hollow l.segments.val s p.val a.val := by
  have pos : 0 < p.val := h ▸ Nat.two_pow_pos k
  have wide : core.cmp.impls.OrdU64.max p 1#u64 = p := UScalar.eq_of_val_eq (by simp; omega)
  have wide' : core.cmp.impls.OrdU64.max a 1#u64 = a := UScalar.eq_of_val_eq (by simp; omega)
  obtain ⟨m,one_,one',vm⟩ := Straight.minus64 p 1#u64 (by scalar_tac)
  have floor := down s.vaddr p m k h (by simpa using vm)
  obtain ⟨r,rem,vr⟩ := Straight.result (U64.rem_spec s.vaddr (y := a) (by omega))
  obtain ⟨_,top,_,_⟩ := st.loads s mem
  unfold empty_load_offset
  simp only [lift,bind_ok,wide,wide',one_,one',rem,iter]
  unfold empty_load_offset_loop
  refine sweep l.segments _ (fun i (b : Std.U64 × Std.U64) => (i,b.1,b.2))
    (fun n b => b.1.val = hollow (l.segments.val.take n) s p.val a.val ∧ ∀ t ∈ l.segments.val.drop n, b.2.val ≤ t.vaddr.val)
    _ ?_ ?_ (r,0#u64) ⟨by simpa [hollow] using vr,by simp⟩
  · rintro n t ⟨at_,near⟩ here ⟨is,low⟩
    obtain ⟨_,top',less,off,_⟩ := st.loads t (List.mem_of_getElem? here)
    have split_ : l.segments.val.drop n = t :: l.segments.val.drop (n+1) := by
      obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
      rw [List.drop_eq_getElem_cons lt,is]
    have take_ : l.segments.val.take (n+1) = l.segments.val.take n ++ [t] := by rw [List.take_add_one,here]; rfl
    have later : ∀ x ∈ l.segments.val.drop (n+1), t.vaddr.val ≤ x.vaddr.val := by
      have := st.sorted.sublist (List.drop_sublist n _)
      rw [split_] at this
      exact (List.pairwise_cons.mp this).1
    have low' := low t (by rw [split_]; exact List.mem_cons_self)
    have rest : ∀ x ∈ l.segments.val.drop (n+1), near.val ≤ x.vaddr.val :=
      fun x m => Nat.le_trans low' (later x m)
    have sum := saturates t.vaddr t.filesz (by omega)
    dsimp only at is ⊢
    by_cases yes : Shares s p.val t
    · obtain ⟨d,two,two',vd⟩ := Straight.minus64 s.vaddr t.vaddr (by have := yes.2.1; omega)
      obtain ⟨o,three,three',vo⟩ := Straight.plus64 t.offset d (by scalar_tac)
      refine .inl ⟨(o,t.vaddr),?_,?_,later⟩
      · obtain ⟨some_,before,page⟩ := yes
        unfold empty_load_offset_loop.body
        simp [next_some here,lift,two,two',three,three',some_,before,low',sum,floor,page]
      · rw [take_]
        simp only [hollow,List.filter_append,List.filter_cons,yes,decide_true,ite_true,List.filter_nil,List.getLast?_append,
          List.getLast?_singleton,Option.some_or]
        omega
    · refine .inl ⟨(at_,near),?_,?_,rest⟩
      · unfold empty_load_offset_loop.body
        simp only [next_some here,bind_ok,uncurry_apply_pair,lift]
        by_cases some_ : t.filesz.val = 0
        · simp [some_]
        by_cases before : t.vaddr.val < s.vaddr.val
        · have page : ¬s.vaddr.val / p.val * p.val < t.vaddr.val + t.filesz.val := fun h => yes ⟨some_,before,h⟩
          simp [some_,before,low',sum,floor,page]
        · simp [some_,before]
      · rw [take_,is]
        simp [hollow,List.filter_append,yes]
  · rintro ⟨at_,near⟩ ⟨is,_⟩
    unfold empty_load_offset_loop.body
    simp only [next_none,bind_ok,uncurry_apply_pair]
    exact ⟨_,rfl,by simpa using is⟩

/-- p_align of a LOAD. -/
def step (l : ElfHeaderLayout) (s : Segment) : Nat :=
  if l.load_align.val = 1 then max 1 s.align.val else
    if l.lld = false ∧ l.pie = false ∧ s.filesz.val = 0 ∧ ¬max l.load_align.val s.align.val ∣ s.vaddr.val then l.load_align.val else max l.load_align.val s.align.val

/-- The row of a LOAD. -/
structure LoadRow (l : ElfHeaderLayout) (s : Segment) (r : Phdr) : Prop where
  kind : r.p_type.val = 1
  flags : r.p_flags = s.flags
  offset : r.p_offset.val = if s.filesz.val ≠ 0 then s.offset.val else hollow l.segments.val s l.load_align.val (step l s)
  vaddr : r.p_vaddr = s.vaddr
  paddr : r.p_paddr = s.paddr
  filesz : r.p_filesz = s.filesz
  memsz : r.p_memsz = s.memsz
  align : r.p_align.val = step l s

theorem step_power (st : Usual l) (s : Segment) (mem : s ∈ l.segments.val) : ∃ k < 47, step l s = 2 ^ k := by
  obtain ⟨i,hi,page⟩ := st.align
  obtain ⟨_,_,_,_,j,hj,own⟩ := st.loads s mem
  have larger (a b : Nat) : max (2 ^ a) (2 ^ b) = 2 ^ max a b := by
    rcases Nat.le_total a b with h | h
    · rw [Nat.max_eq_right h,Nat.max_eq_right (Nat.pow_le_pow_right (by decide) h)]
    · rw [Nat.max_eq_left h,Nat.max_eq_left (Nat.pow_le_pow_right (by decide) h)]
  unfold step
  split
  · rcases own with e | e
    · exact ⟨0,by decide,by rw [e]; rfl⟩
    · exact ⟨max 0 j,by omega,by rw [e]; exact larger 0 j⟩
  split
  · exact ⟨i,hi,page⟩
  · rcases own with e | e
    · exact ⟨i,hi,by rw [e,page]; exact Nat.max_eq_left (Nat.zero_le _)⟩
    · exact ⟨max i j,by omega,by rw [e,page]; exact larger i j⟩

theorem load (st : Usual l) (s : Segment) (mem : s ∈ l.segments.val) : ∃ r, load_row l s = ok r ∧ LoadRow l s r := by
  obtain ⟨k,_,power⟩ := step_power st s mem
  have align : ∃ a, load_alignment l s = ok a ∧ a.val = step l s := by
    unfold step load_alignment
    by_cases one_ : l.load_align.val = 1
    · have one' : l.load_align = 1#u64 := UScalar.eq_of_val_eq one_
      refine ⟨core.cmp.impls.OrdU64.max s.align 1#u64,?_,?_⟩
      · rw [ite_eq_left one']
      · rw [ite_eq_left one_]; simp [Nat.max_comm]
    have one' : ¬l.load_align = 1#u64 := fun h => one_ (by rw [h]; rfl)
    have top : (core.cmp.impls.OrdU64.max l.load_align s.align).val = max l.load_align.val s.align.val := by simp
    have pos : (core.cmp.impls.OrdU64.max l.load_align s.align).val ≠ 0 := by
      obtain ⟨i,_,page⟩ := st.align
      have := Nat.two_pow_pos i
      omega
    have zero_ : (s.filesz = 0#u64) ↔ s.filesz.val = 0 := by rw [UScalar.eq_equiv]; rfl
    rw [ite_eq_right one',ite_eq_right one_]
    have even : core.num.U64.is_multiple_of s.vaddr (core.cmp.impls.OrdU64.max l.load_align s.align) =
        ok (decide (s.vaddr.val % (core.cmp.impls.OrdU64.max l.load_align s.align).val = 0)) := rfl
    simp only [lift,bind_ok,zero_,even]
    cases l.lld <;> cases l.pie <;> by_cases empty_ : s.filesz.val = 0 <;> by_cases on : max l.load_align.val s.align.val ∣ s.vaddr.val <;>
      simp [empty_,on,Nat.dvd_iff_mod_eq_zero.symm]
  obtain ⟨a,run,is⟩ := align
  unfold load_row
  simp only [run,bind_ok]
  by_cases none_ : s.filesz.val = 0
  · obtain ⟨j,_,page⟩ := st.align
    obtain ⟨o,run',is'⟩ := empty st s mem l.load_align a j page (is ▸ power ▸ Nat.two_pow_pos k)
    refine ⟨_,by simp only [show s.filesz = 0#u64 from UScalar.eq_of_val_eq none_,ite_true,run',bind_ok]; rfl,
      by simp [bald_elf_types.PT_LOAD],rfl,?_,rfl,rfl,?_,rfl,is⟩
    · rw [is',is]; simp [none_]
    · exact UScalar.eq_of_val_eq none_.symm
  · have ne : ¬s.filesz = 0#u64 := fun h => none_ (by rw [h]; rfl)
    exact ⟨_,by simp only [ne,ite_false]; rfl,by simp [bald_elf_types.PT_LOAD],rfl,by simp [none_],rfl,rfl,rfl,rfl,is⟩

theorem loads (st : Usual l) (rows : alloc.vec.Vec Phdr) (h : Room rows l.segments.val.length) :
    ∃ v new, push_loads rows l = ok v ∧ v.val = rows.val ++ new ∧ List.Forall₂ (LoadRow l) l.segments.val new := by
  suffices s : ∃ v, push_loads rows l = ok v ∧ ∃ new, v.val = rows.val ++ new ∧ List.Forall₂ (LoadRow l) l.segments.val new by
    obtain ⟨v,run,new,is,all⟩ := s
    exact ⟨v,new,run,is,all⟩
  unfold push_loads push_loads_loop
  rw [iter,bind_ok]
  refine sweep l.segments _ (fun i v => (i,v))
    (fun k v => ∃ new, v.val = rows.val ++ new ∧ List.Forall₂ (LoadRow l) (l.segments.val.take k) new) _ ?_ ?_ rows ⟨[],by simp,by simp⟩
  · rintro k s v here ⟨new,is,all⟩
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have count := all.length_eq
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)] at count
    obtain ⟨r,row,good⟩ := load st s (List.mem_of_getElem? here)
    obtain ⟨w,run,is'⟩ := append v r (by unfold Room at *; rw [is,List.length_append]; omega)
    refine .inl ⟨w,?_,new ++ [r],by rw [is',is,List.append_assoc],?_⟩
    · unfold push_loads_loop.body
      simp only [next_some here,bind_ok,uncurry_apply_pair]
      change Std.bind (load_row l s) (fun r => Std.bind (alloc.vec.Vec.push v r) (fun w => ok (ControlFlow.cont (_,w)))) = _
      rw [row,bind_ok,run,bind_ok]
    · rw [List.take_add_one,here]
      exact List.rel_append all (.cons good .nil)
  · rintro v ⟨new,is,all⟩
    unfold push_loads_loop.body
    simp only [next_none,bind_ok,uncurry_apply_pair]
    exact ⟨_,rfl,new,is,by rwa [List.take_length] at all⟩

/-! ## The whole table -/

/-- The row that describes the table itself. -/
def tableRow (l : ElfHeaderLayout) (r : Phdr) : Prop :=
  r.p_type.val = 6 ∧ r.p_flags.val = 4 ∧ r.p_offset.val = 64 ∧ r.p_filesz.val = 56 * l.phnum.val ∧ r.p_memsz.val = 56 * l.phnum.val ∧
    ∃ s ∈ l.segments.val, s.offset.val ≤ 64 ∧ 64 + 56 * l.phnum.val ≤ s.offset.val + s.filesz.val ∧ r.p_vaddr.val = s.vaddr.val + (64 - s.offset.val)

theorem table_ (st : Usual l) (room : l.phnum.val < 2 ^ 16) : ∃ o, table_row l = ok (.Ok o) ∧ one o = (if l.phdr then 1 else 0) ∧
    ∀ r, o = some r → ∀ p, Held l {r with p_paddr := p} ∧ tableRow l {r with p_paddr := p} := by
  unfold table_row
  cases has : l.phdr with
  | false => exact ⟨none,rfl,rfl,by simp⟩
  | true =>
    obtain ⟨s,mem,lo,hi⟩ := st.phdr has
    have ehdr : bald_layout_placement.ehdr_size l.arch = ok 64#u64 := by simp [bald_layout_placement.ehdr_size,narrow st]
    have phdr : bald_layout_placement.phdr_size l.arch = ok 56#u64 := by
      simp [bald_layout_placement.phdr_size,narrow st,bald_layout_placement.PHDR_SIZE]
    obtain ⟨m,times,vm⟩ : ∃ m, U64.checked_mul l.phnum 56#u64 = some m ∧ m.val = 56 * l.phnum.val := by
      have spec := U64.checked_mul_bv_spec l.phnum 56#u64
      cases h : U64.checked_mul l.phnum 56#u64 with
      | none => rw [h] at spec; simp at spec; scalar_tac
      | some z => rw [h] at spec; exact ⟨z,rfl,by have := spec.2.1; simp at this; omega⟩
    obtain ⟨e,plus,ve⟩ : ∃ e, U64.checked_add 64#u64 m = some e ∧ e.val = 64 + 56 * l.phnum.val := by
      have spec := U64.checked_add_bv_spec 64#u64 m
      cases h : U64.checked_add 64#u64 m with
      | none => rw [h] at spec; simp at spec; scalar_tac
      | some z => rw [h] at spec; exact ⟨z,rfl,by have := spec.2.1; simp at this; omega⟩
    let hit (s : Segment) : Bool := decide (s.offset ≤ 64#u64) && decide (e ≤ core.num.U64.saturating_add s.offset s.filesz)
    have agrees (s : Segment) :
        bald_layout_placement.header_segment.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared1SegmentBool.call_mut (64#u64,e) s =
          ok (hit s,(64#u64,e)) := by
      unfold bald_layout_placement.header_segment.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared1SegmentBool.call_mut
      by_cases a : s.offset.val ≤ 64 <;> simp [a,lift,hit] <;> rfl
    have found_ := core.slice.iter.IteratorSliceIter.find_eq
      bald_layout_placement.header_segment.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared1SegmentBool (64#u64,e) hit agrees l.segments 0 _ rfl
    obtain ⟨x,first⟩ : ∃ x, l.segments.val.find? hit = some x := by
      rw [← Option.isSome_iff_exists,List.find?_isSome]
      obtain ⟨_,top,small,off,_⟩ := st.loads s mem
      have sum := saturates s.offset s.filesz (by omega)
      have a : s.offset ≤ 64#u64 := lo
      have b : e ≤ core.num.U64.saturating_add s.offset s.filesz := by
        change e.val ≤ _
        rw [sum,ve]
        exact hi
      exact ⟨s,mem,by simp only [hit,a,b,decide_true,Bool.and_self]⟩
    rw [show l.segments.val.drop 0 = l.segments.val from rfl,first] at found_
    change core.slice.iter.IteratorSliceIter.find _ _ _ = _ at found_
    have at_ := List.mem_of_find?_eq_some first
    obtain ⟨_,top,small,off,_⟩ := st.loads x at_
    obtain ⟨ok_,whole_⟩ : x.offset.val ≤ 64 ∧ 64 + 56 * l.phnum.val ≤ x.offset.val + x.filesz.val := by
      have := List.find?_some first
      simp only [hit,Bool.and_eq_true,decide_eq_true_eq] at this
      have b : e.val ≤ (core.num.U64.saturating_add x.offset x.filesz).val := this.2
      rw [saturates x.offset x.filesz (by omega),ve] at b
      exact ⟨this.1,b⟩
    obtain ⟨d,r1,r1',vd⟩ := Straight.minus64 64#u64 x.offset ok_
    obtain ⟨v,r2,r2',vv⟩ := Straight.plus64 x.vaddr d (by rw [vd]; scalar_tac)
    obtain ⟨w,word⟩ : ∃ w, bald_elf_types.Arch.word_size l.arch = ok w := by rw [st.arch]; simp [bald_elf_types.Arch.word_size,bald_elf_types.Arch.is_32bit]
    refine ⟨some ⟨bald_elf_types.PT_PHDR,4#u32,64#u64,v,v,m,m,w⟩,?_,rfl,?_⟩
    · simp only [ite_true,ehdr,phdr,bind_ok,lift,times,plus,core.option.Option.Insts.AnyhowContextTNever.context,
        core.result.Result.Insts.CoreOpsTry.branch,bald_layout_placement.header_segment,core.slice.Slice.iter]
      erw [found_]
      simp only [bind_ok,uncurry_apply_pair,r1,r1',r2,r2',word,readonly,lift]
    · rintro r ⟨⟩ p
      exact ⟨⟨by simp [Quiet,bald_elf_types.PT_PHDR],fun n fits => by have := fits.table; change 64 + m.val ≤ n; omega⟩,
        by simp [bald_elf_types.PT_PHDR],rfl,rfl,vm,vm,x,at_,ok_,whole_,by rw [vv,vd]; rfl⟩

/-- How many rows there are, without the spare ones. Only GNU mode has rows for the nodes of `mbind`. -/
def count (l : ElfHeaderLayout) : Nat :=
  l.segments.val.length + l.note_segments.val.length + one l.tls + one l.gnu_property_sec + one l.eh_hdr_sec +
    one l.sframe_sec + one l.gnu_stack + markers l + (if l.lld then 0 else nodes l) + one l.relro + (if l.phdr then 1 else 0)

/-- The table of a static image: its LOADs, PT_TLS, PT_GNU_EH_FRAME and quiet rows. -/
structure Table (l : ElfHeaderLayout) (rows : List Phdr) : Prop where
  parts : ∃ pre loads a b index c, rows = pre ++ loads ++ a ++ l.tls.toList.map threadRow ++ b ++ index ++ c ∧
    List.Forall₂ (LoadRow l) l.segments.val loads ∧ (∀ r ∈ pre ++ a ++ b ++ c, Held l r) ∧
    ((l.eh_hdr_sec = none ∧ index = []) ∨ ∃ r, index = [r] ∧ indexRow l r)

/-- The row of the unwind index goes to the end. -/
theorem push_index (st : Usual l) {o : Option Phdr} (size : one o = one l.eh_hdr_sec) (q : ∀ r, o = some r → ∀ p, indexRow l {r with p_paddr := p})
    (rows : alloc.vec.Vec Phdr) (h : Room rows (one l.eh_hdr_sec)) : ∃ v x, push rows l o = ok v ∧ v.val = rows.val ++ x ∧
      x.length = one l.eh_hdr_sec ∧ ((l.eh_hdr_sec = none ∧ x = []) ∨ ∃ r, x = [r] ∧ indexRow l r) := by
  cases o with
  | none =>
    refine ⟨rows,[],rfl,by simp,by rw [← size]; rfl,.inl ⟨?_,rfl⟩⟩
    cases h : l.eh_hdr_sec with
    | none => rfl
    | some _ => rw [h] at size; cases size
  | some r =>
    obtain ⟨v,p,run,is,_⟩ := push_some st rows r (by rw [← size] at h; exact h)
    exact ⟨v,_,run,is,by rw [← size]; rfl,.inr ⟨_,rfl,q r rfl p⟩⟩

theorem segments (st : Static l) (room : l.phnum.val < 2 ^ 16) :
    ∃ rows, segment_rows l = ok (.Ok rows) ∧ Table l rows.val ∧ rows.val.length = count l := by
  have small := st.small
  have few {α} (o : Option α) : one o ≤ 1 := by unfold one; split <;> omega
  have marks : markers l ≤ 2 := by unfold markers; split <;> split <;> omega
  have bound_ : nodes l ≤ l.outsecs.val.length := List.length_filter_le ..
  have := few l.tls; have := few l.gnu_property_sec; have := few l.eh_hdr_sec
  have := few l.sframe_sec; have := few l.gnu_stack; have := few l.relro
  obtain ⟨n,fits,_⟩ := (Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec l.phnum)).imp
    fun _ h => And.intro h.1 (h.2.1 (by scalar_tac))
  obtain ⟨cap,rfl,_⟩ := ‹_›
  have interp_ : interp_row l = ok (.Ok none) := by
    simp [interp_row,interp,st.dynamic,core.option.Try.branch,core.option.FromResidual.from_residual]
  have riscv (v) : push_riscv v l = ok v := by simp [push_riscv,st.arch,bald_elf_types.Arch.is_riscv]
  have dynamic : dynamic_row l = ok (.Ok none) := by simp [dynamic_row,st.dynamic]
  have exidx : exidx_row l = ok none := by simp [exidx_row,st.arch,bald_elf_types.Arch.is_arm]
  have length {u v : alloc.vec.Vec Phdr} {n P} (h : Added u v n P) : v.val.length = u.val.length + n := by
    obtain ⟨_,e,rfl,_⟩ := h; rw [e,List.length_append]
  let v0 : alloc.vec.Vec Phdr := alloc.vec.Vec.with_capacity Phdr cap
  have zero : v0.val = [] := rfl
  obtain ⟨o0,p0,c0,q0⟩ := table_ st.toUsual room
  have := few o0
  obtain ⟨w0,r0,a0⟩ := push_quiet st.toUsual v0 o0 (by unfold Room; simp [zero]; omega) fun r e p => (q0 r e p).1
  have n0 := length a0
  rw [zero,List.length_nil,c0] at n0
  obtain ⟨pre,e0,_,qpre⟩ := a0
  rw [zero,List.nil_append] at e0
  obtain ⟨v1,loads_,r1,e1,all⟩ := loads st.toUsual w0 (by unfold Room; omega)
  have n1 : v1.val.length = w0.val.length + l.segments.val.length := by rw [e1,List.length_append,← all.length_eq]
  obtain ⟨o4,p4,c4,q4⟩ := property st.toUsual
  obtain ⟨o5,p5,c5,q5⟩ := index st.toUsual
  obtain ⟨o6,p6,c6,q6⟩ := sframe st.toUsual
  obtain ⟨o10,p10,c10,q10⟩ := relro st.toUsual
  have thread_length {u v : alloc.vec.Vec Phdr} (e : v.val = u.val ++ l.tls.toList.map threadRow) : v.val.length = u.val.length + one l.tls := by
    rw [e,List.length_append,List.length_map]
    cases l.tls <;> simp [one]
  cases mode : l.lld with
  | false =>
    obtain ⟨v2,r2,a2⟩ := notes st.toUsual v1 (by unfold Room; omega)
    have n2 := length a2
    obtain ⟨a,e2,_,qa⟩ := a2
    obtain ⟨v3,r3,e3⟩ := push_thread st.toUsual v2 (by unfold Room; omega)
    have n3 := thread_length e3
    obtain ⟨v4,r4,a4⟩ := push_quiet st.toUsual v3 o4 (by unfold Room; omega) fun r e p => (q4 r e p).1
    have n4 := length a4
    rw [c4] at n4
    obtain ⟨b,e4,_,qb⟩ := a4
    obtain ⟨v5,x,r5,e5,n5,idx⟩ := push_index st.toUsual c5 q5 v4 (by unfold Room; omega)
    have n5 : v5.val.length = v4.val.length + one l.eh_hdr_sec := by rw [e5,List.length_append,n5]
    obtain ⟨v6,r6,a6⟩ := push_quiet st.toUsual v5 o6 (by unfold Room; omega) fun r e p => (q6 r e p).1
    rw [c6] at a6
    have n6 := length a6
    obtain ⟨v7,r7,a7⟩ := stack st v6 (by unfold Room; omega)
    have n7 := length a7
    obtain ⟨v8,r8,a8⟩ := openbsd (l := l) v7 (by unfold Room; omega)
    replace a8 := a8.imp fun _ h => h.1
    have n8 := length a8
    obtain ⟨v9,r9,a9⟩ := mbind st.toUsual v8 (by unfold Room; omega)
    replace a9 := a9.imp fun _ h => h.1
    have n9 := length a9
    obtain ⟨v10,r10,a10⟩ := push_quiet st.toUsual v9 o10 (by unfold Room; omega) fun r e p => (q10 r e p).1
    have n10 := length a10
    rw [c10] at n10
    obtain ⟨c,ec,_,qc⟩ := (((a6.trans a7).trans a8).trans a9).trans a10
    refine ⟨v10,?_,⟨pre,loads_,a,b,x,c,?_,all,?_,idx⟩,?_⟩
    · unfold segment_rows
      simp only [fits,bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,p0,interp_,riscv,
        push_none,dynamic,exidx,mode,st.pgste,Bool.false_eq_true,ite_false,thread,p4,p5,p6,p10]
      erw [r0]
      simp only [bind_ok,push_none,riscv,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10]
    · rw [ec,e5,e4,e3,e2,e1,e0]
    · intro r mem
      simp only [List.mem_append] at mem
      rcases mem with ((h | h) | h) | h
      exacts [qpre r h,qa r h,qb r h,qc r h]
    · simp only [count,mode,Bool.false_eq_true,ite_false]
      omega
  | true =>
    obtain ⟨v3,r3,e3⟩ := push_thread st.toUsual v1 (by unfold Room; omega)
    have n3 := thread_length e3
    obtain ⟨v4,r4,a4⟩ := push_quiet st.toUsual v3 o10 (by unfold Room; omega) fun r e p => (q10 r e p).1
    have n4 := length a4
    rw [c10] at n4
    obtain ⟨b,e4,_,qb⟩ := a4
    obtain ⟨v5,x,r5,e5,n5,idx⟩ := push_index st.toUsual c5 q5 v4 (by unfold Room; omega)
    have n5 : v5.val.length = v4.val.length + one l.eh_hdr_sec := by rw [e5,List.length_append,n5]
    obtain ⟨v6,r6,a6⟩ := push_quiet st.toUsual v5 o6 (by unfold Room; omega) fun r e p => (q6 r e p).1
    rw [c6] at a6
    have n6 := length a6
    obtain ⟨v7,r7,a7⟩ := stack st v6 (by unfold Room; omega)
    have n7 := length a7
    obtain ⟨v8,r8,a8⟩ := openbsd (l := l) v7 (by unfold Room; omega)
    replace a8 := a8.imp fun _ h => h.1
    have n8 := length a8
    obtain ⟨v9,r9,a9⟩ := push_quiet st.toUsual v8 o4 (by unfold Room; omega) fun r e p => (q4 r e p).1
    have n9 := length a9
    rw [c4] at n9
    obtain ⟨v10,r10,a10⟩ := notes st.toUsual v9 (by unfold Room; omega)
    have n10 := length a10
    obtain ⟨c,ec,_,qc⟩ := (((a6.trans a7).trans a8).trans a9).trans a10
    refine ⟨v10,?_,⟨pre,loads_,[],b,x,c,?_,all,?_,idx⟩,?_⟩
    · unfold segment_rows
      simp only [fits,bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,p0,interp_,riscv,
        push_none,dynamic,exidx,mode,st.pgste,Bool.false_eq_true,ite_false,ite_true,thread,p4,p5,p6,p10]
      erw [r0]
      simp only [bind_ok,push_none,riscv,r1,r3,r4,r5,r6,r7,r8,r9,r10]
    · rw [ec,e5,e4,e3,e1,e0,List.append_nil]
    · intro r mem
      simp only [List.mem_append,List.append_nil] at mem
      rcases mem with (h | h) | h
      exacts [qpre r h,qb r h,qc r h]
    · simp only [count,mode,ite_true]
      omega

theorem number (a b : Std.U64) (h : a.val < b.val) : ∃ n : Std.U64, n.val = a.val + 1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepU64 ⟨a,b⟩ = ok (some a,⟨n,b⟩) := by
  obtain ⟨⟨o,r⟩,run,rfl,up,same⟩ := Straight.result (core.iter.range.IteratorRange.next_UScalar_some_spec (ty := .U64)
    (cloneInst := core.clone.CloneU64) (partialOrdInst := core.cmp.PartialOrdU64) (fun _ => rfl) (fun _ _ => rfl) ⟨a,b⟩ h)
  obtain ⟨c,d⟩ := r
  obtain rfl : d = b := same
  exact ⟨c,up,run⟩

theorem past (a b : Std.U64) (h : b.val ≤ a.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepU64 ⟨a,b⟩ = ok (none,⟨a,b⟩) := by
  obtain ⟨⟨o,r⟩,run,rfl,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_UScalar_none_spec (ty := .U64)
    (cloneInst := core.clone.CloneU64) (partialOrdInst := core.cmp.PartialOrdU64) (fun _ _ => rfl) ⟨a,b⟩ h)
  exact run

theorem spare (n : Std.U64) (rows : alloc.vec.Vec Phdr) (h : Room rows n.val) :
    ∃ v, program_headers_loop ⟨0#u64,n⟩ rows = ok v ∧ Added rows v n.val (fun r => Held l r ∧ r.p_type.val = 0) := by
  unfold program_headers_loop
  suffices all : ∀ k (a : Std.U64) (v : alloc.vec.Vec Phdr), n.val - a.val = k → a.val ≤ n.val → Added rows v a.val (fun r => Held l r ∧ r.p_type.val = 0) →
      ∃ w, loop (fun (x : _ × _) => program_headers_loop.body x.1 x.2) (⟨a,n⟩,v) = ok w ∧ Added rows w n.val (fun r => Held l r ∧ r.p_type.val = 0) from
    all _ 0#u64 rows rfl (Nat.zero_le _) (.none ..)
  intro k
  induction k with
  | zero =>
    intro a v left le add
    refine ⟨v,?_,by rwa [show n.val = a.val by omega]⟩
    rw [loop.eq_def]
    simp [program_headers_loop.body,past a n (by omega)]
  | succ k ih =>
    intro a v left le add
    obtain ⟨b,up,next⟩ := number a n (by omega)
    obtain ⟨w,push,is⟩ := append v ⟨bald_elf_types.PT_NULL,0#u32,0#u64,0#u64,0#u64,0#u64,0#u64,0#u64⟩
      (add.room (by unfold Room at *; omega))
    obtain ⟨z,run,done⟩ := ih b w (by omega) (by omega)
      (up ▸ add.trans ⟨[_],is,rfl,by simp [Held,Quiet,bald_elf_types.PT_NULL]⟩)
    refine ⟨z,?_,done⟩
    have round : program_headers_loop.body ⟨a,n⟩ v = ok (.cont (⟨b,n⟩,w)) := by
      simp only [program_headers_loop.body,next,blank,bind_ok,uncurry_apply_pair,push]
    rw [loop.eq_def]
    simp only [round,bind_ok]
    exact run

theorem Table.more {rows more : List Phdr} (t : Table l rows) (q : ∀ r ∈ more, Held l r) : Table l (rows ++ more) := by
  obtain ⟨pre,loads,a,b,x,c,rfl,all,quiet,idx⟩ := t.parts
  refine ⟨pre,loads,a,b,x,c ++ more,by simp,all,?_,idx⟩
  intro r mem
  simp only [← List.append_assoc] at mem
  exact (List.mem_append.mp mem).elim (quiet r) (q r)

/-- The table has exactly the number of rows for which layout left room. -/
theorem headers (st : Static l) (room : l.phnum.val < 2 ^ 16) (planned : l.phnum.val = count l + l.spare_program_headers.val) :
    ∃ rows, program_headers l = ok (.Ok rows) ∧ Table l rows.val ∧ rows.val.length = l.phnum.val := by
  obtain ⟨v,run,table,size⟩ := segments st room
  obtain ⟨w,run',add⟩ := spare l.spare_program_headers v (by unfold Room; omega)
  obtain ⟨more,is,n,q⟩ := add.imp fun _ h => h.1
  have sub : ∃ z, U64.checked_sub l.phnum l.spare_program_headers = some z ∧ z.val = count l := by
    have spec := U64.checked_sub_bv_spec l.phnum l.spare_program_headers
    cases h : U64.checked_sub l.phnum l.spare_program_headers with
    | none => rw [h] at spec; simp at spec; omega
    | some z => rw [h] at spec; exact ⟨z,rfl,by have := spec.2.1; omega⟩
  obtain ⟨z,sub,vz⟩ := sub
  have len : (UScalar.cast .U64 (alloc.vec.Vec.len v)) = z := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,vz,← size]
    exact Nat.mod_eq_of_lt (by have := alloc.vec.Vec.len_val v; simp; omega)
  refine ⟨w,?_,is ▸ table.more q,by rw [is,List.length_append,n,size]; omega⟩
  unfold program_headers
  simp only [run,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,lift,sub,
    core.option.Option.Insts.AnyhowContextTNever.context,len,bne_self_eq_false,Bool.false_eq_true,ite_false,run']

#print axioms segments
#print axioms headers
end HeaderRows
