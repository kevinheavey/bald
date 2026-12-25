import DsoAlign
import DsoFixed
import LibraryStage

/-! Each field that Bald records about a definition is the one that the reference reads. -/
open Aeneas Aeneas.Std Result LinkBytes HashedNames
namespace bald_dynamic
open Stub (field unsigned)
open bald_dso_gnu_hash (Lookup)
open bald_dso_definitions bald_dso_tables
open bald_elf_abi (Ehdr Shdr Phdr Sym)
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo Section)
open SystemLink (Machine SharedFile SharedSymbol)
open SystemLink.Stages (LibrarySymbol)
variable {σ : Type} [Foreign σ] [Calls σ]
variable {l : Lookup} {m : Machine} {b : ByteArray} {f : FileInfo} {defs needs : List (Nat × String)} {versions : Option Section}

omit [Foreign σ] [Calls σ] in
/-- The fields of a definition that the reference reads. -/
theorem fields_ok (same : Beside l m b f defs versions) {i : Nat} (h : i < l.syms.val.length) {r : SharedSymbol}
    (run : SharedFile.symbolAt m b f defs needs versions i = .ok (some r)) (defined_ : r.defined = true) :
    let y := l.syms.val[i]
    y.st_shndx.val ≠ 0 ∧ r.version = (if 1 < versionOf l i then (called l (versionOf l i)).map letters else none) ∧
      r.binding = y.st_info.val / 16 ∧ r.kind = y.st_info.val % 16 ∧ r.visibility = y.st_other.val % 4 ∧ r.absolute = (y.st_shndx.val == 0xfff1) ∧
      r.value = y.st_value.val ∧ r.size = y.st_size.val ∧
      r.zeros = (y.st_shndx.val == 0xfff2 || y.st_size.val != 0 && (f.sections[y.st_shndx.val]?).any (·.kind == 8)) ∧
      r.align = Nat.gcd (Nat.gcd y.st_value.val (if y.st_shndx.val < f.sections.size then
        max 1 (m.format.sectionAlign b (m.format.sections b + m.format.section_*y.st_shndx.val)) else 1)) (2^30) := by
  have row := same.rows i h
  unfold SharedFile.symbolAt at run
  dsimp only at run
  obtain ⟨raw,isRaw,named_,plain_,hides,used⟩ := raw_ok same h
  have binding : f.symbols[i]!.binding = l.syms.val[i].st_info.val / 16 := by unfold Relr.Elf.Objects.Symbol.binding; rw [row.info]
  have kind : f.symbols[i]!.kind = l.syms.val[i].st_info.val % 16 := by unfold Relr.Elf.Objects.Symbol.kind; rw [row.info]
  rw [isRaw,row.sect,row.size,binding,kind,row.other,row.value] at run
  split at run
  · cases run
  split at run
  · cases run
  split at run
  · cases run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
  have version_ : l.syms.val[i].st_shndx.val ≠ 0 → (if raw % 32768 ≤ 1 then none else List.lookup (raw % 32768)
      (if (l.syms.val[i].st_shndx.val != 0) = true then defs else needs)) =
      if 1 < versionOf l i then (called l (versionOf l i)).map letters else none := by
    intro some_
    rw [ite_eq_left (show (l.syms.val[i].st_shndx.val != 0) = true by simpa using some_)]
    by_cases big : 1 < raw % 32768
    · rw [ite_eq_right (by omega),same.names _ big,named_ big,ite_eq_left (by rw [← named_ big]; exact big)]
    · rw [ite_eq_left (by omega),ite_eq_right (plain_ (by omega))]
  generalize (if raw % 32768 ≤ 1 then none else List.lookup (raw % 32768) _) = ver at run version_
  split at run
  · cases run
  cases run
  have some_ : l.syms.val[i].st_shndx.val ≠ 0 := by simpa using defined_
  exact ⟨some_,version_ some_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
omit [Calls σ] in
/-- Each definition has an alignment. -/
theorem align_some (u : SharedObject (σ := σ)) (d : DsoSym) : ∃ a, u.copy_alignment d = ok a := by
  have rest (low : Std.U32) : ∃ a, (if low > 31#u32 then ok 1#u64 else 1#u64 <<< low : Result Std.U64) = ok a := by
    by_cases big : low > 31#u32
    · exact ⟨_,ite_eq_left big⟩
    · rw [ite_eq_right big]
      have : low.val < 64 := by have : ¬ 31 < low.val := big; omega
      refine ⟨⟨1#64 <<< low.val⟩,?_⟩
      change UScalar.shiftLeft_UScalar _ _ = _
      simp only [UScalar.shiftLeft_UScalar,UScalar.shiftLeft]
      rw [ite_eq_left (show low.val < UScalarTy.U64.numBits from this)]
      rfl
  -- The shift wraps if the translation does not check overflow.
  have rest' (low : Std.U32) : (if low > 31#u32 then ok 1#u64 else ok (Std.U64.wrapping_shl 1#u64 low) : Result Std.U64) =
      ok (if low > 31#u32 then 1#u64 else Std.U64.wrapping_shl 1#u64 low) := by split <;> rfl
  let address : Std.U32 := if d.value = 0#u64 then core.num.U32.MAX else core.num.U64.trailing_zeros d.value
  let index : Std.Usize := core.convert.num.FromUsizeU16.from d.shndx
  obtain ⟨o,h1⟩ : ∃ o, core.option.Option.filter SharedObject.copy_alignment.closure.Insts.CoreOpsFunctionFnOnceTupleShared5Shared3ShdrBool
      u.sections.headers.val[index.val]? index = ok o := by
    cases u.sections.headers.val[index.val]? with
    | none => exact ⟨_,rfl⟩
    | some h =>
      simp only [core.option.Option.filter,SharedObject.copy_alignment.closure.Insts.CoreOpsFunctionFnOnceTupleShared5Shared3ShdrBool.call_once]
      exact ⟨_,Straight.pass rfl _⟩
  obtain ⟨i1,h2⟩ : ∃ i1, core.option.Option.map_or SharedObject.copy_alignment.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3ShdrU32
      o core.num.U32.MAX () = ok i1 := by
    cases o with
    | none => exact ⟨_,rfl⟩
    | some h => exact ⟨_,Straight.pass rfl _⟩
  have steps {last : Std.U32 → Result Std.U64} {a} (ends : last (core.cmp.impls.OrdU32.min address i1) = ok a) : (do
      let address ← if d.value = 0#u64 then ok core.num.U32.MAX else ok (core.num.U64.trailing_zeros d.value)
      let (i,_) ← DsoSym.location d
      let index ← lift (core.convert.num.FromUsizeU16.from i)
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Shdr) u.sections.headers index
      let section_ ← core.option.Option.filter SharedObject.copy_alignment.closure.Insts.CoreOpsFunctionFnOnceTupleShared5Shared3ShdrBool o index
      let i1 ← core.option.Option.map_or SharedObject.copy_alignment.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3ShdrU32 section_ core.num.U32.MAX ()
      let log2 ← lift (core.cmp.impls.OrdU32.min address i1)
      last log2) = ok a := by
    refine (Straight.pass (show _ = ok address by dsimp only [address]; split <;> rfl) _).trans ?_
    refine (Straight.pass (show DsoSym.location d = ok (d.shndx,d.value) from rfl) _).trans ?_
    refine (Straight.pass (show _ = ok index from rfl) _).trans ((Straight.pass (get_index _ _) _).trans ?_)
    refine (Straight.pass h1 _).trans ((Straight.pass h2 _).trans ?_)
    exact (Straight.pass (show _ = ok (core.cmp.impls.OrdU32.min address i1) from rfl) _).trans ends
  obtain ⟨a,ends⟩ := rest (core.cmp.impls.OrdU32.min address i1)
  unfold SharedObject.copy_alignment
  first
    | exact ⟨a,steps ends⟩
    | exact ⟨_,steps (rest' _)⟩

/-- The record of the claim, from what Bald keeps of a definition and what it answers about it. -/
def recorded (d : DsoSym) (grows replaces : Bool) (align : Std.U64) : LibrarySymbol :=
  { version := d.version.map fun v => letters v.val, weak := d.weak, protected_ := d.«protected», absolute := d.shndx.val == 0xfff1, kind := d.sym_type.val,
    value := d.value.val, size := d.size.val, align := align.val, readonly := d.readonly, grows, replaces }

/-- The section of a definition is as linkers write it: it is absolute, or its access is that of the segment at the address, and the section
has a power of two below 2^31 as its alignment, or 0. -/
def Placed_ (d : List Std.U8) (hs : List Shdr) (y : Sym) : Prop := y.st_shndx.val = 0xfff1 ∨ ∃ h, hs[y.st_shndx.val]? = some h ∧
  (∃ k ≤ 30, max 1 h.sh_addralign.val = 2^k) ∧ (y.st_info.val % 16 = 6 ∨
    (h.sh_flags.val &&& 1 != 0) = !within y.st_value.val (if h.sh_flags.val &&& 1 != 0 then frozen (bytes d) else SharedFile.protected_ .x86 (bytes d)))

omit [Calls σ] in
/-- Bald's record of a definition is about the symbol that the reference reads. -/
theorem is_ok {d : Slice Std.U8} {e : Ehdr} {hs : Slice Shdr} {ps : List Phdr} (headers : Headers d.val e hs.val) (programs : Programs d.val e ps)
    (secs : f.sections.toList = hs.val.mapIdx section_) {u : SharedObject (σ := σ)} {s : Source (σ := σ)} (kept : u.sections.headers = hs)
    (sections : s.sections = hs) (relro : s.relro.val = guarded ps)
    (same : Beside s.lookup .x86 (bytes d.val) f defs versions)
    {i : Nat} (h : i < s.lookup.syms.val.length) {r : SharedSymbol}
    (run : SharedFile.symbolAt .x86 (bytes d.val) f defs needs versions i = .ok (some r)) (defined_ : r.defined = true)
    (placed : Placed_ d.val hs.val s.lookup.syms.val[i]) {rec : DsoSym} (tells : Tells s i s.lookup.syms.val[i] rec)
    {file : SharedFile} (guarded_ : file.readonly = SharedFile.protected_ .x86 (bytes d.val)) :
    ∃ grows replaces align, u.enlarges_common rec = ok grows ∧ u.displaces_common rec = ok replaces ∧ u.copy_alignment rec = ok align ∧
      (recorded rec grows replaces align).is file r = true := by
  obtain ⟨some_,ver,bind_,kind,vis,abs,value,size,zeros,align⟩ := fields_ok same h run defined_
  generalize s.lookup.syms.val[i] = y at *
  have at_ (j : Nat) : (f.sections[j]?).any (·.kind == 8) = (hs.val[j]?).any (·.sh_type.val == 8) := by
    rw [← Array.getElem?_toList,secs,List.getElem?_mapIdx]
    cases hs.val[j]? <;> rfl
  have meeting : Meeting s.sections.val y r := ⟨bind_,kind,by rw [zeros,at_,sections]⟩
  have grows := enlarges_ok (u := u) tells meeting
  have replaces := displaces_ok (u := u) tells (kept.trans sections.symm) meeting
  -- What does not depend on the section.
  have done_ (a : Std.U64) (al : r.absolute = true ∨ a.val = r.align)
      (ro : r.absolute = true ∨ r.kind = 6 ∨ rec.readonly = file.readonly.any fun (a,z) => a ≤ r.value && r.value < z) :
      (recorded rec (r.meets false != .yields) (r.meets false == .replaces) a).is file r = true := by
    have v : rec.version.map (fun v => letters v.val) = r.version := by
      have : rec.version.map (fun v => letters v.val) = (rec.version.map (·.val)).map letters := by cases rec.version <;> rfl
      rw [this,ver,tells.version]; split <;> rfl
    have k : rec.sym_type.val = if r.kind = 5 then 1 else r.kind := by rw [tells.kind,kind]
    unfold LibrarySymbol.is recorded
    dsimp only
    rw [v,k,tells.weak,tells.hidden,tells.sect,tells.size,tells.value,bind_,vis,abs,value,size]
    rw [abs] at al ro
    rw [value] at ro
    generalize (y.st_shndx.val == 0xfff1) = ab at *
    cases ab with
    | true => simp; exact ⟨rfl,rfl⟩
    | false =>
      have al : a.val = r.align := by simpa using al
      rw [al]
      rcases ro with no | six | ro
      · cases no
      · simp [six]; exact ⟨rfl,rfl⟩
      · simp [ro]; exact ⟨rfl,rfl⟩
  refine ⟨r.meets false != .yields,r.meets false == .replaces,?_⟩
  rcases placed with abs_ | ⟨h',here,⟨k,small,power⟩,access⟩
  · obtain ⟨a,run_⟩ := align_some u rec
    have yes : r.absolute = true := by rw [abs,abs_]; rfl
    exact ⟨a,grows,replaces,run_,done_ a (.inl yes) (.inl yes)⟩
  · obtain ⟨a,run_,isA⟩ := align_ok tells (kept.trans sections.symm) some_ (by rw [sections]; exact here) small power
    refine ⟨a,grows,replaces,run_,done_ a (.inr ?_) (.inr ?_)⟩
    · have inside : y.st_shndx.val < hs.val.length := (List.getElem?_eq_some_iff.mp here).1
      have size_ : f.sections.size = hs.val.length := by rw [← Array.length_toList,secs,List.length_mapIdx]
      have room : e.e_shoff.val + y.st_shndx.val*64 + 64 ≤ d.val.length := by have := headers.sections.fits; omega
      have num (p n : Nat) : Relr.Elf.Format.number (Machine.format .x86) (bytes d.val) p n = number (bytes d.val) p n :=
        Relr.Elf.Format.number_little {} (bytes d.val) p n rfl
      have start : Relr.Elf.Format.sections (Machine.format .x86) (bytes d.val) = e.e_shoff.val := by
        rw [headers.file.shoff]
        have := number_field d.val (p := 0) (N := 64) (by have := headers.fits; omega) 40 8 (by decide)
        rw [Nat.zero_add] at this
        exact (num 40 8).trans this
      have own : Relr.Elf.Format.sectionAlign (Machine.format .x86) (bytes d.val)
          (Relr.Elf.Format.sections (Machine.format .x86) (bytes d.val) + Relr.Elf.Format.section_ (Machine.format .x86)*y.st_shndx.val) = h'.sh_addralign.val := by
        have row := headers.sections.row _ _ here
        rw [start,row.align,← number_field d.val room 48 8 (by decide)]
        have : e.e_shoff.val + Relr.Elf.Format.section_ (Machine.format .x86)*y.st_shndx.val + 16 + 4*8 = e.e_shoff.val + y.st_shndx.val*64 + 48 := by
          show e.e_shoff.val + 64*y.st_shndx.val + 16 + 4*8 = _; omega
        exact (num _ 8).trans (by rw [← this]; rfl)
      rw [isA,align,ite_eq_left (by rw [size_]; exact inside),own]
    · rcases access with six | access
      · exact .inl (kind.trans six)
      · refine .inr ?_
        rw [tells.readonly,sections,relro,fixed_same headers programs here access,guarded_,value]
        rfl

#print axioms fields_ok
#print axioms is_ok

end bald_dynamic
