import ScanReads
import ParseReference
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
/-! The object that the stages of a link pass on holds the file as the scan needs it. -/
set_option linter.unusedSimpArgs false
namespace Scan.Reads
open Scan.Forms Scan.Static BaldStage bald_reloc_records bald_reloc_scan_loop
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The rows beside the object are those that `relas_for` returns for its loaded sections. -/
def Beside (u : Parsed σ) : Prop := ∀ (i : Std.Usize) h, u.file.sections.val[i.val]? = some h → h.sh_flags.val &&& 2 ≠ 0 →
  ∃ r, bald_input_types.ObjectFile.relas_for u.file i = ok (.Ok r) ∧ count r = (u.rows i.val).length ∧
    ∀ (k : Std.Usize) x, Relocations.get r k = ok (some x) → (u.rows i.val)[k.val]? = some x

omit [Calls σ] in
private theorem stored_runs {data : Slice Std.U8} {h : bald_elf_abi.Shdr} (inside : h.sh_type.val ≠ 8 → h.sh_type.val ≠ 0 → h.sh_offset.val + h.sh_size.val ≤ data.val.length) :
    ∃ x, bald_input_types.stored data h = ok x ∧ x.val.length ≤ data.val.length := by
  by_cases none_ : h.sh_type.val = 8 ∨ h.sh_type.val = 0
  · refine ⟨(Std.Array.empty Std.U8).to_slice,?_,Nat.zero_le _⟩
    unfold bald_input_types.stored
    split
    · simp only [bind_ok,ite_true]
    · simp only [bind_ok,ite_true]
    · rename_i eight zero
      rcases none_ with e | e
      · exact absurd (UScalar.eq_of_val_eq e) eight
      · exact absurd (UScalar.eq_of_val_eq e) zero
  obtain ⟨eight,zero⟩ := not_or.mp none_
  have inside := inside eight zero
  have most := data.property
  have fits {x : Std.U64} (le : x.val ≤ data.val.length) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have offset := fits (x := h.sh_offset) (by omega)
  have size := fits (x := h.sh_size) (by omega)
  obtain ⟨stop,run,wraps,sum⟩ := Straight.plusSize (UScalar.cast .Usize h.sh_offset) (UScalar.cast .Usize h.sh_size) (by rw [offset,size]; omega)
  rw [offset,size] at sum
  obtain ⟨x,ran⟩ : ∃ x, bald_input_types.stored data h = ok x := by
    unfold bald_input_types.stored
    split
    · rename_i e; exact absurd (by rw [e]; rfl) eight
    · rename_i e; exact absurd (by rw [e]; rfl) zero
    · have low : (UScalar.cast .Usize h.sh_offset : Std.Usize) ≤ stop := (UScalar.le_equiv _ _).mpr (by rw [offset,sum]; omega)
      have high : stop.val ≤ data.length := by rw [sum]; exact inside
      simp only [bind_ok,lift,run,wraps,Bool.false_eq_true,ite_false,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
      split
      · exact ⟨_,rfl⟩
      · rename_i no; exact absurd ⟨low,high⟩ no
  rw [same_stored] at ran ⊢
  have len := (stored_exact ⟨eight,zero⟩ inside ran).2
  exact ⟨x,ran,by omega⟩

private theorem bytes_run {u : Parsed σ} (raw : u.file.decompressed = none) {i : Std.Usize} {h} (at_ : u.file.sections.val[i.val]? = some h)
    (inside : h.sh_type.val ≠ 8 → h.sh_type.val ≠ 0 → h.sh_offset.val + h.sh_size.val ≤ u.file.data.val.length) :
    ∃ x, bald_input_types.ObjectFile.section_bytes u.file i = ok (.Ok x) ∧ x.val.length ≤ u.file.data.val.length := by
  obtain ⟨x,run,len⟩ := stored_runs inside
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Shdr) u.file.sections i = ok (some h) := by
    simp [core.slice.Slice.get,core.slice.index.Usize.get,at_]
  refine ⟨x,?_,len⟩
  unfold bald_input_types.ObjectFile.section_bytes
  simp only [raw,get,run,bind_ok]

omit [Calls σ] in
private theorem empty_exact (r : Relocations) : Relocations.is_empty r = ok (decide (count r = 0)) := by
  obtain ⟨n,run,is⟩ := len_exact r
  unfold Relocations.is_empty
  simp only [run,bind_ok]
  congr 1
  rw [← is]
  exact decide_eq_decide.mpr ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩

/-- What the scan reads of a section: nothing without relocations. -/
private theorem section_run {x : X86} {cx : FileCx} {i : Std.Usize} {r : Relocations} {h} (at_ : cx.obj.sections.val[i.val]? = some h) {n : Nat}
    (runs : ∃ y, bald_input_types.ObjectFile.section_bytes cx.obj i = ok (.Ok y) ∧ y.val.length ≤ n) :
    ∃ t, X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x cx i r = ok (.Ok t) ∧ t.bytes.val.length ≤ n ∧
      (count r ≠ 0 → bald_input_types.ObjectFile.section_bytes cx.obj i = ok (.Ok t.bytes)) := by
  unfold X86.Insts.Bald_reloc_scan_loopRelocScanU8.section
  rw [empty_exact]
  by_cases none_ : count r = 0
  · simp only [none_,decide_true,bind_ok,ite_true,lift]
    exact ⟨_,rfl,Nat.zero_le _,fun no => absurd rfl no⟩
  · obtain ⟨y,run,len⟩ := runs
    have head : Slice.index_usize cx.obj.sections i = ok h := by
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      obtain ⟨y,ry,vy⟩ := Straight.result (Slice.index_usize_spec cx.obj.sections i lt)
      rw [ry,vy,Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans at_)]
    have exec : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by simp only [bald_elf_types.SHF_EXECINSTR]; rw [Straight.shl _ _ (by decide)]; rfl
    have write : bald_elf_types.SHF_WRITE = ok 1#u64 := by simp only [bald_elf_types.SHF_WRITE]; rw [Straight.shl _ _ (by decide)]; rfl
    simp only [none_,decide_false,Bool.false_eq_true,ite_false,run,head,exec,write,lift,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    split <;> exact ⟨_,rfl,len,fun _ => rfl⟩

private theorem shown {b : ByteArray} {f : Relr.Elf.Objects.FileInfo} {s : Relr.Elf.Objects.Section} {x : Slice Std.U8}
    (is : bytesOf x = b.extract s.start (s.start+s.size)) (fits : s.start + s.size ≤ b.size) : Shows ⟨b,f,s⟩ (nats x) := by
  have size : x.val.length = s.size := by
    have := congrArg ByteArray.size is
    rw [ByteArray.size_extract] at this
    simp only [bytesOf,ByteArray.size,List.size_toArray,List.length_map] at this
    simp only [ByteArray.size] at fits
    omega
  have each (i : Nat) (lt : i < x.val.length) : Relr.Elf.bytes b (s.start+i) = (x.val[i]).val := by
    have at_ := congrArg (fun y : ByteArray => y.data[i]?) is
    simp only [bytesOf,ByteArray.data_extract,Array.getElem?_extract] at at_
    rw [ite_eq_left (by simp only [ByteArray.size] at fits; omega)] at at_
    unfold Relr.Elf.bytes
    rw [dite_eq_left (show s.start+i < b.size by omega)]
    rw [Array.getElem?_eq_getElem (show s.start+i < b.data.size by simp only [ByteArray.size] at fits; omega)] at at_
    simp only [List.getElem?_toArray,List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,Option.some.injEq] at at_
    change (b.data[s.start+i]'(by simp only [ByteArray.size] at fits; omega)).toNat = _
    rw [← at_]
    have := (x.val[i]).hBounds
    simp
  refine ⟨by simp [nats,size],fun p n inside => ?_⟩
  have inside : p+n ≤ s.size := by simpa [nats,size] using inside
  unfold View.read
  rw [ite_eq_left inside]
  refine List.ext_getElem (by simp [Relr.Store.read,nats,size]; omega) fun k l1 l2 => ?_
  have lt : k < n := by simpa [Relr.Store.read] using l1
  simp only [Relr.Store.read,List.getElem_map,List.getElem_range,nats,List.getElem_take,List.getElem_drop]
  rw [Nat.add_assoc]
  exact each (p+k) (by omega)

/-- The relocations that the scan reads for a section: those of a loaded one. -/
def loads (u : Parsed σ) (f : Relr.Elf.Objects.FileInfo) (n : Nat) : Nat := match f.sections[n]? with
  | some s => if s.flags &&& 2 = 0 then 0 else (u.rows n).length
  | none => 0

/-- **The scan holds the file**: what stage 79 proves about the parsed object is what `file_scanned` needs to know about it, if the object keeps no decompressed content,
its rows are those that `relas_for` returns, and names section 0 as such. -/
theorem held_of {u : Parsed σ} {b : ByteArray} {f} (read : BaldStage.Reads u b f)
    (beside : Beside u) (raw : u.file.decompressed = none)
    (extended : ∀ (n : Nat) y s, u.file.symbols.val[n]? = some y → f.symbols[n]? = some s → y.st_shndx.val = 0xffff → s.sect ≠ 0)
    (few : ∀ i < f.sections.size, (u.rows i).length < 2^32) (room : b.size + 32 ≤ Std.Usize.max)
    (x : X86) (cx : FileCx) (obj : cx.obj = u.file) : ∃ rows text, Held x cx rows text b f ∧ ∀ n, count (rows n) = loads u f n := by
  have data : u.file.data.val.length = b.size := by rw [← read.bytes]; simp [bytesOf,ByteArray.size]
  have shape := LinkReference.Edited.read_shape read.read
  have one (n : Nat) : ∃ (r : Relocations) (t : X86Section), count r = loads u f n ∧ ∀ i : Std.Usize, i.val = n → n < f.sections.size → ∃ h s, cx.obj.sections.val[i.val]? = some h ∧
      f.sections[i.val]? = some s ∧ s.index = i.val ∧ h.sh_flags.val = s.flags ∧ h.sh_size.val = s.size ∧ t.bytes.val.length + 32 ≤ Std.Usize.max ∧ count r < 2^32 ∧
      (s.flags &&& 2 ≠ 0 → bald_input_types.ObjectFile.relas_for cx.obj i = ok (.Ok r) ∧
        X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x cx i r = ok (.Ok t) ∧
        (s.kind ≠ 8 → s.kind ≠ 0 → count r ≠ 0 → Shows ⟨b,f,s⟩ (nats t.bytes)) ∧
        (s.flags &&& 0x800 = 0 → ∀ rs, LinkReference.Edited.rowsFor b f s = some rs → count r = rs.length ∧
          ∀ (k : Std.Usize) y, Relocations.get r k = ok (some y) → rs[k.val]? = some (row y))) := by
    by_cases inside : n < f.sections.size ∧ n ≤ Std.Usize.max
    swap
    · refine ⟨.Full (Slice.new _),⟨Slice.new _,false,false⟩,?_,fun i is lt => absurd ⟨lt,by have := i.hBounds; scalar_tac⟩ inside⟩
      have over : f.sections[n]? = none := by
        refine Array.getElem?_eq_none ?_
        have := u.file.sections.property
        have : u.file.sections.val.length = f.sections.size := by rw [read.sections.length_eq,Array.length_toList]
        have : u.file.sections.val.length ≤ Std.Usize.max := by scalar_tac
        omega
      simp [loads,over,count]
    obtain ⟨lt,small⟩ := inside
    let i : Std.Usize := Std.Usize.ofNatCore n (by scalar_tac)
    have is : i.val = n := by simp [i]
    have alone (j : Std.Usize) (e : j.val = n) : j = i := UScalar.eq_of_val_eq (e.trans is.symm)
    have len : u.file.sections.val.length = f.sections.size := by rw [read.sections.length_eq,Array.length_toList]
    have here : f.sections[i.val]? = some f.sections[n] := by rw [is]; exact Array.getElem?_eq_getElem lt
    have there : u.file.sections.val[i.val]? = some (u.file.sections.val[n]'(by omega)) := by rw [is]; exact List.getElem?_eq_getElem (by omega)
    have same : SameSection (u.file.sections.val[n]'(by omega)) f.sections[n] := by
      simpa using (List.forall₂_iff_get.mp read.sections).2 n (by omega) (by simpa using lt)
    have index := shape.1 _ _ here
    have own : loads u f n = if f.sections[n].flags &&& 2 = 0 then 0 else (u.rows n).length := by simp [loads,Array.getElem?_eq_getElem lt]
    have mem : f.sections[n] ∈ f.sections.toList := by simp
    generalize u.file.sections.val[n]'(by omega) = h at there same
    generalize f.sections[n] = s at here same index mem own
    by_cases loaded : s.flags &&& 2 = 0
    · refine ⟨.Full (Slice.new _),⟨Slice.new _,false,false⟩,by rw [own,ite_eq_left loaded]; rfl,fun j e _ => ?_⟩
      cases alone j e
      exact ⟨h,s,by rw [obj]; exact there,here,index,same.flags,same.size,by simp; omega,by simp [count],fun on => absurd loaded on⟩
    · obtain ⟨r,returned,size,rows_⟩ := beside i h there (by rw [same.flags]; exact loaded)
      have inside (full : s.kind ≠ 8) (used : s.kind ≠ 0) : s.start + s.size ≤ b.size := by
        have := ((bald_input_parse.header_of read.read).2.2 s mem)
        have := this.2
        omega
      obtain ⟨t,run,most,bytes⟩ := section_run (x := x) (cx := cx) (i := i) (r := r) (n := b.size) (by rw [obj]; exact there)
        (by rw [obj,← data]; exact bytes_run raw there fun a z => by rw [same.start,same.size,data]; exact inside (same.kind ▸ a) (same.kind ▸ z))
      refine ⟨r,t,by rw [own,ite_eq_right loaded,size,is],fun j e _ => ?_⟩
      cases alone j e
      refine ⟨h,s,by rw [obj]; exact there,here,index,same.flags,same.size,by omega,by rw [size,is]; exact few n lt,fun _ =>
        ⟨by rw [obj]; exact returned,run,fun full used some_ => ?_,fun plain rs is_ => ?_⟩⟩
      · have ran := bytes some_
        rw [obj] at ran
        exact shown (bytes_read read.toReadsTables raw here ⟨full,used⟩ (inside full used) ran) (inside full used)
      · have eq := read.relocations s mem loaded plain rs is_
        rw [index] at eq
        subst eq
        refine ⟨by rw [size,List.length_map],fun k y got => ?_⟩
        rw [List.getElem?_map,rows_ k y got]
        rfl
  choose rows text many all using one
  refine ⟨rows,text,⟨fun i lt => all i.val i rfl lt,fun n s here => ?_⟩,many⟩
  rw [obj]
  exact symbols_read read.toReadsTables extended n s here

#print axioms held_of
end Scan.Reads
