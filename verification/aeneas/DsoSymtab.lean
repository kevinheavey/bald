import DsoVersym

/-! `.dynsym`: the symbols of a library, with their names and the hash table. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_dynamic.bald_dso_tables
open Stub (field unsigned)
variable {σ : Type} [Foreign σ] [Calls σ]

structure SymOf (l : List Std.U8) (y : bald_elf_abi.Sym) : Prop where
  label : y.st_name.val = unsigned (field l 0 4)
  info : y.st_info.val = unsigned (field l 4 1)
  other : y.st_other.val = unsigned (field l 5 1)
  sect : y.st_shndx.val = unsigned (field l 6 2)
  value : y.st_value.val = unsigned (field l 8 8)
  size : y.st_size.val = unsigned (field l 16 8)

/-- What the reader of the symbols found. -/
structure Found {σ : Type} [Foreign σ] [Calls σ] (d : List Std.U8) (e : bald_elf_abi.Ehdr) (hs : List bald_elf_abi.Shdr) (h : bald_elf_abi.Shdr) (versions : Option Std.Usize) (t : Tables) : Prop where
  stride : h.sh_entsize.val = 24
  count : t.syms.val.length * 24 = h.sh_size.val
  rows : Table 24 SymOf d h.sh_offset.val t.syms.val
  info : h.sh_info.val ≤ t.syms.val.length
  versions : ∀ n, versions = some n → n.val = t.syms.val.length
  names : ∃ s, hs[h.sh_link.val]? = some s ∧ s.sh_type.val = 3 ∧ s.sh_offset.val + s.sh_size.val ≤ d.length ∧
    (t.strtab.val = field d s.sh_offset.val s.sh_size.val ∨ s.sh_size.val = 0) ∧ t.strtab.val.getLast? = some 0#u8
  /-- The hash table is what its reader makes of the bytes of its section, for all symbols. Its filter has narrow words if the file was made from a 32-bit one. -/
  hash : ∀ g, t.hash = some g → ∃ x ∈ hs, x.sh_type.val = 0x6ffffff6 ∧ ∃ (d' bytes : Slice Std.U8) (n : Std.Usize) (c : Std.U8), d'.val = d ∧ n.val = x.sh_size.val ∧
    cast_slice (σ := σ) U8.Insts.BytemuckPodPod d' x.sh_offset n (toStr "") = ok (.Ok bytes) ∧
    e.e_ident.val[15]? = some c ∧ bald_dso_gnu_hash.GnuHash.parse (σ := σ) bytes (Slice.len t.syms) (decide (c = 1#u8)) = ok (some g)

/-- A zero byte ends the string table. -/
theorem bounded_last {nm what : Str} {t v : Slice Std.U8}
    (h : bald_elf_string_table.validate_elf_string_table nm t what = ok (.Ok v)) : v.val.getLast? = some 0#u8 := by
  rcases validated h with same_ | ⟨_,h⟩
  · unfold bald_elf_string_table.validate_elf_string_table at h
    peel h with b ends
    rcases tested h with ⟨yes,_⟩ | ⟨_,h⟩
    · rw [yes] at ends
      unfold bald_binary_read.nul_strings.nul_bounded at ends
      peel ends with o first
      peel ends with b1 zero
      rcases tested ends with ⟨_,ends⟩ | ⟨_,ends⟩
      · peel ends with o1 last
        have last : o1 = t.val.getLast? := by
          rw [← same last]
        rw [same_,← last]
        cases o1 with
        | none => cases same ends
        | some x =>
          have := same ends
          have : x = 0#u8 := by simpa using this
          rw [this]
      · cases same ends
    · peel h with e empty
      need h with yes
      have v_ := same h
      rw [yes] at empty
      have : t.val = [] := by simpa [core.slice.Slice.is_empty] using empty
      rw [this] at same_
      have : v = bald_binary_read.nul_strings.EMPTY_NAMES := by simpa using v_.symm
      rw [this] at same_
      simp [bald_binary_read.nul_strings.EMPTY_NAMES] at same_
  · rw [h]; rfl

theorem passed {T P : Type} {pred : core.ops.function.FnOnce P T Bool} {o : Option T} {p : P} {x : T}
    (h : core.option.Option.filter pred o p = ok (some x)) : o = some x := by
  cases o with
  | none => cases same h
  | some y =>
    simp only [core.option.Option.filter] at h
    obtain ⟨b,_,h⟩ := bind_ok.mp h
    cases b <;> simp at h
    rw [h]

theorem followed {T U F : Type} {f : core.ops.function.FnOnce F T (Option U)} {o : Option T} {c : F} {x : U}
    (h : core.option.Option.and_then f o c = ok (some x)) : ∃ t, o = some t ∧ f.call_once c t = ok (some x) := by
  cases o with
  | none => cases same h
  | some t => exact ⟨t,rfl,h⟩

/-- The bytes that the reader of the hash table gets are those of its section. -/
theorem hash_bytes {d bytes : Slice Std.U8} {x : bald_elf_abi.Shdr}
    (read : dynsym.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared4ShdrOptionShared5SliceU8.call_once (σ := σ) d x = ok (some bytes)) :
    ∃ n : Std.Usize, n.val = x.sh_size.val ∧ cast_slice (σ := σ) U8.Insts.BytemuckPodPod d x.sh_offset n (toStr "") = ok (.Ok bytes) := by
  unfold dynsym.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared4ShdrOptionShared5SliceU8.call_once at read
  peel read with r fits
  peel read with o kept
  pick read with size e
  subst e
  have size_ : size.val = x.sh_size.val := by
    cases r with
    | Ok y => cases same kept; exact usize_ok fits
    | Err _ => cases same kept
  peel read with r1 cast
  cases r1 with
  | Ok y => cases same read; exact ⟨size,size_,cast⟩
  | Err _ => cases same read

theorem dynsym_ok (host : Host σ) (layout : Casts σ bald_elf_abi.Sym.Insts.BytemuckPodPod 24 SymOf) {nm : Str} {d : Slice Std.U8} {eh}
    {hs : Slice bald_elf_abi.Shdr} {h : bald_elf_abi.Shdr} {versions lld t} (run : dynsym (σ := σ) nm d eh hs h versions lld = ok (.Ok t)) :
    Found (σ := σ) d.val eh hs.val h versions t := by
  unfold dynsym at run
  peel run with m size
  have size := layout.size m size
  peel run with n wide
  have n_ : n.val = 24 := by rw [← same wide,widened64,size]
  skip run with stride
  have stride : h.sh_entsize.val = 24 := by
    have : h.sh_entsize.val = n.val := by simpa using stride
    rw [this,n_]
  peel run with b whole
  need run with yes
  peel run with q quot
  obtain ⟨z,eq,times⟩ := UScalar.div_spec h.sh_size (y := n) (by omega)
  rw [eq] at quot
  cases same quot
  have whole_ : h.sh_size.val % 24 = 0 := by
    rw [yes] at whole
    simp only [core.num.U64.is_multiple_of,UScalar.is_multiple_of] at whole
    have := same whole
    rw [n_] at this; simpa using this
  rw [n_] at times
  peel run with r fits
  peel run with r1 kept
  pass run with count e
  subst e
  obtain rfl := mapped kept
  have count_ := usize_ok fits
  peel run with b1 counted
  skip run with agree
  peel run with first cast
  have first_ : first.val = h.sh_info.val := by rw [← same cast]; exact widened _
  skip run with inside
  have versions_ : ∀ n, versions = some n → n.val = count.val := by
    rintro n rfl
    have := same counted
    rw [← this] at agree
    simpa using agree
  rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
  case' inl => skip run with nonzero
  all_goals
    peel run with r2 rows
    peel run with r3 kept2
    pass run with syms e
    subst e
    obtain rfl := in_context kept2
    peel run with r4 linked
    pass run with strings e
    subst e
    peel run with r5 bound
    pass run with names e
    subst e
    peel run with i3 iter
    peel run with p found
    obtain ⟨o,it⟩ := p
    peel run with o1 data_
    peel run with o2 parsed
    peel run with hash kept3
    cases same run
    obtain ⟨len,table⟩ := cast_ok host layout rows (by decide)
    obtain ⟨s,at_,kind,room,are⟩ := linked_ok host linked
    refine ⟨stride,by dsimp only; rw [len]; omega,table,by dsimp only; rw [len]; scalar_tac,fun n h => (versions_ n h).trans len.symm,⟨s,at_,kind,room,?_,?_⟩,?_⟩
    · rcases validated bound with h | ⟨h,_⟩
      · exact .inl (h.trans are)
      · right
        have := congrArg List.length (are.symm.trans h)
        simp [field] at this; omega
    · exact bounded_last bound
    · intro g is
      dsimp only at is ⊢
      subst is
      obtain rfl := passed kept3
      obtain ⟨bytes,rfl,parsed⟩ := followed parsed
      obtain ⟨x,rfl,read⟩ := followed data_
      have first := kind_found (kind := bald_elf_types.SHT_GNU_HASH) (fun a => rfl) iter found
      have kind : x.sh_type.val = 0x6ffffff6 := by
        have := List.find?_some first.symm
        rw [of_decide_eq_true this,bald_elf_types.SHT_GNU_HASH]; rfl
      obtain ⟨n,size_,cast⟩ := hash_bytes read
      have size : Slice.len syms = count := UScalar.eq_of_val_eq (by simpa using len)
      rw [size]
      change dynsym.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU8OptionGnuHash.call_once (eh,count) bytes = _ at parsed
      unfold dynsym.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU8OptionGnuHash.call_once at parsed
      peel parsed with class_ class_at
      have there : eh.e_ident.val[15]? = some class_ := by
        rw [bald_elf_types.EI_WIDENED_ELF32] at class_at
        unfold Array.index_usize at class_at
        split at class_at
        · simp at class_at
        · rename_i y at_; rw [← same class_at]; exact at_
      exact ⟨x,List.mem_of_find?_eq_some first.symm,kind,d,bytes,n,class_,rfl,size_,cast,there,by rwa [bald_elf_types.ELFCLASS32] at parsed⟩

#print axioms dynsym_ok

end bald_dynamic.bald_dso_tables
