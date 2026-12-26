import ScanFile
import LinkPreparedRows
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
/-! A section whose relocations the reference takes, after it made its thread-local accesses shorter, is one that Bald's scan takes. -/
namespace Scan.Static
open Scan.Forms bald_reloc_scan_loop bald_reloc_records bald_layout_placement
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem before_length (l : List Nat) (p n : Nat) : (before l p n).length ≤ p := by
  unfold before
  split
  · rw [List.length_take]; omega
  · exact Nat.zero_le _

private theorem gd_back {b a : List Nat} {f c} (h : gdForm b a = some (f,c)) : f.back ≤ b.length := by
  unfold gdForm at h
  dsimp only at h
  repeat' split at h
  · rename_i k; cases h; simp only [Bool.and_eq_true,beq_iff_eq] at k; rw [k.1]; exact Nat.le_refl _
  · rename_i k; cases h; simp only [Bool.and_eq_true,beq_iff_eq] at k; rw [k.1]; exact Nat.le_refl _
  · rename_i k; cases h; simp only [Bool.and_eq_true,beq_iff_eq] at k
    have := congrArg List.length k.1
    rw [List.length_drop] at this
    change b.length - (b.length - 3) = 3 at this
    change 3 ≤ b.length
    omega
  · cases h

private theorem ld_back {b a : List Nat} {f c} (h : ldForm b a = some (f,c)) : f.back ≤ b.length := by
  unfold ldForm at h
  split at h
  · cases h
  · rename_i k
    have : b = [0x48,0x8d,0x3d] := by simpa using k
    rw [this]
    repeat' split at h
    all_goals first | (cases h; exact Nat.le_refl _) | cases h

/-- The section in the file has these bytes. -/
structure Shows (v : View) (l : List Nat) : Prop where
  size : v.text.size = l.length
  read : ∀ p n, p + n ≤ l.length → v.read p n = (l.drop p).take n

theorem Shows.before {v : View} {l : List Nat} (h : Shows v l) {p : Nat} (fits : p ≤ l.length) (n : Nat) : v.before p n = Scan.Forms.before l p n := by
  unfold View.before Scan.Forms.before
  split
  · exact h.read _ _ (by omega)
  · rfl

theorem Shows.after {v : View} {l : List Nat} (h : Shows v l) {p : Nat} (fits : p + 4 ≤ l.length) (n : Nat) : v.after p n = Scan.Forms.after l p n := by
  unfold View.after Scan.Forms.after
  rw [h.read _ _ (by rw [h.size]; omega),h.size]
  by_cases le : n ≤ l.length - (p+4)
  · rw [Nat.min_eq_left le]
  · rw [Nat.min_eq_right (by omega),List.take_of_length_le (by simp),List.take_of_length_le (by simp; omega)]

/-- An access that the reference changes alone. -/
theorem single_heard {v : View} {l : List Nat} (h : Shows v l) {x : LinkReference.TlsLower.Row} {c : Change} (made : LinkReference.TlsLower.single none v x = some c)
    (inside : x.record.offset ≤ l.length) : x.record.code ∈ plain ∨ Single l x.record := by
  rcases single_needs made with e | e | ⟨e,bytes⟩ | ⟨addend,fits,forms⟩
  · exact .inl (by rw [e]; decide)
  · exact .inl (by rw [e]; decide)
  · right; left
    refine ⟨e,?_⟩
    by_cases fits : x.record.offset + 2 ≤ l.length
    · rw [← h.read _ _ fits]; exact bytes
    · unfold View.read at bytes
      rw [ite_eq_right (by rw [h.size]; exact fits)] at bytes
      cases bytes
  · rw [h.size] at fits
    simp only [h.before inside] at forms
    exact .inr (.inr ⟨addend,fits,forms⟩)

private theorem not_calls {l : List Nat} {x : LinkCrel.Record} (h : x.code ∈ plain ∨ Single l x) : x.code ≠ 19 ∧ x.code ≠ 20 := by
  rcases h with h | ⟨h,_⟩ | ⟨_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩
  · constructor <;> (intro e; rw [e] at h; revert h; decide)
  all_goals rw [h]; decide

omit [Calls σ] in
/-- An access that the reference changes together with the call in the next row. -/
theorem pair_heard {v : View} {l : List Nat} {obj : bald_input_types.ObjectFile} (h : Shows v l) {x y : LinkReference.TlsLower.Row} {c : Change}
    (made : LinkReference.TlsLower.pair none v x y = some c)
    (calls : v.symbol y.record resolver = true → Resolver obj y.record.symbol) (inside : x.record.offset + 4 ≤ l.length) : Call l obj x.record y.record := by
  obtain ⟨f,c',form,at_,code,addend,call,fits⟩ := pair_needs made
  simp only [h.before (Nat.le_trans (Nat.le_add_right _ 4) inside),h.after inside] at form
  rw [h.size] at fits
  refine ⟨f,c',?_,at_,code,addend,calls call⟩
  refine form.imp (fun ⟨e,form⟩ => ⟨e,?_⟩) fun ⟨e,form⟩ => ⟨e,?_⟩
  · unfold gd
    refine Option.filter_eq_some_iff.mpr ⟨form,?_⟩
    simp only [decide_eq_true_eq]
    refine ⟨?_,fits⟩
    rcases Option.or_eq_some_iff.mp form with form | ⟨_,form⟩ <;> exact Nat.le_trans (gd_back form) (before_length ..)
  · unfold ld
    refine Option.filter_eq_some_iff.mpr ⟨form,?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨Nat.le_trans (ld_back form) (before_length ..),fits⟩

private theorem first (l : List Std.U8) : (l.take (l.findIdx fun b => decide (b.val = 0))).map (·.val) = (l.map (·.val)).takeWhile (· != 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases z : a.val = 0
    · simp [List.findIdx_cons,z]
    · have : (a.val != 0) = true := by simpa using z
      rw [List.map_cons,List.takeWhile_cons,ite_eq_left this,← ih,List.findIdx_cons]
      simp only [z,decide_false]; rfl

omit [Foreign σ] [Calls σ] in
/-- A name is what stands in the table up to the first zero, or up to the end. -/
theorem name_exact (table : Slice Std.U8) (at_ : Std.U32) : ∃ s, bald_input_name.c_str table at_ = ok s ∧ nats s = ((nats table).drop at_.val).takeWhile (· != 0) := by
  have wide : (UScalar.cast .Usize at_).val = at_.val := by simp
  unfold bald_input_name.c_str
  simp only [lift,bind_ok]
  split
  · rename_i h
    have h : table.val.length ≤ at_.val := by
      have : (Slice.len table).val ≤ (UScalar.cast .Usize at_).val := h
      rw [wide] at this; simpa [Slice.length] using this
    refine ⟨_,rfl,?_⟩
    rw [List.drop_eq_nil_of_le (by rw [size]; exact h)]
    simp [nats,Array.to_slice,Std.Array.empty]
  · rename_i h
    have h : at_.val < table.val.length := by
      have : ¬ (Slice.len table).val ≤ (UScalar.cast .Usize at_).val := h
      rw [wide] at this; simpa [Slice.length] using this
    have le : (UScalar.cast .Usize at_).val ≤ table.length := by rw [wide]; exact Nat.le_of_lt h
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,le,ite_true,bind_ok,bald_input_name.nul_len]
    generalize e : table.drop (UScalar.cast .Usize at_) = rest
    have val : rest.val = table.val.drop at_.val := by rw [← e,← wide]; simp
    have bound : rest.val.findIdx (fun b => decide (b.val = 0)) ≤ rest.val.length := List.findIdx_le_length
    simp only [core.slice.index.SliceIndexRangeToUsizeSlice.index,Usize.ofNatCore_val_eq,Slice.length,bound,ite_true]
    refine ⟨_,rfl,?_⟩
    rw [show (nats table).drop at_.val = rest.val.map (·.val) by rw [val,nats,List.map_drop],← first]
    simp [nats,List.slice]

/-- What the reference takes and what Bald reads about the section fit together. `own` is the condition of Bald that a relocation of a thread-local
access names a thread-local symbol. -/
structure Matches (cx : FileCx) (text : X86Section) (rows : Relocations) (v : View) (rs : List LinkCrel.Record) : Prop where
  bytes : Shows v (nats text.bytes)
  count : count rows = rs.length
  get : ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) → rs[i.val]? = some (row r)
  calls : ∀ r ∈ rs, v.symbol r resolver = true → Resolver cx.obj r.symbol
  own : ∀ r ∈ rs, r.code ∈ alone → ∀ n : Std.Usize, n.val = r.symbol → Local cx.obj n
  inside : ∀ r ∈ rs, r.offset ≤ text.bytes.val.length ∧ (r.code = 19 ∨ r.code = 20 → r.offset + 4 ≤ text.bytes.val.length)

omit [Calls σ] in
/-- **What the reference takes after it made the thread-local accesses shorter, Bald's scan takes as it is.** -/
theorem heard_of_handled {cx : FileCx} {text : X86Section} {rows : Relocations} {v : View} {rs : List LinkCrel.Record} (same : Matches cx text rows v rs)
    {good : Nat → Prop} (easy : ∀ n, good n → n ∈ plain) (all : Handled none v good (rs.map (LinkReference.TlsLower.Row.mk 0))) : Heard cx text rows 0 := by
  suffices go : ∀ qs : List LinkReference.TlsLower.Row, Handled none v good qs → ∀ i, qs = (rs.drop i).map (LinkReference.TlsLower.Row.mk 0) → Heard cx text rows i from go _ all 0 rfl
  have take {i : Nat} {q : LinkReference.TlsLower.Row} {qs : List LinkReference.TlsLower.Row} (eq : q::qs = (rs.drop i).map (LinkReference.TlsLower.Row.mk 0)) :
      ∃ (n : Std.Usize) (r : bald_elf_abi.Rela), n.val = i ∧ Relocations.get rows n = ok (some r) ∧ q.record = row r ∧ row r ∈ rs ∧ rs[i]? = some (row r) ∧
        qs = (rs.drop (i+1)).map (LinkReference.TlsLower.Row.mk 0) := by
    obtain ⟨r₀,rest,cut,rfl,rfl⟩ := List.map_eq_cons_iff.mp eq.symm
    have at_ : rs[i]? = some r₀ := by have := congrArg (·[0]?) cut; simpa using this
    have lt : i < Static.count rows := by rw [same.count]; exact (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨n,vn⟩ : ∃ n : Std.Usize, n.val = i := by
      obtain ⟨len,_,vl⟩ := len_exact rows
      exact ⟨Std.Usize.ofNatCore i (by have := len.hBounds; scalar_tac),by simp⟩
    obtain ⟨r,here,_⟩ := read rows n (by omega)
    have is := same.get n r here
    rw [vn,at_] at is
    refine ⟨n,r,vn,here,Option.some.inj is,by rw [← Option.some.inj is]; exact List.mem_of_getElem? at_,by rw [at_]; exact is,?_⟩
    rw [← List.tail_drop,cut]; rfl
  have next {n : Std.Usize} {r : bald_elf_abi.Rela} (_ : rs[n.val]? = some (row r)) {o : Option bald_elf_abi.Rela}
      (at_ : ∀ j : Std.Usize, j.val = n.val + 1 → Relocations.get rows j = ok o) {j : Std.Usize} {y} (vj : j.val = n.val + 1) (here : Relocations.get rows j = ok (some y)) : o = some y := by
    have := (at_ j vj).symm.trans here
    simpa using this
  intro qs h
  induction h with
  | nil =>
    intro i eq
    refine .done ?_
    have := List.map_eq_nil_iff.mp eq.symm
    rw [List.drop_eq_nil_iff] at this
    rw [same.count]; exact this
  | @plain x rest ok _ ih =>
    intro i eq
    obtain ⟨n,r,rfl,here,is,mem,at_,tail_⟩ := take eq
    have code := easy _ ok
    rw [is] at code
    refine .step here ⟨fun no => absurd code ((by decide : ∀ n ∈ alone, n ∉ plain) _ no),(same.inside _ mem).1,fun _ _ => .inl code⟩ (fun _ => ih _ tail_) fun ⟨_,_,_,_,_,_,kind,_⟩ => ?_
    rcases kind with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] at code <;> exact absurd code (by decide)
  | @alone x rest c made _ ih =>
    intro i eq
    obtain ⟨n,r,rfl,here,is,mem,at_,tail_⟩ := take eq
    have one := single_heard same.bytes made (by rw [is]; simpa using (same.inside _ mem).1)
    rw [is] at one
    refine .step here ⟨same.own _ mem,(same.inside _ mem).1,fun _ _ => one.elim .inl fun h => .inr (.inl h)⟩ (fun _ => ih _ tail_) fun ⟨_,_,_,_,_,_,kind,_⟩ => ?_
    exact (kind.elim (fun k => (not_calls one).1 k.1) fun k => (not_calls one).2 k.1).elim
  | @pair x y rest c made _ ih =>
    intro i eq
    obtain ⟨n,r,rfl,here,is,mem,at_,tail_⟩ := take eq
    obtain ⟨j,q,vj,here',is',mem',at',tail'⟩ := take tail_
    have kind : x.record.code = 19 ∨ x.record.code = 20 := by
      obtain ⟨_,_,form,_⟩ := pair_needs made
      exact form.imp (·.1) (·.1)
    have call : Call (nats text.bytes) cx.obj (row r) (row q) := by
      rw [← is,← is']
      exact pair_heard same.bytes made (by rw [is']; exact same.calls _ mem') (by rw [is] at kind ⊢; simpa using (same.inside _ mem).2 kind)
    refine .step here ⟨same.own _ mem,(same.inside _ mem).1,fun o get => .inr (.inr ⟨q,next at_ get vj here',call⟩)⟩ (fun one => ?_) fun _ => ih _ tail'
    obtain ⟨_,_,kind,_⟩ := call
    exact (kind.elim (fun k => (not_calls one).1 k.1) fun k => (not_calls one).2 k.1).elim

/-! ## A whole file -/

/-- **The scan's translation of an object holds this file.** `rows` and `text` are what the scan reads for each section, and of the sections that the output
doesn't load it reads nothing. `held_of` in [ScanHeld](ScanHeld.lean) derives this from what stage 79 proves about the object. -/
structure Held (x : X86) (cx : FileCx) (rows : Nat → Relocations) (text : Nat → X86Section) (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) : Prop where
  sections : ∀ (i : Std.Usize), i.val < f.sections.size → ∃ h s, cx.obj.sections.val[i.val]? = some h ∧ f.sections[i.val]? = some s ∧ s.index = i.val ∧
    h.sh_flags.val = s.flags ∧ h.sh_size.val = s.size ∧
    (text i.val).bytes.val.length + 32 ≤ Std.Usize.max ∧ Static.count (rows i.val) < 2^32 ∧
    -- The scan reads the relocations of loaded sections only, and the bytes of a section only if it has relocations.
    (s.flags &&& 2 ≠ 0 → bald_input_types.ObjectFile.relas_for cx.obj i = ok (.Ok (rows i.val)) ∧
      X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x cx i (rows i.val) = ok (.Ok (text i.val)) ∧
      (s.kind ≠ 8 → s.kind ≠ 0 → Static.count (rows i.val) ≠ 0 → Shows ⟨b,f,s⟩ (nats (text i.val).bytes)) ∧
      (s.flags &&& 0x800 = 0 → ∀ rs, LinkReference.Edited.rowsFor b f s = some rs → Static.count (rows i.val) = rs.length ∧
        ∀ (k : Std.Usize) r, Relocations.get (rows i.val) k = ok (some r) → rs[k.val]? = some (row r)))
  symbols : ∀ (n : Nat) (s : Relr.Elf.Objects.Symbol), f.symbols[n]? = some s → ∃ y called, cx.obj.symbols.val[n]? = some y ∧ (s.kind = 6 → y.st_info &&& 15#u8 = 6#u8) ∧
    (s.sect = 0 → y.st_shndx = 0#u16) ∧ bald_input_types.ObjectFile.sym_name cx.obj y = ok called ∧ nats called = s.name

/-- A section that counts has rows that the loop takes. -/
theorem Held.heard {x : X86} {cx : FileCx} {rows : Nat → Relocations} {text : Nat → X86Section} {b : ByteArray} {f : Relr.Elf.Objects.FileInfo}
    (held : Held x cx rows text b f) {i : Std.Usize} {s : Relr.Elf.Objects.Section} (at_ : f.sections[i.val]? = some s) {good : Nat → Prop}
    (counts : LinkReference.Edited.Counts b f s) (stored : s.kind ≠ 0 ∧ s.flags &&& 0x800 = 0)
    (easy : ∀ n, good n → n ∈ plain) (served : LinkReference.Edited.Served good b f s) : Heard cx (text i.val) (rows i.val) 0 := by
  by_cases none_ : Static.count (rows i.val) = 0
  · exact .done (by omega)
  obtain ⟨rs,is,all,safe⟩ := served
  obtain ⟨_,s',_,at',_,_,_,_,_,more⟩ := held.sections i (Array.getElem?_eq_some_iff.mp at_).choose
  obtain rfl := Option.some.inj (at_.symm.trans at')
  obtain ⟨loaded,full,_,_⟩ := LinkReference.Edited.patched_facts counts.patched
  obtain ⟨_,_,bytes,same⟩ := more loaded
  obtain ⟨len,get⟩ := same stored.2 rs is
  have shows := bytes full stored.1 none_
  have size : s.size = (text i.val).bytes.val.length := by have := shows.size; simpa using this
  refine heard_of_handled ⟨shows,len,get,fun r _ call => ?_,fun r mr code n vn => ?_,fun r mr => ?_⟩ easy all
  · unfold View.symbol at call
    rw [Option.any_eq_true] at call
    obtain ⟨y,at_,h⟩ := call
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨z,letters,here,_,_,run,spelt⟩ := held.symbols _ _ at_
    exact ⟨z,here,letters,run,spelt.trans h.2⟩
  · have thread := (safe r mr).thread code
    rw [Option.any_eq_true] at thread
    obtain ⟨y,at_,h⟩ := thread
    obtain ⟨z,_,here,kind,sect,_⟩ := held.symbols _ _ at_
    intro w isw
    rw [vn,here] at isw
    obtain rfl := Option.some.inj isw
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    exact h.elim (fun h => .inl (kind h)) fun h => .inr (.inl (sect h.1))
  · have := safe r mr
    exact ⟨size ▸ this.inside,fun c => size ▸ this.call c⟩

/-- Where the sections of the file go. `many` counts the relocations that the scan reads for each. Bald leaves out (0) or places apart what does not count: unwind records (1), merged data (2), and what no linker copies. -/
structure Sent (x : X86) (cx : FileCx) (places : ScanTargets) (many : Nat → Nat) (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) (i : Std.Usize) : Prop where
  place : ∃ place, ScanTargets.get places i = ok (some place) ∧
    (place = 1#u32 → ∀ a, ∃ b, bald_reloc_scan_eh_x86_64.scan cx i a x.placements = ok (.Ok (),b) ∧ Within (many i.val) a b) ∧
    (place ≠ 0#u32 → place ≠ 1#u32 → place ≠ 2#u32 → ∃ index flags, PlacementTarget.output_index place = ok index ∧ cx.common.section_flags.val[index.val]? = some flags)
  counts : ∀ s, f.sections[i.val]? = some s → s.flags &&& 2 ≠ 0 → LinkReference.Edited.Counts b f s ∧ s.kind ≠ 0 ∧ s.flags &&& 0x800 = 0 ∨ many i.val = 0
  filled : ∀ s, f.sections[i.val]? = some s → s.size ≠ 0 ∨ many i.val = 0

/-- **Bald's scan of a file ends without an error** if the relocations that count can be scanned (`Served`, which `Linking.scannable` proves for
every file of a link). For a static link at fixed addresses without IFUNCs. -/
theorem file_scanned (x : X86) (first_ : x.options.initial_exec = none) (symbols absolute : Bool)
    (table : bald_reloc_scan_x86_64_classes.build_rclass false false symbols false absolute = ok x.classes)
    (cx : FileCx) (closed : Closed cx) (pic : cx.common.pic = false) (still : cx.has_ifuncs = false) (once : cx.common.all_errors = false)
    {rows : Nat → Relocations} {text : Nat → X86Section} {b : ByteArray} {f : Relr.Elf.Objects.FileInfo} (held : Held x cx rows text b f)
    {good : Nat → Prop} (easy : ∀ n, good n → n ∈ plain) (served : ∀ s ∈ f.sections.toList, LinkReference.Edited.Counts b f s → LinkReference.Edited.Served good b f s)
    (places : ScanTargets) (first last : Std.Usize) (all : core.ops.range.Range Std.Usize)
    (indices : ScanTargets.indices places = ok all) (range : first.val ≤ last.val ∧ last.val ≤ all.end.val)
    (few : last.val ≤ f.sections.size ∧ f.sections.size ≤ 2^32) (sent : ∀ i : Std.Usize, i.val < last.val → Sent x cx places (fun i => Static.count (rows i)) b f i)
    (out : demands.Demands) (space : out.absolute.val.length + total rows last.val ≤ Std.Usize.max)
    (space' : noted out + total rows last.val ≤ Std.Usize.max) :
    ∃ d, scan_sections (target (σ := σ)) x cx places ⟨first,last⟩ out = ok (.Ok (),x,d) ∧ d.got = out.got := by
  have number (i : Nat) (lt : i < last.val) : ∃ n : Std.Usize, n.val = i := ⟨Std.Usize.ofNatCore i (by scalar_tac),by simp⟩
  refine file_slots x first_ symbols absolute table cx closed pic still once places rows text first last all indices range (fun i _ lt => ?_)
    ⟨by omega,fun i lt => ?_⟩ (fun i lt => ?_) out space space'
  · obtain ⟨h,s,head,at_,_,flags,size,_,_,more⟩ := held.sections i (by omega)
    have on : h.sh_flags &&& 2#u64 ≠ 0#u64 → s.flags &&& 2 ≠ 0 := fun loaded zero =>
      loaded (UScalar.eq_of_val_eq (by rw [UScalar.val_and,flags]; exact zero))
    have goes := sent i lt
    obtain ⟨place,get,frames,output⟩ := goes.place
    refine ⟨place,h,⟨get,head,frames,output,fun l => (more (on l)).1,fun l => (more (on l)).2.1⟩,?_,fun loaded => ?_⟩
    · refine (goes.filled s at_).imp (fun some_ zero => some_ ?_) id
      rw [← size,zero]; rfl
    · rcases goes.counts s at_ (on loaded) with ⟨c,stored⟩ | none_
      · refine held.heard at_ c stored easy (served s ?_ c)
        rw [← Array.getElem?_toList] at at_
        exact List.mem_of_getElem? at_
      · exact .done (by omega)
  · obtain ⟨n,rfl⟩ := number i lt
    obtain ⟨_,_,_,_,_,_,_,_,small,_⟩ := held.sections n (by omega)
    exact small
  · obtain ⟨n,rfl⟩ := number i lt
    obtain ⟨_,_,_,_,_,_,_,room,_⟩ := held.sections n (by omega)
    exact room

#print axioms heard_of_handled
#print axioms file_scanned

/-- The possible results of definition_flags for a static link, with no
preemption, loader lookup of weak names, or indirect functions. In particular
a weak undefined name still has a flag, and a section may be absolute. -/
def StaticFlag (g : bald_resolve_types.Global) (f : Std.U8) : Prop :=
  match g.def with
  | .Section _ => f = 2#u8 ∨ f = 6#u8
  | .Common .. => f = 6#u8
  | .Absolute .. => f = 0#u8 ∨ f = 2#u8 ∨ f = 4#u8
  | .LinkerDefined => f = 0#u8 ∨ f = 2#u8 ∨ f = 6#u8
  | .WeakUndef => f = 32#u8
  | .DeferredUndef | .DiscardedCommon .. => f = 0#u8
  | .Dynamic .. => False

omit [Calls σ] in
/-- Resolution supplies the file's IDs. One pass over its globals supplies
both the bounds on flag reads and the two bit tests in the scan. -/
theorem closed_of_flags {cx : FileCx} (program : cx.shared = false) (wide : cx.obj.elf32 = false)
    (direct : cx.common.gnu_hidden_calls = false)
    (ids : ∀ id ∈ cx.globals.val, ∃ g, cx.common.resolution.globals.val[id.val]? = some g)
    (flags : List.Forall₂ StaticFlag cx.common.resolution.globals.val cx.global_flags.val) : Closed cx := by
  have named : ∀ id ∈ cx.globals.val, id.val < cx.common.resolution.globals.val.length := by
    intro id mem
    obtain ⟨_,at_⟩ := ids id mem
    exact (List.getElem?_eq_some_iff.mp at_).1
  have both (f : Std.U8) (mem : f ∈ cx.global_flags.val) : f.val % 2 = 0 ∧ f &&& 8#u8 = 0#u8 := by
    obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp at_
    obtain ⟨len,each⟩ := List.forall₂_iff_get.mp flags
    have h := each n (by omega) lt
    simp only [List.get_eq_getElem,StaticFlag] at h
    split at h
    all_goals
      first
      | contradiction
      | rw [h]; decide
      | rcases h with h | h <;> rw [h] <;> decide
      | rcases h with h | h | h <;> rw [h] <;> decide
  exact ⟨⟨program,wide,fun id mem => by rw [← (List.forall₂_iff_get.mp flags).1]; exact named id mem,named⟩,
    fun f mem => (both f mem).1,fun f mem => (both f mem).2,direct⟩

/-- A target obtained from the placement table, excluding the separate
unwind pass. Normal targets encode the complement of an output number. -/
def Routed (cx : FileCx) (places : ScanTargets) (i : Std.Usize) : Prop :=
  ∃ p : Std.U32, ScanTargets.get places i = ok (some p) ∧
    (p = 0#u32 ∨ p = 2#u32 ∨ (p > 2#u32 ∧ (~~~p).val < cx.common.section_flags.val.length))

/-- A nonempty list of relocations on a loaded input belongs to ordinary
stored content. No restriction on the kind of sections with no such rows. -/
def StoredRows (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) (many : Nat → Nat) (i : Nat) : Prop :=
  ∀ s, f.sections[i]? = some s → many i ≠ 0 →
    s.flags &&& 2 ≠ 0 ∧ s.size ≠ 0 ∧ s.kind ≠ 0 ∧ s.kind ≠ 8 ∧ s.flags &&& 0x800 = 0 ∧
    s.flags &&& 0x80000000 = 0 ∧ LinkReference.Edited.lasting s = true ∧
    LinkReference.Edited.unwinds b f s = false ∧
    (s.kind = 7 → s.flags = 2 → (LinkReference.Edited.called b f s).any LinkReference.Edited.madeNote = false)

theorem sent_of_route {x : X86} {cx : FileCx} {places : ScanTargets} {i : Std.Usize}
    {b : ByteArray} {f : Relr.Elf.Objects.FileInfo} {many : Nat → Nat}
    (route : Routed cx places i) (rows : StoredRows b f many i.val) :
    Sent x cx places many b f i := by
  obtain ⟨p,get,kind⟩ := route
  refine ⟨⟨p,get,?_,?_⟩,?_,?_⟩
  · intro one
    rw [one] at kind
    rcases kind with h | h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h.1 (by decide)
  · intro drop _ merge
    obtain ⟨large,lt⟩ := (kind.resolve_left drop).resolve_left merge
    have found : PlacementTarget.output_section p = ok (some (~~~p)) := by
      unfold PlacementTarget.output_section
      simp only [PlacementTarget.MERGE,large,ite_true,lift,bind_ok,bald_layout_merge_types.OutputSectionId.from_u32]
    have yes : massert (core.option.Option.is_some (some (~~~p))) = ok () := Straight.holds _ rfl
    have cast : (UScalar.cast .Usize (~~~p) : Std.Usize).val = (~~~p).val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have : (~~~p).val < 2^32 := (~~~p).hBounds; scalar_tac)
    refine ⟨UScalar.cast .Usize (~~~p),_,?_,List.getElem?_eq_getElem (by rw [cast]; exact lt)⟩
    unfold PlacementTarget.output_index
    simp only [*,lift,bind_ok]
  · intro s at_ _
    by_cases zero : many i.val = 0
    · exact .inr zero
    obtain ⟨alloc,filled,nonzero,full,raw,keep,lasting,plain,note⟩ := rows s at_ zero
    refine .inl ⟨⟨?_,filled,keep,fun h => ?_⟩,nonzero,raw⟩
    · simp [LinkReference.Edited.patched,alloc,full,lasting,plain]
    · have := note h.1 h.2.1
      simp [this] at h
  · intro s at_
    by_cases zero : many i.val = 0
    · exact .inr zero
    exact .inl (rows s at_ zero).2.1

#print axioms closed_of_flags
#print axioms sent_of_route

/-! The range arithmetic of bald-reloc-scan-split. The caller supplies the
section weights (zero for dropped and merged sections). Only comparisons
with 2 and 8 MiB matter, so saturation at the u64 limit is immaterial. -/
abbrev Interval := core.ops.range.Range Std.Usize

/-- Adjacent ranges with no gaps, in collection order. -/
inductive Covers (stop : Std.Usize) : Std.Usize → List Interval → Prop
  | nil : Covers stop stop []
  | cons {a b : Std.Usize} {rs} : a.val ≤ b.val → Covers stop b rs → Covers stop a (⟨a,b⟩ :: rs)

def divide (weight : Nat → Nat) (stop : Std.Usize) (start : Std.Usize) (bytes : Nat) : Nat → List Interval
  | 0 => [⟨start,stop⟩]
  | n+1 =>
    let next := stop.val - n
    let total := bytes + weight (next - 1)
    if total ≥ 2^21 ∧ 0 < n then
      let cut := Std.Usize.ofNatCore next (by unfold next; scalar_tac)
      ⟨start,cut⟩ :: divide weight stop cut 0 n
    else divide weight stop start total n

theorem divide_covers (weight : Nat → Nat) (stop start : Std.Usize) (bytes n : Nat)
    (le : start.val + n ≤ stop.val) : Covers stop start (divide weight stop start bytes n) := by
  induction n generalizing start bytes with
  | zero => exact .cons (by omega) .nil
  | succ n ih =>
    rw [divide]
    dsimp only
    split
    · refine .cons ?_ (ih _ _ ?_) <;> simp <;> omega
    · exact ih _ _ (by omega)

def ranges (size workers : Nat) (weight : Nat → Nat) (stop : Std.Usize) : List Interval :=
  if size < 2^23 ∨ workers = 1 ∨ ((List.range stop.val).map weight).sum < 2^23 then
    [⟨0#usize,stop⟩]
  else divide weight stop 0#usize 0 stop.val

theorem ranges_cover (size workers : Nat) (weight : Nat → Nat) (stop : Std.Usize) :
    Covers stop 0#usize (ranges size workers weight stop) := by
  unfold ranges
  split
  · exact .cons (Nat.zero_le _) .nil
  · exact divide_covers _ _ _ _ _ (by simp)

theorem Covers.bounds {stop a : Std.Usize} {rs} (h : Covers stop a rs) :
    a.val ≤ stop.val ∧ ∀ r ∈ rs, r.start.val ≤ r.end.val ∧ r.end.val ≤ stop.val := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons le _ ih =>
    refine ⟨Nat.le_trans le ih.1,fun r mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨le,ih.1⟩
    · exact ih.2 r mem

/-- Each job starts with a fresh accumulator. Retain the actual demands,
so a failed outer Result or a Rust error cannot count as success. -/
structure Job (σ : Type) [Foreign σ] where
  x : X86 (σ := σ)
  cx : FileCx (σ := σ)
  stop : Std.Usize
  workers : Nat
  fresh : demands.Demands

/-- Price the same inputs that scan_section visits. The fallback outside
the placement table is unused under Routed. -/
def Job.weight (j : Job σ) (n : Nat) : Nat :=
  if h : n < j.stop.val then
    let i := Std.Usize.ofNatCore n (by scalar_tac)
    match (ScanTargets.get j.x.placements i).match, j.cx.obj.sections.val[n]? with
    | .ok (some p), some header => if p = 0#u32 ∨ p = 2#u32 then 0 else header.sh_size.val
    | _, _ => 0
  else 0

def Job.parts (j : Job σ) := ranges j.cx.obj.data.val.length j.workers j.weight j.stop

def Job.run (j : Job σ) (r : Interval) : Option demands.Demands :=
  match (scan_sections (target (σ := σ)) j.x j.cx j.x.placements r j.fresh).match with
  | .ok (.Ok (),_,out) => some out
  | _ => none

def Job.collect (j : Job σ) := j.parts.mapM j.run

theorem map_success {α β : Type} {xs : List α} {run : α → Option β} {good : α → β → Prop}
    (each : ∀ x ∈ xs, ∃ y, run x = some y ∧ good x y) :
    ∃ ys, xs.mapM run = some ys ∧ List.Forall₂ good xs ys := by
  induction xs with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons x xs ih =>
    obtain ⟨y,first,hy⟩ := each x (by simp)
    obtain ⟨ys,rest,hs⟩ := ih (fun z mem => each z (by simp [mem]))
    exact ⟨y::ys,by simp [List.mapM_cons,first,rest],.cons hy hs⟩

/-- Record the native result of every part in order, including unchanged GOT requests. -/
def Job.Done (j : Job σ) (outs : List demands.Demands) : Prop :=
  List.Forall₂ (fun r out => scan_sections (target (σ := σ)) j.x j.cx j.x.placements r j.fresh =
    ok (.Ok (),j.x,out) ∧ out.got = j.fresh.got) j.parts outs

theorem Job.collected (j : Job σ)
    (each : ∀ a b : Std.Usize, a.val ≤ b.val → b.val ≤ j.stop.val →
      ∃ out, scan_sections (target (σ := σ)) j.x j.cx j.x.placements ⟨a,b⟩ j.fresh =
        ok (.Ok (),j.x,out) ∧ out.got = j.fresh.got) :
    ∃ outs, j.collect = some outs ∧ j.Done outs := by
  unfold Job.collect Job.Done
  apply map_success
  rintro ⟨a,b⟩ mem
  have bounds := (ranges_cover j.cx.obj.data.val.length j.workers j.weight j.stop).bounds.2 _ mem
  obtain ⟨out,run,got⟩ := each a b bounds.1 bounds.2
  exact ⟨out,by unfold Job.run; rw [run]; rfl,run,got⟩

#print axioms divide_covers
#print axioms ranges_cover
#print axioms Job.collected

/-- A file or a range receives a new Demands, never the accumulated
demands of earlier files. A bound for the whole file therefore suffices. -/
theorem prefix_room (many : Nat → Nat) {n m cap : Nat} (le : n ≤ m)
    (fits : ((List.range m).map many).sum ≤ cap) : ((List.range n).map many).sum ≤ cap := by
  induction le with
  | refl => exact fits
  | step _ ih =>
    simp only [List.range_succ,List.map_append,List.sum_append] at fits
    exact ih (by omega)

/-- Jobs are indexed by file position, even for duplicate objects. -/
def batch (jobs : Nat → Job σ) (count : Nat) :=
  (List.range count).mapM fun k => (jobs k).collect

theorem batch_done (jobs : Nat → Job σ) (count : Nat)
    (each : ∀ k < count, ∃ outs, (jobs k).collect = some outs ∧ (jobs k).Done outs) :
    ∃ results, batch jobs count = some results ∧
      List.Forall₂ (fun k outs => (jobs k).Done outs) (List.range count) results :=
  map_success (fun k mem => each k (List.mem_range.mp mem))

#print axioms batch_done
end Scan.Static
