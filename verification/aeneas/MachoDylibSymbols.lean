import MachoDylibCommands

/-! What a dylib without an export trie exports: its symbol table says so. -/
open Aeneas Aeneas.Std Result bald_macho_dylib LinkBytes ParseRun ControlFlow
open Stub (field)
open MachoInput (num upto read_ok num_part Rowed RowOf rowOf textAt)
open MachoLink (LibraryExport)
open MachoLink.Read (Command Row Header)
open bald_macho_types (Nlist64)
open MachoDylibCommands (Pods)
namespace MachoDylibSymbols
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-! ## The types of the sections -/

/-- The types that the headers of one segment say. -/
def Typed (command : List Std.U8) (n i : Nat) (t t' : List Std.U32) : Prop :=
  ∃ more, t' = t ++ more ∧ more.length = n-i ∧ ∀ (k : Nat) (x : Std.U32), more[k]? = some x → x.val = num (field command (72+80*(i+k)) 80) 64 4 % 256

theorem kinds_loop (pods : Pods σ) {command : List Std.U8} {n : Nat} : ∀ (m i : Nat) {it} {t t' : alloc.vec.Vec Std.U32} {o}, n - i = m → MachoInput.Headers command n i it →
    segment_kinds_loop (σ := σ) it t = ok (t',o) → (∃ e, o = some (.Err e)) ∨ o = none ∧ Typed command n i t.val t'.val := by
  intro m
  induction m with
  | zero =>
    intro i it t t' o left at_ h
    unfold segment_kinds_loop at h
    rw [loop] at h
    peel h with r step
    unfold segment_kinds_loop.body at step
    two step with x it1 go
    rcases MachoInput.headers_ok pods.toReads at_ go with ⟨rfl,_⟩ | ⟨lt,_⟩
    · cases same step
      cases same h
      exact .inr ⟨rfl,[],by simp,by simp; omega,fun _ _ e => by cases e⟩
    · omega
  | succ m ih =>
    intro i it t t' o left at_ h
    unfold segment_kinds_loop at h
    rw [loop] at h
    peel h with r step
    unfold segment_kinds_loop.body at step
    two step with x it1 go
    rcases MachoInput.headers_ok pods.toReads at_ go with ⟨_,ge⟩ | ⟨lt,⟨e,rfl⟩ | ⟨sc,rfl,is,after⟩⟩
    · omega
    · peel step with cf tried
      rcases branched.mp tried with ⟨_,no,_⟩ | ⟨e',_,rfl⟩
      · cases no
      · peel step with r1 back
        cases same step
        cases same h
        cases r1 with
        | Ok v => exact (residual back).elim
        | Err e => exact .inl ⟨e,rfl⟩
    · peel step with cf tried
      rcases branched.mp tried with ⟨_,yes,rfl⟩ | ⟨_,no,_⟩
      rotate_left
      · cases no
      cases yes
      peel step with kind e1
      peel step with t1 push
      cases same step
      have kind_ : kind.val = sc.flags.val % 256 := by
        rw [← same e1,UScalar.val_and]
        unfold bald_macho_types.SECTION_TYPE
        exact Nat.and_two_pow_sub_one_eq_mod _ 8
      rcases ih (i+1) (by omega) after h with bad | ⟨none_,more,ht,long,each⟩
      · exact .inl bad
      · refine .inr ⟨none_,kind :: more,by rw [ht,vec_pushed push]; simp,by simp; omega,?_⟩
        intro k x e
        cases k with
        | zero => cases e; rw [kind_,is.flags]; rfl
        | succ k => rw [show i+(k+1) = i+1+k by omega]; exact each k x (by simpa using e)

theorem segment_ok (pods : Pods σ) {command : Slice Std.U8} {t t' : alloc.vec.Vec Std.U32} (h : segment_kinds (σ := σ) command false t = ok (.Ok (),t')) :
    72 + 80*num command.val 64 4 ≤ command.val.length ∧ Typed command.val (num command.val 64 4) 0 t.val t'.val := by
  unfold segment_kinds at h
  peel h with r head
  onward h with it
  obtain ⟨room,at_⟩ := MachoInput.headers_open pods.toReads head
  two h with t1 o run
  rcases kinds_loop pods _ 0 rfl at_ run with ⟨e,rfl⟩ | ⟨rfl,typed⟩
  · cases same h
  · cases same h; exact ⟨room,typed⟩

theorem segment_code : bald_macho_types.LC_SEGMENT_64.val = 0x19 := by unfold bald_macho_types.LC_SEGMENT_64; rfl

/-- The types of all sections are those that the Lean linker reads. -/
def Same (d : ByteArray) (cs : List Command) (t t' : List Std.U32) : Prop :=
  ∀ out parts, cs.foldlM (fun found c => do
    if c.code != MachoLink.Read.segment then return found
    let table ← CoreLink.slice c.data 72 (80*(← CoreLink.field c.data 64 4))
    let more ← (Array.range (table.size/80)).mapM fun i => do MachoLink.Read.readSection d (← CoreLink.slice table (80*i) 80)
    return found++more) out = Except.ok parts → t.map (·.val) = out.toList.map (fun s => s.1.flags % 256) → t'.map (·.val) = parts.toList.map (fun s => s.1.flags % 256)

theorem section_flags {d head : ByteArray} {r} (run : MachoLink.Read.readSection d head = .ok r) : CoreLink.field head 64 4 = .ok r.1.flags := by
  unfold MachoLink.Read.readSection at run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨_,h1,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
  rw [← Except.ok.inj run]
  exact h1

/-- One segment, as the Lean linker reads it. -/
theorem one_segment {d : ByteArray} {s : Slice Std.U8} {c : Command} {t t1 : List Std.U32} {out out1 : Array (MachoLink.Section × Nat × Nat)}
    (typed : 72 + 80*num s.val 64 4 ≤ s.val.length ∧ Typed s.val (num s.val 64 4) 0 t t1) (is : bytes s.val = c.data) (lean : (do
      let table ← CoreLink.slice c.data 72 (80*(← CoreLink.field c.data 64 4))
      let more ← (Array.range (table.size/80)).mapM fun i => do MachoLink.Read.readSection d (← CoreLink.slice table (80*i) 80)
      return out++more) = Except.ok out1) (old : t.map (·.val) = out.toList.map (fun s => s.1.flags % 256)) : t1.map (·.val) = out1.toList.map (fun s => s.1.flags % 256) := by
    obtain ⟨cnt,hn,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨table,cut,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨here,read,lean⟩ := CoreLink.bind_ok.mp lean
    cases lean
    rw [← is] at hn cut
    obtain rfl := MachoInput.field_num hn
    obtain ⟨_,rfl⟩ := CoreLink.slice_ok cut
    obtain ⟨room,added,ht,long,each⟩ := typed
    rw [LinkFields.bytes_extract] at read
    rw [show (bytes (field s.val 72 (80*num s.val 64 4))).size/80 = num s.val 64 4 by rw [bytes_size,MachoInput.field_length room]; omega] at read
    obtain ⟨len,ones⟩ := MachoLink.Bald.array_mapM_ok read
    rw [ht]
    simp only [List.map_append,Array.toList_append,old]
    congr 1
    apply List.ext_getElem?
    intro k
    have len : here.size = num s.val 64 4 := by simpa using len
    cases e : added[k]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp e
      rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]
    | some x =>
      have lt := (List.getElem?_eq_some_iff.mp e).1
      have lt : k < num s.val 64 4 := by omega
      obtain ⟨r,there,run⟩ := ones k k (by simp [lt])
      obtain ⟨head,cut,run⟩ := CoreLink.bind_ok.mp run
      obtain ⟨fits,rfl⟩ := CoreLink.slice_ok cut
      rw [LinkFields.bytes_extract] at run
      have x_ := each k x e
      have flags : r.1.flags = num (field s.val (72+80*(0+k)) 80) 64 4 := by
        rw [show 72+80*(0+k) = 72+80*k by omega,← MachoInput.field_field _ 72 (80*num s.val 64 4) (80*k) 80 (by omega)]
        exact MachoInput.field_num (section_flags run)
      rw [List.getElem?_map,e,List.getElem?_map,Array.getElem?_toList,there]
      simp [x_,flags]

theorem sections_loop (pods : Pods σ) {d : ByteArray} {size : Nat} {data : List Std.U8} : ∀ {cs : List Command} {n p : Nat} {t t' : alloc.vec.Vec Std.U32} {it : bald_macho_read.Commands} {o},
    MachoInput.Standing data size n p it → MachoLink.Read.Walk (bytes (field data 32 size)) n p cs →
    section_kinds_loop (σ := σ) false bald_macho_types.LC_SEGMENT_64 t it = ok (t',o) → (∀ x, o ≠ some (.Ok x)) ∧ (o = none → Same d cs t.val t'.val) := by
  intro cs
  induction cs with
  | nil =>
    intro n p t t' it o at_ walk h
    unfold section_kinds_loop at h
    rw [loop] at h
    peel h with r step
    unfold section_kinds_loop.body at step
    two step with o it1 go
    rcases MachoInput.next_ok pods.toReads at_ walk go with ⟨_,rfl⟩ | ⟨_,_,_,_,_,_,_,no,_⟩
    · cases same step
      cases same h
      exact ⟨fun _ e => (by cases e),fun _ out parts e s => by cases e; exact s⟩
    · cases no
  | cons c rest ih =>
    intro n p t t' it o at_ walk h
    unfold section_kinds_loop at h
    rw [loop] at h
    peel h with r step
    unfold section_kinds_loop.body at step
    two step with o it1 go
    rcases MachoInput.next_ok pods.toReads at_ walk go with ⟨no,_⟩ | ⟨off,lc,s,c',rest',q,m,same_,rfl,is,data_,more,after⟩
    · cases no
    cases same_
    try dsimp only at step
    rcases tested step with ⟨yes,step⟩ | ⟨no,step⟩
    · have code : c.code = 0x19 := by rw [← is,yes]; exact segment_code
      two step with r1 t1 run
      peel step with cf tried
      rcases branched.mp tried with ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      · cases same step
        obtain ⟨a,b⟩ := ih after more h
        refine ⟨a,fun e out parts lean old => ?_⟩
        rw [List.foldlM_cons] at lean
        obtain ⟨out1,one,lean⟩ := CoreLink.bind_ok.mp lean
        refine b e out1 parts lean ?_
        rw [ite_eq_right (by simp [MachoLink.Read.segment,code])] at one
        exact one_segment (segment_ok pods run) data_ one old
      · peel step with r2 back
        cases same step
        cases same h
        exact ⟨fun x e => (by cases e; exact residual back),fun e => (by cases e)⟩
    · have code : c.code ≠ 0x19 := fun e => no (UScalar.eq_of_val_eq (is.trans (e.trans segment_code.symm)))
      cases same step
      obtain ⟨a,b⟩ := ih after more h
      refine ⟨a,fun e out parts lean old => ?_⟩
      rw [List.foldlM_cons] at lean
      obtain ⟨out1,one,lean⟩ := CoreLink.bind_ok.mp lean
      rw [ite_eq_left (by simpa [MachoLink.Read.segment] using code)] at one
      cases one
      exact b e out parts lean old

theorem is_wide {d : List Std.U8} {hdr : bald_macho_types.MachHeader64} {head : Header} (is : MachoInput.HeaderOf d hdr) (lean : MachoLink.Read.readHeader (bytes d) = .ok head) : ¬ hdr.magic = bald_macho_types.MH_MAGIC := by
  obtain ⟨_,_,_,_,_,magic,_⟩ := MachoLink.Read.header_walk lean
  intro no
  have magic_ : hdr.magic.val = 0xfeedfacf := is.magic.trans (MachoInput.field_num magic).symm
  rw [no] at magic_
  unfold bald_macho_types.MH_MAGIC at magic_
  simp at magic_

theorem section_kinds_ok (pods : Pods σ) {d : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} {kinds : alloc.vec.Vec Std.U32} {head : Header}
    (is : MachoInput.HeaderOf d.val hdr) (lean : MachoLink.Read.readHeader (bytes d.val) = .ok head) (h : section_kinds (σ := σ) d hdr = ok (.Ok kinds))
    {parts} (all : head.sections (bytes d.val) = .ok parts) : kinds.val.map (·.val) = parts.toList.map (fun s => s.1.flags % 256) := by
  have wide := is_wide is lean
  unfold section_kinds at h
  simp only [wide,ite_false,decide_false] at h
  peel h with seg e
  cases same e
  peel h with r found
  peel h with cf tried
  rcases branched.mp tried with ⟨it,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  case inr => exact (residual h).elim
  try dsimp only at h
  obtain ⟨size,count,at_,walk⟩ := MachoInput.iter_ok is lean found
  two h with k1 o go
  obtain ⟨no,same_⟩ := sections_loop pods (d := bytes d.val) at_ walk go
  cases o with
  | some r => exact absurd (congrArg some (same h)) (no _)
  | none =>
    cases same h
    unfold Header.sections at all
    rw [← Array.foldlM_toList] at all
    exact same_ rfl _ _ all rfl

/-! ## The symbols -/

theorem same_ {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a b : α) : (a != b) = !decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem stab_is (s) (y : Nlist64) : bald_macho_types.Nlist64.is_stab y = ok (rowOf s y).stab := by
  unfold bald_macho_types.Nlist64.is_stab bald_macho_types.N_STAB
  simp only [lift,Std.bind_ok,Row.stab,rowOf,same_,UScalar.eq_equiv,UScalar.val_and]
  rfl
theorem ext_is (s) (y : Nlist64) : bald_macho_types.Nlist64.is_ext y = ok (rowOf s y).external := by
  unfold bald_macho_types.Nlist64.is_ext bald_macho_types.N_EXT
  simp only [lift,Std.bind_ok,Row.external,rowOf,same_,UScalar.eq_equiv,UScalar.val_and]
  rfl
theorem absolute_is (s) (y : Nlist64) : bald_macho_types.Nlist64.is_absolute y = ok ((rowOf s y).kind == 0x2) := by
  unfold bald_macho_types.Nlist64.is_absolute bald_macho_types.Nlist64.n_type_field bald_macho_types.N_TYPE bald_macho_types.N_ABS
  simp only [lift,Std.bind_ok,Row.kind,rowOf,UScalar.eq_equiv,UScalar.val_and]
  rfl
theorem defined_is (s) (y : Nlist64) : bald_macho_types.Nlist64.is_defined_sect y = ok ((rowOf s y).kind == 0xe) := by
  unfold bald_macho_types.Nlist64.is_defined_sect bald_macho_types.Nlist64.n_type_field bald_macho_types.N_TYPE bald_macho_types.N_SECT
  simp only [lift,Std.bind_ok,Row.kind,rowOf,UScalar.eq_equiv,UScalar.val_and]
  rfl

theorem is_export_ok (s) {y : Nlist64} {b} (h : is_export y = ok b) : b = !((rowOf s y).stab || !(rowOf s y).external || !((rowOf s y).kind == 0xe || (rowOf s y).kind == 0x2)) := by
  unfold is_export at h
  rw [stab_is s,ext_is s,defined_is s,absolute_is s] at h
  simp only [Std.bind_ok] at h
  cases e1 : (rowOf s y).stab <;> cases e2 : (rowOf s y).external <;> cases e3 : (rowOf s y).kind == 0xe <;> rw [e1,e2,e3] at h <;> (rw [← same h]; simp)

theorem weak_bit (x : Std.U16) : ((x &&& bald_macho_types.N_WEAK_DEF) != 0#u16) = x.val.testBit 7 := by
  have v : (x &&& bald_macho_types.N_WEAK_DEF).val = (x.val.testBit 7).toNat * 2^7 := by
    rw [← Nat.and_two_pow,UScalar.val_and]
    unfold bald_macho_types.N_WEAK_DEF
    rfl
  rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,UScalar.eq_equiv,v]
  cases x.val.testBit 7 <;> decide

theorem one_less {a c : Std.Usize} (h : a - 1#usize = ok c) : c.val = a.val - 1 := by
  have total := UScalar.sub_equiv a 1#usize
  rw [h] at total
  simp at total
  omega

theorem one_wrapped {a c : Std.Usize} (h : lift (Std.Usize.wrapping_sub a 1#usize) = ok c) (le : 1 ≤ a.val) : c.val = a.val - 1 := by
  have high := a.hBounds
  have wide : 1 ≤ 2^UScalarTy.Usize.numBits := Nat.one_le_two_pow
  rw [← same h]
  simp only [Std.Usize.wrapping_sub,UScalar.wrapping_sub_val_eq,UScalar.size_def]
  rw [show a.val + (2^UScalarTy.Usize.numBits - (1#usize : Std.Usize).val) = (a.val - 1) + 2^UScalarTy.Usize.numBits by rw [show (1#usize : Std.Usize).val = 1 from rfl]; omega,Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- The name up to its zero. -/
theorem memchr_upto {s t : Slice Std.U8} {o n} (h : memchr_1.memchr.memchr 0#u8 s = ok o) (some_ : o = some n) (cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s ⟨n⟩ = ok t) :
    t.val = upto s.val := by
  have t_ : t.val = s.val.take n.val := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at cut
    split at cut
    · cases same cut; simp [List.slice]
    · exact (failed cut).elim
  have h := same h
  rw [some_] at h
  split at h
  · have n_ : n.val = s.val.findIdx (· == 0#u8) := by
      cases h
      exact UScalar.ofNatCore_val_eq _
    rw [t_,n_,← MachoInput.upto_prefix,MachoInput.upto_length]
    congr 2
    funext x; by_cases e : x = 0#u8 <;> simp [e]
  · cases h

/-- What the Lean linker takes from a row. -/
def exported (parts : List (MachoLink.Section × Nat × Nat)) (r : Row) : Option LibraryExport :=
  if r.stab || !r.external || !(r.kind == 0xe || r.kind == 0x2) then none
  else some ⟨r.name,r.desc.testBit 7,r.kind == 0xe && r.sect != 0 && (((parts.map (·.1))[r.sect-1]?).any fun s => s.flags % 256 == 0x13)⟩

/-- Bald's lists have these exports more, and nothing else has changed. -/
structure Offered (f f' : MachoDylib) (es : List LibraryExport) : Prop where
  rest : f' = { f with exports := f'.exports, weak_exports := f'.weak_exports, thread_local_exports := f'.thread_local_exports }
  all : f'.exports.val.map (fun v => CoreLink.spell (bytes v.val)) = f.exports.val.map (fun v => CoreLink.spell (bytes v.val)) ++ es.map (·.name)
  weak : f'.weak_exports.val.map (fun v => CoreLink.spell (bytes v.val)) = f.weak_exports.val.map (fun v => CoreLink.spell (bytes v.val)) ++ (es.filter (·.weak)).map (·.name)
  tlv : f'.thread_local_exports.val.map (fun v => CoreLink.spell (bytes v.val)) = f.thread_local_exports.val.map (fun v => CoreLink.spell (bytes v.val)) ++ (es.filter (·.threadLocal)).map (·.name)

theorem symbol_export_ok {nm : Str} {strings : Slice Std.U8} {kinds : Slice Std.U32} {i : Std.Usize} {y : Nlist64} {f f' : MachoDylib} {parts : List (MachoLink.Section × Nat × Nat)}
    (h : symbol_export nm strings kinds i y f = ok (.Ok (),f')) (kinds_ : kinds.val.map (·.val) = parts.map (fun s => s.1.flags % 256)) :
    Offered f f' (exported parts (rowOf strings.val y)).toList := by
  unfold symbol_export at h
  peel h with p e1
  have p_ : p.val = y.n_strx.val := by rw [← same e1]; exact widened _
  rcases tested h with ⟨_,h⟩ | ⟨inside,h⟩
  · exfalso
    peel h with a c1
    peel h with a c2
    peel h with a c3
    peel h with a c4
    peel h with a c5
    cases same h
  peel h with b e2
  have b_ := is_export_ok strings.val e2
  rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
  rotate_left
  · cases same h
    have : exported parts (rowOf strings.val y) = none := by
      unfold exported
      rw [ite_eq_left (by rw [Bool.eq_false_iff.mpr no] at b_; simpa only [Bool.not_eq_false'] using b_.symm)]
    rw [this]
    exact ⟨rfl,by simp,by simp,by simp⟩
  rcases tested h with ⟨_,h⟩ | ⟨some_,h⟩
  · exfalso
    peel h with a c1
    peel h with a c2
    peel h with a c3
    peel h with a c4
    cases same h
  have some_ : p.val ≠ 0 := fun e => some_ (UScalar.eq_of_val_eq e)
  have inside : p.val < strings.val.length := by
    have : ¬strings.val.length ≤ p.val := inside
    omega
  peel h with rest e3
  have rest_ : rest.val = strings.val.drop p.val := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at e3
    split at e3
    · cases same e3; simp
    · exact (failed e3).elim
  peel h with o e4
  peel h with r1 e5
  onward h with n
  have o_ : o = some n := by
    cases o with
    | none => cases same e5
    | some x => cases same e5; rfl
  peel h with symbol e6
  have symbol_ := memchr_upto e4 o_ e6
  -- The name is the one that the Lean linker reads.
  have name_ : (rowOf strings.val y).name = CoreLink.spell (bytes symbol.val) := by
    show textAt strings.val y.n_strx.val = _
    unfold textAt
    rw [ite_eq_right (by omega),symbol_,rest_,p_]; rfl
  peel h with i2 e7
  cases same e7
  peel h with f1 e8
  peel h with b2 e9
  rw [defined_is strings.val] at e9
  obtain rfl := same e9
  peel h with f2 e10
  peel h with v e11
  peel h with v1 e12
  cases same h
  have weak_ : y.n_desc.val.testBit 7 = (rowOf strings.val y).desc.testBit 7 := rfl
  have e_ : exported parts (rowOf strings.val y) = some ⟨CoreLink.spell (bytes symbol.val),(rowOf strings.val y).desc.testBit 7,
      (rowOf strings.val y).kind == 0xe && (rowOf strings.val y).sect != 0 && (((parts.map (·.1))[(rowOf strings.val y).sect-1]?).any fun s => s.flags % 256 == 0x13)⟩ := by
    unfold exported
    rw [ite_eq_right (Bool.eq_false_iff.mp (by rw [yes] at b_; simpa only [Bool.not_eq_true'] using b_.symm)),name_]
  rw [e_]
  have f1_ : f1 = { f with weak_exports := f1.weak_exports } ∧ f1.weak_exports.val.map (fun v => CoreLink.spell (bytes v.val)) = f.weak_exports.val.map (fun v => CoreLink.spell (bytes v.val)) ++
      if (rowOf strings.val y).desc.testBit 7 then [CoreLink.spell (bytes symbol.val)] else [] := by
    rw [weak_bit,weak_] at e8
    rcases tested e8 with ⟨yes,e8⟩ | ⟨no,e8⟩
    · peel e8 with a c1
      peel e8 with a1 c2
      cases same e8
      refine ⟨rfl,?_⟩
      dsimp only
      rw [vec_pushed c2,ite_eq_left yes,List.map_append]
      simp [MachoDylibTrie.copy_ok c1]
    · cases same e8
      exact ⟨rfl,by rw [ite_eq_right no]; simp⟩
  have f2_ : f2 = { f1 with thread_local_exports := f2.thread_local_exports } ∧ f2.thread_local_exports.val.map (fun v => CoreLink.spell (bytes v.val)) = f1.thread_local_exports.val.map (fun v => CoreLink.spell (bytes v.val)) ++
      if (rowOf strings.val y).kind == 0xe && (rowOf strings.val y).sect != 0 && (((parts.map (·.1))[(rowOf strings.val y).sect-1]?).any fun s => s.flags % 256 == 0x13) then [CoreLink.spell (bytes symbol.val)] else [] := by
    have none_ {c : Bool} (no : c = false) (e : ok f1 = ok f2) : f2 = { f1 with thread_local_exports := f2.thread_local_exports } ∧
        f2.thread_local_exports.val.map (fun v => CoreLink.spell (bytes v.val)) = f1.thread_local_exports.val.map (fun v => CoreLink.spell (bytes v.val)) ++ if c then [CoreLink.spell (bytes symbol.val)] else [] := by
      cases same e
      exact ⟨rfl,by rw [no]; simp⟩
    have sect_ : (rowOf strings.val y).sect = y.n_sect.val := rfl
    rcases tested e10 with ⟨yes,e10⟩ | ⟨no,e10⟩
    rotate_left
    · exact none_ (by rw [Bool.eq_false_iff.mpr no]; rfl) e10
    rcases tested e10 with ⟨some_,e10⟩ | ⟨no,e10⟩
    rotate_left
    · refine none_ ?_ e10
      rw [bne_iff_ne,not_not] at no
      have : y.n_sect = 0#u8 := no
      rw [sect_,this]; simp
    have some_ : y.n_sect.val ≠ 0 := by
      intro e
      have : y.n_sect = 0#u8 := UScalar.eq_of_val_eq e
      rw [this] at some_; simp at some_
    peel e10 with i3 c1
    have i3_ : i3.val = y.n_sect.val := by rw [← same c1]; simp
    peel e10 with i4 c2
    have i4_ : i4.val = y.n_sect.val - 1 := by first | exact (one_less c2).trans (by rw [i3_]) | exact (one_wrapped c2 (by omega)).trans (by rw [i3_])
    peel e10 with o1 c3
    have o1_ : o1 = kinds.val[y.n_sect.val-1]? := by rw [← same c3,← i4_]; rfl
    peel e10 with b3 c4
    have b3_ : b3 = (((parts.map (·.1))[y.n_sect.val-1]?).any fun s => s.flags % 256 == 0x13) := by
      have at_ : (kinds.val[y.n_sect.val-1]?).map (·.val) = (parts[y.n_sect.val-1]?).map (fun s => s.1.flags % 256) := by
        rw [← List.getElem?_map,← List.getElem?_map,kinds_]
      rw [← o1_] at at_
      rw [List.getElem?_map]
      cases ho : o1 with
      | none =>
        rw [ho] at at_ c4
        cases hp : parts[y.n_sect.val-1]? with
        | none => simpa [core.option.PartialEqOption.eq,eq_comm] using c4
        | some x => rw [hp] at at_; cases at_
      | some k =>
        rw [ho] at at_ c4
        cases hp : parts[y.n_sect.val-1]? with
        | none => rw [hp] at at_; cases at_
        | some x =>
          rw [hp] at at_
          simp only [Option.map_some,Option.some.injEq] at at_
          have tl : bald_macho_types.S_THREAD_LOCAL_VARIABLES.val = 0x13 := by unfold bald_macho_types.S_THREAD_LOCAL_VARIABLES; rfl
          have c4 : decide (k = bald_macho_types.S_THREAD_LOCAL_VARIABLES) = b3 := by simpa [core.option.PartialEqOption.eq,core.cmp.PartialEqShared,core.cmp.PartialEqU32] using c4
          rw [← c4]
          simp only [Option.map_some,Option.any_some,← at_,UScalar.eq_equiv,tl]
          rfl
    rw [yes,sect_,← b3_,show (y.n_sect.val != 0) = true by simpa using some_]
    simp only [Bool.true_and]
    rcases tested e10 with ⟨yes,e10⟩ | ⟨no,e10⟩
    · peel e10 with a d1
      peel e10 with a1 d2
      cases same e10
      refine ⟨rfl,?_⟩
      dsimp only
      rw [vec_pushed d2,yes,List.map_append]
      simp [MachoDylibTrie.copy_ok d1]
    · exact none_ (Bool.eq_false_iff.mpr no) e10
  obtain ⟨a1,a2⟩ := f1_
  obtain ⟨c1,c2⟩ := f2_
  have ex : f2.exports = f.exports := by rw [c1,a1]
  have wk : f2.weak_exports = f1.weak_exports := by rw [c1]
  have tl : f1.thread_local_exports = f.thread_local_exports := by rw [a1]
  refine ⟨by rw [c1,a1],?_,?_,?_⟩
  · dsimp only
    rw [vec_pushed e12,ex,List.map_append]
    simp [MachoDylibTrie.copy_ok e11]
  · dsimp only
    rw [wk,a2]
    cases (rowOf strings.val y).desc.testBit 7 <;> simp
  · dsimp only
    rw [c2,tl]
    split
    · rename_i hc; rw [Option.toList_some,List.filter_cons_of_pos (by exact hc)]; rfl
    · rename_i hc; rw [Option.toList_some,List.filter_cons_of_neg (by exact hc)]; rfl

theorem Offered.none_ (f : MachoDylib) : Offered f f [] := ⟨rfl,by simp,by simp,by simp⟩

theorem Offered.more {f f1 f2 : MachoDylib} {a b : List LibraryExport} (h : Offered f f1 a) (h' : Offered f1 f2 b) : Offered f f2 (a ++ b) := by
  refine ⟨?_,?_,?_,?_⟩
  · have a1 := h.rest
    have b1 := h'.rest
    rw [a1] at b1
    exact b1
  · rw [h'.all,h.all]; simp
  · rw [h'.weak,h.weak]; simp
  · rw [h'.tlv,h.tlv]; simp

/-- One row after another, from row `i` on. -/
theorem symbols_loop (pods : Pods σ) {nm : Str} {strings : Slice Std.U8} {kinds : alloc.vec.Vec Std.U32} {parts : List (MachoLink.Section × Nat × Nat)} (kinds_ : kinds.val.map (·.val) = parts.map (fun s => s.1.flags % 256))
    {d : List Std.U8} {start n : Nat} : ∀ (m i : Nat) {it} {f f' : MachoDylib} {o}, n - i = m → MachoInput.RowsFrom d start n i it.iter →
    symbol_exports_loop (σ := σ) it nm f kinds strings = ok (f',o) → (∃ e, o = some (.Err e)) ∨ o = none ∧ ∃ ys, Rowed d start n i [] ys ∧ Offered f f' ((ys.map (rowOf strings.val)).filterMap (exported parts)) := by
  have deref_ : (alloc.vec.Vec.deref kinds).val = kinds.val := by unfold alloc.vec.Vec.deref; simp
  -- One round, before the row is looked at.
  have next_ {i : Nat} {it it1 : core.iter.adapters.enumerate.Enumerate _} {x} (at_ : MachoInput.RowsFrom d start n i it.iter)
      (go : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        (bald_macho_read.symbols.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultNlist64Error (σ := σ))) it = ok (x,it1)) :
      (x = none ∧ n ≤ i) ∨ i < n ∧ ((∃ j e, x = some (j,.Err e)) ∨ ∃ j y, x = some (j,.Ok y) ∧ RowOf (field d (start+16*i) 16) y ∧ MachoInput.RowsFrom d start n (i+1) it1.iter) := by
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next at go
    two go with x1 it2 step
    rcases MachoInput.rows_next_ok pods.toReads at_ step with ⟨rfl,ge⟩ | ⟨lt,⟨e,rfl⟩ | ⟨y,rfl,is,after⟩⟩
    · cases same go; exact .inl ⟨rfl,ge⟩
    · peel go with c c1; cases same go; exact .inr ⟨lt,.inl ⟨_,_,rfl⟩⟩
    · peel go with c c1; cases same go; exact .inr ⟨lt,.inr ⟨_,_,rfl,is,after⟩⟩
  intro m
  induction m with
  | zero =>
    intro i it f f' o left at_ h
    unfold symbol_exports_loop at h
    rw [loop] at h
    peel h with r step
    unfold symbol_exports_loop.body at step
    two step with x it1 go
    rcases next_ at_ go with ⟨rfl,_⟩ | ⟨lt,_⟩
    · cases same step
      cases same h
      exact .inr ⟨rfl,[],⟨[],rfl,by simp; omega,fun _ _ e => by cases e⟩,Offered.none_ _⟩
    · omega
  | succ m ih =>
    intro i it f f' o left at_ h
    unfold symbol_exports_loop at h
    rw [loop] at h
    peel h with r step
    unfold symbol_exports_loop.body at step
    two step with x it1 go
    rcases next_ at_ go with ⟨_,ge⟩ | ⟨lt,⟨j,e,rfl⟩ | ⟨j,y,rfl,is,after⟩⟩
    · omega
    · try dsimp only at step
      peel step with cf tried
      rcases branched.mp tried with ⟨_,no,_⟩ | ⟨e',_,rfl⟩
      · cases no
      · peel step with r1 back
        cases same step
        cases same h
        cases r1 with
        | Ok v => exact (residual back).elim
        | Err e => exact .inl ⟨e,rfl⟩
    · try dsimp only at step
      peel step with cf tried
      rcases branched.mp tried with ⟨_,yes,rfl⟩ | ⟨_,no,_⟩
      rotate_left
      · cases no
      cases yes
      two step with r1 f1 one
      peel step with cf tried
      rcases branched.mp tried with ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      · cases same step
        have here := symbol_export_ok one (by rw [deref_]; exact kinds_)
        rcases ih (i+1) (by omega) after h with bad | ⟨none_,ys,⟨_,rfl,long,each⟩,offered⟩
        · exact .inl bad
        · refine .inr ⟨none_,y :: ys,⟨y :: ys,rfl,by simp; omega,?_⟩,?_⟩
          · intro k x e
            cases k with
            | zero => cases e; exact is
            | succ k => rw [show i+(k+1) = i+1+k by omega]; exact each k x (by simpa using e)
          · have := here.more offered
            rw [List.map_cons,List.filterMap_cons]
            cases e : exported parts (rowOf strings.val y) <;> rw [e] at this <;> simpa using this
      · peel step with r2 back
        cases same step
        cases same h
        cases r2 with
        | Ok v => exact (residual back).elim
        | Err e => exact .inl ⟨e,rfl⟩

theorem symbol_exports_ok (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} {table : bald_macho_types.SymtabCommand} {f f' : MachoDylib} {head : Header}
    (is : MachoInput.HeaderOf d.val hdr) (lean : MachoLink.Read.readHeader (bytes d.val) = .ok head) (h : symbol_exports (σ := σ) nm d hdr table f = ok (.Ok (),f'))
    {c : Command} (one : head.only MachoLink.Read.symbolTable = .ok (some c)) {s : List Std.U8} (data : bytes s = c.data) (table_ : MachoInput.SymtabOf s table)
    {es} (rows : MachoLink.Read.rowExports head (bytes d.val) = .ok es) : Offered f f' es.toList := by
  have wide := is_wide is lean
  unfold MachoLink.Read.rowExports at rows
  obtain ⟨parts,all,rows⟩ := CoreLink.bind_ok.mp rows
  obtain ⟨rs,table',shape⟩ := CoreLink.bind_ok.mp rows
  cases shape
  unfold Header.rows at table'
  rw [one] at table'
  obtain ⟨_,shape,table'⟩ := CoreLink.bind_ok.mp table'
  cases shape
  dsimp only at table'
  unfold symbol_exports at h
  simp only [wide,decide_false] at h
  peel h with r e1
  onward h with kinds
  have kinds_ := section_kinds_ok pods is lean e1 all
  peel h with p e2
  peel h with n e3
  peel h with r e4
  onward h with stop
  obtain ⟨sum,le⟩ := MachoInput.array_ok e4
  have p_ : p.val = num s 16 4 := by rw [← same e2]; exact (widened _).trans table_.stroff
  have n_ : n.val = num s 20 4 := by rw [← same e3]; exact (widened _).trans table_.strsize
  have sum : stop.val = p.val+n.val := by rw [sum]; simp
  peel h with strings e5
  obtain ⟨_,_,strings_⟩ := MachoInput.cut_ok e5
  rw [sum,Nat.add_sub_cancel_left,p_,n_] at strings_
  peel h with r e6
  onward h with u
  peel h with p1 e7
  have p1_ : p1.val = num s 8 4 := by rw [← same e7]; exact (widened _).trans table_.symoff
  peel h with n1 e8
  have n1_ : n1.val = num s 12 4 := by rw [← same e8]; exact (widened _).trans table_.nsyms
  peel h with r e9
  onward h with it
  obtain ⟨room,at_⟩ := MachoInput.rows_open e9
  rw [p1_,n1_] at room at_
  peel h with it1 e10
  cases same e10
  two h with f1 o go
  rcases symbols_loop pods kinds_ _ 0 rfl at_ go with ⟨e,rfl⟩ | ⟨rfl,ys,rowed,offered⟩
  · cases same h
  cases same h
  obtain ⟨_,h1,table'⟩ := CoreLink.bind_ok.mp table'
  obtain ⟨_,h2,table'⟩ := CoreLink.bind_ok.mp table'
  obtain ⟨_,cut1,table'⟩ := CoreLink.bind_ok.mp table'
  obtain ⟨_,h3,table'⟩ := CoreLink.bind_ok.mp table'
  obtain ⟨_,h4,table'⟩ := CoreLink.bind_ok.mp table'
  obtain ⟨_,cut2,table'⟩ := CoreLink.bind_ok.mp table'
  obtain ⟨_,rfl⟩ := CoreLink.slice_ok cut1
  obtain ⟨_,rfl⟩ := CoreLink.slice_ok cut2
  rw [← data] at h1 h2 h3 h4
  rw [MachoInput.field_num h1,MachoInput.field_num h2,MachoInput.field_num h3,MachoInput.field_num h4,LinkFields.bytes_extract,LinkFields.bytes_extract] at table'
  have same_rows := MachoInput.rows_same rowed table' room
  rw [← strings_] at same_rows
  rw [← same_rows] at offered
  have : (rs.toList.filterMap (exported parts.toList)) = (rs.filterMap fun r =>
      if r.stab || !r.external || !(r.kind == 0xe || r.kind == 0x2) then none
      else some ⟨r.name,r.desc.testBit 7,r.kind == 0xe && r.sect != 0 && ((parts.map (·.1))[r.sect-1]?.any fun s => s.flags % 256 == 0x13)⟩).toList := by
    rw [Array.toList_filterMap]
    congr 1
    funext r
    unfold exported
    simp only [← Array.getElem?_toList,Array.toList_map]
  rw [this] at offered
  exact offered

#print axioms symbol_export_ok
#print axioms symbol_exports_ok

end MachoDylibSymbols
