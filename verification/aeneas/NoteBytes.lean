import OutputNotes
import FileParts

/-! The notes that Bald writes itself: the note header for a build ID and
the contents of metadata sections. -/
open Aeneas Aeneas.Std Result
namespace NoteBytes
open bald_output_notes FileParts
set_option linter.unusedSimpArgs false

abbrev Section := bald_layout_merge_types.OutputSection
abbrev Id := bald_layout_merge_types.OutputSectionId
abbrev Own := Id × Std.U64 × Std.U64
abbrev Property := bald_layout_records.GnuProperty
abbrev Piece := Std.Usize × alloc.vec.Vec Std.U8

def number (id : Id) : Nat := UScalar.val (ty := .U32) id
theorem usize (id : Id) : (UScalar.cast .Usize (id : Std.U32) : Std.Usize).val = number id := by simp [number]

/-- Where the linker's own bytes start in a section. -/
def start (own : List Own) (id : Id) : Nat := ((own.find? fun t => decide (number t.1 = number id)).map (·.2.1.val)).getD 0

theorem own_start_run (own : Slice Own) (id : Id) : ∃ n, own_start own id = ok n ∧ n.val = start own.val id := by
  unfold own_start own_start_loop
  rw [iter,bind_ok]
  refine sweep own (fun i => own_start_loop.body id i) (fun i (_ : Unit) => i)
    (fun k _ => start own.val id = start (own.val.drop k) id) (fun n => n.val = start own.val id) ?_ ?_ () rfl
  · intro k x _ here same
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    have cut : own.val.drop k = x :: own.val.drop (k+1) := by rw [List.drop_eq_getElem_cons lt,is]
    obtain ⟨y,from_,last⟩ := x
    have open_ : own_start_loop.body id ⟨own,k⟩ = (if (UScalar.cast .Usize (y : Std.U32) : Std.Usize) = UScalar.cast .Usize (id : Std.U32)
        then ok (.done from_) else ok (.cont ⟨own,k+1⟩)) := by
      unfold own_start_loop.body
      simp only [next_some here,bind_ok,uncurry_apply_pair,bald_layout_merge_types.OutputSectionId.index]
    rw [open_]
    by_cases e : number y = number id
    · have e' : (UScalar.cast .Usize (y : Std.U32) : Std.Usize) = UScalar.cast .Usize (id : Std.U32) :=
        UScalar.eq_of_val_eq (by rw [usize,usize,e])
      rw [ite_eq_left e']
      exact .inr ⟨_,rfl,by rw [same,cut]; simp [start,e]⟩
    · have e' : ¬(UScalar.cast .Usize (y : Std.U32) : Std.Usize) = UScalar.cast .Usize (id : Std.U32) :=
        fun h => e (by rw [← usize,← usize,h])
      rw [ite_eq_right e']
      exact .inl ⟨(),rfl,by rw [same,cut]; simp [start,e]⟩
  · intro _ same
    unfold own_start_loop.body
    simp only [next_none,bind_ok,uncurry_apply_pair]
    exact ⟨_,rfl,by rw [same]; simp [start]⟩

/-- The section and its own bytes have a place in the file. -/
def Here (l : NoteLayout) (own : List Own) (id : Id) : Prop :=
  ∃ x, l.outsecs.val[number id]? = some x ∧ x.offset.val + start own id ≤ Std.Usize.max

/-- The note is stored at this offset. -/
def Stored (l : NoteLayout) (own : List Own) (id : Id) (at_ : Nat) : Prop :=
  ∃ x, l.outsecs.val[number id]? = some x ∧ x.sh_type.val ≠ 8 ∧ at_ = x.offset.val + start own id

theorem find (l : NoteLayout) (own : Slice Own) (id : Id) (h : Here l own.val id) :
    ∃ o, Places.find ⟨l.outsecs,own⟩ id = ok o ∧ (∀ a, o = some a → Stored l own.val id a.val) ∧
      ((∀ x, l.outsecs.val[number id]? = some x → x.sh_type.val ≠ 8) → o.isSome) := by
  obtain ⟨x,at_,room⟩ := h
  obtain ⟨n,run,vn⟩ := own_start_run own id
  have get : Slice.index_usize l.outsecs (UScalar.cast .Usize (id : Std.U32)) = ok x := by
    unfold Slice.index_usize
    rw [Slice.getElem?_Usize_eq,usize,at_]
  have wide : Std.Usize.max < 2 ^ 64 := by
    have := Std.Usize.bounds_eq
    rcases this with h | h <;> rw [h] <;> simp [U32.max_eq,U64.max_eq]
  obtain ⟨z,sum,sum',vz⟩ := Straight.plus64 x.offset n (by rw [vn]; scalar_tac)
  rw [vn] at vz
  have vc : (UScalar.cast .Usize z : Std.Usize).val = z.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by rw [vz]; scalar_tac)
  unfold Places.find note_offset
  simp only [bald_layout_merge_types.OutputSectionId.index,bind_ok,get,bald_layout_merge_types.OutputSection.is_nobits,
    bald_address_domains.FileOffset.get,run,sum,sum',lift]
  by_cases bits : x.sh_type = bald_elf_types.SHT_NOBITS
  · refine ⟨none,by simp [bits],by simp,fun h => absurd ?_ (h x at_)⟩
    rw [bits]
    simp [bald_elf_types.SHT_NOBITS]
  · refine ⟨some (UScalar.cast .Usize z),by simp [bits],?_,by simp⟩
    rintro a ⟨⟩
    exact ⟨x,at_,fun e => bits (UScalar.eq_of_val_eq (by rw [e]; simp [bald_elf_types.SHT_NOBITS])),by rw [vc,vz]⟩

/-! ## The bytes of a note -/

theorem extend (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) (h : v.val.length + s.val.length ≤ Std.Usize.max) :
    ∃ w, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w ∧ w.val = v.val ++ s.val := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) (by simpa using h))
  exact ⟨w,run,by simpa using is⟩

theorem bytes4 (x : Std.U32) : (Array.to_slice (core.num.U32.to_le_bytes x)).val = little 4 x.val := by
  simp only [Array.to_slice,core.num.U32.to_le_bytes]
  simp [BitVec.toLEBytes,little,List.range_succ]
  have e : x.val = x.bv.toNat := rfl
  have lt := x.bv.isLt
  have lt : x.bv.toNat < 2 ^ 32 := lt
  rw [e]
  refine ⟨?_,?_,?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow] <;> omega

theorem word (v : alloc.vec.Vec Std.U8) (x : Std.U32) (h : v.val.length + 4 ≤ Std.Usize.max) :
    ∃ w, put_word v x false = ok w ∧ w.val = v.val ++ little 4 x.val := by
  obtain ⟨w,run,is⟩ := extend v (Array.to_slice (core.num.U32.to_le_bytes x)) (by rw [bytes4,little_length]; exact h)
  exact ⟨w,by simp only [put_word,Bool.false_eq_true,ite_false,bind_ok,lift]; exact run,by rw [is,bytes4]⟩

theorem head_run (n : Slice Std.U8) (size kind : Std.U32) (h : n.val.length ≤ 16) :
    ∃ v, head n size kind false = ok v ∧ v.val = little 4 n.val.length ++ little 4 size.val ++ little 4 kind.val ++ n.val := by
  have top : 100 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨c,sum,sum',_⟩ := Straight.plusSize 12#usize (Slice.len n) (by simp; omega)
  have e : (UScalar.cast .U32 (Slice.len n) : Std.U32).val = n.val.length := by
    rw [UScalar.cast_val_eq,Slice.len_val]
    exact Nat.mod_eq_of_lt (by simp [Slice.length]; omega)
  have none_ : (alloc.vec.Vec.with_capacity Std.U8 c).val = [] := rfl
  obtain ⟨a,r1,v1⟩ := word (alloc.vec.Vec.with_capacity Std.U8 c) (UScalar.cast .U32 (Slice.len n)) (by rw [none_,List.length_nil]; omega)
  rw [none_,List.nil_append,e] at v1
  obtain ⟨b,r2,v2⟩ := word a size (by rw [v1,little_length]; omega)
  obtain ⟨d,r3,v3⟩ := word b kind (by rw [v2,v1,List.length_append,little_length,little_length]; omega)
  obtain ⟨f,r4,v4⟩ := extend d n (by rw [v3,v2,v1]; simp only [List.length_append,little_length]; omega)
  refine ⟨f,?_,by rw [v4,v3,v2,v1]⟩
  unfold head
  simp only [sum,sum',bind_ok,lift,r1,r2,r3,r4]

/-! ## Each kind of note -/

/-- The size of a property in a 64-bit file. -/
def wide (p : Property) : Nat := match p.payload with | .Empty => 8 | .Word => 16 | .Wide => 16 | .Pair => 24

/-- A property is written with its size, whatever its bytes. -/
def Grows (σ : Type) [Foreign σ] : Prop :=
  ∀ v p, v.val.length + wide p ≤ Std.Usize.max →
    ∃ w, add_property (σ := σ) v p false false = ok w ∧ w.val.length = v.val.length + wide p

variable {σ : Type} [Foreign σ]

theorem encoded (p : Property) : ∃ n, bald_layout_records.GnuProperty.encoded_size p false = ok n ∧ n.val = wide p := by
  have next (x : Std.U64) (h : x.val ≤ 16) : ∃ y, core.num.U64.next_multiple_of x 8#u64 = ok y ∧ y.val = 8 * ((x.val + 7) / 8) := by
    have fits : UScalar.roundUp x.val (8#u64 : Std.U64).val < 2 ^ UScalarTy.U64.numBits := by
      simp only [UScalarTy.U64_numBits_eq,UScalar.roundUp,show (8#u64 : Std.U64).val = 8 from rfl]; omega
    refine ⟨UScalar.ofNatCore (ty := .U64) _ fits,?_,by rw [UScalar.ofNatCore_val_eq fits]; rfl⟩
    unfold core.num.U64.next_multiple_of UScalar.next_multiple_of UScalar.checked_next_multiple_of
    rw [ite_eq_right (by decide),dite_eq_left fits]
  unfold bald_layout_records.GnuProperty.encoded_size bald_layout_records.GnuProperty.payload_size wide
  have go (d : Std.U32) (h : d.val ≤ 16) : ∃ y z, core.num.U64.next_multiple_of (core.convert.num.FromU64U32.from d) 8#u64 = ok y ∧
      8#u64 + y = ok z ∧ Std.U64.wrapping_add 8#u64 y = z ∧ z.val = 8 + 8 * ((d.val + 7) / 8) := by
    have e : (core.convert.num.FromU64U32.from d).val = d.val := by simp
    obtain ⟨y,r1,v1⟩ := next (core.convert.num.FromU64U32.from d) (by rw [e]; exact h)
    obtain ⟨z,r2,r2',v2⟩ := Straight.plus64 8#u64 y (by rw [v1,e]; scalar_tac)
    exact ⟨y,z,r1,r2,r2',by rw [v2,v1,e]; rfl⟩
  simp only [lift,bind_ok,Bool.false_eq_true,ite_false]
  cases p.payload with
  | Empty =>
    obtain ⟨y,z,r1,r2,r2',v⟩ := go (UScalar.cast .U32 (Discriminant.read_discriminant bald_layout_records.Payload.Empty)) (by decide)
    exact ⟨z,by simp only [r1,bind_ok,r2,r2'],v⟩
  | Word =>
    obtain ⟨y,z,r1,r2,r2',v⟩ := go (UScalar.cast .U32 (Discriminant.read_discriminant bald_layout_records.Payload.Word)) (by decide)
    exact ⟨z,by simp only [r1,bind_ok,r2,r2'],v⟩
  | Wide =>
    obtain ⟨y,z,r1,r2,r2',v⟩ := go (UScalar.cast .U32 (Discriminant.read_discriminant bald_layout_records.Payload.Wide)) (by decide)
    exact ⟨z,by simp only [r1,bind_ok,r2,r2'],v⟩
  | Pair =>
    obtain ⟨y,z,r1,r2,r2',v⟩ := go (UScalar.cast .U32 (Discriminant.read_discriminant bald_layout_records.Payload.Pair)) (by decide)
    exact ⟨z,by simp only [r1,bind_ok,r2,r2'],v⟩

/-- The bytes of several properties. -/
def total (ps : List Property) : Nat := (ps.map wide).sum

/-- The space that a metadata note takes in its section. -/
inductive Meta (l : NoteLayout) : Id → Nat → Prop
  | property {v} : l.gnu_property = some v → Meta l v.section (16 + total v.value.val)
  | attributes {v} : l.riscv_attributes = some v → Meta l v.section v.value.val.length
  | package {v} : l.package = some v → Meta l v.section (16 + v.value.val.length)
  | memtag {v} : l.memtag = some v → Meta l v.section 24

/-- A piece holds a metadata note. -/
def Owned (l : NoteLayout) (own : List Own) (q : Piece) : Prop :=
  ∃ id n, Meta l id n ∧ Stored l own id q.1.val ∧ q.2.val.length = n

/-- The header of the note for a build ID. -/
def idHead (size : Nat) : List Std.U8 := little 4 4 ++ little 4 size ++ little 4 3 ++ [71#u8,78#u8,85#u8,0#u8]

theorem add_run (v : alloc.vec.Vec Piece) (o : Option Piece) (h : v.val.length < Std.Usize.max) :
    ∃ w, add v o = ok w ∧ w.val = v.val ++ o.toList := by
  cases o with
  | none => exact ⟨v,rfl,by simp⟩
  | some q => simpa [add] using Straight.result (alloc.vec.Vec.push_spec v q (by scalar_tac))

/-- What layout settles about the notes. -/
structure Room (l : NoteLayout) (own : List Own) : Prop where
  arch : l.arch = .X86_64
  here : ∀ id n, Meta l id n → Here l own id ∧ n < 2 ^ 31
  identity : ∀ v, l.build_id = some v → Here l own v.section ∧ v.value.val < 2 ^ 31

variable {l : NoteLayout} {own : Slice Own}

/-- Every note is written in this way, if its section has bytes in the file. -/
theorem note {β : Type} (o : Option (SectionValue β)) (m : Result (Option Piece)) (P : Piece → Prop) (own : Slice Own)
    (here : ∀ v, o = some v → Here l own.val v.section) (skip : o = none → m = ok none)
    (gone : ∀ v, o = some v → Places.find ⟨l.outsecs,own⟩ v.section = ok none → m = ok none)
    (each : ∀ v a, o = some v → Places.find ⟨l.outsecs,own⟩ v.section = ok (some a) → Stored l own.val v.section a.val →
      ∃ q, m = ok (some q) ∧ P q) :
    ∃ r, m = ok r ∧ (∀ q, r = some q → P q) ∧
      ∀ v, o = some v → (∀ x, l.outsecs.val[number v.section]? = some x → x.sh_type.val ≠ 8) → r.isSome := by
  cases o with
  | none => exact ⟨none,skip rfl,by simp,by simp⟩
  | some v =>
    obtain ⟨a,run,place,there⟩ := find l own v.section (here v rfl)
    cases a with
    | none =>
      refine ⟨none,gone v rfl run,by simp,?_⟩
      rintro _ ⟨⟩ h
      exact absurd (there h) (by simp)
    | some a =>
      obtain ⟨q,go,p⟩ := each v a rfl run (place a rfl)
      exact ⟨some q,go,by rintro _ ⟨⟩; exact p,by simp⟩

theorem tag (a b c d : Std.U8) : (Array.to_slice (Array.make 4#usize [a,b,c,d])).val = [a,b,c,d] := by simp [Array.to_slice,Array.make]

theorem properties (g : Grows σ) (r : Room l own.val) : ∃ o, properties_note (σ := σ) l.arch ⟨l.outsecs,own⟩ l.gnu_property = ok o ∧
    ∀ q, o = some q → Owned l own.val q := by
  have top : 2 ^ 31 + 100 ≤ Std.Usize.max := by scalar_tac
  have big : bald_elf_types.Arch.big_endian l.arch = ok false := by rw [r.arch]; simp [bald_elf_types.Arch.big_endian]
  have narrow : bald_elf_types.Arch.is_32bit l.arch = ok false := by rw [r.arch]; simp [bald_elf_types.Arch.is_32bit]
  refine (note l.gnu_property _ (Owned l own.val) own (fun v e => (r.here _ _ (.property e)).1) (fun e => ?_) (fun v e gone => ?_)
    fun v a e run place => ?_).imp fun _ h => ⟨h.1,h.2.1⟩
  · simp [properties_note,e,core.option.Try.branch,core.option.FromResidual.from_residual]
  · simp [properties_note,e,gone,core.option.Try.branch,core.option.FromResidual.from_residual]
  have fits := (r.here _ _ (.property e)).2
  have step (k : Nat) (x : Property) (h : v.value.val[k]? = some x) :
      total (v.value.val.take (k+1)) = total (v.value.val.take k) + wide x := by
    rw [List.take_add_one,h]; simp [total]
  have part (k : Nat) : total (v.value.val.take k) ≤ total v.value.val := by
    have := congrArg total (List.take_append_drop k v.value.val)
    unfold total at this ⊢
    rw [List.map_append,List.sum_append] at this
    omega
  obtain ⟨n,one_,vn⟩ := sweep v.value (fun (i,b) => properties_note_loop0.body false i b) (fun i (b : Std.U64) => (i,b))
    (fun k b => b.val = total (v.value.val.take k)) (fun n => n.val = total v.value.val)
    (by
      intro k x b here is
      obtain ⟨w,r1,v1⟩ := encoded x
      have := step k x here
      have := part (k+1)
      obtain ⟨c,r2,r2',v2⟩ := Straight.plus64 b w (by rw [v1,is]; scalar_tac)
      refine .inl ⟨c,?_,by rw [v2,v1,is]; omega⟩
      unfold properties_note_loop0.body
      simp only [next_some here,bind_ok,uncurry_apply_pair,r1,r2,r2',lift])
    (by
      intro b is
      refine ⟨b,?_,by rw [is,List.take_length]⟩
      unfold properties_note_loop0.body
      simp only [next_none,bind_ok,uncurry_apply_pair]) 0#u64 (by simp [total])
  obtain ⟨h,r1,v1⟩ := head_run (Array.to_slice (Array.make 4#usize [71#u8,78#u8,85#u8,0#u8])) (UScalar.cast .U32 n)
    bald_elf_types.NT_GNU_PROPERTY_TYPE_0 (by rw [tag]; decide)
  have start_ : h.val.length = 16 := by rw [v1,tag]; simp only [List.length_append,little_length]; rfl
  obtain ⟨b,two,vb⟩ := sweep v.value (fun (i,b) => properties_note_loop1.body (σ := σ) l.arch false i b) (fun i (b : alloc.vec.Vec Std.U8) => (i,b))
    (fun k b => b.val.length = 16 + total (v.value.val.take k)) (fun b => b.val.length = 16 + total v.value.val)
    (by
      intro k x b here is
      have := step k x here
      have := part (k+1)
      obtain ⟨w,r1,v1⟩ := g b x (by rw [is]; omega)
      refine .inl ⟨w,?_,by rw [v1,is]; omega⟩
      unfold properties_note_loop1.body
      simp only [next_some here,bind_ok,uncurry_apply_pair,r1,big])
    (by
      intro b is
      refine ⟨b,?_,by rw [is,List.take_length]⟩
      unfold properties_note_loop1.body
      simp only [next_none,bind_ok,uncurry_apply_pair]) h (by simp [total,start_])
  refine ⟨(a,b),?_,_,_,.property e,place,vb⟩
  unfold properties_note
  simp only [e,core.option.Try.branch,bind_ok,run,narrow,big,iter,lift]
  unfold properties_note_loop0 properties_note_loop1
  simp only [one_,bind_ok,r1,two]

theorem attributed (r : Room l own.val) : ∃ o, attributes ⟨l.outsecs,own⟩ l.riscv_attributes = ok o ∧
    ∀ q, o = some q → Owned l own.val q := by
  refine (note l.riscv_attributes _ (Owned l own.val) own (fun v e => (r.here _ _ (.attributes e)).1) (fun e => ?_) (fun v e gone => ?_)
    fun v a e run place => ?_).imp fun _ h => ⟨h.1,h.2.1⟩
  · simp [attributes,e,core.option.Try.branch,core.option.FromResidual.from_residual]
  · simp [attributes,e,gone,core.option.Try.branch,core.option.FromResidual.from_residual]
  obtain ⟨b,copy,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 v.value (fun _ _ => rfl))
  refine ⟨(a,b),?_,_,_,.attributes e,place,by rw [is]; rfl⟩
  unfold attributes
  simp only [e,core.option.Try.branch,bind_ok,run,copy]

theorem package (r : Room l own.val) : ∃ o, package_note false l.lld ⟨l.outsecs,own⟩ l.package = ok o ∧
    ∀ q, o = some q → Owned l own.val q := by
  refine (note l.package _ (Owned l own.val) own (fun v e => (r.here _ _ (.package e)).1) (fun e => ?_) (fun v e gone => ?_)
    fun v a e run place => ?_).imp fun _ h => ⟨h.1,h.2.1⟩
  · simp [package_note,e,core.option.Try.branch,core.option.FromResidual.from_residual]
  · simp [package_note,e,gone,core.option.Try.branch,core.option.FromResidual.from_residual]
  have fits := (r.here _ _ (.package e)).2
  have top : 2 ^ 31 + 100 ≤ Std.Usize.max := by scalar_tac
  have size := size64 v.value
  obtain ⟨n,r1,r1',v1⟩ := Straight.plus64 (UScalar.cast .U64 (Slice.len v.value)) 1#u64 (by rw [size]; simp; scalar_tac)
  obtain ⟨m,r2⟩ : ∃ m, (if l.lld = true then ok n else bald_arithmetic.align_up_pow2 n 4#u64) = ok m := by
    split
    · exact ⟨_,rfl⟩
    · obtain ⟨three,s1,s1',_⟩ := Straight.minus64 4#u64 1#u64 (by decide)
      have p : core.num.U64.is_power_of_two 4#u64 = ok true := by
        obtain ⟨b,h,e⟩ := Straight.result (UScalar.is_power_of_two.spec 4#u64)
        refine h.trans (congrArg ok ?_)
        rw [e]
        have : (4#u64 : Std.U64).val.isPowerOfTwo := ⟨2,by simp⟩
        simpa using this
      refine ⟨core.num.U64.wrapping_add n three &&& ~~~three,?_⟩
      unfold bald_arithmetic.align_up_pow2
      simp only [p,bind_ok,massert,ite_true,s1,s1',lift]
  obtain ⟨h,r3,v3⟩ := head_run (Array.to_slice (Array.make 4#usize [70#u8,68#u8,79#u8,0#u8])) (UScalar.cast .U32 m)
    bald_elf_types.NT_FDO_PACKAGING_METADATA (by rw [tag]; decide)
  have start_ : h.val.length = 16 := by rw [v3,tag]; simp only [List.length_append,little_length]; rfl
  obtain ⟨b,r4,v4⟩ := extend h v.value (by rw [start_]; omega)
  refine ⟨(a,b),?_,_,_,.package e,place,by rw [v4,List.length_append,start_]⟩
  unfold package_note
  simp only [e,core.option.Try.branch,bind_ok,run,lift,r1,r1']
  simp only [r2,bind_ok,r3,r4]

theorem memtag (r : Room l own.val) : ∃ o, memtag_note false ⟨l.outsecs,own⟩ l.memtag = ok o ∧
    ∀ q, o = some q → Owned l own.val q := by
  refine (note l.memtag _ (Owned l own.val) own (fun v e => (r.here _ _ (.memtag e)).1) (fun e => ?_) (fun v e gone => ?_)
    fun v a e run place => ?_).imp fun _ h => ⟨h.1,h.2.1⟩
  · simp [memtag_note,e,core.option.Try.branch,core.option.FromResidual.from_residual]
  · simp [memtag_note,e,gone,core.option.Try.branch,core.option.FromResidual.from_residual]
  have top : 2 ^ 31 + 100 ≤ Std.Usize.max := by scalar_tac
  have eight : (Array.to_slice (Array.make 8#usize [65#u8,110#u8,100#u8,114#u8,111#u8,105#u8,100#u8,0#u8])).val.length = 8 := by
    simp [Array.to_slice,Array.make]
  obtain ⟨h,r1,v1⟩ := head_run (Array.to_slice (Array.make 8#usize [65#u8,110#u8,100#u8,114#u8,111#u8,105#u8,100#u8,0#u8])) 4#u32
    bald_elf_types.NT_ANDROID_TYPE_MEMTAG (by rw [eight]; decide)
  have start_ : h.val.length = 20 := by rw [v1]; simp only [List.length_append,little_length,eight]
  obtain ⟨b,r2,v2⟩ := word h v.value (by rw [start_]; omega)
  refine ⟨(a,b),?_,_,_,.memtag e,place,by rw [v2,List.length_append,start_,little_length]⟩
  unfold memtag_note
  simp only [e,core.option.Try.branch,bind_ok,run,lift,r1,r2]

theorem identity (r : Room l own.val) : ∃ o, build_id_note false ⟨l.outsecs,own⟩ l.build_id = ok o ∧
    (∀ q, o = some q → ∃ v, l.build_id = some v ∧ Stored l own.val v.section q.1.val ∧ q.2.val = idHead v.value.val) ∧
    ∀ v, l.build_id = some v → (∀ x, l.outsecs.val[number v.section]? = some x → x.sh_type.val ≠ 8) → o.isSome := by
  refine note l.build_id _ _ own (fun v e => (r.identity v e).1) (fun e => ?_) (fun v e gone => ?_) fun v a e run place => ?_
  · simp [build_id_note,e,core.option.Try.branch,core.option.FromResidual.from_residual]
  · simp [build_id_note,e,gone,core.option.Try.branch,core.option.FromResidual.from_residual]
  obtain ⟨b,r1,is⟩ := head_run (Array.to_slice (Array.make 4#usize [71#u8,78#u8,85#u8,0#u8])) (UScalar.cast .U32 v.value)
    bald_elf_types.NT_GNU_BUILD_ID (by rw [tag]; decide)
  have size : (UScalar.cast .U32 v.value : Std.U32).val = v.value.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (r.identity v e).2 (by decide))
  rw [tag,size,show bald_elf_types.NT_GNU_BUILD_ID.val = 3 by simp [bald_elf_types.NT_GNU_BUILD_ID]] at is
  refine ⟨(a,b),?_,v,e,place,is⟩
  unfold build_id_note
  simp only [e,core.option.Try.branch,bind_ok,run,lift,r1]

/-- Everything that Bald's notes write: metadata, and then the note header for the build ID. -/
theorem written (g : Grows σ) (r : Room l own.val) : ∃ ps, notes (σ := σ) l own = ok ps ∧ ∃ first last, ps.val = first ++ Option.toList last ∧
    (∀ q ∈ first, Owned l own.val q) ∧
    (∀ q, last = some q → ∃ v, l.build_id = some v ∧ Stored l own.val v.section q.1.val ∧ q.2.val = idHead v.value.val) ∧
    ∀ v, l.build_id = some v → (∀ x, l.outsecs.val[number v.section]? = some x → x.sh_type.val ≠ 8) → last.isSome := by
  have top : 100 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨o1,r1,h1⟩ := properties g r
  obtain ⟨o2,r2,h2⟩ := attributed r
  obtain ⟨o3,r3,h3⟩ := package r
  obtain ⟨o4,r4,h4⟩ := memtag r
  obtain ⟨o5,r5,h5,h6⟩ := identity r
  have few (o : Option Piece) : o.toList.length ≤ 1 := by cases o <;> simp
  have := few o1; have := few o2; have := few o3; have := few o4
  obtain ⟨p1,a1,v1⟩ := add_run (alloc.vec.Vec.new Piece) o1 (by simp; omega)
  rw [show (alloc.vec.Vec.new Piece).val = [] from rfl,List.nil_append] at v1
  obtain ⟨p2,a2,v2⟩ := add_run p1 o2 (by rw [v1]; omega)
  obtain ⟨p3,a3,v3⟩ := add_run p2 o3 (by rw [v2,v1]; simp only [List.length_append]; omega)
  obtain ⟨p4,a4,v4⟩ := add_run p3 o4 (by rw [v3,v2,v1]; simp only [List.length_append]; omega)
  obtain ⟨p5,a5,v5⟩ := add_run p4 o5 (by rw [v4,v3,v2,v1]; simp only [List.length_append]; omega)
  have big : bald_elf_types.Arch.big_endian l.arch = ok false := by rw [r.arch]; simp [bald_elf_types.Arch.big_endian]
  refine ⟨p5,?_,p4.val,o5,v5,?_,h5,h6⟩
  · unfold notes
    simp only [r1,r2,r3,r4,r5,bind_ok,a1,a2,a3,a4,a5,big]
  · intro q m
    rw [v4,v3,v2,v1] at m
    simp only [List.mem_append,Option.mem_toList,Option.mem_def] at m
    rcases m with ((m | m) | m) | m
    exacts [h1 q m,h2 q m,h3 q m,h4 q m]

#print axioms written
end NoteBytes
