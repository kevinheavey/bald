import HeaderRows

/-! The program headers of every kind of x86-64 image: static and dynamic programs, PIEs and shared libraries. For each kind of row that the
kernel, the loader or a program reads, this says which rows there are and what they contain. -/
open Aeneas Aeneas.Std Result
namespace HeaderKinds
open bald_output_program_headers FileParts HeaderRows
set_option linter.unusedSimpArgs false

variable {l : ElfHeaderLayout}

/-- The section with the name of the loader. -/
def interpreter (l : ElfHeaderLayout) : Option Std.U32 := l.dynamic.bind (·.interp)
def dynamic (l : ElfHeaderLayout) : Option Std.U32 := l.dynamic.bind (·.dynamic)

/-- The two sections exist. -/
def Present (l : ElfHeaderLayout) : Prop := ∀ id : Std.U32, interpreter l = some id ∨ dynamic l = some id → id.val < l.outsecs.val.length

def interpreterRow (l : ElfHeaderLayout) (r : Phdr) : Prop := ∃ id, interpreter l = some id ∧ Shows l id 3 4 (fun _ => 1) r

/-- The dynamic section is writable if the loader changes it. -/
def dynamicRow (l : ElfHeaderLayout) (r : Phdr) : Prop := ∃ id, dynamic l = some id ∧
  ∃ flags, Shows l id 2 flags (·.align.val) r ∧ ∀ x, l.outsecs.val[id.val]? = some x → flags = if x.flags.val.testBit 0 then 6 else 4

def propertyRow (l : ElfHeaderLayout) (r : Phdr) : Prop := ∃ id, l.gnu_property_sec = some id ∧ Shows l id 0x6474e553 4 (fun _ => 8) r

def protectedRow (l : ElfHeaderLayout) (r : Phdr) : Prop :=
  r.p_type.val = 0x6474e552 ∧ ∀ q, l.relro = some q → Alone l q → relroRow l q r

/-- The rows of one kind. -/
def of (kind : Nat) (rows : List Phdr) : List Phdr := rows.filter fun r => r.p_type.val == kind

/-- There are `n` rows of a kind, and `P` holds for each. -/
structure Only (rows : List Phdr) (kind n : Nat) (P : Phdr → Prop) : Prop where
  count : (of kind rows).length = n
  each : ∀ r ∈ of kind rows, P r

/-- What the table has of each kind. -/
structure Kinds (l : ElfHeaderLayout) (rows : List Phdr) : Prop where
  loads : List.Forall₂ (LoadRow l) l.segments.val (of 1 rows)
  dynamic : Only rows 2 (one (dynamic l)) (dynamicRow l)
  interpreter : Only rows 3 (one (interpreter l)) (interpreterRow l)
  notes : List.Forall₂ noteRow l.note_segments.val (of 4 rows)
  table : Only rows 6 (if l.phdr then 1 else 0) (tableRow l)
  thread : of 7 rows = l.tls.toList.map threadRow
  index : Only rows 0x6474e550 (one l.eh_hdr_sec) (indexRow l)
  stack : Only rows 0x6474e551 (one l.gnu_stack) (stackRow l)
  relro : Only rows 0x6474e552 (one l.relro) (protectedRow l)
  property : Only rows 0x6474e553 (one l.gnu_property_sec) (propertyRow l)

theorem interp_ (h : Present l) : ∃ o, interp_row l = ok (.Ok o) ∧ one o = one (interpreter l) ∧
    ∀ r, o = some r → ∀ p, interpreterRow l {r with p_paddr := p} := by
  have name_ : interp l = ok (interpreter l) := by
    unfold interp interpreter
    cases l.dynamic <;> simp [core.option.Try.branch,core.option.FromResidual.from_residual]
  unfold interp_row
  rw [name_,bind_ok]
  cases e : interpreter l with
  | none => exact ⟨none,rfl,rfl,by simp⟩
  | some id =>
    have lt := h id (.inl e)
    have at_ := found lt (toStr "internal error: missing interpreter output section")
    simp only
    erw [at_]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,described]
    refine ⟨some _,rfl,rfl,?_⟩
    rintro r ⟨⟩ p
    exact ⟨id,e,_,List.getElem?_eq_getElem lt,by simp [bald_elf_types.PT_INTERP],rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem dynamic_ (h : Present l) : ∃ o, dynamic_row l = ok (.Ok o) ∧ one o = one (dynamic l) ∧
    ∀ r, o = some r → ∀ p, dynamicRow l {r with p_paddr := p} := by
  unfold dynamicRow dynamic_row dynamic
  cases d : l.dynamic with
  | none => exact ⟨none,rfl,rfl,by simp⟩
  | some d' =>
    cases e : d'.dynamic with
    | none => exact ⟨none,by simp [e],by simp [e,one],by simp⟩
    | some id =>
      have lt := h id (.inr (by simp [dynamic,d,e]))
      have at_ := found lt (toStr "internal error: missing dynamic output section")
      simp only [e]
      erw [at_]
      have write : bald_elf_types.SHF_WRITE = ok 1#u64 := by unfold bald_elf_types.SHF_WRITE; rfl
      have both : (4#u32 ||| 2#u32 : Std.U32) = 6#u32 := by decide
      have access : dynamic_access l.outsecs.val[id.val].flags = ok (if l.outsecs.val[id.val].flags.val.testBit 0 then 6#u32 else 4#u32) := by
        have bit : (l.outsecs.val[id.val].flags &&& 1#u64 != 0#u64) = l.outsecs.val[id.val].flags.val.testBit 0 := by
          rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,UScalar.eq_equiv,UScalar.val_and,Nat.testBit_zero]
          show ¬ _ &&& 1 = 0 ↔ _
          rw [Nat.and_one_is_mod]; simp
        unfold dynamic_access
        simp only [write,bind_ok,lift,flagR,flagW,both,bit]
        split <;> rfl
      simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,described,access]
      refine ⟨some _,rfl,by simp [one,e],?_⟩
      rintro r ⟨⟩ p
      refine ⟨id,by simp [e],_,⟨_,List.getElem?_eq_getElem lt,by simp [bald_elf_types.PT_DYNAMIC],rfl,rfl,rfl,rfl,rfl,rfl⟩,fun x f => ?_⟩
      rw [List.getElem?_eq_getElem lt] at f
      cases f
      split <;> rfl

/-! ## All rows -/

theorem of_typed {b : List Phdr} {n : Nat} (h : ∀ r ∈ b, r.p_type.val = n) (k : Nat) : of k b = if k = n then b else [] := by
  unfold of
  split
  · rename_i e; exact List.filter_eq_self.mpr fun r m => by simp [h r m,e]
  · rename_i e; exact List.filter_eq_nil_iff.mpr fun r m => by simp [h r m,Ne.symm e]

theorem of_other {b : List Phdr} (h : ∀ r ∈ b, Other r) (k : Nat) (lt : k < 0x6474e554) : of k b = [] :=
  List.filter_eq_nil_iff.mpr fun r m => by have := h r m; unfold Other at this; simp only [beq_iff_eq]; omega

theorem of_append (k : Nat) (a b : List Phdr) : of k (a ++ b) = of k a ++ of k b := List.filter_append ..

/-- The number of rows. -/
def total (l : ElfHeaderLayout) : Nat := count l + one (interpreter l) + one (dynamic l)

/-- **The program headers of an image**, for every kind of output. -/
theorem kinds (st : Usual l) (present : Present l) (room : l.phnum.val < 2 ^ 16) :
    ∃ rows, segment_rows l = ok (.Ok rows) ∧ Kinds l rows.val ∧ rows.val.length = total l := by
  have small := st.small
  have few {α} (o : Option α) : one o ≤ 1 := by unfold one; split <;> omega
  have marks : markers l ≤ 2 := by unfold markers; split <;> split <;> omega
  have bound_ : nodes l ≤ l.outsecs.val.length := List.length_filter_le ..
  have := few l.tls; have := few l.gnu_property_sec; have := few l.eh_hdr_sec
  have := few l.sframe_sec; have := few l.gnu_stack; have := few l.relro
  have := few (interpreter l); have := few (dynamic l)
  obtain ⟨n,fits,_⟩ := (Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec l.phnum)).imp
    fun _ h => And.intro h.1 (h.2.1 (by scalar_tac))
  obtain ⟨cap,rfl,_⟩ := ‹_›
  have riscv (v) : push_riscv v l = ok v := by simp [push_riscv,st.arch,bald_elf_types.Arch.is_riscv]
  have exidx : exidx_row l = ok none := by simp [exidx_row,st.arch,bald_elf_types.Arch.is_arm]
  let v0 : alloc.vec.Vec Phdr := alloc.vec.Vec.with_capacity Phdr cap
  have zero : v0.val = [] := rfl
  obtain ⟨o0,p0,c0,q0⟩ := table_ st room
  obtain ⟨oi,pi,ci,qi⟩ := interp_ present
  obtain ⟨od,pd,cd,qd⟩ := dynamic_ present
  obtain ⟨o4,p4,c4,q4⟩ := property st
  obtain ⟨o5,p5,c5,q5⟩ := index st
  obtain ⟨o6,p6,c6,q6⟩ := sframe st
  obtain ⟨o10,p10,c10,q10⟩ := relro st
  have := few o0
  obtain ⟨w0,r0,b0,e0,n0,t0⟩ := push_quiet (P := tableRow l) st v0 o0 (by unfold Room; simp [zero]; omega) fun r e p => (q0 r e p).2
  obtain ⟨w1,r1,b1,e1,n1,t1⟩ := push_quiet (P := interpreterRow l) st w0 oi (by unfold Room; simp [e0,zero,n0]; omega) qi
  obtain ⟨w2,b2,r2,e2,all⟩ := loads st w1 (by unfold Room; simp [e1,e0,zero,n0,n1]; omega)
  have n2 := all.length_eq
  have t2 : ∀ r ∈ b2, r.p_type.val = 1 := fun r m => by
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp m
    exact ((List.forall₂_iff_get.mp all).2 i (by omega) lt).kind
  have t7 : ∀ r ∈ l.tls.toList.map threadRow, r.p_type.val = 7 := fun r m => by
    obtain ⟨t,-,rfl⟩ := List.mem_map.mp m; rfl
  have n7 : (l.tls.toList.map threadRow).length = one l.tls := by cases l.tls <;> simp [one]
  have k0 := of_typed fun r m => (t0 r m).1
  have k1 := of_typed fun r m => by obtain ⟨id,-,x,-,h,-⟩ := t1 r m; exact h
  have k2 := of_typed t2
  have k7 := of_typed t7
  have noteKind {b : List Phdr} (a : List.Forall₂ noteRow l.note_segments.val b) : ∀ r ∈ b, r.p_type.val = 4 := fun r m => by
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp m
    exact ((List.forall₂_iff_get.mp a).2 i (by have := a.length_eq; omega) lt).1
  cases mode : l.lld with
  | false =>
    obtain ⟨v1,s1,d1,f1,m1,u1⟩ := push_quiet (P := dynamicRow l) st w2 od (by unfold Room; simp [e2,e1,e0,zero,n0,n1]; omega) qd
    obtain ⟨v2,s2,d2,f2,a2,-⟩ := noted st v1 (by unfold Room; simp [f1,e2,e1,e0,zero,n0,n1,m1]; omega)
    have m2 := a2.length_eq
    obtain ⟨v3,s3,f3⟩ := push_thread st v2 (by unfold Room; simp [f2,f1,e2,e1,e0,zero,n0,n1,m1]; omega)
    obtain ⟨v4,s4,d4,f4,m4,u4⟩ := push_quiet (P := propertyRow l) st v3 o4 (by unfold Room; simp [f3,f2,f1,e2,e1,e0,zero,n0,n1,m1,n7]; omega) fun r e p => (q4 r e p).2
    obtain ⟨v5,s5,d5,f5,m5,u5⟩ := push_quiet (P := indexRow l) st v4 o5 (by unfold Room; simp [f4,f3,f2,f1,e2,e1,e0,zero,n0,n1,m1,n7,m4]; omega) q5
    obtain ⟨v6,s6,d6,f6,m6,u6⟩ := push_quiet (P := Other) st v5 o6 (by unfold Room; simp [f5,f4,f3,f2,f1,e2,e1,e0,zero,n0,n1,m1,n7,m4,m5]; omega) fun r e p => (q6 r e p).2
    obtain ⟨v7,s7,d7,f7,m7,u7⟩ := stacked st v6 (by unfold Room; simp [f6,f5,f4,f3,f2,f1,e2,e1,e0,zero,n0,n1,m1,n7,m4,m5,m6]; omega)
    obtain ⟨v8,s8,d8,f8,m8,u8⟩ := openbsd (l := l) v7 (by unfold Room; simp [f7,f6,f5,f4,f3,f2,f1,e2,e1,e0,zero,n0,n1,m1,n7,m4,m5,m6,m7]; omega)
    obtain ⟨v9,s9,d9,f9,m9,u9⟩ := mbind st v8 (by unfold Room; simp [f8,f7,f6,f5,f4,f3,f2,f1,e2,e1,e0,zero,n0,n1,m1,n7,m4,m5,m6,m7,m8]; omega)
    obtain ⟨v10,s10,d10,f10,m10,u10⟩ := push_quiet (P := protectedRow l) st v9 o10
      (by unfold Room; simp [f9,f8,f7,f6,f5,f4,f3,f2,f1,e2,e1,e0,zero,n0,n1,m1,n7,m4,m5,m6,m7,m8,m9]; omega) fun r e p => (q10 r e p).2
    have g1 := of_typed fun r m => by obtain ⟨id,-,fl,⟨x,-,h,-⟩,-⟩ := u1 r m; exact h
    have g2 := of_typed (noteKind a2)
    have g4 := of_typed fun r m => by obtain ⟨id,-,x,-,h,-⟩ := u4 r m; exact h
    have g5 := of_typed fun r m => by obtain ⟨id,x,-,-,h,-⟩ := u5 r m; exact h
    have g6 := of_other u6
    have g7 := of_typed fun r m => (u7 r m).1
    have g8 := of_other fun r m => (u8 r m).2
    have g9 := of_other fun r m => (u9 r m).2
    have g10 := of_typed fun r m => (u10 r m).1
    refine ⟨v10,?_,?_,?_⟩
    rotate_left 2
    · simp only [f10,f9,f8,f7,f6,f5,f4,f3,f2,f1,e2,e1,e0,zero,List.length_append,List.length_nil,n0,n1,m1,n7,m4,m5,m6,m7,m8,m9,m10,total,count,mode,
        Bool.false_eq_true,ite_false]
      omega
    · unfold segment_rows
      simp only [fits,bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,p0,pi,riscv,
        push_none,pd,exidx,mode,st.pgste,Bool.false_eq_true,ite_false,thread,p4,p5,p6,p10]
      erw [r0]
      simp only [bind_ok,push_none,riscv,r1,r2,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10]
    · have whole : v10.val = b0 ++ b1 ++ b2 ++ d1 ++ d2 ++ l.tls.toList.map threadRow ++ d4 ++ d5 ++ d6 ++ d7 ++ d8 ++ d9 ++ d10 := by
        rw [f10,f9,f8,f7,f6,f5,f4,f3,f2,f1,e2,e1,e0,zero]; simp
      rw [whole]
      constructor <;> (try constructor) <;>
        simp only [of_append,k0,k1,k2,k7,g1,g2,g4,g5,g6,g7,g8,g9,g10,
          reduceIte,Nat.reduceEqDiff,Nat.reduceLT,List.append_nil,List.nil_append]
      all_goals first
        | exact all
        | exact a2
        | exact m1.trans cd
        | exact n1.trans ci
        | exact n0.trans c0
        | exact m5.trans c5
        | exact m7
        | exact m10.trans c10
        | exact m4.trans c4
        | exact u1
        | exact t1
        | exact t0
        | exact u5
        | exact u7
        | exact u10
        | exact u4
  | true =>
    obtain ⟨v1,s1,d2,f1,m2,u2⟩ := push_quiet (P := dynamicRow l) st w2 od (by unfold Room; simp [e2,e1,e0,zero,n0,n1]; omega) qd
    obtain ⟨v2,s2,f2⟩ := push_thread st v1 (by unfold Room; simp [f1,e2,e1,e0,zero,n0,n1,m2]; omega)
    obtain ⟨v3,s3,d3,f3,m3,u3⟩ := push_quiet (P := protectedRow l) st v2 o10 (by unfold Room; simp [f2,f1,e2,e1,e0,zero,n0,n1,n7,m2]; omega)
      fun r e p => (q10 r e p).2
    obtain ⟨v4,s4,d4,f4,m4,u4⟩ := push_quiet (P := indexRow l) st v3 o5 (by unfold Room; simp [f3,f2,f1,e2,e1,e0,zero,n0,n1,n7,m2,m3]; omega) q5
    obtain ⟨v5,s5,d5,f5,m5,u5⟩ := push_quiet (P := Other) st v4 o6 (by unfold Room; simp [f4,f3,f2,f1,e2,e1,e0,zero,n0,n1,n7,m2,m3,m4]; omega)
      fun r e p => (q6 r e p).2
    obtain ⟨v6,s6,d6,f6,m6,u6⟩ := stacked st v5 (by unfold Room; simp [f5,f4,f3,f2,f1,e2,e1,e0,zero,n0,n1,n7,m2,m3,m4,m5]; omega)
    obtain ⟨v7,s7,d7,f7,m7,u7⟩ := openbsd (l := l) v6 (by unfold Room; simp [f6,f5,f4,f3,f2,f1,e2,e1,e0,zero,n0,n1,n7,m2,m3,m4,m5,m6]; omega)
    obtain ⟨v8,s8,d8,f8,m8,u8⟩ := push_quiet (P := propertyRow l) st v7 o4
      (by unfold Room; simp [f7,f6,f5,f4,f3,f2,f1,e2,e1,e0,zero,n0,n1,n7,m2,m3,m4,m5,m6,m7]; omega) fun r e p => (q4 r e p).2
    obtain ⟨v9,s9,d9,f9,a9,-⟩ := noted st v8 (by unfold Room; simp [f8,f7,f6,f5,f4,f3,f2,f1,e2,e1,e0,zero,n0,n1,n7,m2,m3,m4,m5,m6,m7,m8]; omega)
    have g2 := of_typed fun r m => by obtain ⟨id,-,fl,⟨x,-,h,-⟩,-⟩ := u2 r m; exact h
    have g3 := of_typed fun r m => (u3 r m).1
    have g4 := of_typed fun r m => by obtain ⟨id,x,-,-,h,-⟩ := u4 r m; exact h
    have g5 := of_other u5
    have g6 := of_typed fun r m => (u6 r m).1
    have g7 := of_other fun r m => (u7 r m).2
    have g8 := of_typed fun r m => by obtain ⟨id,-,x,-,h,-⟩ := u8 r m; exact h
    have g9 := of_typed (noteKind a9)
    refine ⟨v9,?_,?_,?_⟩
    rotate_left 2
    · have m9 := a9.length_eq
      simp only [f9,f8,f7,f6,f5,f4,f3,f2,f1,e2,e1,e0,zero,List.length_append,List.length_nil,n0,n1,n7,m2,m3,m4,m5,m6,m7,m8,total,count,mode,ite_true]
      omega
    · unfold segment_rows
      simp only [fits,bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,p0,pi,riscv,
        push_none,pd,exidx,mode,st.pgste,Bool.false_eq_true,ite_false,ite_true,thread,p4,p5,p6,p10]
      erw [r0]
      simp only [bind_ok,push_none,riscv,r1,r2,s1,s2,s3,s4,s5,s6,s7,s8,s9]
    · have whole : v9.val = b0 ++ b1 ++ b2 ++ d2 ++ l.tls.toList.map threadRow ++ d3 ++ d4 ++ d5 ++ d6 ++ d7 ++ d8 ++ d9 := by
        rw [f9,f8,f7,f6,f5,f4,f3,f2,f1,e2,e1,e0,zero]; simp
      rw [whole]
      constructor <;> (try constructor) <;>
        simp only [of_append,k0,k1,k2,k7,g2,g3,g4,g5,g6,g7,g8,g9,
          reduceIte,Nat.reduceEqDiff,Nat.reduceLT,List.append_nil,List.nil_append]
      all_goals first
        | exact all
        | exact a9
        | exact m2.trans cd
        | exact n1.trans ci
        | exact n0.trans c0
        | exact m4.trans c5
        | exact m6
        | exact m3.trans c10
        | exact m8.trans c4
        | exact u2
        | exact t1
        | exact t0
        | exact u4
        | exact u6
        | exact u3
        | exact u8

/-- Spare rows for later tools are of no kind that anybody reads. -/
theorem Kinds.more {rows more : List Phdr} (k : Kinds l rows) (null : ∀ r ∈ more, r.p_type.val = 0) : Kinds l (rows ++ more) := by
  have none_ (n : Nat) (h : n ≠ 0) : of n (rows ++ more) = of n rows := by
    rw [of_append,of_typed null,ite_eq_right h,List.append_nil]
  have keep {n m : Nat} {P : Phdr → Prop} (h : n ≠ 0) (o : Only rows n m P) : Only (rows ++ more) n m P :=
    ⟨by rw [none_ n h]; exact o.count,by rw [none_ n h]; exact o.each⟩
  exact ⟨by rw [none_ 1 (by decide)]; exact k.loads,keep (by decide) k.dynamic,keep (by decide) k.interpreter,by rw [none_ 4 (by decide)]; exact k.notes,
    keep (by decide) k.table,by rw [none_ 7 (by decide)]; exact k.thread,keep (by decide) k.index,keep (by decide) k.stack,keep (by decide) k.relro,
    keep (by decide) k.property⟩

/-- **The whole table** has exactly the rows for which layout left room. -/
theorem usual_headers (st : Usual l) (present : Present l) (room : l.phnum.val < 2 ^ 16) (planned : l.phnum.val = total l + l.spare_program_headers.val) :
    ∃ rows, program_headers l = ok (.Ok rows) ∧ Kinds l rows.val ∧ rows.val.length = l.phnum.val := by
  obtain ⟨v,run,k,size⟩ := kinds st present room
  obtain ⟨w,go,more,is,n,q⟩ := spare (l := l) l.spare_program_headers v (by unfold Room; omega)
  have sub : ∃ z, U64.checked_sub l.phnum l.spare_program_headers = some z ∧ z.val = total l := by
    have spec := U64.checked_sub_bv_spec l.phnum l.spare_program_headers
    cases h : U64.checked_sub l.phnum l.spare_program_headers with
    | none => rw [h] at spec; simp at spec; omega
    | some z => rw [h] at spec; exact ⟨z,rfl,by have := spec.2.1; omega⟩
  obtain ⟨z,sub,vz⟩ := sub
  have len : (UScalar.cast .U64 (alloc.vec.Vec.len v)) = z := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,vz,← size]
    exact Nat.mod_eq_of_lt (by have := alloc.vec.Vec.len_val v; simp; omega)
  refine ⟨w,?_,is ▸ k.more fun r m => (q r m).2,by rw [is,List.length_append,n]; omega⟩
  unfold program_headers
  simp only [run,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,lift,sub,
    core.option.Option.Insts.AnyhowContextTNever.context,len,bne_self_eq_false,Bool.false_eq_true,ite_false,go]

#print axioms kinds
#print axioms usual_headers
end HeaderKinds
