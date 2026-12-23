import HeaderStore

/-! The parts of the PE header writer, each with the fields that it stores. Distances are from the optional header, or from the signature
for `coff`. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_headers
open HeaderStore
namespace HeaderFields
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem pick {α} (c : Prop) [Decidable c] (a b : α) : (if c then ok a else ok b : Result α) = ok (if c then a else b) := by
  split <;> rfl

abbrev Options := HeaderOptions
abbrev Image := bald_pe_write_plan.ImageOptions

/-- One bit of a flags word. -/
def flag (on : Bool) (bit : Nat) : Nat := if on then bit else 0

/-- The characteristics of the file: an executable, and what the options say. -/
def kind (i : Image) (pe32 : Bool) : Nat :=
  2 ||| flag i.fixed 1 ||| i.file_characteristics.val ||| flag i.large_address_aware 0x20 ||| flag i.dll 0x2000 ||| flag pe32 0x100

/-- The characteristics for the loader. -/
def protection (o : Options) : Nat :=
  o.image.dll_characteristics.val ||| flag o.no_seh 0x400 ||| flag o.image.high_entropy_va 0x20 ||| flag o.image.dynamic_base 0x40 |||
    flag o.image.nx_compat 0x100 ||| flag o.guard_cf 0x4000

/-- The fields that the options alone decide. -/
def options (o : Options) : List Field :=
  [(32,4,o.section_alignment.val),(36,4,o.image.file_alignment.val),(40,2,o.image.os_version.1.val),(42,2,o.image.os_version.2.val),(44,2,o.image.version.1.val),(46,2,o.image.version.2.val),(48,2,o.image.subsystem_version.1.val),(50,2,o.image.subsystem_version.2.val),(68,2,o.image.subsystem.val),(70,2,protection o)]

/-- They are stored. -/
theorem options_run (file : Slice Std.U8) (opt : Std.Usize) (o : Options) (room : opt.val + 72 ≤ file.val.length) :
    ∃ r, write_options file opt o = ok r ∧ Adds opt.val (options o) file r := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  obtain ⟨k1,a1,w1,e1⟩ := Straight.plusSize opt 32#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e1
  obtain ⟨f1,p1,s1⟩ := put32_at file k1 o.section_alignment opt.val 32 e1 (by omega)
  have l1 := s1.length
  have t1 := s1
  obtain ⟨k2,a2,w2,e2⟩ := Straight.plusSize opt 36#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e2
  obtain ⟨f2,p2,s2⟩ := put32_at f1 k2 o.image.file_alignment opt.val 36 e2 (by omega)
  have l2 := s2.length
  have t2 := t1.trans s2 (by simp [Apart])
  obtain ⟨k3,a3,w3,e3⟩ := Straight.plusSize opt 40#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e3
  obtain ⟨f3,p3,s3⟩ := put16_at f2 k3 o.image.os_version.1 opt.val 40 e3 (by omega)
  have l3 := s3.length
  have t3 := t2.trans s3 (by simp [Apart])
  obtain ⟨k4,a4,w4,e4⟩ := Straight.plusSize opt 42#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e4
  obtain ⟨f4,p4,s4⟩ := put16_at f3 k4 o.image.os_version.2 opt.val 42 e4 (by omega)
  have l4 := s4.length
  have t4 := t3.trans s4 (by simp [Apart])
  obtain ⟨k5,a5,w5,e5⟩ := Straight.plusSize opt 44#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e5
  obtain ⟨f5,p5,s5⟩ := put16_at f4 k5 o.image.version.1 opt.val 44 e5 (by omega)
  have l5 := s5.length
  have t5 := t4.trans s5 (by simp [Apart])
  obtain ⟨k6,a6,w6,e6⟩ := Straight.plusSize opt 46#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e6
  obtain ⟨f6,p6,s6⟩ := put16_at f5 k6 o.image.version.2 opt.val 46 e6 (by omega)
  have l6 := s6.length
  have t6 := t5.trans s6 (by simp [Apart])
  obtain ⟨k7,a7,w7,e7⟩ := Straight.plusSize opt 48#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e7
  obtain ⟨f7,p7,s7⟩ := put16_at f6 k7 o.image.subsystem_version.1 opt.val 48 e7 (by omega)
  have l7 := s7.length
  have t7 := t6.trans s7 (by simp [Apart])
  obtain ⟨k8,a8,w8,e8⟩ := Straight.plusSize opt 50#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e8
  obtain ⟨f8,p8,s8⟩ := put16_at f7 k8 o.image.subsystem_version.2 opt.val 50 e8 (by omega)
  have l8 := s8.length
  have t8 := t7.trans s8 (by simp [Apart])
  obtain ⟨k9,a9,w9,e9⟩ := Straight.plusSize opt 68#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e9
  obtain ⟨f9,p9,s9⟩ := put16_at f8 k9 o.image.subsystem opt.val 68 e9 (by omega)
  have l9 := s9.length
  have t9 := t8.trans s9 (by simp [Apart])
  obtain ⟨k10,a10,w10,e10⟩ := Straight.plusSize opt 70#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e10
  obtain ⟨f10,p10,s10⟩ := put16_at f9 k10 (((((o.image.dll_characteristics ||| (if o.no_seh then 1024#u16 else 0#u16)) ||| (if o.image.high_entropy_va then 32#u16 else 0#u16)) ||| (if o.image.dynamic_base then 64#u16 else 0#u16)) ||| (if o.image.nx_compat then 256#u16 else 0#u16)) ||| (if o.guard_cf then 16384#u16 else 0#u16)) opt.val 70 e10 (by omega)
  have l10 := s10.length
  have t10 := t9.trans s10 (by simp [Apart])
  refine ⟨f10,?_,t10.of ?_⟩
  · simp only [write_options,pick,lift,bind_ok,bind_tc_ok,uncurry,a1,w1,p1,a2,w2,p2,a3,w3,p3,a4,w4,p4,a5,w5,p5,a6,w6,p6,a7,w7,p7,a8,w8,p8,a9,w9,p9,a10,w10,p10]
  · unfold options protection flag
    cases o.no_seh <;> cases o.image.high_entropy_va <;> cases o.image.dynamic_base <;> cases o.image.nx_compat <;> cases o.guard_cf <;>
      simp [UScalar.val_or]
/-- The linker's version, and the fields that the layout decides. -/
def sizes (gnu : Bool) (e : Encoded) : List Field :=
  (2,1,if gnu then 2 else 14) :: (3,1,if gnu then 44 else 0) :: [(4,4,e.content.size_code.val),(8,4,e.content.size_init.val),(12,4,e.content.size_uninit.val),(16,4,e.entry_rva.val),(20,4,e.content.base_of_code.val),(52,4,0),(56,4,e.image_end.val),(60,4,e.headers_size.val),(64,4,0)]

theorem sizes_run (file : Slice Std.U8) (opt : Std.Usize) (gnu : Bool) (e : Encoded) (room : opt.val + 68 ≤ file.val.length) :
    ∃ r, write_sizes file opt gnu e = ok r ∧ Adds opt.val (sizes gnu e) file r := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  obtain ⟨j1,b1,v1,c1⟩ := Straight.plusSize opt 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨j2,b2,v2,c2⟩ := Straight.plusSize opt 3#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at c1 c2
  obtain ⟨g1,q1,r1⟩ := set_at file j1 (if gnu then 2#u8 else 14#u8) opt.val 2 c1 (by omega)
  have m1 := r1.length
  obtain ⟨g2,q2,r2⟩ := set_at g1 j2 (if gnu then 44#u8 else 0#u8) opt.val 3 c2 (by omega)
  have m2 := r2.length
  obtain ⟨k1,a1,w1,e1⟩ := Straight.plusSize opt 4#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e1
  obtain ⟨f1,p1,s1⟩ := put32_at g2 k1 e.content.size_code opt.val 4 e1 (by omega)
  have l1 := s1.length
  have t1 := s1
  obtain ⟨k2,a2,w2,e2⟩ := Straight.plusSize opt 8#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e2
  obtain ⟨f2,p2,s2⟩ := put32_at f1 k2 e.content.size_init opt.val 8 e2 (by omega)
  have l2 := s2.length
  have t2 := t1.trans s2 (by simp [Apart])
  obtain ⟨k3,a3,w3,e3⟩ := Straight.plusSize opt 12#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e3
  obtain ⟨f3,p3,s3⟩ := put32_at f2 k3 e.content.size_uninit opt.val 12 e3 (by omega)
  have l3 := s3.length
  have t3 := t2.trans s3 (by simp [Apart])
  obtain ⟨k4,a4,w4,e4⟩ := Straight.plusSize opt 16#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e4
  obtain ⟨f4,p4,s4⟩ := put32_at f3 k4 e.entry_rva opt.val 16 e4 (by omega)
  have l4 := s4.length
  have t4 := t3.trans s4 (by simp [Apart])
  obtain ⟨k5,a5,w5,e5⟩ := Straight.plusSize opt 20#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e5
  obtain ⟨f5,p5,s5⟩ := put32_at f4 k5 e.content.base_of_code opt.val 20 e5 (by omega)
  have l5 := s5.length
  have t5 := t4.trans s5 (by simp [Apart])
  obtain ⟨k6,a6,w6,e6⟩ := Straight.plusSize opt 52#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e6
  obtain ⟨f6,p6,s6⟩ := put32_at f5 k6 0#u32 opt.val 52 e6 (by omega)
  have l6 := s6.length
  have t6 := t5.trans s6 (by simp [Apart])
  obtain ⟨k7,a7,w7,e7⟩ := Straight.plusSize opt 56#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e7
  obtain ⟨f7,p7,s7⟩ := put32_at f6 k7 e.image_end opt.val 56 e7 (by omega)
  have l7 := s7.length
  have t7 := t6.trans s7 (by simp [Apart])
  obtain ⟨k8,a8,w8,e8⟩ := Straight.plusSize opt 60#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e8
  obtain ⟨f8,p8,s8⟩ := put32_at f7 k8 e.headers_size opt.val 60 e8 (by omega)
  have l8 := s8.length
  have t8 := t7.trans s8 (by simp [Apart])
  obtain ⟨k9,a9,w9,e9⟩ := Straight.plusSize opt 64#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e9
  obtain ⟨f9,p9,s9⟩ := put32_at f8 k9 0#u32 opt.val 64 e9 (by omega)
  have l9 := s9.length
  have t9 := t8.trans s9 (by simp [Apart])
  refine ⟨f9,?_,((r1.trans r2 (by simp [Apart])).trans t9 (by simp [Apart])).of ?_⟩
  · simp only [write_sizes,pick,lift,bind_ok,bind_tc_ok,uncurry,b1,b2,v1,v2,q1,q2,a1,w1,p1,a2,w2,p2,a3,w3,p3,a4,w4,p4,a5,w5,p5,a6,w6,p6,a7,w7,p7,a8,w8,p8,a9,w9,p9]
  · unfold sizes; cases gnu <;> simp

/-- The signature `PE` and the COFF header. ARM64EC has the machine number of x64. -/
def coff (o : Options) (pe32 : Bool) (count : Nat) : List Field :=
  (0,4,0x4550) :: [(4,2,if o.image.machine.val = 0xa641 then 0x8664 else o.image.machine.val),(6,2,count),(8,4,o.timestamp.val),(12,4,0),(16,4,0),(20,2,(if pe32 then 224 else 240)),(22,2,kind o.image pe32)]

theorem coff_run (file : Slice Std.U8) (pe : Std.Usize) (o : Options) (pe32 : Bool) (count : Std.U16) (room : pe.val + 24 ≤ file.val.length) :
    ∃ r, write_coff file pe o pe32 count = ok r ∧ Adds pe.val (coff o pe32 count.val) file r := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  obtain ⟨g,sign,signed⟩ := bytes_at file (Array.to_slice (Array.make 4#usize [80#u8,69#u8,0#u8,0#u8])) pe 4#usize pe.val 0 (Nat.add_zero _).symm
    (by simp [Array.to_slice]) (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have m := signed.length
  let c0 : Std.U16 := (2#u16 ||| core.convert.num.FromU16Bool.from o.image.fixed) ||| o.image.file_characteristics
  let c1 := if o.image.large_address_aware then c0 ||| 32#u16 else c0
  let c2 := if o.image.dll then c1 ||| 8192#u16 else c1
  let c3 := if pe32 then c2 ||| 256#u16 else c2
  obtain ⟨k1,a1,w1,e1⟩ := Straight.plusSize pe 4#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e1
  obtain ⟨f1,p1,s1⟩ := put16_at g k1 (if o.image.machine = bald_coff_types.IMAGE_FILE_MACHINE_ARM64EC then 34404#u16 else o.image.machine) pe.val 4 e1 (by omega)
  have l1 := s1.length
  have t1 := s1
  obtain ⟨k2,a2,w2,e2⟩ := Straight.plusSize pe 6#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e2
  obtain ⟨f2,p2,s2⟩ := put16_at f1 k2 count pe.val 6 e2 (by omega)
  have l2 := s2.length
  have t2 := t1.trans s2 (by simp [Apart])
  obtain ⟨k3,a3,w3,e3⟩ := Straight.plusSize pe 8#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e3
  obtain ⟨f3,p3,s3⟩ := put32_at f2 k3 o.timestamp pe.val 8 e3 (by omega)
  have l3 := s3.length
  have t3 := t2.trans s3 (by simp [Apart])
  obtain ⟨k4,a4,w4,e4⟩ := Straight.plusSize pe 12#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e4
  obtain ⟨f4,p4,s4⟩ := put32_at f3 k4 0#u32 pe.val 12 e4 (by omega)
  have l4 := s4.length
  have t4 := t3.trans s4 (by simp [Apart])
  obtain ⟨k5,a5,w5,e5⟩ := Straight.plusSize pe 16#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e5
  obtain ⟨f5,p5,s5⟩ := put32_at f4 k5 0#u32 pe.val 16 e5 (by omega)
  have l5 := s5.length
  have t5 := t4.trans s5 (by simp [Apart])
  obtain ⟨k6,a6,w6,e6⟩ := Straight.plusSize pe 20#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e6
  obtain ⟨f6,p6,s6⟩ := put16_at f5 k6 (if pe32 then 224#u16 else 240#u16) pe.val 20 e6 (by omega)
  have l6 := s6.length
  have t6 := t5.trans s6 (by simp [Apart])
  obtain ⟨k7,a7,w7,e7⟩ := Straight.plusSize pe 22#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e7
  obtain ⟨f7,p7,s7⟩ := put16_at f6 k7 c3 pe.val 22 e7 (by omega)
  have l7 := s7.length
  have t7 := t6.trans s7 (by simp [Apart])
  obtain ⟨i,s,back,s1,ri,wi,cut,copy,put⟩ := sign
  have i1 : i = k1 := by have := ri.symm.trans a1; simpa using this
  subst i1
  refine ⟨f7,?_,(signed.trans t7 (by simp [Apart])).of ?_⟩
  · simp only [write_coff,pick,lift,bind_ok,bind_tc_ok,uncurry,cut,copy,put,a1,w1,p1,a2,w2,p2,a3,w3,p3,a4,w4,p4,a5,w5,p5,a6,w6,p6,a7,w7,p7]
    exact p7
  · have machine : (if o.image.machine = bald_coff_types.IMAGE_FILE_MACHINE_ARM64EC then 34404#u16 else o.image.machine).val = if o.image.machine.val = 0xa641 then 0x8664 else o.image.machine.val := by
      have v : bald_coff_types.IMAGE_FILE_MACHINE_ARM64EC.val = 0xa641 := by simp [bald_coff_types.IMAGE_FILE_MACHINE_ARM64EC]
      by_cases h : o.image.machine.val = 0xa641
      · rw [ite_eq_left (UScalar.eq_of_val_eq (h.trans v.symm)),ite_eq_left h]; rfl
      · rw [ite_eq_right (fun e => h (by rw [e,v])),ite_eq_right h]
    have flags : c3.val = kind o.image pe32 := by
      simp only [c3,c2,c1,c0]
      unfold kind flag
      cases o.image.fixed <;> cases o.image.large_address_aware <;> cases o.image.dll <;> cases pe32 <;>
        simp [UScalar.val_or,core.convert.num.FromU16Bool.from]
    unfold coff
    rw [machine,flags]
    cases pe32 <;> simp [Stub.unsigned,Array.to_slice]

#print axioms options_run

end HeaderFields
