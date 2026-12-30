import MachoInputTables
import MachoInputHints
import MachoInputOptions

/-! What each load command adds to the rest of Bald's tables. -/
open Aeneas Aeneas.Std Result LinkBytes ParseRun ControlFlow bald_macho_atoms bald_macho_atoms.bald_macho_input
open Stub (field)
open bald_macho_atoms.bald_macho_read (linker_option)
namespace MachoInput
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The effect of one command. -/
structure Did (σ : Type) [Foreign σ] [Calls σ] (nm : Str) (d : Slice Std.U8) (cputype : Std.I32) (code : Nat) (command : Slice Std.U8) (t t' : Tables) : Prop where
  options : if code = 0x2d then ∃ args, linker_option (σ := σ) nm command = ok (.Ok args) ∧ t'.linker_options.val = t.linker_options.val ++ (if args.val = [] then [] else [args])
    else t'.linker_options = t.linker_options
  hints : if code = 0x2e then bald_macho_atoms.bald_macho_read.hints.decode (σ := σ) d command t.optimization_hints = ok (.Ok (),t'.optimization_hints) else t'.optimization_hints = t.optimization_hints
  codes : if code = 0x29 then num command.val 8 4 + num command.val 12 4 ≤ d.val.length ∧ 8 ∣ num command.val 12 4 ∧ t'.data_in_code.1.val = num command.val 8 4 ∧ t'.data_in_code.2.val = num command.val 12 4 / 8
    else t'.data_in_code = t.data_in_code
  platform : if code = 0x32 then t'.platform.val = num command.val 8 4 ∧ t'.minimum_os.val = num command.val 12 4 else match MachoLink.Read.oldPlatform code with
    | some id => t'.platform.val = (if cputype = bald_macho_types.CPU_TYPE_X86_64 && id != 1 then id+5 else id) ∧ t'.minimum_os.val = num command.val 8 4
    | none => t'.platform = t.platform ∧ t'.minimum_os = t.minimum_os

/-- The rest is unchanged. -/
structure Still (t t' : Tables) : Prop where
  options : t'.linker_options = t.linker_options
  hints : t'.optimization_hints = t.optimization_hints
  codes : t'.data_in_code = t.data_in_code
  platform : t'.platform = t.platform
  minimum : t'.minimum_os = t.minimum_os

theorem Still.did {nm : Str} {d command : Slice Std.U8} {cputype : Std.I32} {code : Nat} {t t' : Tables} (s : Still t t') (no : code ∉ [0x2d,0x2e,0x29,0x32]) (old : MachoLink.Read.oldPlatform code = none) : Did σ nm d cputype code command t t' := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
  refine ⟨?_,?_,?_,?_⟩
  · rw [ite_eq_right no.1]; exact s.options
  · rw [ite_eq_right no.2.1]; exact s.hints
  · rw [ite_eq_right no.2.2.1]; exact s.codes
  · rw [ite_eq_right no.2.2.2,old]; exact ⟨s.platform,s.minimum⟩

theorem small_ok {x : Std.U32} {y : Std.U8} (h : (if h : x.val < 2^8 then core.result.Result.Ok (UScalar.ofNatCore x.val (by simpa using h) : Std.U8) else .Err ()) = .Ok y) : y.val = x.val := by
  split at h
  · cases h; exact UScalar.ofNatCore_val_eq _
  · cases h

theorem raised {x y : Std.U8} (h : lift (Std.U8.wrapping_add x 5#u8) = ok y) (few : x.val < 5) : y.val = x.val+5 := by
  rw [← same h,Std.U8.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (show x.val + 5 < _ by simp [UScalar.size_def]; omega)

/-- The commands of old systems. -/
theorem old_ok (pods : Pods σ) {command : Slice Std.U8} {cputype : Std.I32} {t t' : Tables} {w1 w2 : Str} {device : Result Std.U8} {id : Nat} (raise : Std.U8 → Result Std.U8) (up : ∀ x y, raise x = ok y → x.val < 5 → y.val = x.val+5) (one : ∀ x, device = ok x → x.val = id) (few : id < 5)
    (h : (do
      let r ← bald_macho_atoms.bald_macho_read.read_at (σ := σ) U32.Insts.BytemuckPodPod command 12#usize w1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => do
        let r1 ← bald_macho_atoms.bald_macho_read.read_at (σ := σ) U32.Insts.BytemuckPodPod command 8#usize w2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue val => do
          let device ← device
          let simulator ← if device != 1#u8 then ok (decide (cputype = bald_macho_types.CPU_TYPE_X86_64)) else ok false
          if simulator then do
            let device1 ← raise device
            ok (core.result.Result.Ok (),{ t with platform := device1, minimum_os := val })
          else ok (core.result.Result.Ok (),{ t with platform := device, minimum_os := val })
        | .Break residual => do
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
          ok (r2,t)
      | .Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
        ok (r1,t)) = ok (.Ok (),t')) :
    t'.platform.val = (if cputype = bald_macho_types.CPU_TYPE_X86_64 && id != 1 then id+5 else id) ∧ t'.minimum_os.val = num command.val 8 4 ∧
      t'.linker_options = t.linker_options ∧ t'.optimization_hints = t.optimization_hints ∧ t'.data_in_code = t.data_in_code := by
  peel h with r _u
  peel h with cf tried
  rcases branched.mp tried with ⟨x,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  rotate_left
  · exfalso; peel h with r1 back; cases same h; exact residual back
  try dsimp only at h
  peel h with r1 read
  peel h with cf1 tried1
  rcases branched.mp tried1 with ⟨least,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  rotate_left
  · exfalso; peel h with r2 back; cases same h; exact residual back
  obtain ⟨_,m⟩ := read_ok pods.word read
  rw [num_part _ _ _ _ _ (by decide)] at m
  have m : least.val = num command.val 8 4 := by simpa using m
  try dsimp only at h
  peel h with x e1
  have x_ := one x e1
  peel h with sim e2
  have sim_ : sim = (decide (cputype = bald_macho_types.CPU_TYPE_X86_64) && id != 1) := by
    have : (x != 1#u8) = (id != 1) := by
      rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,← x_]
      exact not_congr ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
    rw [this] at e2
    rcases tested e2 with ⟨yes,e2⟩ | ⟨no,e2⟩
    · rw [← same e2,yes,Bool.and_true]
    · rw [← same e2,Bool.eq_false_iff.mpr no,Bool.and_false]
  rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
  · peel h with y e3
    cases same h
    refine ⟨?_,m,rfl,rfl,rfl⟩
    rw [ite_eq_left (by rw [← sim_]; exact yes),← x_]
    exact up _ _ e3 (by omega)
  · cases same h
    refine ⟨?_,m,rfl,rfl,rfl⟩
    rw [ite_eq_right (by rw [← sim_]; exact no)]
    exact x_

/-- Both overflow modes of `old_ok`. -/
macro "old_command " h:ident : tactic =>
  `(tactic| first
      | exact old_ok (by assumption) (· + 5#u8) (fun _ _ e _ => plus e) (fun x e => by cases same e; rfl) (by decide) $h
      | exact old_ok (by assumption) (fun x => lift (Std.U8.wrapping_add x 5#u8)) (fun _ _ => raised) (fun x e => by cases same e; rfl) (by decide) $h)

theorem command_did (pods : Pods σ) {nm : Str} {d command : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} {code : Std.U32} {t t' : Tables} (h : read_command (σ := σ) nm d hdr code command t = ok (.Ok (),t')) :
    Did σ nm d hdr.cputype code.val command t t' := by
  have still {code : Nat} (s : Still t t') (no : code ∉ [0x2d,0x2e,0x29,0x32]) (old : MachoLink.Read.oldPlatform code = none) : Did σ nm d hdr.cputype code command t t' := s.did no old
  have old_ {code id : Nat} (known : MachoLink.Read.oldPlatform code = some id) (no : code ∉ [0x2d,0x2e,0x29,0x32]) (h : t'.platform.val = (if hdr.cputype = bald_macho_types.CPU_TYPE_X86_64 && id != 1 then id+5 else id) ∧ t'.minimum_os.val = num command.val 8 4 ∧
      t'.linker_options = t.linker_options ∧ t'.optimization_hints = t.optimization_hints ∧ t'.data_in_code = t.data_in_code) : Did σ nm d hdr.cputype code command t t' := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
    obtain ⟨a,b,c,e,f⟩ := h
    exact ⟨by rw [ite_eq_right no.1]; exact c,by rw [ite_eq_right no.2.1]; exact e,by rw [ite_eq_right no.2.2.1]; exact f,by rw [ite_eq_right no.2.2.2,known]; exact ⟨a,b⟩⟩
  unfold read_command at h
  split at h
  -- The version commands are at 1 to 5, and the options, hints and data in code at 8 to 10.
  case h_1 =>
    peel h with r read
    peel h with cf tried
    rcases branched.mp tried with ⟨x,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · exfalso; peel h with r1 back; cases same h; exact residual back
    obtain ⟨_,a,b⟩ := read_ok pods.build read
    rw [num_part _ _ _ _ _ (by decide)] at a b
    try dsimp only at h
    peel h with r1 conv
    peel h with r2 again
    peel h with cf1 tried1
    rcases branched.mp tried1 with ⟨y,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · exfalso; peel h with r3 back; cases same h; exact residual back
    obtain rfl := mapped again
    cases same h
    refine ⟨rfl,rfl,rfl,?_⟩
    rw [ite_eq_left (by rfl)]
    refine ⟨(small_ok (same conv)).trans ?_,?_⟩
    · simpa using a
    · simpa using b
  case h_2 =>
    refine old_ (id := 1) rfl (by decide) ?_
    old_command h
  case h_3 =>
    refine old_ (id := 2) rfl (by decide) ?_
    old_command h
  case h_4 =>
    refine old_ (id := 3) rfl (by decide) ?_
    old_command h
  case h_5 =>
    refine old_ (id := 4) rfl (by decide) ?_
    old_command h
  case h_8 =>
    peel h with r read
    peel h with cf tried
    rcases branched.mp tried with ⟨args,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · exfalso; peel h with r1 back; cases same h; exact residual back
    try dsimp only at h
    peel h with b e1
    have b_ : b = decide (args.val = []) := by rw [← same e1]; simp [alloc.vec.Vec.length]
    peel h with t1 e2
    have : t1 = t' := by
      rcases tested h with ⟨_,h⟩ | ⟨_,h⟩ <;> (cases same h; rfl)
    subst this
    rcases tested e2 with ⟨yes,e2⟩ | ⟨no,e2⟩
    · cases same e2
      refine ⟨?_,rfl,rfl,⟨rfl,rfl⟩⟩
      rw [ite_eq_left (by rfl)]
      refine ⟨args,read,?_⟩
      rw [ite_eq_left (by rw [b_] at yes; simpa using yes),List.append_nil]
    · peel e2 with v push
      cases same e2
      refine ⟨?_,rfl,rfl,⟨rfl,rfl⟩⟩
      rw [ite_eq_left (by rfl)]
      refine ⟨args,read,?_⟩
      rw [ite_eq_right (by rw [b_] at no; simpa using no)]
      exact pushed push
  case h_9 =>
    two h with r hs run
    peel h with cf tried
    rcases branched.mp tried with ⟨u,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · exfalso; peel h with r1 back; cases same h; exact residual back
    cases same h
    refine ⟨rfl,?_,rfl,⟨rfl,rfl⟩⟩
    rw [ite_eq_left (by rfl)]
    exact run
  case h_10 =>
    peel h with r read
    peel h with cf tried
    rcases branched.mp tried with ⟨start,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · exfalso; peel h with r1 back; cases same h; exact residual back
    obtain ⟨_,a⟩ := read_ok pods.word read
    rw [num_part _ _ _ _ _ (by decide)] at a
    have a : start.val = num command.val 8 4 := by simpa using a
    try dsimp only at h
    peel h with start1 e1
    cases same e1
    peel h with r1 read1
    peel h with cf1 tried1
    rcases branched.mp tried1 with ⟨size,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · exfalso; peel h with r1 back; cases same h; exact residual back
    obtain ⟨_,b⟩ := read_ok pods.word read1
    rw [num_part _ _ _ _ _ (by decide)] at b
    have b : size.val = num command.val 12 4 := by simpa using b
    try dsimp only at h
    peel h with size1 e2
    cases same e2
    peel h with whole e3
    have whole_ : whole = decide (8 ∣ size.val) := by
      unfold core.num.Usize.is_multiple_of UScalar.is_multiple_of at e3
      rw [← same e3,Bool.eq_iff_iff]
      simp only [widened]
      simp [Nat.dvd_iff_mod_eq_zero]
    rcases tested h with ⟨yes,h⟩ | ⟨_,h⟩
    rotate_left
    · exfalso
      peel h with a1 _u
      peel h with a2 _u
      peel h with a3 _u
      cases same h
    have divides : 8 ∣ size.val := by rw [whole_] at yes; simpa using yes
    peel h with n e4
    have n_ : n.val = size.val/8 := by
      obtain ⟨z,run,z_⟩ := UScalar.div_spec (UScalar.cast .Usize size : Std.Usize) (y := 8#usize) (by decide)
      rw [show (UScalar.cast .Usize size : Std.Usize) / 8#usize = ok n from e4] at run
      cases same run
      rw [z_,widened]; rfl
    peel h with r2 bound
    peel h with cf2 tried2
    rcases branched.mp tried2 with ⟨stop,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · exfalso; peel h with r1 back; cases same h; exact residual back
    obtain ⟨sum,le⟩ := array_ok bound
    rw [widened] at sum
    have eight : (8#usize : Std.Usize).val = 8 := rfl
    rw [eight] at sum
    have all : size.val/8*8 = size.val := Nat.div_mul_cancel divides
    try dsimp only at h
    peel h with i1 e5
    cases same e5
    peel h with i2 e6
    cases same e6
    cases same h
    refine ⟨rfl,rfl,?_,⟨rfl,rfl⟩⟩
    rw [ite_eq_left (by rfl)]
    have narrow_ (x : Std.Usize) (h : x.val < 2^32) : (UScalar.cast .U32 x : Std.U32).val = x.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
    have s1 : start.val < 2^32 := by have := start.hBounds; simpa using this
    have s2 : size.val < 2^32 := by have := size.hBounds; simpa using this
    refine ⟨by omega,by omega,?_,?_⟩
    · show (UScalar.cast .U32 (UScalar.cast .Usize start : Std.Usize) : Std.U32).val = _
      rw [narrow_ _ (by rw [widened]; exact s1),widened]; exact a
    · show (UScalar.cast .U32 n : Std.U32).val = _
      rw [narrow_ _ (by omega),n_,b]
  case h_13 =>
    refine still ?_ ?_ ?_
    · settle h
    all_goals
      rename_i a b c d e _ _ f g i _ _
      have no {x : Nat} (lt : x < 2^32) (n : ¬code = ⟨BitVec.ofNat 32 x⟩) : code.val ≠ x := fun e => n (UScalar.eq_of_val_eq (e.trans (Nat.mod_eq_of_lt lt).symm))
      have a := no (by decide) a
      have b := no (by decide) b
      have c := no (by decide) c
      have d := no (by decide) d
      have e := no (by decide) e
      have f := no (by decide) f
      have g := no (by decide) g
      have i := no (by decide) i
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨f,g,i,a⟩
    · unfold MachoLink.Read.oldPlatform
      split <;> first | contradiction | rfl
  all_goals
    refine still ?_ (by decide) (by rfl)
    settle h
#print axioms command_did
end MachoInput
