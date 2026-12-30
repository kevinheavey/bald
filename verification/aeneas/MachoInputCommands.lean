import MachoInputBytes

/-! The header and the load commands. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open Stub (field unsigned)
open MachoLink.Read (readHeader readCommands Command)
namespace MachoInput
-- Some steps are needed in only one of the two overflow modes.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

theorem read_u32 {d : Slice Std.U8} {p : Std.Usize} {x : Std.U32} (h : bald_binary_read.read_u32_le d p = ok (some x)) :
    p.val + 4 ≤ d.val.length ∧ x.val = num d.val p.val 4 := by
  unfold bald_binary_read.read_u32_le at h
  peel h with o cut
  pick h with s is
  subst is
  obtain ⟨fits,eq⟩ := slice_ok cut
  obtain ⟨a,copy,same_⟩ := Stub.array (n := 4#usize) s (by rw [eq]; exact field_length fits)
  simp only [copy,Std.bind_ok,core.result.Result.ok,core.option.Try.branch,lift] at h
  cases same h
  exact ⟨fits,by rw [Stub.word32,same_,eq]; rfl⟩

/-- The magic number of the 64-bit format. -/
theorem is_wide {d : Slice Std.U8} {b : Bool} (h : bald_macho_read.is_macho_32 d = ok b) (magic : num d.val 0 4 = 0xfeedfacf) : b = false := by
  unfold bald_macho_read.is_macho_32 at h
  peel h with o got
  cases o with
  | none => simpa [core.option.PartialEqOption.eq,eq_comm] using h
  | some x =>
    have : x.val = 0xfeedfacf := (read_u32 got).2.trans magic
    have : ¬ x = bald_macho_types.MH_MAGIC := by rintro rfl; simp [bald_macho_types.MH_MAGIC] at this
    simpa [core.option.PartialEqOption.eq,core.cmp.PartialEqU32,this,eq_comm] using h

theorem header_ok (p : Pods σ) {d : Slice Std.U8} {h : bald_macho_types.MachHeader64} (run : bald_macho_read.read_header (σ := σ) d = ok (.Ok h))
    (magic : num d.val 0 4 = 0xfeedfacf) : 32 ≤ d.val.length ∧ HeaderOf d.val h := by
  unfold bald_macho_read.read_header at run
  peel run with b wide
  obtain rfl := is_wide wide magic
  simp only [Bool.false_eq_true,ite_false] at run
  obtain ⟨fits,is⟩ := read_ok p.header run
  refine ⟨by simpa using fits,?_⟩
  have part : ∀ k n, k+n ≤ 32 → num (field d.val 0 32) k n = num d.val k n := fun k n le => by rw [num_part _ _ _ _ _ le,Nat.zero_add]
  exact ⟨by rw [is.magic]; exact part 0 4 (by decide),by rw [is.cputype]; exact part 4 4 (by decide),by rw [is.cpusubtype]; exact part 8 4 (by decide),
    by rw [is.filetype]; exact part 12 4 (by decide),by rw [is.ncmds]; exact part 16 4 (by decide),by rw [is.sizeofcmds]; exact part 20 4 (by decide),
    by rw [is.flags]; exact part 24 4 (by decide)⟩

private theorem less_checked {a b c : Std.U32} (h : a - b = ok c) : c.val = a.val - b.val := by
  have total := UScalar.sub_equiv a b
  rw [h] at total
  simp at total
  omega

private theorem less_wrapped {a b c : Std.U32} (h : lift (Std.U32.wrapping_sub a b) = ok c) (le : b.val ≤ a.val) : c.val = a.val - b.val := by
  have high := a.hBounds
  rw [← same h]
  simp only [Std.U32.wrapping_sub,UScalar.wrapping_sub_val_eq,UScalar.size_def]
  rw [show a.val + (2^UScalarTy.U32.numBits - b.val) = (a.val - b.val) + 2^UScalarTy.U32.numBits by omega,Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- Where a walk over the commands of the file stands. -/
structure Standing (d : List Std.U8) (size n p : Nat) (it : bald_macho_read.Commands) : Prop where
  room : 32 + size ≤ d.length
  commands : it.commands.val = d.take (32+size)
  offset : it.offset.val = 32 + p
  remaining : it.remaining.val = n

theorem table_num {d : List Std.U8} {size p n v : Nat} (h : CoreLink.field (bytes (field d 32 size)) p n = .ok v) (room : 32 + size ≤ d.length) :
    p + n ≤ size ∧ v = num d (32+p) n := by
  have fits : p + n ≤ (field d 32 size).length := by
    by_contra no
    simp [CoreLink.field,no] at h
  rw [field_length room] at fits
  exact ⟨fits,by rw [field_num h,num_part _ _ _ _ _ fits]⟩

abbrev next := bald_macho_read.Commands.Insts.CoreIterTraitsIteratorIteratorTupleUsizeLoadCommandSharedASliceU8.next (σ := σ)

theorem part_take (d : List Std.U8) (N p n : Nat) (fits : p + n ≤ N) : field (d.take N) p n = field d p n := by
  simp only [field,List.drop_take,List.take_take]
  congr 1; omega

/-- One step of the walk. -/
theorem next_ok (pods : Pods σ) {d : List Std.U8} {size n p : Nat} {it it' : bald_macho_read.Commands} {o cs} (at_ : Standing d size n p it)
    (walk : MachoLink.Read.Walk (bytes (field d 32 size)) n p cs) (h : next (σ := σ) it = ok (o,it')) :
    (cs = [] ∧ o = none) ∨ ∃ (off : Std.Usize) (lc : bald_macho_types.LoadCommand) (s : Slice Std.U8) (c : Command) (rest : List Command) (q m : Nat),
      cs = c :: rest ∧ o = some (off,lc,s) ∧ lc.cmd.val = c.code ∧ bytes s.val = c.data ∧ MachoLink.Read.Walk (bytes (field d 32 size)) m q rest ∧
      Standing d size m q it' := by
  unfold next bald_macho_read.Commands.Insts.CoreIterTraitsIteratorIteratorTupleUsizeLoadCommandSharedASliceU8.next at h
  cases walk with
  | nil =>
    have : it.remaining = 0#u32 := UScalar.eq_of_val_eq at_.remaining
    simp only [this,ite_true] at h
    cases same h
    exact .inl ⟨rfl,rfl⟩
  | @cons n _ length code data rest long least is cut more =>
    have some_ : ¬ it.remaining = 0#u32 := by
      intro no
      have := at_.remaining
      rw [no] at this
      simp at this
    simp only [some_,ite_false] at h
    obtain ⟨_,long_⟩ := table_num long at_.room
    obtain ⟨_,is_⟩ := table_num is at_.room
    obtain ⟨inside,rfl⟩ := CoreLink.slice_ok cut
    rw [bytes_size,field_length at_.room] at inside
    have top : it.commands.val.length = 32+size := by rw [at_.commands,List.length_take]; have := at_.room; omega
    have cap := it.commands.property
    have start := at_.offset
    peel h with i sum
    have sum : i.val = it.offset.val + 8 := by sum sum under it.commands.len
    peel h with s read
    obtain ⟨_,_,eq⟩ := cut_ok read
    peel h with lc run
    have eq : s.val = field d (32+p) 8 := by
      rw [eq,at_.commands,start,show i.val - (32+p) = 8 by omega]
      exact part_take _ _ _ _ (by omega)
    have lc_ := pods.command.read s lc (by rw [eq]; exact field_length (by have := at_.room; omega)) run
    rw [eq] at lc_
    have size_ : lc.cmdsize.val = length := by rw [lc_.cmdsize,num_part _ _ _ _ _ (by decide),long_]; rfl
    have code_ : lc.cmd.val = code := by rw [lc_.cmd,num_part _ _ _ _ _ (by decide),is_]; rfl
    peel h with i1 less
    have less : i1.val = n := by
      have := at_.remaining
      have full : it.remaining.val = n + 1 := this
      have : i1.val = it.remaining.val - (1#u32 : Std.U32).val := by
        first | exact less_checked less | exact less_wrapped less (by simp; omega)
      simp at this; omega
    peel h with i2 wide
    obtain rfl := same wide
    peel h with i3 sum3
    have sum3 : i3.val = 32 + (p + length) := by
      have : i3.val = it.offset.val + (UScalar.cast .Usize lc.cmdsize : Std.Usize).val := by
        have := widened lc.cmdsize
        sum sum3 under it.commands.len
      rw [this,widened,size_,start]; omega
    peel h with s1 cut1
    cases same h
    obtain ⟨_,_,eq1⟩ := cut_ok cut1
    refine .inr ⟨_,lc,s1,_,rest,_,_,rfl,rfl,code_,?_,more,?_⟩
    · rw [eq1,sum3,start,at_.commands,part_take _ _ _ _ (by omega),show 32+(p+length)-(32+p) = length by omega]
      rw [LinkFields.bytes_extract,field_field _ _ _ _ _ inside]
    · exact ⟨at_.room,at_.commands,sum3,less⟩

/-! ## All commands -/

theorem residual_ok {β : Type} {e : anyhow.Error} {v : β}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β (core.convert.FromSame anyhow.Error) (.Err e) = ok (.Ok v)) : False :=
  ParseRun.residual h

theorem residual_is {β : Type} {e : anyhow.Error} {r : core.result.Result β anyhow.Error}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β (core.convert.FromSame anyhow.Error) (.Err e) = ok r) : ∃ e, r = .Err e := by
  cases r with
  | Ok v => exact (residual_ok h).elim
  | Err e => exact ⟨e,rfl⟩

/-- The commands were read one after another. -/
inductive Steps (σ : Type) [Foreign σ] [Calls σ] (nm : Str) (d : Slice Std.U8) (hdr : bald_macho_types.MachHeader64) : Tables → List Command → Tables → Prop
  | nil {t} : Steps σ nm d hdr t [] t
  | cons {t t1 t2 c rest code s} (is : code.val = c.code) (data : bytes s.val = c.data) (run : read_command (σ := σ) nm d hdr code s t = ok (.Ok (),t1))
      (more : Steps σ nm d hdr t1 rest t2) : Steps σ nm d hdr t (c :: rest) t2

theorem loop_steps (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} {size : Nat} : ∀ {cs : List Command} {n p : Nat}
    {t t' : Tables} {it : bald_macho_read.Commands} {o}, Standing d.val size n p it → MachoLink.Read.Walk (bytes (field d.val 32 size)) n p cs →
    read_commands_loop (σ := σ) nm d hdr t it = ok (t',o) → (o = none ∧ Steps σ nm d hdr t cs t') ∨ ∃ e, o = some (.Err e) := by
  intro cs
  induction cs with
  | nil =>
    intro n p t t' it out at_ walk h
    unfold read_commands_loop at h
    rw [loop] at h
    peel h with r step
    unfold read_commands_loop.body at step
    peel step with x go
    obtain ⟨o,it'⟩ := x
    rcases next_ok pods at_ walk go with ⟨_,rfl⟩ | ⟨_,_,_,_,_,_,_,no,_⟩
    · cases same step
      cases same h
      exact .inl ⟨rfl,.nil⟩
    · cases no
  | cons c rest ih =>
    intro n p t t' it out at_ walk h
    unfold read_commands_loop at h
    rw [loop] at h
    peel h with r step
    unfold read_commands_loop.body at step
    peel step with x go
    obtain ⟨o,it'⟩ := x
    rcases next_ok pods at_ walk go with ⟨no,_⟩ | ⟨off,lc,s,c',rest',q,m,same_,rfl,is,data,more,after⟩
    · cases no
    · cases same_
      peel step with y run
      obtain ⟨r1,t1⟩ := y
      peel step with cf tried
      rcases branched.mp tried with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      · cases same step
        exact (ih after more h).imp_left fun ⟨e,all⟩ => ⟨e,.cons is data run all⟩
      · peel step with r2 back
        cases same step
        cases same h
        obtain ⟨e,rfl⟩ := residual_is back
        exact .inr ⟨e,rfl⟩

theorem commands_ok (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} {t : Tables} {head : MachoLink.Read.Header}
    (is : HeaderOf d.val hdr) (lean : readHeader (bytes d.val) = .ok head) (h : read_commands (σ := σ) nm d hdr = ok (.Ok t)) :
    ∃ t0, Tables.Insts.CoreDefaultDefault.default (σ := σ) = ok t0 ∧ Steps σ nm d hdr t0 head.commands.toList t := by
  obtain ⟨cpu,subtype,size,count,table,magic,_,_,_,hs,ht,hn,walk,_,_⟩ := MachoLink.Read.header_walk lean
  unfold read_commands at h
  peel h with t0 fresh
  refine ⟨t0,fresh,?_⟩
  peel h with r found
  peel h with cf tried
  rcases branched.mp tried with ⟨it,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  case inr => exact (residual_ok h).elim
  dsimp only at h
  have magic_ : hdr.magic.val = 0xfeedfacf := is.magic.trans (field_num magic).symm
  have wide : ¬ hdr.magic = bald_macho_types.MH_MAGIC := by
    intro no
    rw [no] at magic_
    simp [bald_macho_types.MH_MAGIC] at magic_
  have size_ : hdr.sizeofcmds.val = size := is.sizeofcmds.trans (field_num hs).symm
  have count_ : hdr.ncmds.val = count := is.ncmds.trans (field_num hn).symm
  unfold bald_macho_read.command_iter bald_macho_read.header_size at found
  simp only [wide,ite_false,Std.bind_ok] at found
  peel found with i wide_
  obtain rfl := same wide_
  peel found with r bound
  pass found with stop e
  subst e
  obtain ⟨sum,le⟩ := array_ok bound
  have sum : stop.val = 32 + size := by rw [sum,widened,size_]; simp
  peel found with s cut
  peel found with r valid
  pass found with u e
  cases same found
  have table_is : 32 + size ≤ d.val.length ∧ s.val = d.val.take (32+size) := by
    refine ⟨by omega,?_⟩
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at cut
    split at cut
    all_goals first
      | exact (failed cut).elim
      | (cases same cut; simp [List.slice,sum])
  obtain ⟨room,taken⟩ := table_is
  obtain ⟨_,rfl⟩ := CoreLink.slice_ok ht
  rw [LinkFields.bytes_extract] at walk
  peel h with x go
  obtain ⟨t1,o⟩ := x
  rcases loop_steps pods ⟨room,taken,by simp,count_⟩ walk go with ⟨rfl,all⟩ | ⟨e,rfl⟩
  · cases same h
    exact all
  · cases same h

#print axioms commands_ok

end MachoInput
