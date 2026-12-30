import MachoCommandHeader

/-! Bald's `write_header_and_commands` leaves the header and the load commands of `Commands` in the file, and nothing else changes. -/
open Aeneas Aeneas.Std Result
open MachoLink.Loads (fields Load Commands Wanted)
open MachoOctets (octets step)
open MachoSegmentWords (wide is_wide)
open MachoCommandPuts MachoCommandSegments MachoCommandWriter MachoCommandHeader
open bald_macho_commands
namespace MachoCommandWhole
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The numbers of all commands, from what the writer gets. -/
def commandsOf (c : CommandInputs) (sections : List bald_macho_core.OutSec) (text_out : List Std.U32) (flags : Nat) : Commands where
  cpu := cpuOf c.header
  subtype := subtypeOf c.header
  kind := kindOf c.header.mode
  flags := flags
  segments := segmentsOf c.header c.segments sections text_out
  fixups := fixupsOf c.header c.linkedit
  symbols := (c.linkedit.symoff.val,c.linkedit.nsyms.val,c.linkedit.stroff.val,c.linkedit.strsize.val)
  kinds := kindsOf c.linkedit
  install := installOf c.header
  libraries := librariesOf c.header
  runpaths := c.header.rpaths.val.map fun r => octets r.val
  starts := (place c.linkedit.func_starts.offset c.linkedit.func_starts.size,c.linkedit.func_starts.size.val)
  data := (c.linkedit.data_in_code.offset.val,c.linkedit.data_in_code.size.val)
  uuid := List.replicate 16 0
  platform := versionOf c.header
  source := c.header.options.source_version.val
  main := mainOf c.header c.segments
  signature := if c.header.options.no_code_signature then none else some (c.linkedit.code_sig.offset.val,c.linkedit.code_sig.size.val)

/-- What the writer needs of its input: an ordinary image whose names fit. -/
structure Ready (c : CommandInputs) (sections : List bald_macho_core.OutSec) : Prop where
  plain : Plain c.header c.segments
  names : Names c.header
  sections : ∀ s ∈ sections, Good s
  segments : ∀ t ∈ c.segments.data_segs.val, (text t.name).length ≤ 16
  locals : c.linkedit.nlocal.val+c.linkedit.ndef.val < 2^32

theorem main_some (h : CommandHeader) (s : CommandSegments) : (mainOf h s).isSome = isProgram h.mode := by
  unfold mainOf
  cases isProgram h.mode <;> rfl

theorem page_zeros (h : CommandHeader) : (pageZero h).length =
    if isProgram h.mode then (if h.options.pagezero_size = some 0#u64 then 0 else 1) else 0 := by
  unfold pageZero
  cases isProgram h.mode with
  | false => simp
  | true =>
    cases z : h.options.pagezero_size with
    | none => simp
    | some v =>
      by_cases e : v = 0#u64
      · subst e; simp
      · have : v.val ≠ 0 := fun o => e (UScalar.eq_of_val_eq o)
        simp [e,this]

theorem fixup_count (h : CommandHeader) (l : CommandLinkedit) {c : Commands} (e : c.fixups = fixupsOf h l) :
    c.fixupLoads.length = 1 + (if h.chained then 1 else 0) := by
  unfold Commands.fixupLoads
  rw [e]
  unfold fixupsOf
  cases h.chained <;> rfl

theorem count_loads {c : CommandInputs} {sections text_out flags} (p : Plain c.header c.segments) {n : Std.U32}
    (run : count_commands c.header c.segments = ok (.Ok n)) : (commandsOf c sections text_out flags).loads.length = n.val := by
  have number := count_is p run
  have zero := page_zeros c.header
  have fix_ := fixup_count c.header c.linkedit (c := commandsOf c sections text_out flags) rfl
  have segments : (commandsOf c sections text_out flags).segments.length = (pageZero c.header).length + c.segments.data_segs.val.length + 2 := by
    simp only [commandsOf,segmentsOf,List.length_append,List.length_map,List.length_cons,List.length_nil]; omega
  have libraries : (commandsOf c sections text_out flags).libraryLoads.length = c.header.dylib_names.val.length + c.header.rpaths.val.length := by
    simp [commandsOf,Commands.libraryLoads,librariesOf]
  have signature : (commandsOf c sections text_out flags).signature.toList.length = if c.header.options.no_code_signature then 0 else 1 := by
    simp only [commandsOf]; cases c.header.options.no_code_signature <;> rfl
  have install : (commandsOf c sections text_out flags).install.toList.length = if isDylib c.header.mode then 1 else 0 := by
    simp only [commandsOf,installOf]; cases isDylib c.header.mode <;> rfl
  have main : (commandsOf c sections text_out flags).main.isSome = isProgram c.header.mode := main_some c.header c.segments
  generalize commandsOf c sections text_out flags = all at *
  have total : all.loads.length = all.segments.length + all.fixupLoads.length + 2 + all.install.toList.length + 5 + all.signature.toList.length +
      all.libraryLoads.length + (if isProgram c.header.mode then 2 else 0) := by
    rw [← main]
    unfold Commands.loads
    cases all.main <;> simp <;> omega
  rw [total,segments,fix_,libraries,signature,install,zero]
  revert number
  have apart : isProgram c.header.mode = true → isDylib c.header.mode = false := by cases c.header.mode <;> simp [isProgram,isDylib]
  cases a : isProgram c.header.mode <;> cases b : isDylib c.header.mode <;> cases c.header.chained <;> cases c.header.options.no_code_signature <;>
    by_cases z : c.header.options.pagezero_size = some 0#u64 <;> simp only [z,true_and,and_true,false_and,and_false,Bool.false_eq_true,ite_true,ite_false,reduceCtorEq] <;>
    first | (rw [b] at apart; exact absurd (apart a) (by decide)) | (intro number; omega)

theorem strings_none {h : CommandHeader} (none_ : h.options.string_commands.val = []) (out : Slice Std.U8) (off : Std.Usize) :
    write_strings out off h = ok (.Ok (),out,off) := by
  unfold write_strings
  refine (Straight.pass (x := (⟨alloc.vec.Vec.deref h.options.string_commands,0⟩ : core.slice.iter.Iter (Std.U32 × String))) rfl _).trans ?_
  unfold write_strings_loop
  apply LoopRounds.last
  dsimp only
  unfold write_strings_loop.body
  rw [LoopRounds.noItem _ _ (by simp [alloc.vec.Vec.deref,none_])]
  simp

theorem program_or_not {z out off d} (h : On z out off d) {header : CommandHeader} {s : CommandSegments} (p : Plain header s) (n : Names header) {all : Commands}
    (main : all.main = mainOf header s) (libraries : all.libraries = librariesOf header) (runpaths : all.runpaths = header.rpaths.val.map fun r => octets r.val)
    {out' off' q} (run : (match header.mode with
      | .StaticExecutable => do
        let (r10,out15,offset14) ← write_unix_thread out off header.arch s.entry_addr
        ok (out15,offset14,r10)
      | .DynamicExecutable => do
        let (r10,out15,offset14) ← write_dynamic_executable_commands out off header s
        ok (out15,offset14,r10)
      | .Dylib => ok (out,off,core.result.Result.Ok ())
      | .Bundle => ok (out,off,core.result.Result.Ok ())) = ok (out',off',q)) (fine : q = .Ok ()) :
    (header.mode = .DynamicExecutable → s.base.val ≤ s.entry_addr.val) ∧ On z out' off' (d ++ MachoLink.Loads.bytes
      (all.main.toList.flatMap fun m => [.loader "/usr/lib/dyld".toUTF8.data.toList,.main m.1 m.2] ++ all.libraryLoads)) := by
  subst fine
  rw [main]
  unfold mainOf
  have loaded := p.loaded
  revert run
  cases m : header.mode with
  | StaticExecutable => rw [m] at loaded; exact absurd rfl loaded
  | Dylib =>
    intro run
    obtain ⟨rfl,rfl⟩ : out = out' ∧ off = off' := by simpa using run
    exact ⟨fun e => (by cases e),by simpa [isProgram,MachoLink.Loads.bytes] using h⟩
  | Bundle =>
    intro run
    obtain ⟨rfl,rfl⟩ : out = out' ∧ off = off' := by simpa using run
    exact ⟨fun e => (by cases e),by simpa [isProgram,MachoLink.Loads.bytes] using h⟩
  | DynamicExecutable =>
    intro run
    obtain ⟨⟨r,o,f⟩,p1,run⟩ := step run
    obtain ⟨rfl,rfl,rfl⟩ : o = out' ∧ f = off' ∧ r = .Ok () := by simpa using run
    obtain ⟨low,done_⟩ := program_did h n libraries runpaths p1
    exact ⟨fun _ => low,done_.as (by simp [isProgram])⟩

/-- What is no program has its libraries here. -/
theorem library_or_not {z out off d} (h : On z out off d) {header : CommandHeader} {s : CommandSegments} (n : Names header) {all : Commands}
    (main : all.main = mainOf header s) (libraries : all.libraries = librariesOf header) (runpaths : all.runpaths = header.rpaths.val.map fun r => octets r.val)
    {out' off'} (run : (if !isProgram header.mode then write_dependencies out off header else ok (out,off)) = ok (out',off')) :
    On z out' off' (d ++ MachoLink.Loads.bytes (if all.main.isNone then all.libraryLoads else [])) := by
  have mains := main_some header s
  rw [← main] at mains
  revert run
  cases m : isProgram header.mode with
  | true =>
    intro run
    obtain ⟨rfl,rfl⟩ : out = out' ∧ off = off' := by simpa using run
    have : all.main.isNone = false := by rw [m] at mains; simpa using mains
    simpa [this,MachoLink.Loads.bytes] using h
  | false =>
    intro run
    have : all.main.isNone = true := by rw [m] at mains; simpa using mains
    rw [this]
    exact dependencies_did h n libraries runpaths (by simpa using run)

theorem signature_or_not {z out off d} (h : On z out off d) {no_ : Bool} {t : Payload CodeSig} {out' off'}
    (run : (if no_ then ok (out,off) else Payload.write_command CodeSig.Insts.Bald_macho_commandsLinkeditCommand t out off) = ok (out',off')) :
    On z out' off' (d ++ MachoLink.Loads.bytes ((if no_ then none else some (t.offset.val,t.size.val)).toList.map fun s => .table 0x1d s.1 s.2)) := by
  cases no_ with
  | true =>
    obtain ⟨rfl,rfl⟩ : out = out' ∧ off = off' := by simpa using run
    simpa [MachoLink.Loads.bytes] using h
  | false =>
    refine (table_did (inst := CodeSig.Insts.Bald_macho_commandsLinkeditCommand) h (code := bald_macho_types.LC_CODE_SIGNATURE)
      (by simp [CodeSig.Insts.Bald_macho_commandsLinkeditCommand,CodeSig.Insts.Bald_macho_commandsLinkeditCommand.COMMAND]) (by simpa using run)).as ?_
    simp [MachoLink.Loads.bytes,bald_macho_types.LC_CODE_SIGNATURE]

theorem room_is {size : Std.U32} {e : Std.Usize}
    (h : core.option.Option.ok_or (Usize.checked_add (UScalar.cast .Usize (32#u64 : Std.U64)) (UScalar.cast .Usize size)) Refused.Range = ok (.Ok e)) :
    e.val = 32+size.val := by
  have spec := Std.Usize.checked_add_bv_spec (UScalar.cast .Usize (32#u64 : Std.U64)) (UScalar.cast .Usize size)
  cases q : Usize.checked_add (UScalar.cast .Usize (32#u64 : Std.U64)) (UScalar.cast .Usize size) with
  | none => rw [q] at h; simp [core.option.Option.ok_or] at h
  | some y =>
    rw [q] at h spec
    obtain rfl : y = e := by simpa [core.option.Option.ok_or] using h
    have a : (UScalar.cast .Usize (32#u64 : Std.U64) : Std.Usize).val = 32 := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by change 32 < _; scalar_tac)
    have b : (UScalar.cast .Usize size : Std.Usize).val = size.val := by simp
    rw [← a,← b]; exact spec.2.1

theorem table_at {n : Nat} (e : n = 0x26) (p o s : Nat) :
    (Load.table n (if n = 0x29 ∨ n = 0x1d then o else p) s).bytes = (Load.table 0x26 p s).bytes := by
  subst e; rfl

theorem table_is {n : Nat} (e : n = 0x29) (p o s : Nat) :
    (Load.table n (if n = 0x29 ∨ n = 0x1d then o else p) s).bytes = (Load.table 0x29 o s).bytes := by
  subst e; rfl

/-- The pieces that the writer leaves are the commands in order. -/
theorem together (c : Commands) (h : List UInt8) :
    [] ++ h ++ (c.segments.flatMap fun s => (Load.segment s.1 s.2).bytes) ++ MachoLink.Loads.bytes c.fixupLoads ++
      MachoLink.Loads.bytes [.symbols c.symbols.1 c.symbols.2.1 c.symbols.2.2.1 c.symbols.2.2.2,.kinds c.kinds.1 c.kinds.2.1 c.kinds.2.2.1 c.kinds.2.2.2] ++
      MachoLink.Loads.bytes (c.install.toList.map fun x => .install x.1 x.2.1 x.2.2) ++
      MachoLink.Loads.bytes (if c.main.isNone then c.libraryLoads else []) ++ (Load.table 0x26 c.starts.1 c.starts.2).bytes ++
      (Load.table 0x29 c.data.1 c.data.2).bytes ++ MachoLink.Loads.bytes [.uuid c.uuid,c.platform,.source c.source] ++
      MachoLink.Loads.bytes (c.main.toList.flatMap fun m => [.loader "/usr/lib/dyld".toUTF8.data.toList,.main m.1 m.2] ++ c.libraryLoads) ++
      MachoLink.Loads.bytes (c.signature.toList.map fun s => .table 0x1d s.1 s.2) = h ++ MachoLink.Loads.bytes c.loads := by
  simp only [Commands.loads,MachoLink.Loads.bytes,List.flatMap_append,List.flatMap_map,List.append_assoc,List.nil_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]

/-- Where the image's UUID is: behind its command's two words. -/
def uuidAt (c : Commands) : Nat :=
  32 + (MachoLink.Loads.bytes (c.segments.map (fun s => .segment s.1 s.2) ++ c.fixupLoads ++
    [.symbols c.symbols.1 c.symbols.2.1 c.symbols.2.2.1 c.symbols.2.2.2,.kinds c.kinds.1 c.kinds.2.1 c.kinds.2.2.1 c.kinds.2.2.2] ++
    c.install.toList.map (fun x => .install x.1 x.2.1 x.2.2) ++ (if c.main.isNone then c.libraryLoads else []) ++
    [.table 0x26 c.starts.1 c.starts.2,.table 0x29 c.data.1 c.data.2])).length + 8

theorem head_long (a b c d e f g h : Nat) : ([] ++ fields [(4,a),(4,b),(4,c),(4,d),(4,e),(4,f),(4,g),(4,h)]).length = 32 := by
  simp [MachoLink.Loads.fields_length,MachoLink.Loads.widths]

/-- The commands in front of the UUID, one after the other. -/
theorem uuid_place (c : Commands) {head d : List UInt8} (h : head.length = 32) (is : d = head ++ c.segments.flatMap (fun s => (Load.segment s.1 s.2).bytes) ++ MachoLink.Loads.bytes c.fixupLoads ++
      MachoLink.Loads.bytes [.symbols c.symbols.1 c.symbols.2.1 c.symbols.2.2.1 c.symbols.2.2.2,.kinds c.kinds.1 c.kinds.2.1 c.kinds.2.2.1 c.kinds.2.2.2] ++
      MachoLink.Loads.bytes (c.install.toList.map fun x => .install x.1 x.2.1 x.2.2) ++ MachoLink.Loads.bytes (if c.main.isNone then c.libraryLoads else []) ++
      (Load.table 0x26 c.starts.1 c.starts.2).bytes ++ (Load.table 0x29 c.data.1 c.data.2).bytes) : d.length+8 = uuidAt c := by
  simp only [is,uuidAt,MachoLink.Loads.bytes,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.flatMap_map,List.length_append,List.append_nil,h]
  omega

/-- **The whole writer.** If it succeeds, the file starts with the header and the commands, and the rest is as it was.
`at_` is where the UUID goes. -/
theorem commands_written {out out' : Slice Std.U8} {c : CommandInputs} {sections : Slice bald_macho_core.OutSec} {text_out : Slice Std.U32} {at_}
    (r : Ready c sections.val) (run : write_commands out c sections text_out = ok (.Ok at_,out')) : ∃ flags,
      let all := commandsOf c sections.val text_out.val flags
      octets out'.val = all.bytes ++ (octets out.val).drop all.bytes.length ∧ all.bytes.length = 32+c.segments.sizeofcmds.val ∧
        (∀ k ∈ [2,7,15,16,20,21,22,23], MachoLink.Image.bit flags k = flagged c.header sections.val k) ∧ flags < 2^32 ∧
        all.loads.length < 2^32 ∧ (c.header.mode = .DynamicExecutable → c.segments.base.val ≤ c.segments.entry_addr.val) ∧
        ∃ p, at_ = some p ∧ p.val = uuidAt all := by
  have p := r.plain
  unfold write_commands at run
  obtain ⟨i,size_,run⟩ := step run
  have size_ : i = 32#u64 := by
    unfold bald_macho_core.Arch.header_size at size_
    rw [is_wide,p.wide] at size_
    simp only [bind_ok,ite_true] at size_
    exact (got size_).symm
  subst size_
  simp only [lift,bind_ok] at run
  take run with end_ end_is
  have end_is := room_is end_is
  split at run
  · simp at run
  take run with nothing names_
  past run with p1 o1 f1
  obtain ⟨count,flags,count_,flags_,h1⟩ := header_did (.start out) p p1
  past run with p2 o2 f2
  have h2 := segments_did p.wide p.protections r.sections r.segments h1 p2
  obtain ⟨⟨o3,f3⟩,p3,run⟩ := step run
  let all := commandsOf c sections.val text_out.val flags.val
  have h3 := dyld_did (c := all) h2 p.loaded p3 rfl
  obtain ⟨⟨o4,f4⟩,p4,run⟩ := step run
  rw [p.kinds] at p4
  have h4 := symbols_did h3 r.locals p4
  past run with p5 o5 f5
  rw [p.routine] at p5
  obtain ⟨rfl,rfl⟩ : o4 = o5 ∧ f4 = f5 := by simpa [write_init_routine] using p5
  past run with p6 o6 f6
  have h6 := identity_did h4 p6
  past run with p7 o7 f7
  simp only [write_umbrella,p.umbrella] at p7
  obtain ⟨rfl,rfl⟩ : o6 = o7 ∧ f6 = f7 := by simpa using p7
  past run with p8 o8 f8
  rw [strings_none p.strings] at p8
  obtain ⟨rfl,rfl⟩ : o6 = o8 ∧ f6 = f8 := by simpa using p8
  obtain ⟨like,like_,run⟩ := step run
  have like_ : like = !isProgram c.header.mode := by
    revert like_; cases c.header.mode <;> intro e <;> exact (got e).symm
  subst like_
  obtain ⟨⟨o9,f9⟩,p9,run⟩ := step run
  have h9 := library_or_not h6 r.names (all := all) rfl rfl rfl p9
  simp only [p.starts,Bool.false_eq_true,ite_false] at run
  obtain ⟨⟨o10,f10⟩,p10,run⟩ := step run
  have h10 := table_did (inst := FuncStarts.Insts.Bald_macho_commandsLinkeditCommand) h9 (code := bald_macho_types.LC_FUNCTION_STARTS)
    (by simp [FuncStarts.Insts.Bald_macho_commandsLinkeditCommand,FuncStarts.Insts.Bald_macho_commandsLinkeditCommand.COMMAND]) p10
  have h10 := h10.as (congrArg _ (table_at (by simp [bald_macho_types.LC_FUNCTION_STARTS]) _ _ _))
  simp only [p.data,Bool.false_eq_true,ite_false] at run
  obtain ⟨⟨o11,f11⟩,p11,run⟩ := step run
  have h11 := table_did (inst := DataInCode.Insts.Bald_macho_commandsLinkeditCommand) h10 (code := bald_macho_types.LC_DATA_IN_CODE)
    (by simp [DataInCode.Insts.Bald_macho_commandsLinkeditCommand,DataInCode.Insts.Bald_macho_commandsLinkeditCommand.COMMAND]) p11
  have h11 := h11.as (congrArg _ (table_is (by simp [bald_macho_types.LC_DATA_IN_CODE]) _ _ _))
  past run with p12 o12 f12
  simp only [write_encryption,p.encryptable,Bool.false_eq_true,ite_false] at p12
  obtain ⟨rfl,rfl⟩ : o11 = o12 ∧ f11 = f12 := by simpa using p12
  obtain ⟨⟨said,o13,f13⟩,p13,run⟩ := step run
  obtain ⟨⟨u,said,place⟩,h13⟩ := uuid_did h11 p.variant p.uuid p.version p.source p13
  obtain ⟨⟨o14,f14,q⟩,p14,run⟩ := step run
  simp only [uncurry] at run
  obtain ⟨⟨⟩⟩ | e := q
  rotate_left
  · simp only [stops,fails,bind_ok] at run; simp at run
  simp only [goes,bind_ok] at run
  obtain ⟨low,h14⟩ := program_or_not h13 p r.names (all := all) rfl rfl rfl p14 rfl
  obtain ⟨⟨o15,f15⟩,p15,run⟩ := step run
  have h15 := signature_or_not h14 p15
  simp only [uncurry] at run
  split at run
  · first | (obtain ⟨_,_,run⟩ := step run; simp at run; done) | simp at run
  rename_i full
  have full : f15.val = end_.val := by simpa using full
  obtain ⟨rfl,rfl⟩ : _ = at_ ∧ o15 = out' := by simpa using run
  have number := count_loads (sections := sections.val) (text_out := text_out.val) (flags := flags.val) p count_
  have h1 : (fields [(4,0xfeedfacf),(4,all.cpu),(4,all.subtype),(4,all.kind),(4,all.loads.length),(4,c.segments.sizeofcmds.val),(4,all.flags),(4,0)]).length = 32 := by
    simp only [MachoLink.Loads.fields_length,MachoLink.Loads.widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd]
  have whole := h15.as (e := fields [(4,0xfeedfacf),(4,all.cpu),(4,all.subtype),(4,all.kind),(4,all.loads.length),(4,c.segments.sizeofcmds.val),(4,all.flags),(4,0)] ++
    MachoLink.Loads.bytes all.loads) (by
      rw [number]
      exact together all _)
  have cursor := whole.cursor
  rw [full,end_is,List.length_append,h1] at cursor
  have size : (MachoLink.Loads.bytes all.loads).length = c.segments.sizeofcmds.val := by omega
  have same : all.bytes = fields [(4,0xfeedfacf),(4,all.cpu),(4,all.subtype),(4,all.kind),(4,all.loads.length),(4,c.segments.sizeofcmds.val),(4,all.flags),(4,0)] ++
    MachoLink.Loads.bytes all.loads := by
    simp only [Commands.bytes,MachoLink.Loads.file,size]
  refine ⟨flags.val,?_,?_,flags_say p flags_,by scalar_tac,?_,low,u,said,?_⟩
  · show octets _ = all.bytes ++ _
    rw [same]; exact whole.bytes
  · show all.bytes.length = _
    rw [same,List.length_append,h1,size]
  · rw [number]; scalar_tac
  · exact place.trans (uuid_place all (head_long ..) rfl)

#print axioms count_loads
#print axioms commands_written

end MachoCommandWhole
