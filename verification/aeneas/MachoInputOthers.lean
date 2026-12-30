import MachoInputWhole
import MachoInputRest

/-! The rest of an object, as the Lean linker reads it. -/
open Aeneas Aeneas.Std Result LinkBytes ParseRun ControlFlow bald_macho_atoms bald_macho_atoms.bald_macho_input
open Stub (field)
open MachoLink.Read (Command Header)
open MachoLink.Bald (Platformed platformOf Hinted usable)
namespace MachoInput
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- An entry of the data-in-code table. -/
def codeOf (d : List Std.U8) (start i : Nat) : MachoLink.DataInCode := ⟨num d (start+8*i) 4,num d (start+8*i+4) 2,num d (start+8*i+6) 2⟩

/-- **The rest of Bald's object in plain types.** -/
def restOf (o : MachoObject) : MachoLink.Bald.Rest where
  options := o.linker_options.val.map fun (a : alloc.vec.Vec String) => a.val.map CoreLink.named
  codes := (List.range o.data_in_code.2.val).map (codeOf o.data.val o.data_in_code.1.val)
  hints := o.optimization_hints.val.map hintOf
  platform := (o.platform.val,o.minimum_os.val)

theorem count_ok {command : List Std.U8} {c : Command} (data : bytes command = c.data) {p v : Nat} (h : CoreLink.field c.data p 4 = .ok v) : v = num command p 4 := by
  rw [← data] at h; exact field_num h

theorem steps_options (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} {cs : List Command} {t t' : Tables} (all : Steps σ nm d hdr t cs t') :
    ∀ outs, (cs.filter (·.code == 0x2d)).mapM MachoLink.Read.readOption = .ok outs →
      t'.linker_options.val.map (fun (a : alloc.vec.Vec String) => a.val.map CoreLink.named) = t.linker_options.val.map (fun (a : alloc.vec.Vec String) => a.val.map CoreLink.named) ++ outs.filter (!·.isEmpty) := by
  induction all with
  | nil => intro outs h; cases h; simp
  | @cons t t1 t2 c rest code command is data run _ ih =>
    intro outs h
    have did := (command_did pods run).options
    rw [is] at did
    by_cases one : c.code = 0x2d
    · rw [ite_eq_left one] at did
      obtain ⟨args,read,added⟩ := did
      rw [List.filter_cons_of_pos (by simp [one]),List.mapM_cons] at h
      obtain ⟨words,first,h⟩ := CoreLink.bind_ok.mp h
      obtain ⟨more,others,h⟩ := CoreLink.bind_ok.mp h
      cases h
      obtain ⟨count,n,worded⟩ := MachoLink.Bald.option_read first
      rw [count_ok data n,← data] at worded
      have words_ := option_ok pods read words worded
      rw [ih more others,added,List.map_append,List.append_assoc]
      congr 1
      by_cases empty : args.val = []
      · rw [ite_eq_left empty]
        rw [empty] at words_
        subst words_
        simp
      · rw [ite_eq_right empty,List.filter_cons_of_pos (by rw [← words_]; simpa using empty)]
        simp [words_]
    · rw [ite_eq_right one] at did
      rw [List.filter_cons_of_neg (by simpa using one)] at h
      rw [ih outs h,did]

theorem steps_hints (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} {cs : List Command} {t t' : Tables} (all : Steps σ nm d hdr t cs t') :
    (cs.filter (·.code == 0x2e) = [] → t'.optimization_hints = t.optimization_hints) ∧ ∀ c, cs.filter (·.code == 0x2e) = [c] → ∀ out, MachoLink.Read.readHints (bytes d.val) c = .ok out →
      t'.optimization_hints.val.map hintOf = t.optimization_hints.val.map hintOf ++ out.toList.filter usable := by
  induction all with
  | nil => exact ⟨fun _ => rfl,fun c h => by simp at h⟩
  | @cons t t1 t2 c rest code command is data run _ ih =>
    have did := (command_did pods run).hints
    rw [is] at did
    by_cases one : c.code = 0x2e
    · rw [ite_eq_left one] at did
      refine ⟨fun h => by simp [one] at h,fun c' h out lean => ?_⟩
      rw [List.filter_cons_of_pos (by simp [one]),List.cons.injEq] at h
      obtain ⟨rfl,none_⟩ := h
      rw [ih.1 none_]
      obtain ⟨start,size,table,h1,h2,h3,hinted⟩ := MachoLink.Bald.hints_read lean
      cases count_ok data h1
      cases count_ok data h2
      obtain ⟨_,rfl⟩ := slice_bytes h3
      obtain ⟨room,good⟩ := decode_ok pods did
      have long : (bytes (field d.val (num command.val 8 4) (num command.val 12 4))).size = num command.val 12 4 := by simp [field_length room]
      rw [long] at hinted
      exact good _ hinted
    · rw [ite_eq_right one] at did
      rw [List.filter_cons_of_neg (by simpa using one),← did]
      exact ih

theorem steps_codes (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} {cs : List Command} {t t' : Tables} (all : Steps σ nm d hdr t cs t') :
    (cs.filter (·.code == 0x29) = [] → t'.data_in_code = t.data_in_code) ∧ ∀ c, cs.filter (·.code == 0x29) = [c] → ∀ out, MachoLink.Read.readDataInCode (bytes d.val) c = .ok out →
      out.toList = (List.range t'.data_in_code.2.val).map (codeOf d.val t'.data_in_code.1.val) := by
  induction all with
  | nil => exact ⟨fun _ => rfl,fun c h => by simp at h⟩
  | @cons t t1 t2 c rest code command is data run _ ih =>
    have did := (command_did pods run).codes
    rw [is] at did
    by_cases one : c.code = 0x29
    · rw [ite_eq_left one] at did
      refine ⟨fun h => by simp [one] at h,fun c' h out lean => ?_⟩
      rw [List.filter_cons_of_pos (by simp [one]),List.cons.injEq] at h
      obtain ⟨rfl,none_⟩ := h
      rw [ih.1 none_]
      obtain ⟨start,size,table,h1,h2,h3,_,long,each⟩ := MachoLink.Bald.codes_read lean
      cases count_ok data h1
      cases count_ok data h2
      obtain ⟨_,rfl⟩ := slice_bytes h3
      obtain ⟨room,whole,e1,e2⟩ := did
      have size_ : (bytes (field d.val (num command.val 8 4) (num command.val 12 4))).size = num command.val 12 4 := by simp [field_length room]
      rw [size_] at long
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_map]
      by_cases lt : i < num command.val 12 4 / 8
      · obtain ⟨x,hx⟩ : ∃ x, out.toList[i]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨a,b,c⟩ := each i x hx
        have a := field_num a
        have b := field_num b
        have c := field_num c
        rw [num_part _ _ _ _ _ (by omega)] at a b c
        rw [hx,List.getElem?_range (by rw [e2]; exact lt),Option.map_some,e1]
        unfold codeOf
        rw [show num command.val 8 4 + 8*i + 4 = num command.val 8 4 + (8*i+4) by omega,show num command.val 8 4 + 8*i + 6 = num command.val 8 4 + (8*i+6) by omega,← a,← b,← c]
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp; omega)]; rfl
    · rw [ite_eq_right one] at did
      rw [List.filter_cons_of_neg (by simpa using one),← did]
      exact ih

theorem steps_platform (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} {arch : MachoLink.Arch} (intel : (arch == .x64) = decide (hdr.cputype = bald_macho_types.CPU_TYPE_X86_64))
    {cs : List Command} {t t' : Tables} (all : Steps σ nm d hdr t cs t') :
    ∀ ps, Platformed arch cs ps → (t'.platform.val,t'.minimum_os.val) = (ps.getLast?.map fun p => (p.id,p.minimum)).getD (t.platform.val,t.minimum_os.val) := by
  induction all with
  | nil => intro ps h; cases h; rfl
  | @cons t t1 t2 c rest code command is data run _ ih =>
    intro ps h
    have did := (command_did pods run).platform
    rw [is] at did
    have last (p : MachoLink.Platform) (l : List MachoLink.Platform) (x : Nat × Nat) : ((p :: l).getLast?.map fun p => (p.id,p.minimum)).getD x = (l.getLast?.map fun p => (p.id,p.minimum)).getD (p.id,p.minimum) := by
      cases l with
      | nil => rfl
      | cons q l => rw [List.getLast?_cons_cons]; cases e : (q :: l).getLast? with
        | none => simp at e
        | some => rfl
    cases h with
    | skip none_ more =>
      rw [ih _ more]
      have : t1.platform = t.platform ∧ t1.minimum_os = t.minimum_os := by
        unfold platformOf at none_
        split at none_
        · repeat (obtain ⟨_,_,none_⟩ := CoreLink.bind_ok.mp none_)
          cases none_
        · rename_i no
          have no : ¬c.code = 0x32 := by simpa [MachoLink.Read.buildVersion] using no
          rw [ite_eq_right no] at did
          split at none_
          · repeat (obtain ⟨_,_,none_⟩ := CoreLink.bind_ok.mp none_)
            cases none_
          · rename_i none_1
            cases e : MachoLink.Read.oldPlatform c.code with
            | some id => exact absurd e (none_1 id)
            | none => rw [e] at did; exact did
      rw [this.1,this.2]
    | @cons _ _ p l one more =>
      rw [ih _ more,last]
      congr 1
      unfold platformOf at one
      split at one
      · rename_i yes
        have yes : c.code = 0x32 := by simpa [MachoLink.Read.buildVersion] using yes
        rw [ite_eq_left yes] at did
        obtain ⟨a,ha,one⟩ := CoreLink.bind_ok.mp one
        obtain ⟨b,hb,one⟩ := CoreLink.bind_ok.mp one
        obtain ⟨_,_,one⟩ := CoreLink.bind_ok.mp one
        cases one
        rw [count_ok data ha,count_ok data hb,did.1,did.2]
      · rename_i no
        have no : ¬c.code = 0x32 := by simpa [MachoLink.Read.buildVersion] using no
        rw [ite_eq_right no] at did
        split at one
        · rename_i id known
          rw [known] at did
          obtain ⟨a,ha,one⟩ := CoreLink.bind_ok.mp one
          obtain ⟨_,_,one⟩ := CoreLink.bind_ok.mp one
          cases one
          rw [count_ok data ha,did.1,did.2,intel]
        · cases one

/-- **What else Bald reads from an object is what the Lean linker reads,** if both accept the file. -/
theorem parse_rest_ok (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {o : MachoObject} {path : String} {f : MachoLink.ObjectFile} (h : parse_bytes_impl (σ := σ) nm d = ok (.Ok o))
    (lean : MachoLink.ObjectFile.parse path (bytes d.val) = .ok f) : (restOf o).Means f := by
  obtain ⟨hdr,t,h,e1,_,_,_,_,_,_,carried,_⟩ := tail_ok h
  obtain ⟨t1,s',head_,commands,slots,rfl⟩ := tables_ok h
  obtain ⟨head,parts,rows,indirect,all⟩ := MachoLink.Bald.parsed lean
  obtain ⟨cpu,subtype,_,_,_,magic,hc,hs,known,_,_,_,_,_,hf⟩ := MachoLink.Read.header_walk all.header
  have magic := (field_num magic).symm
  obtain ⟨_,is⟩ := header_ok pods.toReads head_ magic
  obtain ⟨t0,fresh,steps⟩ := commands_ok pods is all.header commands
  have none_ : t0.linker_options.val = [] ∧ t0.optimization_hints.val = [] ∧ t0.data_in_code.2.val = 0 ∧ t0.platform.val = 0 ∧ t0.minimum_os.val = 0 := by
    unfold Tables.Insts.CoreDefaultDefault.default at fresh
    peel fresh with a ha
    peel fresh with b hb
    peel fresh with c hc
    peel fresh with p _p
    peel fresh with o ho
    peel fresh with v3 h3
    peel fresh with v4 h4
    peel fresh with p1 h5
    cases same fresh
    cases same h3
    cases same h4
    unfold Pair.Insts.CoreDefaultDefault.default at h5
    peel h5 with x h6
    peel h5 with y h7
    cases same h5
    cases same h7
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  have intel : (head.arch == .x64) = decide (hdr.cputype = bald_macho_types.CPU_TYPE_X86_64) := by
    have cpu_ : hdr.cputype.bv.toNat = cpu := is.cputype.trans (field_num hc).symm
    have same_ : hdr.cputype = bald_macho_types.CPU_TYPE_X86_64 ↔ cpu = 0x01000007 := by
      rw [← cpu_]
      refine ⟨fun e => by rw [e]; unfold bald_macho_types.CPU_TYPE_X86_64; rfl,fun e => (IScalar.eq_equiv_bv_eq _ _).mpr (BitVec.eq_of_toNat_eq (e.trans (by unfold bald_macho_types.CPU_TYPE_X86_64; rfl)))⟩
    rw [decide_eq_decide.mpr same_]
    unfold MachoLink.Read.archOf at known
    split at known <;> first | (rw [← Option.some.inj known]; rfl) | cases known
  -- A table that there is one of.
  have single {α : Type} {code : Nat} {read : Command → CoreLink.Result (_root_.Array α)} {out : _root_.Array α} (run : (do
      match ← head.only code with
      | some c => read c
      | none => return #[]) = .ok out) : (head.commands.toList.filter (·.code == code) = [] ∧ out = #[]) ∨ ∃ c, head.commands.toList.filter (·.code == code) = [c] ∧ read c = .ok out := by
    obtain ⟨x,one,run⟩ := CoreLink.bind_ok.mp run
    have one := only_ok one
    cases x with
    | none => cases run; exact .inl ⟨by simpa using one,rfl⟩
    | some c => exact .inr ⟨c,by simpa using one,run⟩
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨outs,read,e⟩ := all.options
    have read' : (head.commands.toList.filter (·.code == 0x2d)).mapM MachoLink.Read.readOption = .ok outs.toList := by
      rw [Array.mapM_eq_mapM_toList,Array.toList_filter] at read
      cases e : (head.commands.toList.filter (·.code == 0x2d)).mapM MachoLink.Read.readOption with
      | error => rw [e] at read; cases read
      | ok => rw [e] at read; cases read; rfl
    have := steps_options pods steps _ read'
    rw [none_.1] at this
    show o.linker_options.val.map _ = _
    rw [carried.options,e]
    simpa using this
  · show (List.range o.data_in_code.2.val).map (codeOf o.data.val o.data_in_code.1.val) = _
    rw [carried.codes,e1]
    obtain ⟨zero,one⟩ := steps_codes pods steps
    rcases single all.dataInCode with ⟨no,e⟩ | ⟨c,lone,read⟩
    · rw [e]
      show (List.range t1.data_in_code.2.val).map _ = _
      rw [zero no,none_.2.2.1]; rfl
    · exact (one c lone _ read).symm
  · show o.optimization_hints.val.map hintOf = _
    rw [carried.hints]
    obtain ⟨zero,one⟩ := steps_hints pods steps
    rcases single all.hints with ⟨no,e⟩ | ⟨c,lone,read⟩
    · rw [e]
      show t1.optimization_hints.val.map _ = _
      rw [zero no,none_.2.1]; rfl
    · have := one c lone _ read
      rw [none_.2.1] at this
      simpa using this
  · show (o.platform.val,o.minimum_os.val) = _
    rw [carried.platform,carried.minimum]
    have := steps_platform pods intel steps _ (MachoLink.Bald.platforms_read all.platforms)
    rw [none_.2.2.2.1,none_.2.2.2.2] at this
    exact this

#print axioms parse_rest_ok
end MachoInput
