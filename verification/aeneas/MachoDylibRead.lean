import MachoDylibSymbols

/-! **Bald reads a dylib as the Lean linker does.** -/
open Aeneas Aeneas.Std Result bald_macho_dylib LinkBytes ParseRun ControlFlow
open MachoInput (num)
open MachoLink (LibraryExport Library)
open MachoLink.Read (Command Header Exported)
open MachoLink.Bald (Dylib of texts isTrie exportsOf)
open MachoDylibCommands (Pods Steps Did Fresh Grown textOf)
open MachoDylibSymbols (Offered)
namespace MachoDylibRead
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Bald's record in plain types. -/
def record (x : MachoDylib) : Dylib where
  installName := CoreLink.named x.install_name
  current := x.current_version.val
  compatibility := x.compatibility_version.val
  all := x.exports.val.map fun v => bytes v.val
  weak := x.weak_exports.val.map fun v => bytes v.val
  threadLocal := x.thread_local_exports.val.map fun v => bytes v.val
  reexports := x.reexported.val.map CoreLink.named
  clients := x.allowable_clients.val.map CoreLink.named
  umbrella := x.parent_umbrella.map CoreLink.named
  deadStrippable := x.dead_strippable

/-- The last command of a kind. -/
def last (code : Nat) (cs : List Command) : Option Command := (of code cs).getLast?

theorem of_cons (code : Nat) (c : Command) (cs : List Command) : of code (c :: cs) = (if c.code = code then [c] else []) ++ of code cs := by
  unfold of
  rw [List.filter_cons]
  by_cases h : c.code = code <;> simp [h]

theorem last_cons (code : Nat) (c : Command) (cs : List Command) : last code (c :: cs) = (last code cs).or (if c.code = code then some c else none) := by
  unfold last
  rw [of_cons,List.getLast?_append]
  by_cases h : c.code = code <;> simp [h]

/-- What all commands together add. -/
structure Whole (flags : Std.U32) (cs : List Command) (f f' : Found) : Prop where
  clients : f'.dylib.allowable_clients.val.map CoreLink.named = f.dylib.allowable_clients.val.map CoreLink.named ++ (of 0x14 cs).map (textOf 12)
  reexports : f'.dylib.reexported.val.map CoreLink.named = f.dylib.reexported.val.map CoreLink.named ++ if flags.val.testBit 20 then [] else (of 0x8000001f cs).map (textOf 24)
  umbrella : f'.dylib.parent_umbrella.map CoreLink.named = ((last 0x12 cs).map (textOf 12)).or (f.dylib.parent_umbrella.map CoreLink.named)
  id : f'.install_name.map CoreLink.named = ((last 0xd cs).map (textOf 24)).or (f.install_name.map CoreLink.named)
  current : ∀ c, last 0xd cs = some c → CoreLink.field c.data 16 4 = .ok f'.dylib.current_version.val ∧ CoreLink.field c.data 20 4 = .ok f'.dylib.compatibility_version.val
  kept : last 0xd cs = none → f'.dylib.current_version = f.dylib.current_version ∧ f'.dylib.compatibility_version = f.dylib.compatibility_version
  trie : f'.has_export_trie = (f.has_export_trie || cs.any isTrie)
  table : match last 2 cs with
    | some c => ∃ t s, f'.symtab = some t ∧ bytes s = c.data ∧ MachoInput.SymtabOf s t
    | none => f'.symtab = f.symtab

theorem Grown.more {f f1 f2 : MachoDylib} {a b : List Exported} (h : Grown f f1 a) (h' : Grown f1 f2 b) : Grown f f2 (a ++ b) := by
  refine ⟨?_,?_,?_⟩
  · rw [h'.all,h.all]; simp
  · rw [h'.weak,h.weak]; simp
  · rw [h'.tlv,h.tlv]; simp

theorem whole (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {flags : Std.U32} {f f' : Found} {cs : List Command} (steps : Steps σ nm d flags f cs f') :
    Whole flags cs f f' ∧ ∀ g : Command → List Exported, (∀ c ∈ cs, ∃ es, exportsOf (bytes d.val) c = .ok es ∧ es.toList = g c) → ∃ outs : List Exported, outs.Perm (cs.flatMap g) ∧ Grown f.dylib f'.dylib outs := by
  induction steps with
  | nil => exact ⟨⟨by simp [of],by simp [of],by simp [last,of],by simp [last,of],by simp [last,of],fun _ => ⟨rfl,rfl⟩,by simp,by simp [last,of]⟩,fun g _ => ⟨[],by simp,by simp,by simp,by simp⟩⟩
  | @cons f f1 f2 c rest code s is data run more ih =>
    obtain ⟨did,grew⟩ := MachoDylibCommands.read_command_ok pods run is data
    obtain ⟨w,all⟩ := ih
    have sizes (k : c.code = 0xd) : 16+4 ≤ s.val.length ∧ 20+4 ≤ s.val.length := by
      have := did.room k
      omega
    refine ⟨?_,?_⟩
    · constructor
      · rw [w.clients,did.clients,of_cons]; by_cases k : c.code = 0x14 <;> simp [k]
      · rw [w.reexports,did.reexports,of_cons]; by_cases k : c.code = 0x8000001f <;> cases flags.val.testBit 20 <;> simp [k]
      · rw [w.umbrella,did.umbrella,last_cons]; by_cases k : c.code = 0x12 <;> cases last 0x12 rest <;> simp [k]
      · rw [w.id,did.id,last_cons]; by_cases k : c.code = 0xd <;> cases last 0xd rest <;> simp [k]
      · intro c' e
        rw [last_cons] at e
        cases l : last 0xd rest with
        | some x => rw [l] at e; exact w.current c' (l.trans (by simpa using e))
        | none =>
          rw [l] at e
          by_cases k : c.code = 0xd
          · have e : c = c' := by simpa [k] using e
            subst e
            obtain ⟨a,b⟩ := w.kept l
            obtain ⟨r1,r2⟩ := (sizes k)
            rw [a,b,did.current,did.compatibility,ite_eq_left k,ite_eq_left k,← data]
            exact ⟨MachoInput.num_field r1,MachoInput.num_field r2⟩
          · simp [k] at e
      · intro e
        rw [last_cons] at e
        cases l : last 0xd rest with
        | some x => rw [l] at e; simp at e
        | none =>
          rw [l] at e
          have k : c.code ≠ 0xd := by intro k; simp [k] at e
          obtain ⟨a,b⟩ := w.kept l
          have c1 := did.current
          have c2 := did.compatibility
          rw [ite_eq_right k] at c1 c2
          exact ⟨a.trans (UScalar.eq_of_val_eq c1),b.trans (UScalar.eq_of_val_eq c2)⟩
      · rw [w.trie,did.trie,List.any_cons,Bool.or_assoc]
      · have t := w.table
        have t1 := did.table
        rw [last_cons]
        cases l : last 2 rest with
        | some x => rw [l] at t; simpa using t
        | none =>
          rw [l] at t
          by_cases k : c.code = 2
          · rw [ite_eq_left k] at t1
            obtain ⟨tb,e,so⟩ := t1
            simp only [k,ite_true,Option.none_or]
            exact ⟨tb,s.val,t.trans e,data,so⟩
          · rw [ite_eq_right k] at t1
            simp only [k,ite_false,Option.none_or]
            exact t.trans t1
    · intro g exact_
      obtain ⟨es,h1,h2⟩ := exact_ c List.mem_cons_self
      obtain ⟨a,pa,ga⟩ := grew es h1
      obtain ⟨b,pb,gb⟩ := all g (fun c m => exact_ c (List.mem_cons_of_mem _ m))
      exact ⟨a ++ b,by rw [List.flatMap_cons,← h2]; exact pa.append pb,Grown.more ga gb⟩

theorem dead_bit (f : Std.U32) : ((f &&& bald_macho_types.MH_DEAD_STRIPPABLE_DYLIB) != 0#u32) = f.val.testBit 22 := by
  have v : (f &&& bald_macho_types.MH_DEAD_STRIPPABLE_DYLIB).val = (f.val.testBit 22).toNat * 2^22 := by
    rw [← Nat.and_two_pow,UScalar.val_and]
    unfold bald_macho_types.MH_DEAD_STRIPPABLE_DYLIB
    rfl
  rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,UScalar.eq_equiv,v]
  cases f.val.testBit 22 <;> simp

/-- The Lean linker refuses a second command of such a kind. -/
theorem only_last {head : Header} {code : Nat} {o} (h : head.only code = .ok o) : last code head.commands.toList = o := by
  unfold Header.only at h
  obtain ⟨_,few,h⟩ := CoreLink.bind_ok.mp h
  have few := CoreLink.require_ok.mp few
  rw [← Except.ok.inj h,← Array.getElem?_toList]
  have is : (head.commands.filter (·.code == code)).toList = of code head.commands.toList := by simp [of]
  have few : (of code head.commands.toList).length ≤ 1 := by rw [← is,Array.length_toList]; simpa using few
  rw [is]
  unfold last
  match e : of code head.commands.toList with
  | [] => rfl
  | [c] => rfl
  | _::_::_ => rw [e] at few; simp at few

theorem filter_ok {s o : Option bald_macho_types.SymtabCommand} {b : Bool} (h : core.option.Option.filter read_dylib.closure.Insts.CoreOpsFunctionFnOnceTupleShared3SymtabCommandBool s b = ok o) : o = if b then none else s := by
  cases s with
  | none => simp only [core.option.Option.filter] at h; cases same h; simp
  | some t =>
    simp only [core.option.Option.filter] at h
    peel h with c e
    have c_ : c = !b := by rw [← same e]; cases b <;> rfl
    rw [c_] at h
    cases b <;> exact (same h).symm

theorem texts_are {code fixed : Nat} {cs : List Command} {out : List String} (h : texts code fixed cs out) : out = (of code cs).map (textOf fixed) := by
  unfold texts at h
  generalize of code cs = l at h
  induction l generalizing out with
  | nil => cases h; rfl
  | cons c l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨t,h1,h⟩ := CoreLink.bind_ok.mp h
    obtain ⟨ts,h2,h⟩ := CoreLink.bind_ok.mp h
    cases h
    rw [List.map_cons,← ih h2]
    simp [textOf,h1]

theorem read_dylib_ok (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {cpu : Std.I32} {x : MachoDylib} {path : String} {l : Library} (h : read_dylib (σ := σ) nm d cpu = ok (.Ok x))
    (lean : Library.readImage path (bytes d.val) = .ok l) (umbrella : ∀ head, MachoLink.Read.readHeader (bytes d.val) = .ok head → (of 0x12 head.commands.toList).length ≤ 1) : (record x).Means l := by
  obtain ⟨head,lean,facts⟩ := MachoLink.Bald.library_read lean
  have umbrella := umbrella head lean
  unfold read_dylib at h
  peel h with r e1
  peel h with cf tried
  rcases branched.mp tried with ⟨hdr,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  case inr => exact (residual h).elim
  try dsimp only at h
  obtain ⟨_,_,_,_,_,magic,_,_,_,_,_,_,_,_,header_flags⟩ := MachoLink.Read.header_walk lean
  obtain ⟨_,is⟩ := MachoInput.header_ok pods.toReads e1 (MachoInput.field_num magic).symm
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · exfalso; peel h with a c1; peel h with a c2; peel h with a c3; cases same h
  peel h with r e2
  peel h with cf tried
  rcases branched.mp tried with ⟨f,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  case inr => exact (residual h).elim
  try dsimp only at h
  obtain ⟨f0,fresh,steps⟩ := MachoDylibCommands.commands_ok pods is lean e2
  obtain ⟨w,names⟩ := whole pods steps
  obtain ⟨id,single,text,current,compat⟩ := facts.id
  have last_id : last 0xd head.commands.toList = some id := by unfold last; rw [single]; rfl
  have title := w.id
  rw [last_id,fresh.id] at title
  have title : f.install_name.map CoreLink.named = some l.installName := by rw [title]; simp [textOf,text]
  have versions := w.current id last_id
  rw [current,compat] at versions
  have current_ : f.dylib.current_version.val = l.current := (Except.ok.inj versions.1).symm
  have compat_ : f.dylib.compatibility_version.val = l.compatibility := (Except.ok.inj versions.2).symm
  have clients_ : f.dylib.allowable_clients.val.map CoreLink.named = l.clients := by rw [w.clients,fresh.clients,texts_are facts.clients]; rfl
  have flags_ : hdr.flags.val = head.flags := is.flags.trans (MachoInput.field_num header_flags).symm
  have reexports_ : f.dylib.reexported.val.map CoreLink.named = l.reexports := by
    rw [w.reexports,fresh.reexports,flags_]
    have := facts.reexports
    cases bit : head.flags.testBit 20 with
    | true => rw [bit] at this; exact this.symm
    | false => rw [bit] at this; rw [texts_are this]; rfl
  have umbrella_ : f.dylib.parent_umbrella.map CoreLink.named = l.umbrella := by
    rw [w.umbrella,fresh.umbrella]
    have := facts.umbrella
    unfold last
    match e : of 0x12 head.commands.toList with
    | [] => rw [e] at this; exact Except.ok.inj this
    | [c] =>
      rw [e] at this
      obtain ⟨t,h1,h2⟩ := CoreLink.bind_ok.mp this
      rw [← Except.ok.inj h2]
      simp [textOf,h1]
    | _::_::_ => rw [e] at umbrella; simp at umbrella
  have dead_ {i : Std.U32} (e : lift (hdr.flags &&& bald_macho_types.MH_DEAD_STRIPPABLE_DYLIB) = ok i) : (i != 0#u32) = l.deadStrippable := by
    rw [facts.deadStrippable,← flags_,← same e]; exact dead_bit _
  cases names_ : f.install_name with
  | none => rw [names_] at title; cases title
  | some title_ =>
  rw [names_] at title h
  have title : CoreLink.named title_ = l.installName := by simpa using title
  try dsimp only at h
  have build {y : MachoDylib} (t : y.install_name = title_) (a1 : y.current_version = f.dylib.current_version) (a2 : y.compatibility_version = f.dylib.compatibility_version) (a3 : y.reexported = f.dylib.reexported)
      (a4 : y.allowable_clients = f.dylib.allowable_clients) (a5 : y.parent_umbrella = f.dylib.parent_umbrella) (a6 : y.dead_strippable = l.deadStrippable)
      (b1 : (y.exports.val.map fun v => CoreLink.spell (bytes v.val)).Perm (l.exports.toList.map (·.name)))
      (b2 : (y.weak_exports.val.map fun v => CoreLink.spell (bytes v.val)).Perm ((l.exports.toList.filter (·.weak)).map (·.name)))
      (b3 : (y.thread_local_exports.val.map fun v => CoreLink.spell (bytes v.val)).Perm ((l.exports.toList.filter (·.threadLocal)).map (·.name))) : (record y).Means l := by
    constructor
    · show CoreLink.named y.install_name = _; rw [t,title]
    · show y.current_version.val = _; rw [a1,current_]
    · show y.compatibility_version.val = _; rw [a2,compat_]
    · show ((y.exports.val.map fun v => bytes v.val).map CoreLink.spell).Perm _; rw [List.map_map]; exact b1
    · show ((y.weak_exports.val.map fun v => bytes v.val).map CoreLink.spell).Perm _; rw [List.map_map]; exact b2
    · show ((y.thread_local_exports.val.map fun v => bytes v.val).map CoreLink.spell).Perm _; rw [List.map_map]; exact b3
    · show y.reexported.val.map CoreLink.named = _; rw [a3,reexports_]
    · show y.allowable_clients.val.map CoreLink.named = _; rw [a4,clients_]
    · show y.parent_umbrella.map CoreLink.named = _; rw [a5,umbrella_]
    · exact a6
  -- Without a trie, no command has given names.
  have bare (no : head.commands.toList.any isTrie = false) : f.dylib.exports.val = [] ∧ f.dylib.weak_exports.val = [] ∧ f.dylib.thread_local_exports.val = [] := by
    obtain ⟨outs,p,grown⟩ := names (fun _ => []) (fun c m => by
      have : isTrie c = false := by simpa using List.any_eq_false.mp no c m
      unfold isTrie at this
      simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne] at this
      exact ⟨#[],by unfold exportsOf; rw [ite_eq_right this.2,ite_eq_right (not_or.mpr this.1)],rfl⟩)
    have : outs = [] := List.Perm.eq_nil (p.trans (List.Perm.of_eq (List.flatMap_eq_nil_iff.mpr fun _ _ => rfl)))
    subst this
    obtain ⟨g1,g2,g3⟩ := grown
    rw [fresh.exports.1] at g1
    rw [fresh.exports.2.1] at g2
    rw [fresh.exports.2.2] at g3
    exact ⟨by simpa using g1,by simpa using g2,by simpa using g3⟩
  have trie_ : f.has_export_trie = head.commands.toList.any isTrie := by rw [w.trie,fresh.trie]; rfl
  have rows_ (no : head.commands.toList.any isTrie = false) : MachoLink.Read.rowExports head (bytes d.val) = .ok l.exports :=
    facts.table (fun c m => by simpa using List.any_eq_false.mp no c m)
  -- The table that Bald found is the one of the Lean linker.
  have table_ (no : head.commands.toList.any isTrie = false) : (f.symtab = none → l.exports = #[]) ∧ ∀ t, f.symtab = some t → ∃ c s, head.only MachoLink.Read.symbolTable = .ok (some c) ∧ bytes s = c.data ∧ MachoInput.SymtabOf s t := by
    have rows := rows_ no
    unfold MachoLink.Read.rowExports at rows
    obtain ⟨_,_,rows⟩ := CoreLink.bind_ok.mp rows
    obtain ⟨rs,rows',shape⟩ := CoreLink.bind_ok.mp rows
    unfold Header.rows at rows'
    obtain ⟨o,single',rows'⟩ := CoreLink.bind_ok.mp rows'
    have t := w.table
    rw [show last 2 head.commands.toList = o from only_last single'] at t
    cases o with
    | none =>
      dsimp only at t rows'
      rw [fresh.table] at t
      refine ⟨fun _ => ?_,fun x e => (by rw [t] at e; cases e)⟩
      have : rs = #[] := (Except.ok.inj rows').symm
      rw [← Except.ok.inj shape,this]; rfl
    | some c =>
      dsimp only at t
      obtain ⟨tb,s,e,d1,so⟩ := t
      refine ⟨fun n => (by rw [n] at e; cases e),fun x e' => ?_⟩
      rw [e] at e'
      cases e'
      exact ⟨c,s,single',d1,so⟩
  peel h with o e3
  cases o with
  | none =>
    peel h with i1 e4
    peel h with i2 e5
    cases same h
    have given : (f.dylib.exports.val.map fun v => CoreLink.spell (bytes v.val)).Perm (l.exports.toList.map (·.name)) ∧
        (f.dylib.weak_exports.val.map fun v => CoreLink.spell (bytes v.val)).Perm ((l.exports.toList.filter (·.weak)).map (·.name)) ∧
        (f.dylib.thread_local_exports.val.map fun v => CoreLink.spell (bytes v.val)).Perm ((l.exports.toList.filter (·.threadLocal)).map (·.name)) := by
      cases some_ : head.commands.toList.any isTrie with
      | false =>
        have gone : f.symtab = none := by
          have := filter_ok e3
          rw [trie_,some_] at this
          exact this.symm
        obtain ⟨a,b,c⟩ := bare some_
        rw [a,b,c,(table_ some_).1 gone]
        simp
      | true =>
        obtain ⟨g,each,all⟩ := facts.tries (List.any_eq_true.mp some_)
        obtain ⟨outs,p,g1,g2,g3⟩ := names g each
        rw [fresh.exports.1] at g1
        rw [fresh.exports.2.1] at g2
        rw [fresh.exports.2.2] at g3
        have all := all.trans (p.map _).symm
        have spelled (l : alloc.vec.Vec (alloc.vec.Vec Std.U8)) : (l.val.map fun v => CoreLink.spell (bytes v.val)) = (l.val.map fun v => bytes v.val).map CoreLink.spell := by rw [List.map_map]; rfl
        rw [spelled,spelled,spelled,g1,g2,g3]
        refine ⟨?_,?_,?_⟩
        · refine List.Perm.trans (List.Perm.of_eq ?_) (all.map _).symm
          simp [Exported.library,Function.comp_def]
        · refine List.Perm.trans (List.Perm.of_eq ?_) ((all.filter _).map _).symm
          simp [Exported.library,Function.comp_def,List.filter_map]
        · refine List.Perm.trans (List.Perm.of_eq ?_) ((all.filter _).map _).symm
          simp [Exported.library,Function.comp_def,List.filter_map]
          rfl
    exact build rfl rfl rfl rfl rfl rfl (dead_ e5) given.1 given.2.1 given.2.2
  | some t =>
    two h with r1 y e4
    peel h with cf tried
    rcases branched.mp tried with ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    case inr => exact (residual h).elim
    try dsimp only at h
    peel h with i1 e5
    peel h with i2 e6
    cases same h
    have facts_ : f.has_export_trie = false ∧ f.symtab = some t := by
      have := filter_ok e3
      cases b : f.has_export_trie with
      | true => rw [b] at this; cases this
      | false => rw [b] at this; exact ⟨rfl,this.symm⟩
    have no : head.commands.toList.any isTrie = false := trie_ ▸ facts_.1
    obtain ⟨a,b,c⟩ := bare no
    obtain ⟨cmd,s,single',data,so⟩ := (table_ no).2 t facts_.2
    obtain ⟨rest,o1,o2,o3⟩ := MachoDylibSymbols.symbol_exports_ok pods is lean e4 single' data so (rows_ no)
    dsimp only at o1 o2 o3
    rw [a] at o1
    rw [b] at o2
    rw [c] at o3
    refine build ?_ ?_ ?_ ?_ ?_ ?_ (dead_ e6) (List.Perm.of_eq o1) (List.Perm.of_eq o2) (List.Perm.of_eq o3) <;> (dsimp only; rw [rest])

#print axioms read_dylib_ok
end MachoDylibRead
