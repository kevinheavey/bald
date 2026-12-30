import MachoDylibTrie
import MachoReadCommands
import MachoReadTable
import MachoReadRows

/-! What the load commands of a dylib add to Bald's record. -/
open Aeneas Aeneas.Std Result bald_macho_dylib LinkBytes ParseRun ControlFlow
open Stub (field)
open MachoInput (num Pod Reads upto read_ok num_part owned_ok)
open MachoLink.Read (Command Exported)
open MachoLink.Bald (isTrie exportsOf)
namespace MachoDylibCommands
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the proofs about dylibs assume of rustc and `bytemuck`. -/
structure Pods (σ : Type) [Foreign σ] [Calls σ] : Prop extends Reads σ where
  id : Pod σ bald_macho_types.DylibCommand.Insts.BytemuckPodPod 24 fun l c => c.current_version.val = num l 16 4 ∧ c.compatibility_version.val = num l 20 4
  info : Pod σ bald_macho_types.DyldInfoCommand.Insts.BytemuckPodPod 48 fun l c => c.export_off.val = num l 40 4 ∧ c.export_size.val = num l 44 4

/-- The Lean linker finds the same text. -/
theorem command_text_ok (pods : Pods σ) {command : Slice Std.U8} {fixed : Std.Usize} {what : Str} {s : String} (h : command_text (σ := σ) command fixed what = ok (.Ok s)) {c : Command} (data : bytes command.val = c.data) :
    c.text fixed.val = .ok (CoreLink.named s) := by
  unfold command_text at h
  peel h with r e1
  pass h with start e
  subst e
  obtain ⟨room,start_⟩ := read_ok pods.word e1
  have room : 8+4 ≤ command.val.length := room
  rw [num_part _ _ _ _ _ (by decide)] at start_
  peel h with p e2
  have p_ : p.val = num command.val 8 4 := by rw [← same e2,widened]; simpa using start_
  peel h with o e3
  peel h with o1 e4
  peel h with r1 e5
  pass h with rest e
  subst e
  have o1_ : o1 = some rest := by
    cases o1 with
    | none => cases same e5
    | some x => cases same e5; rfl
  subst o1_
  have rest_ : fixed.val ≤ p.val ∧ p.val ≤ command.val.length ∧ rest.val = command.val.drop p.val := by
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get] at e3
    rcases tested e3 with ⟨le,e3⟩ | ⟨_,e3⟩
    · cases same e3
      simp only [core.option.Option.filter] at e4
      peel e4 with b test
      have test := same test
      have e4 := same e4
      split at e4
      · rename_i yes
        cases e4
        refine ⟨?_,le,by simp⟩
        rw [← test] at yes
        simpa using yes
      · cases e4
    · cases same e3
      cases same e4
  peel h with o2 e6
  peel h with r2 e7
  pass h with n e
  subst e
  have o2_ : o2 = some n := by
    cases o2 with
    | none => cases same e7
    | some x => cases same e7; rfl
  obtain ⟨less,zero⟩ := MachoDylibTrie.memchr_ok e6 o2_ rest_.2.2 rest_.2.1
  peel h with t e8
  peel h with r3 e9
  peel h with r4 e10
  pass h with u e
  subst e
  peel h with s1 e11
  cases same h
  have t_ : t.val = field command.val p.val n.val := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at e8
    split at e8
    · cases same e8; simp [List.slice,rest_.2.2,field]
    · exact (failed e8).elim
  obtain ⟨valid,u_⟩ : (Str.utf8 t).validateUTF8 = true ∧ u = t := by
    unfold core.str.converts.from_utf8 at e9
    have e9 := same e9
    subst e9
    unfold core.result.Result.Insts.AnyhowContext.with_context at e10
    split at e10
    · rename_i x e
      cases same e10
      split at e
      · rename_i v; cases e; exact ⟨v,rfl⟩
      · cases e
    · cases same e10
  subst u_
  have name_ := owned_ok valid e11
  rw [t_] at name_
  unfold Command.text MachoLink.Read.name
  rw [← data]
  refine CoreLink.bind_ok.mpr ⟨p.val,?_,?_⟩
  · rw [p_]; exact MachoInput.num_field (by omega)
  refine CoreLink.bind_ok.mpr ⟨(),CoreLink.require_ok.mpr (by simpa using rest_.1),?_⟩
  have size : (bytes command.val).size = command.val.length := bytes_size _
  dsimp only
  rw [Nat.min_self,size,zero]
  refine CoreLink.bind_ok.mpr ⟨(),CoreLink.require_ok.mpr (by simpa using less),?_⟩
  rw [LinkFields.bytes_extract,name_]
  rfl

/-- Two lists of names more. -/
structure Grown (f f' : MachoDylib) (es : List Exported) : Prop where
  all : f'.exports.val.map (fun v => bytes v.val) = f.exports.val.map (fun v => bytes v.val) ++ es.map (·.name)
  weak : f'.weak_exports.val.map (fun v => bytes v.val) = f.weak_exports.val.map (fun v => bytes v.val) ++ (es.filter (·.flags.testBit 2)).map (·.name)
  tlv : f'.thread_local_exports.val.map (fun v => bytes v.val) = f.thread_local_exports.val.map (fun v => bytes v.val) ++ (es.filter (·.flags % 4 = 1)).map (·.name)

theorem trie_exports_ok {nm : Str} {d : Slice Std.U8} {start size : Std.U32} {f f' : Found} (h : trie_exports nm d start size f = ok (.Ok (),f')) :
    f' = { f with dylib := f'.dylib, has_export_trie := true } ∧
      f'.dylib = { f.dylib with exports := f'.dylib.exports, weak_exports := f'.dylib.weak_exports, thread_local_exports := f'.dylib.thread_local_exports } ∧
      ∀ s es, CoreLink.slice (bytes d.val) start.val size.val = .ok s → MachoLink.Read.readTrie s = .ok es → ∃ outs : List Exported, outs.Perm es.toList ∧ Grown f.dylib f'.dylib outs := by
  unfold trie_exports at h
  rcases tested h with ⟨some_,h⟩ | ⟨none_,h⟩
  · peel h with p e1
    have p_ : p.val = start.val := by rw [← same e1]; exact widened _
    peel h with n e2
    have n_ : n.val = size.val := by rw [← same e2]; exact widened _
    peel h with r1 e3
    peel h with cf tried
    rcases branched.mp tried with ⟨stop,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · peel h with r2 back; cases same h; exact (residual back).elim
    obtain ⟨sum,le⟩ := MachoInput.array_ok e3
    have sum : stop.val = start.val+size.val := by rw [sum,p_,n_]; simp
    peel h with s1 e4
    obtain ⟨_,_,s1_⟩ := MachoInput.cut_ok e4
    peel h with r2 e5
    peel h with r3 e6
    peel h with cf tried
    rcases branched.mp tried with ⟨names,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · peel h with r2 back; cases same h; exact (residual back).elim
    have r2_ : r2 = .Ok names := by
      unfold core.result.Result.Insts.AnyhowContext.with_context at e6
      split at e6
      · cases same e6; rfl
      · cases same e6
    subst r2_
    peel h with v1 a1
    peel h with v2 a2
    peel h with v3 a3
    cases same h
    refine ⟨rfl,rfl,fun s es cut lean => ?_⟩
    obtain ⟨_,rfl⟩ := CoreLink.slice_ok cut
    rw [LinkFields.bytes_extract,← p_,show size.val = stop.val-p.val by omega,← s1_] at lean
    have some_ : 0 < size.val := some_
    have long : s1.val.length = size.val := by rw [s1_,MachoInput.field_length (by omega)]; omega
    obtain ⟨k,outs,tree,same_⟩ := MachoLink.Bald.trie_ok lean (by rw [bytes_size]; omega)
    have lists := MachoDylibTrie.decode_ok e5 tree
    refine ⟨outs,same_.symm,?_,?_,?_⟩
    · dsimp only; rw [extended a1,List.map_append,lists.all]
    · dsimp only; rw [extended a2,List.map_append,lists.weak]
    · dsimp only; rw [extended a3,List.map_append,lists.tlv]
  · cases same h
    have zero : size.val = 0 := by
      have : ¬(0#u32 : Std.U32).val < size.val := none_
      simpa using this
    refine ⟨rfl,rfl,fun s es cut lean => ⟨[],?_,by simp,by simp,by simp⟩⟩
    obtain ⟨_,rfl⟩ := CoreLink.slice_ok cut
    rw [zero,LinkFields.bytes_extract] at lean
    unfold MachoLink.Read.readTrie at lean
    rw [ite_eq_left (by simp [field,ByteArray.isEmpty])] at lean
    cases lean
    simp

/-- The text of a command, if it can be read. -/
def textOf (fixed : Nat) (c : Command) : String := match c.text fixed with | .ok s => s | .error _ => ""

/-- What one command adds to Bald's record. -/
structure Did (d : List Std.U8) (flags : Std.U32) (c : Command) (f f' : Found) : Prop where
  clients : f'.dylib.allowable_clients.val.map CoreLink.named = f.dylib.allowable_clients.val.map CoreLink.named ++ if c.code = 0x14 then [textOf 12 c] else []
  reexports : f'.dylib.reexported.val.map CoreLink.named = f.dylib.reexported.val.map CoreLink.named ++ if c.code = 0x8000001f ∧ flags.val.testBit 20 = false then [textOf 24 c] else []
  umbrella : f'.dylib.parent_umbrella.map CoreLink.named = if c.code = 0x12 then some (textOf 12 c) else f.dylib.parent_umbrella.map CoreLink.named
  id : f'.install_name.map CoreLink.named = if c.code = 0xd then some (textOf 24 c) else f.install_name.map CoreLink.named
  current : f'.dylib.current_version.val = if c.code = 0xd then num d 16 4 else f.dylib.current_version.val
  compatibility : f'.dylib.compatibility_version.val = if c.code = 0xd then num d 20 4 else f.dylib.compatibility_version.val
  room : c.code = 0xd → 24 ≤ d.length
  trie : f'.has_export_trie = (f.has_export_trie || isTrie c)
  table : if c.code = 2 then ∃ t, f'.symtab = some t ∧ MachoInput.SymtabOf d t else f'.symtab = f.symtab

theorem quiet {b : ByteArray} {c : Command} {f f' : MachoDylib} (no : isTrie c = false) (all : f'.exports = f.exports) (weak : f'.weak_exports = f.weak_exports) (tlv : f'.thread_local_exports = f.thread_local_exports) :
    ∀ es, exportsOf b c = .ok es → ∃ outs : List Exported, outs.Perm es.toList ∧ Grown f f' outs := by
  intro es e
  unfold isTrie at no
  simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne] at no
  unfold exportsOf at e
  rw [ite_eq_right no.2,ite_eq_right (not_or.mpr no.1)] at e
  cases e
  exact ⟨[],by simp,by simp [all],by simp [weak],by simp [tlv]⟩

/-- The text that Bald takes is the one that the Lean linker takes. -/
theorem text_is (pods : Pods σ) {command : Slice Std.U8} {fixed : Std.Usize} {what : Str} {s : String} (h : command_text (σ := σ) command fixed what = ok (.Ok s)) {c : Command} (data : bytes command.val = c.data)
    {n : Nat} (n_ : fixed.val = n) : CoreLink.named s = textOf n c := by
  have := command_text_ok pods h data
  rw [n_] at this
  unfold textOf; rw [this]

/-- Pass a question mark whose error the function returns with its last argument. -/
macro "onward " h:ident " with " v:ident : tactic =>
  `(tactic| (replace $h:ident := ParseRun.bind_ok.mp $h:ident
             obtain ⟨_,go,$h:ident⟩ := $h:ident
             obtain ⟨$v:ident,shape,shape'⟩ | ⟨_,shape,shape'⟩ := ParseRun.branched.mp go
             all_goals subst shape shape'
             case' inr =>
               exfalso
               try dsimp only at $h:ident
               replace $h:ident := ParseRun.bind_ok.mp $h:ident
               obtain ⟨_,back,$h:ident⟩ := $h:ident
               cases same $h:ident
               exact residual back
             clear go
             try dsimp only at $h:ident))

theorem trie_done {nm : Str} {data : Slice Std.U8} {start size : Std.U32} {f f' : Found} (h : (do
      let (r1,found1) ← trie_exports nm data start size f
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | .Continue _ => ok (core.result.Result.Ok (),found1)
      | .Break residual => do
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
        ok (r2,found1)) = ok (.Ok (),f')) : trie_exports nm data start size f = ok (.Ok (),f') := by
  two h with r1 f1 e1
  onward h with u
  cases same h
  exact e1

theorem reexport_bit (f : Std.U32) : (f &&& bald_macho_types.MH_NO_REEXPORTED_DYLIBS) = 0#u32 ↔ f.val.testBit 20 = false := by
  have v : (f &&& bald_macho_types.MH_NO_REEXPORTED_DYLIBS).val = (f.val.testBit 20).toNat * 2^20 := by
    rw [← Nat.and_two_pow,UScalar.val_and]
    unfold bald_macho_types.MH_NO_REEXPORTED_DYLIBS
    rfl
  rw [UScalar.eq_equiv,v]
  cases f.val.testBit 20 <;> simp

theorem read_command_ok (pods : Pods σ) {nm : Str} {data command : Slice Std.U8} {flags code : Std.U32} {f f' : Found} (h : read_command (σ := σ) nm data flags code command f = ok (.Ok (),f'))
    {c : Command} (code_ : code.val = c.code) (is : bytes command.val = c.data) :
    Did command.val flags c f f' ∧ ∀ es, exportsOf (bytes data.val) c = .ok es → ∃ outs : List Exported, outs.Perm es.toList ∧ Grown f.dylib f'.dylib outs := by
  have trie {start size : Std.U32} {p : Nat} (kind : c.code = 0x80000033 ∧ p = 8 ∨ c.code = 0x22 ∧ p = 40 ∨ c.code = 0x80000022 ∧ p = 40) (start_ : start.val = num command.val p 4) (size_ : size.val = num command.val (p+4) 4)
      (room : p+8 ≤ command.val.length) (h : trie_exports nm data start size f = ok (.Ok (),f')) :
      Did command.val flags c f f' ∧ ∀ es, exportsOf (bytes data.val) c = .ok es → ∃ outs : List Exported, outs.Perm es.toList ∧ Grown f.dylib f'.dylib outs := by
    obtain ⟨a,d,e⟩ := trie_exports_ok h
    have a0 : f'.install_name = f.install_name ∧ f'.has_export_trie = true ∧ f'.symtab = f.symtab := by rw [a]; exact ⟨rfl,rfl,rfl⟩
    have d0 : f'.dylib.allowable_clients = f.dylib.allowable_clients ∧ f'.dylib.reexported = f.dylib.reexported ∧ f'.dylib.parent_umbrella = f.dylib.parent_umbrella ∧
        f'.dylib.current_version = f.dylib.current_version ∧ f'.dylib.compatibility_version = f.dylib.compatibility_version := by rw [d]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨?_,fun es lean => ?_⟩
    · rcases kind with ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ <;> constructor <;> simp [k,a0,d0,isTrie]
    · have lean : MachoLink.Bald.trieAt (bytes data.val) c p = .ok es := by
        unfold exportsOf at lean
        rcases kind with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩ <;> simpa [k] using lean
      obtain ⟨_,h1,lean⟩ := CoreLink.bind_ok.mp lean
      obtain ⟨_,h2,lean⟩ := CoreLink.bind_ok.mp lean
      obtain ⟨_,h3,lean⟩ := CoreLink.bind_ok.mp lean
      rw [← is] at h1 h2
      rw [MachoInput.field_num h1,MachoInput.field_num h2,← start_,← size_] at h3
      exact e _ _ h3 lean
  have plain : ∀ k n, 0+k+n = k+n := by omega
  unfold read_command at h
  split at h
  · have k : c.code = 20 := code_.symm
    peel h with r e1
    onward h with s
    peel h with v e2
    cases same h
    have t := text_is pods e1 is (n := 12) rfl
    exact ⟨by constructor <;> simp [k,isTrie,vec_pushed e2,t],quiet (by simp [k,isTrie]) rfl rfl rfl⟩
  · have k : c.code = 18 := code_.symm
    peel h with r e1
    onward h with s
    cases same h
    have t := text_is pods e1 is (n := 12) rfl
    exact ⟨by constructor <;> simp [k,isTrie,t],quiet (by simp [k,isTrie]) rfl rfl rfl⟩
  · have k : c.code = 13 := code_.symm
    peel h with r e1
    onward h with x
    obtain ⟨room,x1,x2⟩ := read_ok pods.id e1
    have room : 24 ≤ command.val.length := by simpa using room
    peel h with n e2
    peel h with r e3
    onward h with s
    cases same h
    have t := text_is pods e3 is (n := 24) (pods.id.size n e2)
    rw [num_part _ _ _ _ _ (by decide)] at x1 x2
    have x1 : x.current_version.val = num command.val 16 4 := by simpa using x1
    have x2 : x.compatibility_version.val = num command.val 20 4 := by simpa using x2
    exact ⟨by constructor <;> simp [k,isTrie,t,x1,x2,room],quiet (by simp [k,isTrie]) rfl rfl rfl⟩
  · have k : c.code = 2147483679 := code_.symm
    peel h with n e2
    peel h with r e3
    onward h with s
    have t := text_is pods e3 is (n := 24) (pods.id.size n e2)
    peel h with i1 e4
    have bit : i1 = 0#u32 ↔ flags.val.testBit 20 = false := by
      rw [← same e4]; exact reexport_bit flags
    rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
    · peel h with v e5
      cases same h
      have yes := bit.mp yes
      exact ⟨by constructor <;> simp [k,isTrie,vec_pushed e5,t,yes],quiet (by simp [k,isTrie]) rfl rfl rfl⟩
    · cases same h
      have no : flags.val.testBit 20 = true := by simpa using mt bit.mpr no
      exact ⟨by constructor <;> simp [k,isTrie,no],quiet (by simp [k,isTrie]) rfl rfl rfl⟩
  · have k : c.code = 2147483699 := code_.symm
    peel h with r e1
    onward h with x
    obtain ⟨room,x1,x2⟩ := read_ok pods.linked e1
    rw [num_part _ _ _ _ _ (by decide)] at x1 x2
    exact trie (.inl ⟨k,rfl⟩) (by simpa using x1) (by simpa using x2) (by simp at room; omega) (trie_done h)
  · have k : c.code = 2147483682 := code_.symm
    peel h with r e1
    onward h with x
    obtain ⟨room,x1,x2⟩ := read_ok pods.info e1
    rw [num_part _ _ _ _ _ (by decide)] at x1 x2
    exact trie (.inr (.inr ⟨k,rfl⟩)) (by simpa using x1) (by simpa using x2) (by simp at room; omega) (trie_done h)
  · have k : c.code = 34 := code_.symm
    peel h with r e1
    onward h with x
    obtain ⟨room,x1,x2⟩ := read_ok pods.info e1
    rw [num_part _ _ _ _ _ (by decide)] at x1 x2
    exact trie (.inr (.inl ⟨k,rfl⟩)) (by simpa using x1) (by simpa using x2) (by simp at room; omega) (trie_done h)
  · have k : c.code = 2 := code_.symm
    peel h with r e1
    onward h with x
    obtain ⟨_,x1⟩ := read_ok pods.symtab e1
    cases same h
    have x1 : MachoInput.SymtabOf command.val x := by
      constructor
      · rw [x1.symoff,num_part _ _ _ _ _ (by decide)]; simp
      · rw [x1.nsyms,num_part _ _ _ _ _ (by decide)]; simp
      · rw [x1.stroff,num_part _ _ _ _ _ (by decide)]; simp
      · rw [x1.strsize,num_part _ _ _ _ _ (by decide)]; simp
    exact ⟨by constructor <;> simp [k,isTrie,x1],quiet (by simp [k,isTrie]) rfl rfl rfl⟩
  · cases same h
    have other (n : Std.U32) (no : code ≠ n) : c.code ≠ n.val := fun e => no (UScalar.eq_of_val_eq (code_.trans e))
    rename_i a1 a2 a3 a4 a5 a6 a7 a8
    have a1 : c.code ≠ 20 := other _ (fun e => a1 e)
    have a2 : c.code ≠ 18 := other _ (fun e => a2 e)
    have a3 : c.code ≠ 13 := other _ (fun e => a3 e)
    have a4 : c.code ≠ 2147483679 := other _ (fun e => a4 e)
    have a5 : c.code ≠ 2147483699 := other _ (fun e => a5 e)
    have a6 : c.code ≠ 2147483682 := other _ (fun e => a6 e)
    have a7 : c.code ≠ 34 := other _ (fun e => a7 e)
    have a8 : c.code ≠ 2 := other _ (fun e => a8 e)
    have none_ : isTrie c = false := by unfold isTrie; simp [a5,a6,a7]
    refine ⟨?_,quiet none_ rfl rfl rfl⟩
    constructor <;> simp [a1,a2,a3,a4,a8,none_]

/-- The commands were read one after another. -/
inductive Steps (σ : Type) [Foreign σ] [Calls σ] (nm : Str) (d : Slice Std.U8) (flags : Std.U32) : Found → List Command → Found → Prop
  | nil {f} : Steps σ nm d flags f [] f
  | cons {f f1 f2 c rest code s} (is : code.val = c.code) (data : bytes (Slice.val s) = c.data) (run : read_command (σ := σ) nm d flags code s f = ok (.Ok (),f1))
      (more : Steps σ nm d flags f1 rest f2) : Steps σ nm d flags f (c :: rest) f2

theorem loop_steps (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} {size : Nat} : ∀ {cs : List Command} {n p : Nat}
    {f f' : Found} {it : bald_macho_read.Commands} {o}, MachoInput.Standing d.val size n p it → MachoLink.Read.Walk (bytes (field d.val 32 size)) n p cs →
    read_commands_loop (σ := σ) nm d hdr f it = ok (f',o) → (∀ x, o ≠ some (.Ok x)) ∧ (o = none → Steps σ nm d hdr.flags f cs f') := by
  intro cs
  induction cs with
  | nil =>
    intro n p f f' it o at_ walk h
    unfold read_commands_loop at h
    rw [loop] at h
    peel h with r step
    unfold read_commands_loop.body at step
    two step with o it1 go
    rcases MachoInput.next_ok pods.toReads at_ walk go with ⟨_,rfl⟩ | ⟨_,_,_,_,_,_,_,no,_⟩
    · cases same step
      cases same h
      exact ⟨fun _ e => (by cases e),fun _ => .nil⟩
    · cases no
  | cons c rest ih =>
    intro n p f f' it o at_ walk h
    unfold read_commands_loop at h
    rw [loop] at h
    peel h with r step
    unfold read_commands_loop.body at step
    two step with o it1 go
    rcases MachoInput.next_ok pods.toReads at_ walk go with ⟨no,_⟩ | ⟨off,lc,s,c',rest',q,m,same_,rfl,is,data,more,after⟩
    · cases no
    · cases same_
      two step with r1 f1 run
      peel step with cf tried
      rcases branched.mp tried with ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      · cases same step
        obtain ⟨a,b⟩ := ih after more h
        exact ⟨a,fun e => .cons is data run (b e)⟩
      · peel step with r2 back
        cases same step
        cases same h
        exact ⟨fun x e => (by cases e; exact residual back),fun e => (by cases e)⟩

/-- Bald's empty record. -/
structure Fresh (f : Found) : Prop where
  clients : f.dylib.allowable_clients.val = []
  reexports : f.dylib.reexported.val = []
  umbrella : f.dylib.parent_umbrella = none
  exports : f.dylib.exports.val = [] ∧ f.dylib.weak_exports.val = [] ∧ f.dylib.thread_local_exports.val = []
  id : f.install_name = none
  trie : f.has_export_trie = false
  table : f.symtab = none

theorem commands_ok (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} {f : Found} {head : MachoLink.Read.Header}
    (is : MachoInput.HeaderOf d.val hdr) (lean : MachoLink.Read.readHeader (bytes d.val) = .ok head) (h : read_commands (σ := σ) nm d hdr = ok (.Ok f)) :
    ∃ f0, Fresh f0 ∧ Steps σ nm d hdr.flags f0 head.commands.toList f := by
  unfold read_commands at h
  peel h with f0 fresh
  peel h with r found
  peel h with cf tried
  rcases branched.mp tried with ⟨it,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  case inr => exact (residual h).elim
  try dsimp only at h
  obtain ⟨size,count,at_,walk⟩ := MachoInput.iter_ok is lean found
  two h with f1 o go
  obtain ⟨no,steps⟩ := loop_steps pods at_ walk go
  cases o with
  | none =>
    cases same h
    refine ⟨_,?_,steps rfl⟩
    unfold Found.Insts.CoreDefaultDefault.default MachoDylib.Insts.CoreDefaultDefault.default at fresh
    peel fresh with md e1
    peel e1 with b e2
    cases same e2
    peel e1 with v e2
    cases same e2
    peel e1 with s e2
    peel e1 with v e3
    cases same e3
    peel e1 with v e4
    cases same e4
    peel e1 with o e5
    cases same e5
    cases same e1
    peel fresh with o e6
    cases same e6
    peel fresh with b e7
    cases same e7
    peel fresh with o e8
    cases same e8
    cases same fresh
    exact ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  | some r => exact absurd (congrArg some (same h)) (no _)

#print axioms read_command_ok
#print axioms commands_ok

end MachoDylibCommands
