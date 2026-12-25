import GotMerge
import OriginWitness
/-! A file for which `merged` says something: its code loads the address of a variable twice, uses a thread-local variable of its own, and takes the
address of an IFUNC, whose word is among those of the IFUNCs. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases bald_layout_ifunc_aliases.bald_got_types FirstUses SlotPlaces AllPaths
set_option linter.unusedSimpArgs false
namespace GotTables
open bald_got_key (GotEntry GotTarget)
open IfuncOrigins.Example (World)
section
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- `merge` returns for a table without a dense index of global names, if the test for IFUNCs does. -/
theorem merges {T : Type} {inst : core.ops.function.Fn T bald_input_types.GlobalId Bool} {files : Slice (bald_input_types.ObjectFile (σ := σ))} {res : bald_resolve_types.Resolution (σ := σ)}
    {flags : Slice Std.U8} {iplt : bald_iplt_table.IpltTable} {arch : bald_elf_types.Arch} {lld pic canonical has_ifuncs : Bool} {imported : T} {t : GotTable} {l : List GotEntry}
    {may : GotTarget → Bool} (sparse : span t.global_addr = none) (h : Holds t l) (s : Slice GotEntry) (simple : ∀ e ∈ s.val, plain e = true)
    (call : ∀ g, GotEntry.Addr g ∈ s.val → retain_got_address (core.ops.function.FnShared inst) (files,flags,iplt) g (arch,lld,pic,canonical) has_ifuncs imported = ok (may g))
    (room : Room t.word.val (l ++ s.val.filter (stays may))) :
    ∃ u, got.merge inst t s false (files,res,flags,iplt) (arch,lld,pic,canonical,has_ifuncs) imported = ok (.Ok (),u) := by
  have rounds : ∀ (todo : List GotEntry) (i : Nat) (l : List GotEntry) (t : GotTable), s.val.drop i = todo → Holds t l → Room t.word.val (l ++ todo.filter (stays may)) →
      ∃ u, again (got.merge.closure.Insts.CoreOpsFunctionFnTupleGotTargetBool inst) files res (files,flags,iplt,arch,lld,pic,canonical,has_ifuncs,imported) ⟨s,i⟩ t = ok (.Ok (),u) := by
    intro todo
    induction todo with
    | nil =>
      intro i l t rest _ _
      refine ⟨t,?_⟩
      unfold again got.add_each_loop
      exact LoopRounds.last (by simp only [got.add_each_loop.body,LoopRounds.noItem s i rest,bind_ok,uncurry])
    | cons e todo ih =>
      intro i l t rest h room
      obtain ⟨next,rest',mem⟩ := LoopRounds.item s i e todo rest
      have skip (no : stays may e = false) := ih (i+1) l t rest' h (by rwa [List.filter_cons_of_neg (by simp [no])] at room)
      have take (yes : stays may e = true) : ∃ u v, GotTable.add t e = ok u ∧
          again (got.merge.closure.Insts.CoreOpsFunctionFnTupleGotTargetBool inst) files res (files,flags,iplt,arch,lld,pic,canonical,has_ifuncs,imported) ⟨s,i+1⟩ u = ok (.Ok (),v) := by
        rw [List.filter_cons_of_pos yes,show l ++ e :: todo.filter (stays may) = l ++ [e] ++ todo.filter (stays may) by simp] at room
        obtain ⟨u,run,kept,h'⟩ := h.add e room.before
        obtain ⟨v,more⟩ := ih (i+1) (l++[e]) u rest' h' (by rw [kept.word]; exact room)
        exact ⟨u,v,run,more⟩
      have simple_ := simple e mem
      unfold again got.add_each_loop at skip take ⊢
      rcases e with target|_|_|_|_|_|_|_|_|_|_|_
      case Addr =>
        have asked := call target mem
        cases m : may target with
        | false =>
          obtain ⟨u,more⟩ := skip m
          refine ⟨u,(LoopRounds.more ?_).trans more⟩
          simp only [got.add_each_loop.body,next,bind_ok,uncurry,got.merge.closure.Insts.CoreOpsFunctionFnTupleGotTargetBool.call,asked,m,Bool.false_eq_true,ite_true,ite_false]
        | true =>
          obtain ⟨u,v,run,more⟩ := take m
          refine ⟨v,(LoopRounds.more ?_).trans more⟩
          simp only [got.add_each_loop.body,next,bind_ok,uncurry,got.merge.closure.Insts.CoreOpsFunctionFnTupleGotTargetBool.call,asked,m,Bool.false_eq_true,ite_true,ite_false,run]
      case AddrAt => simp [plain] at simple_
      case TpOffAt => simp [plain] at simple_
      case DtpOffAt => simp [plain] at simple_
      all_goals
        obtain ⟨u,v,run,more⟩ := take rfl
        refine ⟨v,(LoopRounds.more ?_).trans more⟩
        simp only [got.add_each_loop.body,next,bind_ok,uncurry,Bool.false_eq_true,ite_false,run]
  obtain ⟨u,run⟩ := rounds s.val 0 l t (by simp) h room
  refine ⟨u,?_⟩
  have first : GotTable.extend_global_addresses (got.merge.closure_3.Insts.CoreOpsFunctionFnTupleGlobalIdBool inst) t s flags = ok (false,t) := by
    unfold GotTable.extend_global_addresses
    rcases dense_ : t.global_addr with _|(slots|slots|slots)
    · cases t; cases dense_; simp [core.option.Option.as_deref_mut,core.ops.deref.DerefMutBoxInst,alloc.boxed.Box.deref_mut]
    · rw [dense_] at sparse; cases sparse
    · cases t; cases dense_; simp [core.option.Option.as_deref_mut,core.ops.deref.DerefMutBoxInst,alloc.boxed.Box.deref_mut]
    · cases t; cases dense_; simp [core.option.Option.as_deref_mut,core.ops.deref.DerefMutBoxInst,alloc.boxed.Box.deref_mut]
  unfold got.merge got.add_each
  simp only [uncurry,Bool.false_eq_true,ite_false,first,bind_ok]
  exact (Straight.pass (r := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s) rfl _).trans run
end

namespace Example

instance : ForeignCalls World := ⟨fun _ _ _ _ _ => fail .panic⟩

/-- No name comes from a library. -/
def own : core.ops.function.Fn Unit bald_input_types.GlobalId Bool :=
  let once : core.ops.function.FnOnce Unit bald_input_types.GlobalId Bool := ⟨fun _ _ => ok false⟩
  let mut_ : core.ops.function.FnMut Unit bald_input_types.GlobalId Bool := ⟨once,fun s _ => ok (false,s)⟩
  ⟨mut_,fun _ _ => ok false⟩

/-- A table for words of 8 bytes. -/
def blank : GotTable := ⟨⟨[]⟩,none,.new _,0#u64,8#u64,0#u64,false,false,0#u32,none,none⟩

def x : GotEntry := .Addr (.Global 0#u32)
def f : GotEntry := .Addr (.Global 1#u32)

/-- What the file asks for. -/
def asks : Slice GotEntry := .from [x,.TlsLdIndex,f,x] (by simp; scalar_tac)

/-- The second name is an IFUNC. -/
def flags : Slice Std.U8 := .from [0#u8,16#u8] (by simp; scalar_tac)

/-- It has a stub. -/
def stubs : bald_iplt_table.IpltTable := ⟨⟨[(.Global 1#u32,0#u32)]⟩,.from [.Global 1#u32] (by simp; scalar_tac),⟨[]⟩,⟨[]⟩⟩

/-- An x86-64 program at a fixed address in GNU mode. -/
abbrev how : bald_elf_types.Arch × Bool × Bool × Bool := (.X86_64,false,false,true)

def files : Slice (bald_input_types.ObjectFile (σ := World)) := .from [] (by simp)

theorem start : Holds blank [] := Holds.start rfl rfl (by intro k; rfl) rfl rfl

/-- The address of the variable has its word here, and that of the IFUNC has not. -/
def may : GotTarget → Bool
  | .Global g => g.val == 0
  | _ => false

theorem flag (g : bald_input_types.GlobalId) (b : Std.U8) (h : flags.val[g.val]? = some b) : is_ifunc files flags stubs (.Global g) = ok (b &&& 16#u8 != 0#u8) := by
  have here : Slice.index_usize flags (UScalar.cast .Usize g) = ok b := LoopRun.peek (by rw [wide]; exact h)
  simp [is_ifunc,bald_input_types.GlobalId.index,lift,here,ifunc_bit]

theorem answers (g : GotTarget) (mem : GotEntry.Addr g ∈ asks.val) :
    retain_got_address (core.ops.function.FnShared own) (files,flags,stubs) g how true () = ok (may g) := by
  have which : g = .Global 0#u32 ∨ g = .Global 1#u32 := by
    have : g = .Global 0#u32 ∨ g = .Global 1#u32 ∨ g = .Global 0#u32 := by simpa [asks,x,f] using mem
    tauto
  unfold retain_got_address
  rcases which with rfl | rfl
  · simp [how,flag 0#u32 0#u8 rfl,may]
  · have none_ : std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket GotTarget) GotTarget.Insts.CoreCmpEq stubs.canonical (.Global 1#u32) = ok false := by
      simp [std.collections.hash.set.HashSet.contains,std.collections.hash.set.search,stubs]
    simp [how,flag 1#u32 16#u8 rfl,may,own,core.ops.function.FnShared,none_,resolver_got_target,resolver_got,bald_elf_types.Arch.is_aarch64,bald_elf_types.Arch.is_riscv,
      bald_elf_types.Arch.is_x86_family,bald_elf_types.Arch.is_x86_64,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,
      Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]

theorem left : asks.val.filter (stays may) = [x,.TlsLdIndex,x] := by
  simp [asks,x,f,stays,may,List.filter_cons]

theorem room : Room blank.word.val ([] ++ asks.val.filter (stays may)) := by
  rw [left]
  constructor <;> simp [blank,firsts,fresh,total,bytes,x]

end Example
open Example

/-- **The assumptions of `merged` hold together.** The variable and the module of the thread-local one get their words, each once, and the IFUNC has none here. -/
theorem merged_holds (res : bald_resolve_types.Resolution (σ := World)) : ∃ u, got.merge own blank asks false (files,res,flags,stubs) (.X86_64,false,false,true,true) () = ok (.Ok (),u) ∧
    u.entries.val.map (fun e => (e.1,e.2.val)) = [(x,0),(.TlsLdIndex,8)] ∧ u.size.val = 24 := by
  have simple : ∀ e ∈ asks.val, plain e = true := by simp [asks,x,f,plain]
  obtain ⟨u,run⟩ := merges (inst := own) (files := files) (res := res) (flags := flags) (iplt := stubs) rfl start asks simple answers room
  have keeps : asks.val.filter (stays (retained own files flags stubs how true ())) = asks.val.filter (stays may) := by
    refine List.filter_congr fun e mem => ?_
    cases e <;> try rfl
    rename_i g
    have := answers g mem
    simp only [stays,retained]
    cases m : may g <;> rw [m] at this <;> simp [this]
  obtain ⟨_,kept,holds⟩ := merged (inst := own) (files := files) (res := res) (flags := flags) (iplt := stubs) start asks simple (by rw [keeps]; exact room) (by intro s no; cases no) _ run
  rw [keeps,left] at holds
  have word_ : u.word.val = 8 := by rw [kept.word]; rfl
  refine ⟨u,run,?_,?_⟩
  · have rows := holds.rows
    rw [word_] at rows
    rw [rows]; simp [firsts,fresh,laid,bytes,x]
  · have size := holds.size
    rw [word_] at size
    rw [size]; simp [firsts,fresh,total,bytes,x]
#print axioms merged_holds
end GotTables
