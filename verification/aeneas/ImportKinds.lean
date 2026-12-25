import LayoutDynImports
import AllPaths
/-! Which slot an import gets on x86-64. If Bald accepts the link, the slot serves every use that the files make of the name. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn_imports
open AllPaths
set_option linter.unusedSimpArgs false
namespace ImportEntries
variable {σ : Type} [Foreign σ] [ForeignCalls σ]
open bald_layout_dyn_select (RefFlags)
open bald_elf_types (Arch)

/-- The files use the name in this way. -/
def has (f b : Std.U16) : Bool := f &&& b != 0#u16

theorem direct_ (f : RefFlags) : RefFlags.direct f = ok (has f 1#u16) := by simp [RefFlags.direct,has,RefFlags.DIRECT,lift]
theorem got_ (f : RefFlags) : RefFlags.got f = ok (has f 2#u16) := by simp [RefFlags.got,has,RefFlags.GOT,lift]
theorem tls_ (f : RefFlags) : RefFlags.tls f = ok (has f 4#u16) := by simp [RefFlags.tls,has,RefFlags.TLS,lift]
theorem call_ (f : RefFlags) : RefFlags.plt_call f = ok (has f 8#u16) := by simp [RefFlags.plt_call,has,RefFlags.PLT_CALL,lift]
theorem abs_ (f : RefFlags) : RefFlags.abs_ref f = ok (has f 16#u16) := by simp [RefFlags.abs_ref,has,RefFlags.ABS_REF,lift]
theorem size_ (f : RefFlags) : RefFlags.size f = ok (has f 32#u16) := by simp [RefFlags.size,has,RefFlags.SIZE,lift]

/-- The slot is enough for these uses in a program. Code that uses the address needs one in the program: a copy, or a PLT entry that all modules use.
With --noinhibit-exec the loader gets the word instead, after a warning. -/
structure Serves (f : RefFlags) (s : Slot) : Prop where
  direct : has f 1#u16 = true → s = .Copy ∨ s = .Plt true ∨ ∃ b, s = .RecoveredDirect b
  call : has f 8#u16 = true → s = .Copy ∧ has f 1#u16 = true ∨ (∃ c, s = .Plt c) ∨ s = .RecoveredDirect true
  word : has f 16#u16 = true → has f 1#u16 = false → has f 8#u16 = false → s = .AbsImport
  copy : s = .Copy → has f 1#u16 = true
  published : s = .Plt true → has f 1#u16 = true

theorem recover_serves {p : ImportPolicy (σ := σ)} {f : RefFlags} {m : String} : Every (recover_direct (σ := σ) p f m) fun r => ∀ s, r = .Ok s → s = .RecoveredDirect (has f 8#u16) := by
  unfold recover_direct
  simp only [call_]
  every_path
  all_goals rintro s ⟨⟩
  simp_all

theorem x86_ {a : Arch} (h : a = .X86_64) : Arch.is_ppc64 a = ok false ∧ Arch.is_x86_family a = ok true ∧ Arch.is_x86_64 a = ok true ∧ Arch.is_sh4 a = ok false ∧
    Arch.Insts.CoreCmpPartialEqArch.eq a .Ppc32 = ok false ∧ Arch.Insts.CoreCmpPartialEqArch.eq a .Ppc64V1 = ok false ∧
    Arch.Insts.CoreCmpPartialEqArch.eq a .X86 = ok false ∧ Arch.Insts.CoreCmpPartialEqArch.eq a .M68k = ok false := by
  subst h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [Arch.is_ppc64,Arch.is_x86_family,Arch.is_x86_64,Arch.is_sh4,Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]

/-- Close the ends of the paths: an error, a slot, or what the recovery returns. -/
macro "ends" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| all_goals first
      | contradiction
      | (intro s e; cases e; done)
      | (intro r run s is; have := recover_serves r run s is; subst this; constructor <;> simp [$l,*]; done)
      | (rintro s ⟨⟩; constructor <;> simp [$l,*]; done))

theorem classified {c : ImportCandidate} {p : ImportPolicy (σ := σ)} (x86 : p.arch = .X86_64) :
    Every (classify_executable (σ := σ) c p) fun r => ∀ s, r = .Ok s → Serves c.flags s := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := x86_ x86
  unfold classify_executable takes_address
  simp only [h1,h2,h3,h4,h5,h6,h7,h8,direct_,call_,abs_,size_,bind_ok,ite_true,ite_false,Bool.false_eq_true]
  cases d : has c.flags 1#u16 <;> cases k : has c.flags 8#u16 <;> cases a : has c.flags 16#u16 <;>
    simp only [d,k,a,bind_ok,ite_true,ite_false,Bool.false_eq_true,not_true_eq_false,not_false_eq_true,decide_true,decide_false,ite_self]
  all_goals every_path
  ends [d,k,a]

/-- The import is for a program on x86-64. -/
structure Program (i : Inputs (σ := σ)) : Prop where
  arch : i.policy.arch = .X86_64
  program : i.policy.shared = false
  function : i.canonical_function_word = false

theorem takes {f : RefFlags} {a : Arch} (h : a = .X86_64) : takes_address f a = ok (has f 16#u16 || has f 1#u16) := by
  unfold takes_address
  rw [abs_,(x86_ h).2.2.1]
  cases e : has f 16#u16 <;> simp [direct_,e]

theorem canonical_serves {par : bald_par.Par (σ := σ)} {i : Inputs (σ := σ)} (x86 : Program i) {g : bald_input_types.GlobalId} {f : RefFlags}
    (address : has f 1#u16 = true) :
    Every (canonical_unless_protected (σ := σ) par i (g,f,false)) fun r => ∀ s, r = .Ok s → Serves f s := by
  unfold canonical_unless_protected
  simp only [uncurry,takes x86.arch,address,Bool.or_true,call_,bind_ok,ite_true,ite_false,Bool.false_eq_true,ite_self]
  every_path
  ends [address]

theorem copy_serves {par : bald_par.Par (σ := σ)} {i : Inputs (σ := σ)} {g : bald_input_types.GlobalId} {f : RefFlags} (address : has f 1#u16 = true) :
    Every (copy_unless_protected (σ := σ) par i g f) fun r => ∀ s, r = .Ok s → Serves f s := by
  unfold copy_unless_protected
  every_path
  ends [address]

theorem branch_ok {T E : Type} {r : core.result.Result T E} {x : T} (h : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue x)) : r = .Ok x := by
  cases r <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch]

/-- An error stays one on its way out. -/
theorem refuses {T E F : Type} {inst : core.convert.From F E} {x : core.result.Result Never E} {P : T → Prop} :
    Every (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst x) fun r => ∀ s, r = .Ok s → P s := by
  rcases x with x | e
  · exact x.casesOn
  · unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
    exact Every.step fun _ _ => Every.value fun _ e => by cases e

theorem via {c : ImportCandidate} {p : ImportPolicy (σ := σ)} (x86 : p.arch = .X86_64) {r} {s : Slot} (go : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue s))
    (run : classify_executable (σ := σ) c p = ok r) : Serves c.flags s :=
  classified x86 _ run _ (branch_ok go)

theorem executable_serves {par : bald_par.Par (σ := σ)} {i : Inputs (σ := σ)} (x86 : Program i) {g : bald_input_types.GlobalId} {k : Kind} {f : RefFlags} :
    Every (executable_slot (σ := σ) par i g k f false) fun r => ∀ s, r = .Ok s → Serves f s := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := x86_ x86.arch
  unfold executable_slot
  simp only [h4,h7,direct_,call_,abs_,size_,bind_ok,ite_true,ite_false,Bool.false_eq_true,ite_self]
  cases d : has f 1#u16 <;> cases c : has f 8#u16 <;> cases a : has f 16#u16 <;>
    simp only [d,c,a,bind_ok,ite_true,ite_false,Bool.false_eq_true]
  all_goals every_path
  all_goals first
    | with_reducible exact refuses
    | (with_reducible refine canonical_serves x86 ?_
       subst_vars
       exact (via x86.arch (by assumption) (by assumption)).published rfl)
    | (with_reducible refine copy_serves ?_
       exact (via x86.arch (by assumption) (by assumption)).copy rfl)
    | (rintro s ⟨⟩; exact via x86.arch (by assumption) (by assumption))
    | (rintro s ⟨⟩; constructor <;> simp [d,c,a])
/-- A library reaches a function that it doesn't bind through a PLT entry. -/
theorem shared_serves {n : Slice Std.U8} {ty : Std.U8} {import_ : Bool} {f : RefFlags} :
    Every (classify_shared n ty import_ f) fun r => ∀ s, r = .Ok s → (has f 1#u16 = true ∨ has f 8#u16 = true → s = .Plt false) := by
  unfold classify_shared
  simp only [direct_,call_,abs_,size_,bind_ok]
  cases d : has f 1#u16 <;> cases c : has f 8#u16 <;> simp only [d,c,bind_ok,ite_true,ite_false,Bool.false_eq_true]
  all_goals every_path
  all_goals first
    | (intro s e; cases e; done)
    | (rintro s ⟨⟩; simp)

theorem slot_serves {par : bald_par.Par (σ := σ)} {i : Inputs (σ := σ)} (x86 : i.policy.arch = .X86_64) (function : i.canonical_function_word = false)
    {g : bald_input_types.GlobalId} {k : Kind} {f : RefFlags} :
    Every (import_slot (σ := σ) par i g k f false) fun r => ∀ s, r = .Ok s →
      if i.policy.shared then (has f 1#u16 = true ∨ has f 8#u16 = true → s = .Plt false) else Serves f s := by
  unfold import_slot
  cases shared : i.policy.shared <;> simp only [ite_true,ite_false,Bool.false_eq_true]
  all_goals every_path
  all_goals first
    | with_reducible exact refuses
    | with_reducible exact shared_serves
    | exact executable_serves ⟨x86,shared,function⟩
/-- No file and no library that the output needs defines the name. -/
def Missing (i : Inputs (σ := σ)) (g : bald_input_types.GlobalId) : Prop :=
  ∃ n G, bald_input_types.GlobalId.index g = ok n ∧ alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_resolve_types.Global) i.resolution.globals n = ok G ∧
    (G.def = .WeakUndef ∨ unbound_weak G.def i.effective g = ok true)

/-- The library that is made defines the name, and keeps other modules from replacing it. -/
def Own (i : Inputs (σ := σ)) (g : bald_input_types.GlobalId) : Prop :=
  i.policy.shared = true ∧ i.policy.lld = false ∧
    ∃ n G, bald_input_types.GlobalId.index g = ok n ∧ alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_resolve_types.Global) i.resolution.globals n = ok G ∧
      bald_resolve_types.Global.impl.visibility G = ok 3#u8

/-- What an import with these uses gets: whether it has a word in the GOT, and its other slot. -/
structure Reached (i : Inputs (σ := σ)) (g : bald_input_types.GlobalId) (f : RefFlags) (got : Bool) (s : Slot) : Prop where
  word : got = has f 2#u16 ∨ Own i g
  program : i.policy.shared = false → Serves f s ∨ Missing i g ∧ (has f 8#u16 = true → s = .Plt false)
  library : i.policy.shared = true → has f 1#u16 = true → s = .Plt false
  called : i.policy.shared = true → has f 8#u16 = true → s = .Plt false ∨ Own i g

theorem has_and (f a b : Std.U16) (h : a.bv &&& b.bv = b.bv) : has (f &&& a) b = has f b := by
  have : (f &&& a) &&& b = f &&& b := by
    apply UScalar.eq_of_val_eq
    show ((f.bv &&& a.bv) &&& b.bv).toNat = (f.bv &&& b.bv).toNat
    rw [BitVec.and_assoc,h]
  simp only [has,this]

omit [ForeignCalls σ] in
/-- The uses that a shared library leaves to the loader: all, or fewer if the definition is its own. -/
theorem library_flags_own {i : Inputs (σ := σ)} (x86 : i.policy.arch = .X86_64) (shared : i.policy.shared = true) {g : bald_input_types.GlobalId} {k : Kind} {f : RefFlags} :
    Every (library_flags i g k f) fun f3 => ∃ f2 : RefFlags, (f2 = f ∨ Own i g ∧ f2 = f &&& ~~~RefFlags.GOT) ∧ (f3 = f2 ∨ Own i g ∧ f3 = f2 &&& ~~~RefFlags.PLT_CALL) := by
  have family := (x86_ x86).2.1
  unfold library_flags
  simp only [family,bind_ok,lift]
  refine Every.step fun p hp => ?_
  obtain ⟨k1,b⟩ := p
  dsimp only [uncurry]
  refine Every.either (fun yes => ?_) fun _ => Every.value ⟨f,.inl rfl,.inl rfl⟩
  have own : Own i g := by
    subst yes
    cases lld : i.policy.lld <;> simp only [lld,ite_true,ite_false,Bool.false_eq_true] at hp
    case true => simp at hp
    split at hp
    · simp at hp
    · revert hp
      refine fun hp => (?_ : Every _ fun r => r.2 = true → Own i g) _ hp rfl
      refine Every.step fun b hb => Every.value ?_
      revert hb
      refine fun hb => (?_ : Every _ fun r => r = true → Own i g) _ hb
      refine Every.step fun n at_ => Every.step fun G is => Every.step fun v seen => Every.value fun three => ⟨shared,lld,n,G,at_,is,?_⟩
      rw [seen]
      simpa using three
  refine Every.step fun f2 h2 => ?_
  have two : f2 = f ∨ Own i g ∧ f2 = f &&& ~~~RefFlags.GOT := by
    split at h2
    · exact .inr ⟨own,by simpa using h2.symm⟩
    · split at h2
      · exact .inr ⟨own,by simpa using h2.symm⟩
      · exact .inl (by simpa using h2.symm)
  exact Every.either (fun _ => Every.value ⟨f2,two,.inr ⟨own,rfl⟩⟩) fun _ => Every.value ⟨f2,two,.inl rfl⟩

theorem typed_reached {par : bald_par.Par (σ := σ)} {i : Inputs (σ := σ)} (x86 : i.policy.arch = .X86_64) (function : i.canonical_function_word = false)
    {g : bald_input_types.GlobalId} {k : Kind} {f : RefFlags} :
    Every (typed_outcome (σ := σ) par i g f k) fun r => ∀ o, r = .Ok o →
      match o with
      | .Skip => has f 4#u16 = true
      | .Got => False
      | .Import got s | .Untyped got s => Reached i g f got s := by
  have family := (x86_ x86).2.1
  unfold typed_outcome
  simp only [function,ite_false,Bool.false_eq_true,bind_ok]
  -- The uses that are left after a protected definition of this library.
  have rest {f' : RefFlags} (same : has f' 1#u16 = has f 1#u16 ∧ has f' 4#u16 = has f 4#u16) (calls : has f' 8#u16 = has f 8#u16 ∨ Own i g) (words : has f' 2#u16 = has f 2#u16 ∨ Own i g)
      (kept : i.policy.shared = false → f' = f) {s : Slot}
      (is : if i.policy.shared then (has f' 1#u16 = true ∨ has f' 8#u16 = true → s = .Plt false) else Serves f' s) : Reached i g f (has f' 2#u16) s := by
    refine ⟨words,fun p => ?_,fun p d => ?_,fun p c => ?_⟩
    · rw [p,kept p] at is
      exact .inl (by simpa using is)
    · rw [p] at is
      exact is (.inl (same.1.trans d))
    · rw [p] at is
      rcases calls with calls | own
      · exact .inl (is (.inr (calls.trans c)))
      · exact .inr own
  have low : (~~~RefFlags.GOT : Std.U16).bv = 0xfffd#16 ∧ (~~~RefFlags.PLT_CALL : Std.U16).bv = 0xfff7#16 := by
    simp only [RefFlags.GOT,RefFlags.PLT_CALL]; exact ⟨rfl,rfl⟩
  refine Every.step fun f3 h3 => ?_
  obtain ⟨f2,two,three⟩ : ∃ f2 : RefFlags, (f2 = f ∨ Own i g ∧ f2 = f &&& ~~~RefFlags.GOT) ∧ (f3 = f2 ∨ Own i g ∧ f3 = f2 &&& ~~~RefFlags.PLT_CALL) := by
    cases shared : i.policy.shared <;> simp only [shared,ite_true,ite_false,Bool.false_eq_true] at h3
    · exact ⟨f,.inl rfl,.inl (by simpa using h3.symm)⟩
    · exact library_flags_own x86 shared f3 h3
  have same2 : has f2 1#u16 = has f 1#u16 ∧ has f2 4#u16 = has f 4#u16 ∧ has f2 8#u16 = has f 8#u16 ∧ (has f2 2#u16 = has f 2#u16 ∨ Own i g) := by
    rcases two with rfl | ⟨yes,rfl⟩
    · exact ⟨rfl,rfl,rfl,.inl rfl⟩
    · exact ⟨has_and _ _ _ (by rw [low.1]; rfl),has_and _ _ _ (by rw [low.1]; rfl),has_and _ _ _ (by rw [low.1]; rfl),.inr yes⟩
  have same3 : has f3 1#u16 = has f2 1#u16 ∧ has f3 4#u16 = has f2 4#u16 ∧ has f3 2#u16 = has f2 2#u16 ∧ (has f3 8#u16 = has f2 8#u16 ∨ Own i g) := by
    rcases three with rfl | ⟨yes,rfl⟩
    · exact ⟨rfl,rfl,rfl,.inl rfl⟩
    · exact ⟨has_and _ _ _ (by rw [low.2]; rfl),has_and _ _ _ (by rw [low.2]; rfl),has_and _ _ _ (by rw [low.2]; rfl),.inr yes⟩
  simp only [tls_,bind_ok]
  refine Every.either (fun skip => Every.value ?_) fun _ => ?_
  · rintro o ⟨⟩
    exact same2.2.1.symm.trans (same3.2.1.symm.trans skip)
  refine Every.step fun r run => Every.step fun cf go => ?_
  cases cf with
  | Break x => exact refuses
  | Continue s =>
    have all := rest (f' := f3) (s := s) ⟨same3.1.trans same2.1,same3.2.1.trans same2.2.1⟩
      (same3.2.2.2.imp_left (·.trans same2.2.2.1)) (by rw [same3.2.2.1]; exact same2.2.2.2)
      (fun p => by
        have no : ¬Own i g := fun own => absurd own.1 (by simp [p])
        rcases three with rfl | ⟨yes,_⟩
        · rcases two with rfl | ⟨yes,_⟩
          · rfl
          · exact absurd yes no
        · exact absurd yes no) (slot_serves x86 function _ run s (branch_ok go))
    simp only [got_,bind_ok]
    refine Every.either (fun _ => Every.value ?_) fun _ => Every.value ?_ <;> (rintro o ⟨⟩; exact all)
/-- What every outcome of the classification says. -/
def Answers (i : Inputs (σ := σ)) (g : bald_input_types.GlobalId) (f : RefFlags) : Outcome → Prop
  | .Skip => has f 4#u16 = true ∨ import_kind i g f = ok none ∨
      Missing i g ∧ has f 2#u16 = false ∧ (i.policy.shared = false → has f 1#u16 = false ∧ has f 8#u16 = false)
  | .Got => Missing i g ∧ has f 2#u16 = true ∧ (i.policy.shared = false → has f 1#u16 = false ∧ has f 8#u16 = false)
  | .Import got s | .Untyped got s => Reached i g f got s

theorem provided_reached {par : bald_par.Par (σ := σ)} {i : Inputs (σ := σ)} (x86 : i.policy.arch = .X86_64) (function : i.canonical_function_word = false)
    {g : bald_input_types.GlobalId} {f : RefFlags} :
    Every (provided_outcome (σ := σ) par i g f) fun r => ∀ o, r = .Ok o → Answers i g f o := by
  obtain ⟨_,family,_,_,_,_,x32,_⟩ := x86_ x86
  unfold provided_outcome
  refine Every.step fun n at_ => Every.step fun G is => Every.step fun w weak => Every.step fun u unbound => ?_
  have undefined : w = true → Missing i g := by
    rintro rfl
    refine ⟨n,G,at_,is,.inl ?_⟩
    cases e : G.def <;> simp [e] at weak ⊢
  have left_out : u = true → Missing i g := by
    rintro rfl
    exact ⟨n,G,at_,is,.inr unbound⟩
  refine Every.step fun v _ => Every.either (fun _ => ?_) fun _ => ?_
  · every_path
    (intro o e; cases e)
  refine Every.step fun m lost => Every.either (fun yes => ?_) fun _ => ?_
  · subst yes
    have : i.policy.shared = false ∧ w = true := by
      clear undefined left_out weak
      cases a : i.policy.lld <;> cases b : i.policy.shared <;> cases w <;>
        simp only [a,b,ite_true,ite_false,Bool.false_eq_true] at lost <;> simp_all
    simp only [got_,call_,bind_ok]
    refine Every.either (fun c => Every.value ?_) fun c => Every.value ?_ <;> rintro o ⟨⟩
    · exact ⟨.inl rfl,fun _ => .inr ⟨undefined this.2,fun _ => rfl⟩,fun s => by simp [this.1] at s,fun s => by simp [this.1] at s⟩
    · exact ⟨.inl rfl,fun _ => .inr ⟨undefined this.2,fun d => absurd d c⟩,fun s => by simp [this.1] at s,fun s => by simp [this.1] at s⟩
  refine Every.step fun z gone => Every.either (fun yes => ?_) fun _ => ?_
  · have missing : Missing i g := by
      subst yes
      cases w
      · cases u
        · simp at gone
        · exact left_out rfl
      · exact undefined rfl
    simp only [x32,direct_,abs_,call_,got_,bind_ok,ite_false,Bool.false_eq_true,ite_self]
    cases shared : i.policy.shared <;> cases d : has f 1#u16 <;> cases c : has f 8#u16 <;> cases l : has f 2#u16 <;>
      simp only [shared,d,c,l,bind_ok,ite_true,ite_false,Bool.false_eq_true] <;> refine Every.value ?_ <;> rintro o ⟨⟩ <;>
      first
        | exact ⟨.inl (by simp [l]),fun _ => .inr ⟨missing,fun _ => rfl⟩,fun s => by simp [shared] at s,fun s => by simp [shared] at s⟩
        | exact ⟨missing,l,fun s => by simp_all⟩
        | exact .inr (.inr ⟨missing,l,fun s => by simp_all⟩)
  refine Every.step fun kind known => ?_
  cases kind with
  | none => exact Every.value fun o e => by cases e; exact .inr (.inl known)
  | some k =>
    intro r run o e
    have := typed_reached x86 function r run o e
    cases o with
    | Skip => exact .inl this
    | Got => exact this.elim
    | Import got s => exact this
    | Untyped got s => exact this

/-- The uses that count: a read-only word that a program would need a copy for counts as direct if the library lets other modules replace the name. -/
def Settled (raw f : RefFlags) : Prop := f = raw ∨ has raw 128#u16 = true ∧ f = raw ||| 1#u16

/-- The classification of one import on x86-64. -/
theorem answered {par : bald_par.Par (σ := σ)} {i : Inputs (σ := σ)} (x86 : i.policy.arch = .X86_64) (function : i.canonical_function_word = false)
    (ifunc : i.canonical_ifunc_word = false) {g : bald_input_types.GlobalId} {raw : RefFlags}
    (noted : bald_layout_dyn_select.ImportFlags.Insts.CoreOpsIndexIndexShared0GlobalIdRefFlags.index i.import_flags g = ok raw) :
    Every (outcome (σ := σ) par i g) fun r => ∀ o, r = .Ok o → ∃ f, Settled raw f ∧ Answers i g f o := by
  unfold outcome ifunc_word_flags
  simp only [noted,ifunc,bind_ok,ite_false,Bool.false_eq_true]
  refine Every.step fun f settled => ?_
  intro r run o e
  refine ⟨f,?_,provided_reached x86 function r run o e⟩
  revert settled
  refine fun settled => (?_ : Every _ (Settled raw)) f settled
  unfold notext_flags
  simp only [bald_layout_dyn_select.RefFlags.set,lift,bind_ok,RefFlags.NOTEXT_DIRECT,RefFlags.DIRECT]
  refine Every.either (fun text => ?_) fun _ => Every.value (.inl rfl)
  refine Every.step fun _ _ => Every.either (fun _ => Every.value (.inl rfl)) fun _ => Every.value (.inr ⟨text,rfl⟩)
#print axioms classified
#print axioms answered
end ImportEntries
