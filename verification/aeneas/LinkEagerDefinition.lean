import LinkEagerFiles
import LinkDefiningView

/-! Carry the selected definition into the eager Rust translation.
Only the four variants emitted by the static selector are admitted.
A physical file and symbol number are copied without renumbering. -/
open Aeneas Aeneas.Std Result LinkObjects LinkResolve
open LinkReference.Defining
open _root_.Slots _root_.Slots.bald_input_types _root_.Slots.bald_resolve_types
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 3900000

def transfer : Direct.bald_resolve_types.Definition → Result Definition
  | .Section id => ok (.Section ⟨id.file,id.sym⟩)
  | .Common sz align => ok (.Common sz align)
  | .LinkerDefined => ok .LinkerDefined
  | .WeakUndef => ok .WeakUndef
  | _ => fail .panic

inductive SameDefinition : Direct.bald_resolve_types.Definition → Definition → Prop
  | defined (id) : SameDefinition (.Section id) (.Section ⟨id.file,id.sym⟩)
  | common (sz align) : SameDefinition (.Common sz align) (.Common sz align)
  | linker : SameDefinition .LinkerDefined .LinkerDefined
  | weak : SameDefinition .WeakUndef .WeakUndef

theorem transfer_ok {src dst} (run : transfer src = ok dst) : SameDefinition src dst := by
  cases src <;> simp [transfer] at run <;> subst dst <;> constructor

def lost : Direct.bald_resolve_types.LostCopy → LostCopy
  | .None => .None
  | .Strong => .Strong
  | .Unique => .Unique
  | .Weak => .Weak

abbrev InputGlobal := Direct.bald_resolve_types.Global

def withDefinition (g : InputGlobal) (d : Definition) : Global :=
  { name_start := ⟨g.name_start.token⟩
    name_len := g.name_len
    strong := g.strong
    «def» := d
    rank := g.rank
    undef_type := g.undef_type
    visibility := g.visibility
    tls := g.tls
    lost_copy := lost g.lost_copy
    version_alias := g.version_alias
    variant_cc := g.variant_cc
    unique := ⟨g.unique.token⟩ }

def copyGlobal (g : InputGlobal) : Result Global := do
  let d ← transfer g.def
  ok (withDefinition g d)

variable {r : Request} {j : Job} {fs : Slice InputFile} {base : InputFile}
    {k : Nat} {o : Option Defn}
    {v : Direct.bald_resolve_types.Definition} {rank : Std.U8}

def Usable (fs : Slice InputFile) (d : Definition) :=
  ∀ seed c, Files seed fs c → Slots.StaticDefinition c d

theorem winner (view : View r j k o v rank)
    (win : lookup j.source.input k = o) (ready : prepare r = .ok j)
    (host : Binding.InMemory r) (direct : Binding.Direct r)
    (fits : FitsFiles j) (files : Loaded base r j fs) :
    ∃ d, transfer v = ok d ∧ Usable fs d := by
  cases view with
  | missing => exact ⟨_,rfl,fun _ _ _ => .weak⟩
  | common => exact ⟨_,rfl,fun _ _ _ => .common _ _⟩
  | regular d origin =>
    rcases origin with ⟨assigned,_⟩ | physical
    · simp only [Defining.definition,Defining.symbol,assigned,ite_true]
      exact ⟨_,rfl,fun _ _ _ => .linker⟩
    obtain ⟨id,obj,made,_,hit,entry⟩ := files.winner ready host fits win physical
    obtain ⟨eq,nz⟩ := physical_symbol ready fits win physical made
    rw [eq,Defining.definition,ite_eq_right nz]
    exact ⟨_,rfl,fun _ _ h => h.definition hit entry direct⟩

structure Copied (fs : Slice InputFile) (g : InputGlobal) (out : Global) : Prop where
  result : copyGlobal g = ok out
  pointer : out.name_start.token = g.name_start.token
  length : out.name_len = g.name_len
  rank : out.rank = g.rank
  winner : SameDefinition g.def out.def
  valid : Usable fs out.def

theorem copied {g : InputGlobal} {d : Definition} (run : transfer g.def = ok d)
    (valid : Usable fs d) : ∃ out, Copied fs g out := by
  refine ⟨withDefinition g d,?_,rfl,rfl,rfl,transfer_ok run,valid⟩
  rw [copyGlobal,run,bind_ok]

end LinkReference.Eager
