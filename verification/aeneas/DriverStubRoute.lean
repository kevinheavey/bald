import Std

/-! Control and argument projection for the ordinary x86-64 write_iplt path.
DriverStubRouteSource checks the projection against the Rust sites. This starts
after successful layout, section indexing and the auxiliary RISC-V reach
calculation. The section type stays abstract so offsets and addresses need
no conversion. The state can itself be a Result, including failure or divergence.
No semantics of the writes following the stub copy are required here. -/
namespace DriverStubRoute

inductive Tail where
  | none
  | anyCaller (all : Bool)
  | retpoline
  deriving DecidableEq, Repr

structure Sections where
  tail : Tail
  pac : Bool
  ibt : Bool

/-- configure_ifunc_sections, after the nonempty test. -/
def configure (i386 x86Family aarch64 pic canonical retpoline pac ibt : Bool) : Sections :=
  let tail := if i386 && pic && canonical then Tail.anyCaller retpoline
    else if retpoline && x86Family then .retpoline else .none
  ⟨tail, pac && aarch64, ibt && x86Family⟩

/-- The ordered tests before the final else. Architecture-only branches
are opaque, including the SPARC closure. -/
inductive Guard where
  | arch (name : String)
  | riscv | loongarch | aarch64 | thumb | arm
  | anyCaller
  | retpoline
  deriving BEq, Repr

def guards : List Guard :=
  [.arch "Ppc32", .arch "Ppc64V1", .arch "Ppc64Be", .arch "Ppc64",
   .riscv, .loongarch, .aarch64, .arch "S390x", .arch "Sparc64",
   .thumb, .arm, .anyCaller, .retpoline, .arch "X86"]

def taken (arch : String) (thumb : Bool) (tail : Tail) (addresses : List Bool) (i : Nat) :
    Guard → Bool
  | .arch name => arch == name
  | .riscv => ["Riscv64", "Riscv32", "Riscv64Be", "Riscv32Be"].contains arch
  | .loongarch => ["LoongArch64", "LoongArch32"].contains arch
  | .aarch64 => ["Aarch64", "Aarch64Be"].contains arch
  | .thumb => (arch == "Arm" || arch == "ArmBe") && thumb
  | .arm => arch == "Arm" || arch == "ArmBe"
  | .anyCaller =>
    let every := decide (tail = .anyCaller true)
    let callers := if tail = .anyCaller false then addresses else []
    every || callers[i]? == some true
  | .retpoline => decide (tail = .retpoline)

structure Call (α : Type) where
  code : α
  words : α
  ibt : Bool
  stride : Nat
  word : Nat
  index : Nat
  deriving BEq, Repr

def gotEntrySize (arch : String) : Nat :=
  let small := ["X86", "Riscv32", "Arm", "Sh4", "LoongArch32", "M68k",
    "Riscv32Be", "ArmBe", "Sh4Be", "Ppc32", "X32"].contains arch
  if arch == "X32" then 8 else if small then 4 else 8

/-- Specialize the architecture predicates to X86_64. Unlike X32 it is
also a 64-bit target for word_size. Keep tail and PAC live until layout
is composed with the caller. -/
def dispatch (code words : α) (s : Sections) (landing thumb : Bool)
    (addresses : List Bool) (i : Nat) : Option (Call α) :=
  let ibt := landing || s.ibt
  let stride := if s.pac then 24 else 16
  if guards.any (taken "X86_64" thumb s.tail addresses i) then none
  else some ⟨code, words, ibt, stride, gotEntrySize "X86_64", i⟩

structure Inputs (α : Type) where
  code : α
  words : α
  pic : Bool
  canonical : Bool
  pac : Bool
  ibt : Bool
  landing : Bool
  thumb : Bool
  addresses : List Bool

def site (x : Inputs α) (retpoline : Bool) (i : Nat) :=
  dispatch x.code x.words
    (configure false true false x.pic x.canonical retpoline x.pac x.ibt)
    x.landing x.thumb x.addresses i

theorem selection (x : Inputs α) (retpoline : Bool) (i : Nat) :
    site x retpoline i =
      if retpoline then none
      else some ⟨x.code, x.words, x.landing || x.ibt, 16, 8, i⟩ := by
  cases retpoline <;> simp [site, dispatch, configure, guards, taken, gotEntrySize]

/-- The caller rejects an unreachable slot section even for zero iterations.
A missing call denotes a different stub writer, never a successful no-op. -/
def project (disp32 : α → α → Bool) (x : Inputs α) (retpoline : Bool)
    (resolvers : List ρ) (step : Call α → σ → σ) (start : σ) : Option σ :=
  if disp32 x.code x.words then
    resolvers.zipIdx.foldl (fun acc ri => do
      let before ← acc
      let call ← site x retpoline ri.2
      return step call before) (some start)
  else none

/-- Interface to DriverIpltEmit.rounds. Its successor step binds the
previous Result, checks the usize index, runs writeStub and binds the
side writer. The two equations here are just the recursion equations,
with no requirement that any copy or side effect succeeds. -/
theorem project_rounds (disp32 : α → α → Bool) (x : Inputs α)
    (resolvers : List ρ) (step : Call α → σ → σ) (start : σ)
    (rounds : Nat → σ) (zero : rounds 0 = start)
    (succ : ∀ i, rounds (i+1) =
      step ⟨x.code, x.words, x.landing || x.ibt, 16, 8, i⟩ (rounds i)) :
    project disp32 x false resolvers step start =
      if disp32 x.code x.words then some (rounds resolvers.length) else none := by
  unfold project
  split
  · rw [← List.reverse_reverse resolvers]
    generalize resolvers.reverse = rev
    induction rev with
    | nil => simp [zero]
    | cons r rs ih =>
      rw [List.reverse_cons, List.zipIdx_append, List.foldl_append, ih]
      simp [selection, succ]
  · rfl

/-- The control part of rounds, with the usize conversion and the copy
inside the successful bind. For a checked index, copy receives the exact
section pair, IBT flag, stride, slot width and index. -/
structure Ops (α image result : Type) where
  limit : Nat
  panic : result
  bind : result → (image → result) → result
  copy : (c : Call α) → c.index < limit → image → result
  side : Nat → image → result

def advance (ops : Ops α image result) (c : Call α) (prev : result) :=
  ops.bind prev fun before =>
    if h : c.index < ops.limit then
      ops.bind (ops.copy c h before) (ops.side c.index)
    else ops.panic

def rounds (ops : Ops α image result) (code words : α) (ibt : Bool)
    (start : result) : Nat → result
  | 0 => start
  | i+1 =>
    ops.bind (rounds ops code words ibt start i) fun before =>
      if h : i < ops.limit then
        ops.bind (ops.copy ⟨code, words, ibt, 16, 8, i⟩ h before) (ops.side i)
      else ops.panic

theorem routed (disp32 : α → α → Bool) (x : Inputs α) (rs : List ρ)
    (ops : Ops α image result) (start : result) :
    project disp32 x false rs (advance ops) start =
      if disp32 x.code x.words then
        some (rounds ops x.code x.words (x.landing || x.ibt) start rs.length)
      else none := by
  apply project_rounds
  · rfl
  · intro i
    rw [rounds]
    rfl

#print axioms routed
#print axioms selection
#print axioms project_rounds
end DriverStubRoute
