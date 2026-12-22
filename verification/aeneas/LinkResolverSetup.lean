import LinkResolverLive

/-! Install the starting values before splitting into worker chunks.
The projection observes all names read by live relocations. For the
remaining names the eager context keeps its existing observations. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkObjects LinkLayout LinkPlan LinkResolve LinkReference.Batch LinkReference.Defining
open LinkReference.Eager (InputGlobal)
namespace LinkReference.Resolver
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def needed (j : Job) (word : Binding.Bytes) : Bool :=
  (sites j.source (oracle j.source.input)).any fun a => a.key == some (key (spellingOf word))

abbrev Entry := (Binding.Bytes × InputGlobal) × Std.U64

def install (j : Job) (l : Layout) (x : Entry) : Result Std.U64 :=
  if needed j x.1.1 then initial j l x.1.1 x.2 x.1.2.def else ok x.2

def setup (j : Job) (l : Layout) (names : List Binding.Bytes) (gs : List InputGlobal)
    (prior : List Std.U64) : Result (List Std.U64) :=
  ((names.zip gs).zip prior).mapM (install j l)

def callback (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (emit : Bool) (names : List Binding.Bytes) : Worker.Callback InputGlobal Std.U64 Destination :=
  fun i g old =>
    match names[i]? with
    | none => fail .arrayOutOfBounds
    | some word =>
      if needed j word then do
        let (value,target) ← evaluate mode r j l word (scalar i) old emit g.def
        ok ⟨g,value,target⟩
      else Eager.applyGlobal mode r j l names i g old

def observed (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (x : Binding.Bytes × InputGlobal) : Worker.Row InputGlobal Std.U64 Destination :=
  let target := Eager.byGlobal mode r j l x.1 x.2
  ⟨x.2,Eager.address target,target⟩

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray}
    {addr : NameAddress} {g : InputGlobal} {names : List Binding.Bytes} {word : Binding.Bytes}

theorem needed_iff : needed j word = true ↔
    ∃ a ∈ sites j.source (oracle j.source.input), a.key = some (key (spellingOf word)) := by
  simp [needed]

theorem uses_resolver (mode : GlobalValue.Mode) (r : Request) (l : Layout) (emit : Bool)
    (i : Nat) (g : InputGlobal) (prior old : Std.U64) (atName : names[i]? = some word) {a : Site}
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some (key (spellingOf word))) :
    install j l ((word,g),prior) = initial j l word prior g.def ∧
      callback mode r j l emit names i g old = (do
        let (value,target) ← evaluate mode r j l word (scalar i) old emit g.def
        ok ⟨g,value,target⟩) := by
  have hit := needed_iff.mpr ⟨a,live,named⟩
  simp [install,callback,hit,atName]

theorem row (mode : GlobalValue.Mode) (emit : Bool) (i : Nat) (prior : Std.U64)
    (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (fits : FitsFiles j) (atName : names[i]? = some word) (chosen : Defining.Chosen r j addr word g) :
    ∃ old, install j l ((word,g),prior) = ok old ∧
      callback mode r j l emit names i g old = ok (observed mode r j l (word,g)) := by
  by_cases hit : needed j word
  · obtain ⟨a,live,named⟩ := needed_iff.mp hit
    obtain ⟨old,placed,evaluated⟩ := agrees mode (scalar i) prior emit ready image host fits chosen live named
    exact ⟨old,by simp [install,hit,placed],by simp [callback,atName,hit,evaluated,observed]⟩
  · exact ⟨prior,by simp [install,hit],by simp [callback,atName,hit,Eager.applyGlobal,observed]⟩

theorem staged {α β : Type} (f : α → Result β) (xs : List α) (p : Nat → α → β → Prop)
    (each : ∀ i x, xs[i]? = some x → ∃ v, f x = ok v ∧ p i x v) :
    ∃ ys, xs.mapM f = ok ys ∧ ys.length = xs.length ∧
      ∀ i x, xs[i]? = some x → ∃ v, ys[i]? = some v ∧ f x = ok v ∧ p i x v := by
  induction xs generalizing p with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨v,run,head⟩ := each 0 x rfl
    obtain ⟨ys,mapped,len,all⟩ := ih (fun i => p (i+1)) (fun i y h => each (i+1) y h)
    refine ⟨v::ys,?_,by simp [len],?_⟩
    · rw [List.mapM_cons,run,bind_tc_ok,mapped,bind_tc_ok]
      rfl
    · rintro (_|i) y h
      · simp only [List.getElem?_cons_zero,Option.some.injEq] at h
        subst y
        exact ⟨v,rfl,run,head⟩
      · exact all i y h

end LinkReference.Resolver
