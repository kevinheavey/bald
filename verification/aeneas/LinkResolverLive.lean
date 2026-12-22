import LinkResolverWinner

/-! Compare the result of the resolver with the destination consumed
by the eager context. A weak undefined symbol has a zero address even
when the query requires a definition and therefore has no destination. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkObjects LinkLayout LinkPlan LinkResolve LinkReference.Batch LinkReference.Defining
open Direct.bald_resolve_types
namespace LinkReference.Resolver
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def record (weak : Bool) (p : Pair) : Definition → Option Destination
  | .WeakUndef => if weak then some Extracted.weakTarget else none
  | _ => some (GlobalValue.destination p.1 p.2)

def evaluate (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (word : Binding.Bytes) (index : Std.Usize) (old : Std.U64) (emit : Bool) (v : Definition) :
    Result (Std.U64 × Option Destination) := do
  let p ← run mode r j l word index old emit v
  ok (p.1,record (nameQuery r j word).2 p v)

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {a : Site}
    {word : Binding.Bytes} {d : Defn} {addr : NameAddress} {g : Eager.InputGlobal}
    {v : Definition} {rank : Std.U8} {k : Nat}

private theorem present (weak : Bool) (p : Pair)
    (h : Defining.View r j k (some d) v rank) :
    record weak p v = some (GlobalValue.destination p.1 p.2) := by
  cases h with
  | regular => unfold definition; split <;> rfl
  | common => rfl

private theorem missing (h : Defining.View r j k none v rank) : v = .WeakUndef := by
  cases h; rfl

private theorem splitRun {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a,rfl,by simpa only [bind_ok] using h⟩
  | vis => simp at h
  | div => simp at h

theorem agrees (mode : GlobalValue.Mode) (index : Std.Usize) (prior : Std.U64) (emit : Bool)
    (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (fits : FitsFiles j) (chosen : Defining.Chosen r j addr word g)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some (key (spellingOf word))) :
    ∃ old, initial j l word prior g.def = ok old ∧
      evaluate mode r j l word index old emit g.def =
        ok (Eager.address (Eager.byGlobal mode r j l word g),Eager.byGlobal mode r j l word g) := by
  have h := chosen.winner
  cases win : LinkResolve.lookup j.source.input (key (spellingOf word)) with
  | none =>
    rw [win] at h
    have miss := missing h
    refine ⟨prior,by rw [miss]; rfl,?_⟩
    unfold Eager.byGlobal
    rw [miss,evaluate,weak_read,bind_ok,Eager.deliver]
    cases (nameQuery r j word).2 <;> rfl
  | some d =>
    rw [win] at h
    have len : word.val.length < 2^32 := chosen.length ▸ g.name_len.bv.isLt
    have sel := Eager.delivered mode l (nameQuery r j word).2 ready fits win h
    have value := GlobalValue.assigned mode ready image host live named win
    have both := winning mode index prior emit ready image host fits len live named win h
    unfold assign at both
    obtain ⟨old,installed,result⟩ := splitRun both
    refine ⟨old,installed,?_⟩
    unfold Eager.byGlobal
    rw [evaluate,result,bind_ok,present _ _ h,sel,Eager.expected,Eager.resolved,value,bind_ok]
    rfl

end LinkReference.Resolver
