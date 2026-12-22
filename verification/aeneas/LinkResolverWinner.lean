import LinkResolverGlobal

/-! Run the compiled resolver projection on the winner chosen for a
live spelling. COMMON setup reads the packed base and offset. The
physical branch recovers both indices from the compact SymbolRef. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkObjects LinkLayout LinkPlan LinkResolve LinkReference.Batch
open Direct.bald_resolve_types
namespace LinkReference.Resolver
set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

def initial (j : Job) (l : Layout) (word : Binding.Bytes) (prior : Std.U64) : Definition → Result Std.U64
  | .Common .. => Storage.address (Native.mapFor j l) l (inputCommon + LinkIndex.stride * key (spellingOf word))
  | _ => ok prior

def assign (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (word : Binding.Bytes) (index : Std.Usize) (prior : Std.U64) (emit : Bool) (defn : Definition) : Result Pair := do
  let old ← initial j l word prior defn
  run mode r j l word index old emit defn

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {a : Site}
    {word : Binding.Bytes} {d : Defn} {k : Nat}

private theorem encode (v : Std.U64) : (scalar v.val : Std.U64) = v := by
  apply UScalar.eq_of_val_eq
  exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt v.hmax)

theorem defined (mode : GlobalValue.Mode) (index : Std.Usize) (prior : Std.U64) (emit : Bool)
    (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (fits : Defining.FitsFiles j) (len : word.val.length < 2^32)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (win : LinkResolve.lookup j.source.input k = some d) (raw : Winning.physical d) :
    assign mode r j l word index prior emit (Defining.definition (Defining.symbol r j d)) =
      ok (scalar (target l d),scalar d.size) := by
  obtain ⟨id,x,tag,atRow,located⟩ := Eager.located_id ready fits win raw
  obtain ⟨row,s,input,found,h,size,either⟩ := GlobalValue.recovered ready image host live named win raw
  rw [atRow,Option.some.injEq] at found
  subst row
  have result : lookup mode (Native.mapFor j l) l x s word index prior emit =
      ok (scalar (target l d),scalar d.size) := by
    rw [← size,encode]
    rcases either with ⟨abs,eq⟩ | ⟨sec,ord,eq⟩
    · rw [eq,encode]
      exact absoluteRead mode word index prior emit _ _ h abs
    · obtain ⟨v,got,addr⟩ := ordinaryRead mode word index prior emit (Native.valid ready image) h len ord
      rw [eq,← addr,encode]
      exact got
  simp [tag,assign,initial,run,physical,located,h.read.rowAt_ok,result]

theorem winning (mode : GlobalValue.Mode) (index : Std.Usize) (prior : Std.U64) (emit : Bool)
    (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (fits : Defining.FitsFiles j) (len : word.val.length < 2^32)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some (key (spellingOf word)))
    {v : Definition} {rank : Std.U8}
    (win : LinkResolve.lookup j.source.input (key (spellingOf word)) = some d)
    (view : Defining.View r j (key (spellingOf word)) (some d) v rank) :
    assign mode r j l word index prior emit v = ok (scalar (target l d),scalar d.size) := by
  cases view with
  | regular d origin =>
    rcases origin with ⟨absolute,_⟩ | raw
    · simp [Defining.definition,Defining.symbol,absolute,assign,initial,run,win,script_read]
    exact defined mode index prior emit ready image host fits len live named win raw
  | common size align =>
    have sec : (Common.defn ⟨key (spellingOf word),[],size,align,false⟩).sectionId % LinkIndex.stride = inputCommon :=
      (LinkIndex.split (i := key (spellingOf word)) (s := inputCommon) (by decide)).2
    have installed := Storage.target_ok ready image live named win sec
    change Storage.address _ _ (inputCommon + LinkIndex.stride * key (spellingOf word)) = _ at installed
    rw [assign,initial,installed,bind_ok,run,common_read]
    rfl

end LinkReference.Resolver
