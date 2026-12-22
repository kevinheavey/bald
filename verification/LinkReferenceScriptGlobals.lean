import LinkReferenceScriptWords
import LinkReferencePacking

/-! Script expressions use the same global winners as relocations.
DEFINED can test a selected symbol before its output has an address.
Only a placed definition supplies a section-relative value. -/
namespace LinkReference.Packing.ScriptLayout
open LinkObjects LinkResolve Relr.Dynamic

def definitions (c : Script.Command) : List (String × Script.Tree) :=
  match c.assignment with
  | some t => if c.name.isEmpty then [] else [(c.name,t)]
  | none => c.body.filterMap fun
    | .assign n t => some (n,t)
    | _ => none

def expressions (c : Script.Command) : List Script.Tree :=
  c.address.toList ++ c.minimum.toList ++ c.load.toList ++ c.assignment.toList ++ c.body.filterMap fun
    | .assign _ t | .check t | .bytes _ t => some t
    | _ => none

/-- In a lazy search, a DEFINED test and an untaken branch cannot by
themselves require a provider. Section and region names are not symbols. -/
def references (required : Bool) : Script.Tree → List String
  | .atom s =>
    if s == "." || s == "SIZEOF_HEADERS" || (Script.literal false s).isSome then [] else [s]
  | .unary _ a => references required a
  | .infixOp _ a b | .pair _ a b => references required a ++ references required b
  | .call fn a =>
    if ["ADDR","LOADADDR","SIZEOF","ALIGNOF","LENGTH","ORIGIN","CONSTANT"].contains fn ||
      (fn == "DEFINED" && required) then [] else references required a
  | .branch t a b =>
    references required t ++ if required then [] else references false a ++ references false b

def imports (cs : List Script.Command) (required : Bool) :=
  let defs := cs.flatMap definitions
  let source := if required then defs.filterMap fun (n,t) => if n == "." then none else some t
                else cs.flatMap expressions
  (source.flatMap (references required)).eraseDups.filter fun s =>
    !defs.any (fun d => d.1 == s)

structure Globals where
  winners : List (String × Defn)
  absolute : List Nat
  banks : List Relr.Dynamic.Region.Memory
  surveying : Bool := false
  overlayMembers : List String := []

def globals (j : Job) (cs : List Script.Command) : Globals :=
  ⟨(imports cs false).filterMap fun s =>
     (lookup j.source.input (key (s.toList.map Char.toNat))).map (s,·),j.absoluteIds,Script.configured cs,false,j.options.overlayMembers⟩

/-- The first overlay member enters its bank normally. Subsequent
members reuse the base and can only increase the peak cursor. -/
def Globals.spend (ctx : Globals) (e : Script.Env) (c : Script.Command) (a stop : Nat) :
    Option (List Region.Memory) := do
  if !ctx.overlayMembers.contains c.name then return ← Script.spend e c a stop
  let some m ← Script.selection e c | return e.banks
  let (n,err) := Region.place m.bank m.cur ⟨a,stop-a,true,true,e.lld⟩
  guard (!err && m.bank.origin ≤ a && a ≤ stop && stop ≤ m.bank.stop && n == max m.cur stop)
  return Region.assign e.banks m.name n

def Globals.start (ctx : Globals) (size : Nat) : Script.Env :=
  let fixed := ctx.winners.filter fun x => ctx.absolute.contains x.2.sectionId
  {Script.initial false ctx.banks with
    headers := size, later := some {}, declared := ctx.winners.map Prod.fst,
    symbols := fixed.map fun (s,d) => (s,d.value,none)}

def Globals.insert (ctx : Globals) (e : Script.Env) (p : Part) (addr : Nat) : Script.Env :=
  let here := ctx.winners.filter fun x => x.2.sectionId == p.block.id
  let extra := here.map fun (s,d) => (s,addr+d.value,e.body)
  {e with dot := addr+p.size, symbols := extra ++ e.symbols}

/-- During discovery only, omit unresolved labels and assertions.
A section address or change to dot must still be justified immediately.
The final walk evaluates every expression on the actual placement. -/
def Globals.put (ctx : Globals) (e : Script.Env) (n : String) (t : Script.Tree) : Option Script.Env :=
  (ScriptWords.assign e n t).orElse fun _ =>
    if ctx.surveying && n != "." then some e else none

def Globals.top (ctx : Globals) (e : Script.Env) (n : String) (t : Script.Tree) : Option Script.Env :=
  if ctx.surveying then (if n.isEmpty then some e else ctx.put e n t)
  else Script.top e n t

def Globals.test (ctx : Globals) (e : Script.Env) (t : Script.Tree) : Option Unit := do
  if ctx.surveying then return ()
  let v ← Script.eval e t
  guard (v.n != 0)

theorem Globals.moved {ctx : Globals} {e f : Script.Env} {n : String} {t : Script.Tree}
    (ok : ctx.put e n t = some f) (fit : e.dot < Place.bound) :
    e.dot ≤ f.dot ∧ f.dot < Place.bound := by
  cases step : ScriptWords.assign e n t with
  | some x =>
    simp [put,step] at ok
    exact ScriptWords.moved (ok ▸ step) fit
  | none =>
    by_cases skip : (ctx.surveying && n != ".") = true
    · simp [put,step,skip] at ok
      exact ok ▸ ⟨Nat.le_refl _,fit⟩
    · simp [put,step,skip] at ok

theorem winner {j cs n d} (ok : (n,d) ∈ (globals j cs).winners) :
    n ∈ imports cs false ∧ lookup j.source.input (key (n.toList.map Char.toNat)) = some d := by
  simp only [globals,List.mem_filterMap,Option.map_eq_some_iff,Prod.mk.injEq] at ok
  obtain ⟨_,mem,_,hit,rfl,rfl⟩ := ok
  exact ⟨mem,hit⟩

theorem placed_symbol {ctx : Globals} {n d} {p : Part} (e : Script.Env) (addr : Nat)
    (win : (n,d) ∈ ctx.winners) (id : d.sectionId = p.block.id) :
    (n,addr+d.value,e.body) ∈ (ctx.insert e p addr).symbols :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨win,by simpa using id⟩))

end LinkReference.Packing.ScriptLayout
