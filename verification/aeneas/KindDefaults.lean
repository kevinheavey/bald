import KindEnd

/-! Use the extracted Rust defaults after any sequence of output
switches. Only the final PIE setting and a nonempty entry can create
conflicts here, even when both sticky flags have been applied. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link
namespace Wasm.Kind.Link

def options (e : Option Str) (c : Bool) (g : Option Bool) : LinkOptions :=
  ⟨.None,c,false,e,g,false,false,false,false⟩

def defined : table.Configured := .Ready (.Defined false false)

theorem settings (e : Option Str) (c : Bool) (g : Option Bool) :
    defaults e c g = ok (options e c g,defined) := by
  simp [defaults,options,defined,link.LinkOptions.Insts.CoreDefaultDefault.default,
    link.Strip.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default,table.Policy.Insts.CoreDefaultDefault.default]

def invalidEntry (q : Requests) (e : Option Str) :=
  (q.pie && (q.relocatable || q.shared)) || (q.relocatable && names e)

theorem defaultReasons (q : Requests) (e : Option Str) :
    (conditions (options e false none) q (ambiguous defined)).any id = invalidEntry q e := by
  rw [active]
  simp [options,defined,ambiguous,reject,badKind,badBase,badPartial,compression,
    invalidEntry,gc,Bool.and_or_distrib_left]

theorem withEntry (xs : List Flag) (e : Option Str) (text : valid e) :
    let q := state xs empty
    let o := options e false none
    defaults e false none = ok (o,defined) ∧
    ((invalidEntry q e = true ∧ ∃ err, process xs o defined = ok (.Err err)) ∨
     (invalidEntry q e = false ∧ ∃ v, process xs o defined = ok (.Ok v) ∧
       Chosen (entry q) e v.entry ∧ flags (.Ok v.kind) = q)) := by
  intro q o
  refine ⟨settings _ _ _,?_⟩
  rw [process,start,bind_ok,history,bind_ok,← defaultReasons]
  rcases judgment o q defined text with ⟨h,v,eq,s⟩ | ⟨h,err,eq,_⟩
  · exact .inr ⟨h,v,eq,s.2.2.2.1,s.1⟩
  · exact .inl ⟨h,err,eq⟩

#print axioms settings
#print axioms defaultReasons
#print axioms withEntry
end Wasm.Kind.Link
