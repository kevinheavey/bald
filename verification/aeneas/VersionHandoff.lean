import ArgsNative

/-! Which frontend answers a link that Bald could not parse, and what becomes of the version banner. -/
open Aeneas Aeneas.Std Result bald_args_native bald_args_native.information
namespace VersionHandoff
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ] {T W N V : Type}

/-- WebAssembly is asked only if no frontend was requested and none or WebAssembly was detected. -/
def asked (link : LinkParse) : Bool := link.automatic && (link.frontend.isNone || link.frontend matches some .Wasm)

/-- The question says whether no format was detected. The native frontend answers unless WebAssembly does, and it
alone receives the banner. A frontend that is not asked is not run. -/
theorem reject_exact (wasm : core.ops.function.FnOnce W Bool (Option T)) (native : core.ops.function.FnOnce N (Option String) T)
    (link : LinkParse) (w : W) (n : N) :
    (asked link = false → LinkParse.reject wasm native link w n = native.call_once n link.version_banner) ∧
    (asked link = true → LinkParse.reject wasm native link w n = (do
      let answer ← wasm.call_once w link.frontend.isNone
      match answer with
      | some reply => ok reply
      | none => native.call_once n link.version_banner)) := by
  obtain ⟨rejected,frontend,banner,automatic⟩ := link
  unfold LinkParse.reject asked
  constructor <;> intro h
  · cases automatic <;> rcases frontend with _ | f <;> try cases f
    all_goals first
      | simp at h; done
      | simp
  · cases automatic <;> rcases frontend with _ | f <;> try cases f
    all_goals first
      | simp at h; done
      | (simp only [uncurry,Option.isNone_none,Option.isNone_some,core.option.Option.is_none,bind_ok,ite_true]
         congr 1; funext r; cases r <;> rfl)

/-- With a slot for the banner, a version request that lets the link go on fills it, and one that ends the link
returns the text instead. No other request asks for the text. -/
theorem settle_exact (version : core.ops.function.FnOnce V Unit String) (v : V) (slot : Option String) :
    settle version .Silent v (some slot) = ok (.Continue (),some slot) ∧
    settle version .Stop v (some slot) = (do let text ← version.call_once v (); ok (.Break text,some slot)) ∧
    settle version .Continue v (some slot) = (do let text ← version.call_once v (); ok (.Continue (),some (some text))) := by
  refine ⟨?_,?_,?_⟩ <;> simp [settle,keep]

/-- After a bad address both version options leave a banner. -/
theorem asks_version_exact (short : Bool) (deferred : Option bald_args_state.PrintRequest) :
    asks_version short deferred = ok (short || deferred matches some .Version) := by
  unfold asks_version
  cases short <;> rcases deferred with _ | d <;> try cases d
  all_goals rfl

end VersionHandoff

open VersionHandoff
#print axioms reject_exact
#print axioms settle_exact
#print axioms asks_version_exact
