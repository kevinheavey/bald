import DriverNativeInitFront
import DriverParseFrontRead
import DriverFrontRootReader

/-! Move the reached parser arguments into the reader extraction. On
this edge the two optional path payloads are absent and the directory
search is deferred. The three native fields have identical underlying
types even though the catalogs declare distinct Parse structures. -/
namespace LinkReference.Equivalence.DriverFrontRoot
open Aeneas Aeneas.Std Result
open DriverNativeArgv (Word Cut encode)
open DriverNativeInit (frontParser)
open DriverDriverEmulation (bfd)
open DriverCommandInit (Frame Reached parse_with_diagnostics_inner)
open DriverGnuDomain (argv)
open DriverParseFrontRead (line)
open bald_args_types.bald_args_pe_gnu (ParserDriver)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
variable {D R : Type}

/-- None marks an unsupported path or directory conversion. -/
def prepared {σ : Type} [bald_args.Foreign σ] (r : Reached D R) :
    Result (Option (bald_args.bald_args_plain.words.Before (σ := σ))) := do
  let (early,lld,gnu) ← DriverParseFront.flags (frontParser r.call.options.2.2)
  if early || r.call.options.1.isSome || r.call.scriptRemap.isSome then ok none
  else
    let native := r.call.native
    ok (some ⟨r.call.incremental,none,none,⟨native.active,native.tokens,native.consumed⟩,
      alloc.vec.Vec.new _,lld,gnu⟩)

def entry (strip : Bool) (word : Word) (diag : D) (banner : Option String) (rejected : R) :=
  DriverNativeArgv.link word (fun _ => none) diag ((argv strip names).map encode)
    bfd false banner rejected

variable {τ : Type} [bald_args_types.Foreign τ]

structure Launch (strip : Bool) (word : Word) (diag : D) (banner : Option String)
    (rejected : R) (c : Cut D R) (r : Reached D R) : Prop where
  link : entry strip word diag banner rejected = ok c
  cut : c = ⟨some bfd, DriverNativeArgv.line (DriverNativeSelector.pairDomain strip), false,
    none,true,["LDEMULATION"],⟨false,[],0⟩,diag,true,some false,some banner,some rejected⟩
  selected : DriverNativeSelector.select (entry strip word diag banner rejected) = ok (c,.Gnu,false,true)
  actual : ParserDriver.select c.program c.argv c.defaultPe c.emulation = ok .Gnu
  reads : c.reads = ["LDEMULATION"]
  linking : c.linking = true
  bannerSlot : c.banner = some banner
  reached : parse_with_diagnostics_inner
    (Frame.mk c.diagnostics (some "ld.bfd") none .inputs c.rejected c.defaultPe
      (argv strip names) DriverSelectedCall.plain (DriverNativeSelector.project .Gnu) none) = some r
  errors : r.call.errors = (diag,[])
  rejectSlot : r.call.rejected = some rejected
  input : r.call.input = (argv strip names,.options,some "ld.bfd")
  text : List.Forall₂ CommandWords.Text c.argv.val r.call.input.1
  slice : c.argv = line strip
  active : r.call.native.active = c.native.active
  tokens : r.call.native.tokens.val.map (fun t => (t.1.val,t.2.val)) = c.native.tokens
  consumed : r.call.native.consumed.val = c.native.consumed
  parser : frontParser r.call.options.2.2 = .Gnu
  flags : DriverParseFront.flags (frontParser r.call.options.2.2) = ok (false,false,true)
  pe : r.pe = false
  syntaxFlag : r.elfSyntax = false
  search : r.call.options.2.2.script_search = ok .ParsedDirectories
  lld : r.lld = false
  before : ∀ {σ : Type} [bald_args.Foreign σ],
    prepared (σ := σ) r = ok (some (DriverAfterOptions.before σ))

/-- Match the two NativeInit projections by the results of link,
selection and the call-site MIR, before reusing the slice. -/
theorem launch (strip : Bool) (word : Word) (diag : D) (banner : Option String) (rejected : R) :
    ∃ c r, Launch (τ := τ) strip word diag banner rejected c r := by
  obtain ⟨c,p,r,start,cut,picked,actual,chosen,_,_,hit,errors,options,native,active,tokens,
    consumed,remap,inc,slot,input,texts,_,_,pe,elf,driver,lld,_,_,_,search,_⟩ :=
    DriverNativeInit.linkInputs strip word diag banner rejected
  subst p
  rw [driver,lld] at picked
  obtain ⟨c',p',r',start',picked',hit',_,_,_,_,_,same,_,parser,flags⟩ :=
    DriverNativeInit.frontInputs strip word diag banner rejected
  have ce := CommandSteps.of_ok (start.symm.trans start')
  subst c'
  have ps := CommandSteps.of_ok (picked.symm.trans picked')
  have ep : ParserDriver.Gnu = p' := congrArg (fun v => v.2.1) ps
  subst p'
  have er := Option.some.inj (hit.symm.trans hit')
  subst r'
  rw [driver,lld] at flags
  refine ⟨c,r,start,cut,picked,actual,by rw [cut],by rw [cut],by rw [cut],hit,
    by rw [errors,cut],by rw [slot,cut],input,texts,same _ (DriverParseFrontRead.words strip),
    active,tokens,consumed,parser,flags,pe,elf,search,lld,?_⟩
  intro σ inst
  rw [prepared,flags,bind_ok]
  rw [options,remap,native,inc]
  rfl

#print axioms launch
end LinkReference.Equivalence.DriverFrontRoot
