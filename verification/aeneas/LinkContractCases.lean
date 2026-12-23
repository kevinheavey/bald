import ArgsParseA

/-! Short ELF command lines through the shipped parser steps. -/
open Aeneas Aeneas.Std Result
open bald_args_parse_a bald_args_output_mode bald_args_unresolved bald_args_state bald_args_plain
namespace LinkContractCases

instance : Foreign Unit where
  type0 := Unit
  type1 := Unit

def noWords : core.iter.traits.iterator.Iterator Unit Str := { next := fun _ => ok (none,()) }

def value {α β : Type} (f : α → β) (r : Result α) : Option β :=
  match r.match with
  | .ok x => some (f x)
  | _ => none

def settings : link_mode.Settings := ⟨false,false,false,false,false,false,false⟩

/-- Whether `-static` or its kin came first, archives are preferred, and `-shared` ever came. -/
def modes (lld : Bool) (words : List Str) : Option (Bool × Bool × Bool) := value id do
  let mode ← OutputMode.new lld
  let (mode,settings) ← words.foldlM (init := (mode,settings)) fun (mode,settings) word => do
    let (route,mode,_) ← link_mode.route noWords mode word () false false false
    match route with
    | some (.Switch request (.Ok _)) => do
      let (_,mode,settings) ← link_mode.settle mode settings ⟨false,false,true⟩ request
      ok (mode,settings)
    | _ => fail .panic
  let seen ← OutputMode.saw_shared mode
  ok (settings.static_mode,settings.link_static,seen)

def PartialArchives := modes false [toStr "-r"]
def SharedHistory := modes false [toStr "-shared",toStr "-no-pie",toStr "-r"]
def LeadingArchive := modes true [toStr "-Bstatic"]

def state (search : Bool) : InputState :=
  ⟨(),.new _,.new _,false,false,false,search,false,⟨.Gnu 0#u32,0#u32,⟨.Outside,none,false,none⟩,none⟩,false,none⟩

def ScopeSearch := value id do
  let stack ← (state false).push_state (.new _)
  let (_,input,_) ← (state true).pop_state stack
  ok input.link_static

def PartialOverride := value (fun s => s.val.map (·.link_static)) do
  let input ← (state false).push ()
  bald_args_common.finish_library_search input.inputs.deref true

/-- The policy after one diagnostic option: keep output, fatal, quiet, and whether fatal warnings start to count. -/
def option (lld fatal : Bool) (word : Str) := value (fun (e,p,f,q) => e.map fun e : unresolved_action.Effects =>
    (p.keep_output,f,q,e.begin_fatal)) <|
  unresolved_action.settle ⟨.Error,false⟩ fatal false ⟨lld,false,false,false⟩ word

def QuietKeeps := option false true (toStr "-w")
def BeginFatal := option false true (toStr "--fatal-warnings")
def RetentionAlias := option true false (toStr "--noinhibit_exec")

def ForcedWarning := value (fun a => a matches .Warn) do
  let action ← DiagnosticPolicy.action ⟨.Error,true⟩ true
  action.diagnostic true
def ForcedOutput := value id (bald_args_diagnostics.warnings_block_output true 1#u64 true)

def DylibPie := value (fun r => r matches .Ok .Shared) (OutputMode.resolve (.Lld ⟨true,true,false⟩) true)
def MachoPartial := value id do
  let mode ← OutputMode.set_macho_output (.Gnu (.Relocatable false)) true
  mode.relocatable

end LinkContractCases
