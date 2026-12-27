import DriverFinishParse
import CommandCases

/-! Exercise the extracted finish on a real default state. Fail if any
unexpected format, environment read or LLD setup is reached. The check
callback inspects all four inputs and writes an observable rejection. -/
namespace LinkReference.Equivalence.DriverFinishParse.Controls
open Aeneas Aeneas.Std Result bald_args

private abbrev R := Steps Nat Bool String

private def calls (reject : Bool) : bald_args_finish.Rest (σ := Unit) R where
  thumb _ _ := fail .panic
  formats _ _ := fail .panic
  lld _ _ := fail .panic
  startup _ _ := fail .panic
  bare_metal _ _ := fail .panic
  scripts _ _ := fail .panic
  arrange _ _ := fail .panic
  output_format _ _ := fail .panic
  script_entry _ _ := fail .panic
  fragment _ _ := fail .panic
  safe_thunks _ _ := fail .panic
  mode_error _ _ _ := fail .panic
  check r _ :=
    match r.driver,r.diagnostics,r.incremental,r.rejected with
    | .Gnu,7,true,some none =>
      if reject then ok (.Err default,{r with rejected := some (some "rejected")})
      else ok (.Ok (),r)
    | _,_,_,_ => fail .panic
  check_words r _ := ok (.Ok (),r)
  check_pages r _ := ok (.Ok (),r)
  check_bundle r _ := ok (.Ok (),r)
  check_inputs r _ := ok (.Ok (),r)
  check_link r _ := ok (.Ok (),r)
  style_error _ _ := fail .panic
  incremental r _ := ok (none,r)
  address r _ := ok (false,r)
  replaces r _ := ok (true,r)
  position r _ := ok (⟨0#usize,false,false,false,false,false⟩,r)
  warnings r _ _ v w m := ok (.Ok (),r,v,w,m)
  definitions r o _ := ok (r,o)
  static_inputs r v := ok (v,r)
  version_script _ _ _ := fail .panic
  default_version _ _ _ _ := fail .panic
  input_paths r i _ _ _ := ok (i,r)
  outputs r o _ _ _ _ := ok ((o,⟨none,none⟩),r)
  map_file r m _ := ok (m,r)
  pe r p _ _ _ _ := ok (.Ok (),r,p)
  out_implib r _ := ok (none,r)

private def test (reject : Bool) (driver : Driver) : Bool :=
  match (do
    let s ← bald_args_state.ParseState.Insts.CoreDefaultDefault.default (σ := Unit)
    parse_selected (calls reject) (fun _ => false) (fun _ => fail .panic)
      (fun _ => fail .panic) 7 {s with common.print_version := true, macho.print_search_dirs := true}
      driver true (some none) (some "GNU")).match with
  | .ok (.Ok (.Continue a),r,none) =>
    !reject && (a.driver matches .Gnu) && a.common.version_banner == some "GNU" &&
      !a.macho.print_search_dirs && !a.elf.linking.ld_lld && r.rejected == some none
  | .ok (.Err _,r,some banner) =>
    reject && banner == "GNU" && r.rejected == some (some "rejected")
  | _ => false

#guard test false .Gnu
#guard test true .Gnu
#guard !test false .Ld

end LinkReference.Equivalence.DriverFinishParse.Controls
