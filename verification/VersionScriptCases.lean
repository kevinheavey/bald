import SystemLinkScan

/-! How GNU ld 2.42 and 2.44 and LLD 18 read some version scripts and dynamic lists. -/
namespace VersionScriptCases
open LinkReference.Dynamic SystemLink

private def refused (text : String) (lld : Bool := false) : Bool := (VersionScript.read text lld).toOption.isNone

-- A pattern can't be global in one node and local in another, but in both within one node.
#guard refused "V0 { local: *; }; V1 { global: *; };"
#guard refused "V0 { global: a; }; V1 { local: b; a; };"
#guard refused "V0 { local: \"ab\"; }; V1 { global: a\\b; };"
#guard refused "V0 { local: extern \"C\" { a; }; }; V1 { global: a; };"
#guard refused "V0 { local: extern \"C++\" { a; }; }; V1 { global: extern \"C++\" { \"a\"; }; };"
#guard !refused "V0 { global: a; local: a; b; };"
#guard !refused "V0 { local: a; }; V1 { local: a; };"
#guard !refused "V0 { local: \"a*\"; }; V1 { global: a*; };"
#guard !refused "V0 { local: \"a\\b\"; }; V1 { global: a\\b; };"
#guard !refused "V0 { local: a\\b*; }; V1 { global: ab*; };"
#guard !refused "V0 { local: extern \"C++\" { a; }; }; V1 { global: a; };"
#guard !refused "V0 { local: *; }; V1 { global: *; };" true

-- Brackets keep no word together.
#guard refused "{ global: [b c]; };"
#guard !refused "{ global: [b; c]; };"

/-- Which of `foo`, `foo@@V` and `foo@V` a list has. -/
private def among (text : String) (lld : Bool := false) (name : String := "foo") : List Bool :=
  match VersionScript.read text lld with
  | .error _ => []
  | .ok s => [name,name ++ "@@V",name ++ "@V"].map (listed {patterns := s.rules.map (·.pattern), lazy := lld})

#guard among "{ foo; };" == [true,true,false]
#guard among "{ fo?; };" == [true,false,false]
#guard among "{ f*; };" == [true,true,true]
#guard among "{ *V; };" == [false,true,true]
#guard among "{ foo; };" true == [true,true,false]
#guard among "{ f*; };" true == [true,false,true]

-- LLD reads quotes as names without wildcards only within `extern`.
#guard among "{ \"f*\"; };" == [false,false,false]
#guard among "{ \"f*\"; };" true == [true,false,true]
#guard among "{ extern \"C\" { \"f*\"; }; };" true == [false,false,false]
#guard among "{ extern \"C\" { f*; \"b\"; }; };" true == [true,false,true]

-- The version is no part of a C++ name.
#guard among "{ extern \"C++\" { \"f(int)\"; }; };" false "_Z1fi" == [true,false,false]
#guard among "{ extern \"C++\" { f*; }; };" false "_Z1fi" == [true,true,true]

end VersionScriptCases
