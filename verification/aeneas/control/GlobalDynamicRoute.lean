import GlobalSectionRoute

/-! Weak and dynamic definitions. An AArch64 weak _DYNAMIC retry
hands the result to the recursive invocation. A dynamic definition
writes zero, and then what dynamic_value returns. -/
open Aeneas.Control Observe.Contract
namespace GlobalEffects
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Weak

def retry (q : Tests) : List Event :=
  if q.bit "_148" then
    if q.bit "_153" then
      if q.bit "_155" then [.redirect,.recur] else [.set .zero,.success]
    else [.set .zero,.success]
  else [.set .zero,.success]

def active (q : Tests) : List Event :=
  if q.bit "_142" then [.set .zero,.success] else retry q

def expected (q : Tests) : List Event :=
  if q.bit "_129" then [.set .zero,.success]
  else if q.bit "_134" then if q.bit "_135" then [.set .zero,.success] else active q
  else active q

theorem route : Delivers graph 142 expected := by
  have clear : Delivers graph 167 (fun _ => [.set .zero,.success]) :=
    either 167 [Event.set .zero] (.value "move _163") success
  have redirect := emit 162 [Event.redirect,.recur] stop
  have info := choose 161 (.value "move _155") redirect clear
  have arch := choose 159 (.value "move _153") info clear
  have named : Delivers graph 157 retry := choose 157 (.value "move _148") arch clear
  have missing : Delivers graph 153 active := choose 153 (.value "move _142") zero named
  have inactive := choose 147 (.value "move _135") zero missing
  have lld := choose 144 (.value "move _134") inactive missing
  exact choose 142 (.value "move _129") zero lld

end Weak
namespace Dynamic

def active (_ : Tests) : List Event := [.set .zero,.read .dynamic,.set .dynamic,.success]

def expected (q : Tests) : List Event :=
  if q.bit "_179" then if q.bit "_183" then [.set .zero,.success] else active q
  else active q

theorem route : Delivers graph 178 expected := by
  have value := either 186 [Event.set .dynamic] (.value "move _196") success
  have assign : Delivers graph 184 active :=
    emit 184 [Event.set .zero] (emit 185 [Event.read .dynamic] value)
  exact choose 178 (.value "move _179") (choose 180 (.value "move _183") zero assign) assign

end Dynamic
end GlobalEffects
