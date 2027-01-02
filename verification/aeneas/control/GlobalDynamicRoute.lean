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
  if q.bit "_149" then
    if q.bit "_154" then
      if q.bit "_156" then [.redirect,.recur] else [.set .zero,.success]
    else [.set .zero,.success]
  else [.set .zero,.success]

def active (q : Tests) : List Event :=
  if q.bit "_143" then [.set .zero,.success] else retry q

def expected (q : Tests) : List Event :=
  if q.bit "_130" then [.set .zero,.success]
  else if q.bit "_135" then if q.bit "_136" then [.set .zero,.success] else active q
  else active q

theorem route : Delivers graph 142 expected := by
  have clear : Delivers graph 167 (fun _ => [.set .zero,.success]) :=
    either 167 [Event.set .zero] (.value "move _164") success
  have redirect := emit 162 [Event.redirect,.recur] stop
  have info := choose 161 (.value "move _156") redirect clear
  have arch := choose 159 (.value "move _154") info clear
  have named : Delivers graph 157 retry := choose 157 (.value "move _149") arch clear
  have missing : Delivers graph 153 active := choose 153 (.value "move _143") zero named
  have inactive := choose 147 (.value "move _136") zero missing
  have lld := choose 144 (.value "move _135") inactive missing
  exact choose 142 (.value "move _130") zero lld

end Weak
namespace Dynamic

def active (_ : Tests) : List Event := [.set .zero,.read .dynamic,.set .dynamic,.success]

def expected (q : Tests) : List Event :=
  if q.bit "_180" then if q.bit "_184" then [.set .zero,.success] else active q
  else active q

theorem route : Delivers graph 178 expected := by
  have value := either 186 [Event.set .dynamic] (.value "move _197") success
  have assign : Delivers graph 184 active :=
    emit 184 [Event.set .zero] (emit 185 [Event.read .dynamic] value)
  exact choose 178 (.value "move _180") (choose 180 (.value "move _184") zero assign) assign

end Dynamic
end GlobalEffects
