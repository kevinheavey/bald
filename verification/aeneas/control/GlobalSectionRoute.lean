import GlobalBranches

/-! Section values and record failures. The two fallible address
calculations precede the assignment. A record that cannot be built,
for example without a TLS segment, fails after it. -/
open Aeneas.Control Observe.Contract
namespace GlobalEffects
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Tests.bit (q : Tests) (place : String) := q.answer (.value ("move " ++ place))
def Tests.variant (q : Tests) (place : String) := q.answer (.variant place)

theorem stop : Delivers graph 195 (fun _ => []) := finish graph 195
theorem success : Delivers graph 49 (fun _ => [.success]) := emit 49 [Event.success] stop
theorem zero : Delivers graph 9 (fun _ => [.set .zero,.success]) := emit 9 [Event.set .zero,.success] stop
theorem error : Delivers graph 50 (fun _ => [.error]) := emit 50 [Event.error] stop

namespace Section

def record (q : Tests) : List Event :=
  if q.bit "_80" then if q.variant "_86" then [.success] else [.error]
  else [.success]

def assigned (q : Tests) : List Event := [.set .computed] ++ record q

def ordinary (q : Tests) : List Event :=
  [.read .section] ++ if q.variant "_48" then assigned q else [.error]

def frame (q : Tests) : List Event :=
  [.read .frame] ++ if q.variant "_37" then assigned q else [.error]

def expected (q : Tests) : List Event :=
  if q.bit "_29" then [.set .zero,.success]
  else if q.variant "_34" then frame q
  else ordinary q

private theorem write : Delivers graph 43 assigned :=
  after 43 [Event.set .computed] (.value "move _80") (choose 47 (.variant "_86") success error) success

theorem route : Delivers graph 8 expected := by
  have word : Delivers graph 33 ordinary :=
    emit 33 [Event.read .section] (choose 36 (.variant "_48") write error)
  have label : Delivers graph 13 frame :=
    emit 13 [Event.read .frame] (choose 16 (.variant "_37") write error)
  exact choose 8 (.value "move _29") zero (choose 11 (.variant "_34") label word)

end Section
end GlobalEffects
