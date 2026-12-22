import GlobalBranches

/-! Section values and record failures. The two fallible address
calculations precede the first assignment. A missing output section
or TLS error during record construction follows the assignment. -/
open Aeneas.Control Observe.Contract
namespace GlobalEffects
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Tests.bit (q : Tests) (place : String) := q.answer (.value ("move " ++ place))
def Tests.variant (q : Tests) (place : String) := q.answer (.variant place)

theorem stop : Delivers graph 612 (fun _ => []) := finish graph 612
theorem success : Delivers graph 611 (fun _ => [.success]) := emit 611 [Event.success] stop
theorem zero : Delivers graph 525 (fun _ => [.set .zero,.success]) := emit 525 [Event.set .zero,.success] stop
theorem error : Delivers graph 393 (fun _ => [.error]) := emit 393 [Event.error] stop

namespace Section

def tls (q : Tests) : List Event :=
  if q.answer (.value "copy _173") then
    if q.variant "_176" then [.success] else [.error]
  else [.success]

def output (q : Tests) : List Event :=
  if q.variant "_18" then
    if q.bit "_115" then [.success] -- dropped
    else if q.bit "_120" then tls q -- merge
    else if q.bit "_133" then if q.variant "_140" then tls q else [.error] -- frame
    else tls q
  else [.error]

def record (q : Tests) : List Event :=
  if q.bit "_96" then
    if q.bit "_100" then if q.variant "_101" then tls q else [.error] -- canonical IFUNC
    else if q.bit "_108" then tls q -- absolute
    else output q
  else [.success]

def assigned (q : Tests) : List Event :=
  [.set .computed] ++
    if q.bit "_82" then
      if q.variant "_85" then [.read .stub] ++ ([.set .stub] ++ record q) else record q
    else record q

def ordinary (q : Tests) : List Event :=
  [.read .section] ++ if q.variant "_53" then assigned q else [.error]

def frame (q : Tests) : List Event :=
  [.read .frame] ++ if q.variant "_42" then assigned q else [.error]

def expected (q : Tests) : List Event :=
  if q.bit "_32" then [.set .zero,.success]
  else if q.variant "_18" then if q.bit "_39" then frame q else ordinary q
  else ordinary q

private theorem tlsResult : Delivers graph 126 tls :=
  choose 126 (.value "copy _173") (choose 129 (.variant "_176") success error) success

private theorem outputResult : Delivers graph 77 output := by
  have unwinding := choose 93 (.variant "_140") tlsResult error
  have frameSec := choose 90 (.value "move _133") unwinding tlsResult
  have mergeSec := choose 82 (.value "move _120") tlsResult frameSec
  have dropped := choose 79 (.value "move _115") success mergeSec
  exact choose 77 (.variant "_18") dropped error

private theorem recorded : Delivers graph 55 record := by
  have canonical := choose 59 (.variant "_101") tlsResult error
  have absolute := choose 75 (.value "move _108") tlsResult outputResult
  have route := choose 56 (.value "move _100") canonical absolute
  exact choose 55 (.value "move _96") route success

private theorem write : Delivers graph 46 assigned := by
  have useStub := emit 50 [Event.read .stub] (emit 52 [Event.set .stub] recorded)
  have withSlot := choose 49 (.variant "_85") useStub recorded
  exact emit 46 [Event.set .computed] (choose 47 (.value "move _82") withSlot recorded)

theorem route : Delivers graph 9 expected := by
  have word : Delivers graph 36 ordinary :=
    emit 36 [Event.read .section] (choose 39 (.variant "_53") write error)
  have label : Delivers graph 15 frame :=
    emit 15 [Event.read .frame] (choose 18 (.variant "_42") write error)
  have placed := choose 13 (.value "move _39") label word
  have select := choose 11 (.variant "_18") placed word
  exact choose 9 (.value "move _32") zero select

end Section
end GlobalEffects
