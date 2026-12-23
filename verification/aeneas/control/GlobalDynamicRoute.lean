import GlobalSectionRoute

/-! Weak and dynamic definitions. An AArch64 weak _DYNAMIC retry
hands the result to the recursive invocation. A dynamic definition
always writes zero before any PLT or copy override. -/
open Aeneas.Control Observe.Contract
namespace GlobalEffects
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem clear : Delivers graph 618 (fun _ => [.set .zero,.success]) := emit 618 [Event.set .zero] success

namespace Weak

def retry (q : Tests) : List Event :=
  if q.bit "_283" then
    if q.bit "_288" then
      if q.bit "_290" then [.redirect,.recur] else [.set .zero,.success]
    else [.set .zero,.success]
  else [.set .zero,.success]

def active (q : Tests) : List Event :=
  if q.bit "_277" then [.set .zero,.success] else retry q

def expected (q : Tests) : List Event :=
  if q.bit "_264" then [.set .zero,.success]
  else if q.bit "_269" then if q.bit "_270" then [.set .zero,.success] else active q
  else active q

theorem route : Delivers graph 425 expected := by
  have redirect := emit 445 [Event.redirect,.recur] stop
  have info := choose 444 (.value "move _290") redirect clear
  have arch := choose 442 (.value "move _288") info clear
  have named : Delivers graph 440 retry := choose 440 (.value "move _283") arch clear
  have missing : Delivers graph 436 active := choose 436 (.value "move _277") zero named
  have inactive := choose 430 (.value "move _270") zero missing
  have lld := choose 427 (.value "move _269") inactive missing
  exact choose 425 (.value "move _264") zero lld

end Weak
namespace Dynamic

def nonPie (q : Tests) : List Event :=
  if q.bit "_472" then [.set .plt,.success] else [.success]

def arch (q : Tests) : List Event :=
  if q.bit "_464" then [.set .plt,.success] -- x86-64
  else if q.bit "_467" then nonPie q -- i386
  else if q.bit "_470" then nonPie q -- AArch64
  else [.success]

def plt (q : Tests) : List Event :=
  if q.bit "_461" then [.set .plt,.success] -- canonical
  else if q.bit "_462" then [.success] -- LLD
  else if q.bit "_463" then [.success] -- shared
  else arch q

def withInfo (q : Tests) : List Event :=
  [.read .plt] ++
    if q.variant "_449" then plt q
    else if q.variant "_486" then [.set .copy,.success]
    else [.success]

def active (q : Tests) : List Event :=
  [.set .zero] ++ if q.variant "(*_424)" then withInfo q else [.success]

def expected (q : Tests) : List Event :=
  if q.bit "_406" then if q.bit "_410" then [.set .zero,.success] else active q
  else active q

private theorem write : Delivers graph 561 plt := by
  have assign := emit 585 [Event.set .plt] success
  have pie : Delivers graph 573 nonPie := choose 573 (.value "move _472") assign success
  have arm := choose 571 (.value "move _470") pie success
  have intel := choose 568 (.value "move _467") pie arm
  have selected : Delivers graph 565 arch := choose 565 (.value "move _464") assign intel
  have shared := choose 563 (.value "move _463") success selected
  have lld := choose 562 (.value "move _462") success shared
  exact choose 561 (.value "move _461") assign lld

theorem route : Delivers graph 526 expected := by
  have copy := choose 592 (.variant "_486") (emit 594 [Event.set .copy] success) success
  have address := choose 556 (.variant "_449") write copy
  have available : Delivers graph 555 withInfo := emit 555 [Event.read .plt] address
  have assign : Delivers graph 533 active :=
    after 533 [Event.set .zero] (.variant "(*_424)") available success
  have discarded := choose 528 (.value "move _410") zero assign
  exact choose 526 (.value "move _406") discarded assign

end Dynamic
end GlobalEffects
