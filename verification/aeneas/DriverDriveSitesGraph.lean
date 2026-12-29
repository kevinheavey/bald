import DriverDriveSitesFlow
import Control_bald_elf_driver

namespace LinkReference.Equivalence.DriverDriveSites
open Aeneas.Control Control_bald_elf_driver

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

inductive Op where
  | warm | expand | scripts | implied | enter | forward | invoke
  | load | finish | mapError | residual | cleanup | original | locate
  deriving DecidableEq, Repr

open Op Flow

/-- Nonincremental, below the deferral threshold at both reads,
and no post-expansion replacement pool. -/
def full (p : Program) : Flow Op :=
  lower p [(26,warm),(32,expand),(61,scripts),(68,implied),(100,enter),
    (161,residual),(146,residual),(130,residual),(112,residual),(150,cleanup)]
    [(3,flag false),(24,flag false),(37,flag false),(74,.other)] 96 0

def handoff := lower fn_fullExpanded [(2,forward)] [] 8 0

/-- Overlap disabled, new vector empty, resulting slice empty. -/
def expanded := lower fn_expanded [(35,invoke)]
  [(3,flag false),(28,flag true),(34,flag true)] 64 0

def runBody (p : Program) := lower p
  [(0,load),(5,finish),(6,mapError),(15,residual)] [] 32 0

def callback := lower fn_mapError [(0,locate)] [] 6 0

def ordinaryError := lower fn_locate [(98,original)] [(6,.other)] 16 0

def failed : Flow Op := emit residual (emit cleanup ret)

theorem outer : full fn_full =
    emit warm (branch (emit expand (branch (emit scripts (branch
      (emit implied (branch (emit enter ret) failed)) failed)) failed)) (emit residual ret)) := by
  decide +kernel

theorem passAlong : handoff = emit forward ret := by decide +kernel
theorem serial : expanded = emit invoke ret := by decide +kernel
theorem inner : runBody fn_expandedRun =
    emit load (branch (emit finish (emit mapError ret)) (emit residual ret)) := by decide +kernel
theorem onError : callback = emit locate ret := by decide +kernel
theorem unquoted : ordinaryError = emit original ret := by decide +kernel

#print axioms outer
#print axioms passAlong
#print axioms serial
#print axioms inner
#print axioms onError
#print axioms unquoted
end LinkReference.Equivalence.DriverDriveSites
