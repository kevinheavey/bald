-- Normal-return specification checked against the Aeneas control projection.
namespace LinkDispatch

inductive Event where
  | andThen | bootstrap | cached | classify | commitNull | commitPatch | complete
  | completed | decline | discard | err | expand | expanded | failure
  | fast | finish | full | hasLazy | hasReplace | implied | inner
  | lazy | mapDirty | mapFile | missing | mode | noLazy | noMap
  | noReplace | none | nullLink | ok | other | patch | patchLink
  | precreated | prepare | propagate | publish | publishOnOk | recover | replace
  | replay | requireMap | scripts | singleStage | some | success | twoStage
  | direct | overlap | spawn | invoke | debugScope | validateDebug
  deriving DecidableEq, Repr

abbrev Trace := List Event

namespace Mir

def bootstrap : List Trace :=
  [[.failure],
   [.fast, .none, .expand, .failure],
   [.fast, .none, .expand, .scripts, .failure],
   [.fast, .none, .expand, .scripts, .implied, .expanded],
   [.fast, .none, .expand, .scripts, .implied, .failure],
   [.fast, .none, .failure],
   [.fast, .some, .propagate]]

def complete : List Trace :=
  [[.hasLazy, .lazy, .err, .discard, .recover, .decline],
   [.hasLazy, .lazy, .ok, .success],
   [.noLazy, .hasReplace, .replace, .err, .mode, .none, .recover, .decline],
   [.noLazy, .hasReplace, .replace, .err, .mode, .some, .andThen, .propagate],
   [.noLazy, .hasReplace, .replace, .ok, .success],
   [.noLazy, .noReplace, .mode, .none, .recover, .decline],
   [.noLazy, .noReplace, .mode, .some, .andThen, .propagate]]

def completed : List Trace :=
  [[.expand, .failure],
   [.expand, .scripts, .failure],
   [.expand, .scripts, .implied, .expanded],
   [.expand, .scripts, .implied, .failure],
   [.failure]]

def expandedEntry : List Trace :=
  [[.direct, .invoke],
   [.overlap, .debugScope, .ok, .propagate],
   [.overlap, .debugScope, .err, .validateDebug, .ok, .propagate],
   [.overlap, .debugScope, .err, .validateDebug, .err, .failure]]

def expandedScope : List Trace := [[.spawn, .invoke]]

def expanded : List Trace :=
  [[.prepare, .err, .failure],
   [.prepare, .ok, .finish]]

def fast : List Trace :=
  [[.cached, .complete]]

def full : List Trace :=
  [[.expand, .failure],
   [.expand, .scripts, .failure],
   [.expand, .scripts, .implied, .expanded],
   [.expand, .scripts, .implied, .failure],
   [.failure]]

def inner : List Trace :=
  [[.bootstrap, .twoStage],
   [.fast, .none, .completed],
   [.fast, .none, .failure],
   [.fast, .none, .singleStage],
   [.fast, .some, .propagate],
   [.precreated, .twoStage]]

def mode : List Trace :=
  [[.full, .decline],
   [.nullLink, .commitNull, .err, .missing, .decline],
   [.nullLink, .commitNull, .err, .other, .failure],
   [.nullLink, .commitNull, .ok, .success],
   [.patchLink, .patch, .publishOnOk, .discard, .err, .decline],
   [.patchLink, .patch, .publishOnOk, .ok, .commitPatch, .success]]

def outer : List Trace :=
  [[.inner, .classify, .propagate]]

def post : List Trace :=
  [[.mapFile, .requireMap, .err, .failure],
   [.mapFile, .requireMap, .ok, .replay, .err, .failure],
   [.mapFile, .requireMap, .ok, .replay, .ok, .success],
   [.noMap, .success]]

def precreated : List Trace :=
  [[.failure],
   [.fast, .none, .expand, .failure],
   [.fast, .none, .expand, .scripts, .failure],
   [.fast, .none, .expand, .scripts, .implied, .expanded],
   [.fast, .none, .expand, .scripts, .implied, .failure],
   [.fast, .none, .failure],
   [.fast, .some, .propagate]]

def publish : List Trace :=
  [[.publish, .mapDirty]]

end Mir
end LinkDispatch
