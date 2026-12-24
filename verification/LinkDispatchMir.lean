-- Normal-return specification checked against the Aeneas control projection.
namespace LinkDispatch

inductive Event where
  | andThen | bootstrap | cached | classify | commitNull | commitPatch | complete
  | completed | decline | discard | err | expand | expanded | failure
  | fast | finish | full | hasLazy | hasReplace | implied | inner
  | lazy | locate | mapDirty | mapFile | missing | mode | noLazy | noMap
  | noReplace | none | nullLink | ok | other | patch | patchLink
  | precreated | prepare | propagate | publish | publishOnOk | recover | replace
  | replay | requireMap | scripts | singleStage | some | success | twoStage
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

/-- `locate` names the script in an error of the last step. It keeps a success as it is. -/
def expanded : List Trace :=
  [[.prepare, .err, .failure],
   [.prepare, .ok, .finish, .locate]]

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

namespace Overlap

/-- How the ELF driver schedules deferred debug decompression relative
to the ordinary prepare/finish path. The worker may run concurrently. -/
inductive Step where
  | enabled | disabled | clear | next | obj | other | compressed | plain
  | collect | endInputs | empty | nonempty | arena | inspect
  | run | scoped | spawn | iter | limit | forEach | decode
  | ok | err | validate | overrideError | propagate
  deriving DecidableEq, Repr

abbrev Row := List Step

def start : List Row :=
  [[.enabled, .clear, .next], [.disabled, .endInputs]]

def input : List Row :=
  [[.next, .endInputs], [.next, .other], [.next, .obj, .plain],
   [.next, .obj, .compressed, .collect]]

def allocate : List Row :=
  [[.empty, .inspect], [.nonempty, .arena, .inspect]]

def route : List Row :=
  [[.empty, .run],
   [.nonempty, .scoped, .ok, .propagate],
   [.nonempty, .scoped, .err, .validate, .ok, .propagate],
   [.nonempty, .scoped, .err, .validate, .err, .overrideError]]

def scope : List Row := [[.spawn, .run]]
def worker : List Row := [[.iter, .limit, .forEach]]
def decode : List Row := [[.decode]]

end Overlap

end LinkDispatch
