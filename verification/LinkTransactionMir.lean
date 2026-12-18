-- Normal-return specification checked against the Aeneas control projection.
namespace LinkTransaction

inductive Event where
  | abandon | absent | accepted | backendError | badFields | changed | check
  | checksum | clear | codeRoot | cold | collect | commit | complete
  | crashPoint | dependencies | dependency | dependencyError | dependencyOk | displaced | done
  | earlyError | err | existing | failed | failure | fast | fields
  | finish | goodFields | hasRoot | identity | install | invalid | item
  | known | linked | loaded | mark | noRoot | notify | occupied
  | ok | openCache | other | prepareIfOpen | present | publish | queueRetraction
  | ready | record | refused | regular | remove | removeOutput | removeReverse
  | removeWorking | renameIfNeeded | renameKey | repairs | report | reports | restage
  | restore | restoreReverse | restored | retain | retract | retractReverse | rollback
  | same | save | saveRetractions | seal | settle | staged | stat
  | statFailed | strictKey | success | swap | takeRecords | test | times
  | touch | unchanged | unknown | unstage | validate | visible | withdraw
  | write | writeBoth | writeMarker
  deriving DecidableEq, Repr

abbrev Trace := List Event

namespace Mir

def keys : List (Nat × Nat) := [(112, 0), (32, 0)]

def ranges : List (Nat × Nat) := [(120, 80), (128, 16)]

def runtime : List Trace :=
  [[.backendError, .rollback, .abandon, .failure],
   [.earlyError],
   [.linked, .complete, .err, .refused, .rollback, .abandon, .failure],
   [.linked, .complete, .ok, .commit, .accepted, .finish, .success],
   [.linked, .complete, .ok, .commit, .refused, .rollback, .abandon, .failure],
   [.linked, .dependencies, .complete, .err, .refused, .rollback, .abandon, .failure],
   [.linked, .dependencies, .complete, .ok, .commit, .accepted, .finish, .success],
   [.linked, .dependencies, .complete, .ok, .commit, .refused, .rollback, .abandon, .failure]]

def complete : List Trace :=
  [[.validate, .failure],
   [.validate, .reports, .dependency, .dependencyError, .failure],
   [.validate, .reports, .dependency, .dependencyOk, .failure],
   [.validate, .reports, .dependency, .dependencyOk, .publish, .err, .failure],
   [.validate, .reports, .dependency, .dependencyOk, .publish, .ok, .failure],
   [.validate, .reports, .dependency, .dependencyOk, .publish, .ok, .notify, .failure],
   [.validate, .reports, .dependency, .dependencyOk, .publish, .ok, .notify, .success],
   [.validate, .reports, .dependency, .dependencyOk, .publish, .ok, .success],
   [.validate, .reports, .failure],
   [.validate, .reports, .publish, .err, .failure],
   [.validate, .reports, .publish, .ok, .failure],
   [.validate, .reports, .publish, .ok, .notify, .failure],
   [.validate, .reports, .publish, .ok, .notify, .success],
   [.validate, .reports, .publish, .ok, .success]]

def commit : List Trace :=
  [[.publish, .err, .retain, .failure],
   [.publish, .ok, .clear, .success]]

def publish : List Trace :=
  [[.failure],
   [.install, .err, .failure],
   [.install, .ok, .saveRetractions, .success],
   [.install, .ok, .success]]

def rename : List Trace :=
  [[.done, .takeRecords, .success],
   [.item],
   [.item, .failure],
   [.item, .swap, .unstage, .err, .restage, .failure],
   [.item, .swap, .unstage, .ok, .absent],
   [.item, .swap, .unstage, .ok, .displaced, .save]]

def record : List Trace :=
  [[.record, .queueRetraction]]

def retract : List Trace :=
  [[.retract]]

def rollbackItem : List Trace :=
  [[.remove, .err, .report],
   [.remove, .ok]]

def rollback : List Trace :=
  [[.rollback, .err, .report],
   [.rollback, .ok]]

def phases : List Trace :=
  [[.clear, .retractReverse, .removeReverse, .restoreReverse, .failure],
   [.clear, .retractReverse, .removeReverse, .restoreReverse, .success]]

def remove : List Trace :=
  [[.staged, .removeWorking],
   [.visible, .identity],
   [.visible, .identity, .other],
   [.visible, .identity, .same, .other],
   [.visible, .identity, .same, .regular, .removeOutput]]

def restore : List Trace :=
  [[.known, .other],
   [.known, .same, .occupied],
   [.known, .same, .statFailed, .restore],
   [.unknown]]

def nullCommit : List Trace :=
  [[.openCache, .prepareIfOpen, .mark, .success],
   [.openCache, .prepareIfOpen, .success],
   [.openCache, .prepareIfOpen, .touch, .err, .failure],
   [.openCache, .prepareIfOpen, .touch, .ok, .failed, .mark, .success],
   [.openCache, .prepareIfOpen, .touch, .ok, .failed, .success],
   [.openCache, .prepareIfOpen, .touch, .ok, .ready, .publish, .mark, .success],
   [.openCache, .prepareIfOpen, .touch, .ok, .ready, .publish, .success]]

def prepareNull : List Trace :=
  [[.repairs, .invalid, .test],
   [.repairs, .renameIfNeeded, .changed, .checksum, .test],
   [.repairs, .renameIfNeeded, .invalid, .test],
   [.repairs, .renameIfNeeded, .unchanged, .test]]

def publishNull : List Trace :=
  [[.existing, .stat],
   [.existing, .stat, .times, .write],
   [.restored, .identity],
   [.restored, .identity, .writeMarker, .write]]

def patch : List Trace :=
  [[.mark],
   [.mark, .openCache, .prepareIfOpen, .failed],
   [.mark, .openCache, .prepareIfOpen, .ready, .settle, .seal]]

def prepare : List Trace :=
  [[.hasRoot, .withdraw, .err, .failed],
   [.hasRoot, .withdraw, .ok, .repairs, .fields, .invalid, .badFields, .failed],
   [.hasRoot, .withdraw, .ok, .repairs, .fields, .renameIfNeeded, .checksum, .codeRoot, .badFields, .failed],
   [.hasRoot, .withdraw, .ok, .repairs, .fields, .renameIfNeeded, .checksum, .codeRoot, .goodFields, .ready],
   [.hasRoot, .withdraw, .ok, .repairs, .fields, .renameIfNeeded, .checksum, .invalid, .badFields, .failed],
   [.hasRoot, .withdraw, .ok, .repairs, .fields, .renameIfNeeded, .invalid, .badFields, .failed],
   [.hasRoot, .withdraw, .ok, .repairs, .invalid, .badFields, .failed],
   [.noRoot, .repairs, .fields, .invalid, .badFields, .failed],
   [.noRoot, .repairs, .fields, .renameIfNeeded, .checksum, .codeRoot, .badFields, .failed],
   [.noRoot, .repairs, .fields, .renameIfNeeded, .checksum, .codeRoot, .goodFields, .ready],
   [.noRoot, .repairs, .fields, .renameIfNeeded, .checksum, .invalid, .badFields, .failed],
   [.noRoot, .repairs, .fields, .renameIfNeeded, .invalid, .badFields, .failed],
   [.noRoot, .repairs, .invalid, .badFields, .failed]]

def sealPatch : List Trace :=
  [[.identity, .absent, .failed],
   [.identity, .present, .writeMarker]]

def marker : List Trace :=
  [[.crashPoint, .identity, .write]]

def abandon : List Trace :=
  [[.check, .cold],
   [.check, .fast, .withdraw]]

def disown : List Trace :=
  [[.absent],
   [.loaded, .openCache, .err],
   [.loaded, .openCache, .ok, .renameKey, .strictKey, .writeBoth, .collect]]

end Mir
end LinkTransaction
