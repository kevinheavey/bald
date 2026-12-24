-- Boolean contracts checked by the Aeneas projections in RestartGates.
namespace Relr.Dynamic.Restart.Source

/-- `named`: an archive member defines a name that an expression reads. -/
def direct (lld groups loads reads named externs providers forced split large : Bool) : Bool :=
  !lld && (groups || loads || reads || named || externs || providers || forced || split && large)

def compact (globs host lld report : Bool) : Bool :=
  globs || host || lld && report

def small (compact split forced conditional loads : Bool) : Bool :=
  compact || split || forced || conditional || loads

def depth (lld compact : Bool) : Bool :=
  lld && compact

def permission (compact ordered : Bool) : Bool :=
  compact && !ordered

def early (allowed watch conflict contest : Bool) : Bool :=
  allowed && if watch then conflict else contest

def lldReplay (lld conflict : Bool) : Bool :=
  lld && conflict

def gnuReplay (lld scan contest sorted : Bool) : Bool :=
  !lld && !scan && (contest || !sorted)

def reverseLoad (late back : Bool) : Bool :=
  late || back

def provider (other defined : Bool) : Bool :=
  other || defined

def finish (abort released : Bool) : Bool :=
  abort || !released

end Relr.Dynamic.Restart.Source
