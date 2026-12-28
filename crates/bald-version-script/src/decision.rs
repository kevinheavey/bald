// Decisions after lookup. Keep the probes separate: most names never
// need a wildcard walk, and a global match can avoid the local walk.
// After ranking exact owners by (named in LLD, index, local).
// An unknown @version bypasses wildcards but can match a full literal.
pub enum Exact {
    Global,
    Local,
    Base,
    Patterns,
}

pub fn exact(lld: bool, anonymous_local: bool, winner_local: Option<bool>, versioned: bool) -> Exact {
    if lld && anonymous_local {
        return Exact::Local;
    }
    match winner_local {
        Some(true) => Exact::Local,
        Some(false) => Exact::Global,
        None if versioned => Exact::Base,
        None => Exact::Patterns,
    }
}

// Resolve one class at a time, specific globs before bare stars.
// GNU prefers any global. LLD gives a later local precedence.
pub fn plain(lld: bool, global: bool, local: bool, later: bool) -> Option<bool> {
    if global {
        Some(!(lld && later))
    } else if local {
        Some(false)
    } else {
        None
    }
}

// Some(true) exports under the definition's node, Some(false) hides.
// None asks for the next kind of match.
pub fn literal(lld: bool, default: bool, global: bool, local: bool) -> Option<bool> {
    if lld && default {
        Some(!local)
    } else if global || local {
        Some(global)
    } else {
        None
    }
}

pub fn global_wins(lld: bool, global: bool, star: bool) -> bool {
    global || (star && !lld)
}

pub fn hidden(star: bool, local: bool, local_star: bool) -> bool {
    local || (local_star && !star)
}
