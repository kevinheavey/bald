//! Which library provides a new import.

/// The first of `libraries` with a strong definition, or else the first with
/// a weak one, and whether that is the choice. `None` where only a full link
/// can tell.
// Keep the three membership tests lazy. A strong definition decides the
// result before even its own public re-exports need to be consulted.
#[inline(always)]
pub fn choose<T>(
    libraries: &[T],
    defines: impl Fn(&T) -> bool,
    is_weak: impl Fn(&T) -> bool,
    public: impl Fn(&T) -> bool,
) -> Option<(Option<usize>, bool)> {
    let mut chosen = None;
    let mut weak_choice = false;
    for (index, library) in libraries.iter().enumerate() {
        if defines(library) && (chosen.is_none() || weak_choice) {
            let weak = is_weak(library);
            if chosen.is_none() || !weak {
                chosen = Some(index);
                weak_choice = weak;
            }
        }
        // Public re-exports have their own load commands. Only defer when
        // their lookup position can affect the provider being selected.
        if (chosen.is_none() || weak_choice) && public(library) {
            return None;
        }
        if chosen.is_some() && !weak_choice {
            break;
        }
    }
    Some((chosen, weak_choice))
}

#[cfg(test)]
mod tests {
    /// Whether a library defines the name, weakly, and re-exports a public
    /// library that does.
    fn choose(libraries: &[(bool, bool, bool)]) -> Option<(Option<usize>, bool)> {
        super::choose(libraries, |lib| lib.0, |lib| lib.1, |lib| lib.2)
    }

    #[test]
    fn the_first_strong_provider_replaces_weak_ones() {
        assert_eq!(choose(&[(true, false, false), (true, false, false)]), Some((Some(0), false)));
        assert_eq!(choose(&[(true, true, false), (true, false, false)]), Some((Some(1), false)));
        assert_eq!(choose(&[(true, true, false), (true, true, false)]), Some((Some(0), true)));
    }

    #[test]
    fn public_reexport_only_defers_when_it_can_affect_lookup() {
        assert_eq!(choose(&[(false, false, true), (true, false, false)]), None);
        assert_eq!(choose(&[(true, false, false), (false, false, true)]), Some((Some(0), false)));
    }
}
