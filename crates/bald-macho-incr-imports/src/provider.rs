// Keep the three membership tests lazy. A strong definition decides the
// result before even its own public re-exports need to be consulted.
#[inline(always)]
pub(crate) fn choose<T>(
    libraries: &[T],
    defines: impl Fn(&T) -> bool,
    is_weak: impl Fn(&T) -> bool,
    public: impl Fn(&T) -> bool,
) -> Result<(Option<usize>, bool), ()> {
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
            return Err(());
        }
        if chosen.is_some() && !weak_choice {
            break;
        }
    }
    Ok((chosen, weak_choice))
}
