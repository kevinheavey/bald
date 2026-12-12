//! Keep the archive-demand refusal until a complete population proves the
//! replacement. Section reachability and extraction can change independently.
use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_inputs_tables::Tables;
use bald_elf_replace_population::{self as population, Population, selection::Selection};
use bald_elf_replace_state::State;
use rustc_hash::FxHashSet;
use std::cell::OnceCell;

pub enum Demand {
    Admitted,
    NeedsSelection(String),
    ArchiveEdit,
}

impl Demand {
    pub fn unchanged(self) -> Result<(), String> {
        match self {
            Self::Admitted => Ok(()),
            Self::NeedsSelection(reason) => Err(reason),
            Self::ArchiveEdit => Err("the edited archive needs fresh selection".into()),
        }
    }
}

pub fn preflight<'a>(
    par: &bald_par::Par,
    ordinary: bool,
    shelf: &'a Shelf<'_, '_, '_>,
    tables: &OnceCell<Tables<'a>>,
) -> Result<Demand, String> {
    let changes = shelf.others.changes;
    if shelf.state.is_some_and(|s| s.selected_members.is_some()) {
        if !ordinary {
            return Err("changed archive membership needs fresh selection".into());
        }
        if changes.files.iter().any(|c| c.data.starts_with(b"!<arch>\n")) {
            return Ok(Demand::ArchiveEdit);
        }
    }
    match bald_elf_replace_demand::preflight(par, shelf.state, changes, shelf, shelf.keys, tables) {
        Ok(()) => Ok(Demand::Admitted),
        Err(reason) if ordinary => Ok(Demand::NeedsSelection(reason)),
        Err(reason) => Err(reason),
    }
}

pub enum Collection<'a> {
    Unknown,
    Direct(Population<'a>),
    Archive(Selection<'a>),
}

impl<'a> Collection<'a> {
    pub fn read(
        par: &bald_par::Par,
        image: &Image<'_>,
        shelf: &'a Shelf<'_, '_, '_>,
        changed: &[Changed<'a>],
        roots: Option<&FxHashSet<Vec<u8>>>,
        hooks: population::DefaultHooks,
        demand: Demand,
    ) -> Result<Self, String> {
        if let Some(roots) = roots {
            if let Some(selection) = population::selection::read(par, image, shelf, changed, roots, hooks) {
                return match selection {
                    population::selection::Outcome::Selected(s) => Ok(Self::Archive(s)),
                    population::selection::Outcome::FullLink(reason) => Err(reason.into()),
                };
            }
            if shelf.state.is_some_and(|s| s.selected_members.is_some()) {
                return Err("the prior archive selection cannot be revalidated".into());
            }
            demand.unchanged()?;
            if let Some(population) = population::read(par, image, shelf, changed, roots, hooks)? {
                return Ok(Self::Direct(population));
            }
        } else {
            demand.unchanged()?;
        }
        Ok(Self::Unknown)
    }

    pub fn record(self, state: &mut State, changed: usize) -> Result<(), String> {
        if let Self::Archive(selection) = self {
            selection.record(state, changed)?;
        }
        Ok(())
    }
}
