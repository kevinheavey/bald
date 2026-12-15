// One transaction slot for the patch and any subsequent full link.
// File operations are atomic and discard succeeds. The parallel branch
// joins a staging result computed eagerly, without modeling scheduling.
use ::std::cell::Cell;
include!("publication.rs");

type String = &'static str;
mod std {
    pub(super) mod path {
        pub(crate) type Path = u16;
    }
    pub(super) mod fs {
        pub(crate) type File = u8;
    }
    pub(super) mod io {
        pub(crate) type Result<T> = core::result::Result<T, ()>;
    }
    pub(super) mod thread {
        pub(crate) struct Scope;
        pub(crate) struct Join<T>(T);
        pub(crate) fn scope<T>(run: impl FnOnce(Scope) -> T) -> T {
            run(Scope)
        }
        impl Scope {
            pub(crate) fn spawn<T>(self, work: impl FnOnce() -> T) -> Join<T> {
                Join(work())
            }
        }
        impl<T> Join<T> {
            pub(crate) fn join(self) -> Result<T, ()> {
                Ok(self.0)
            }
        }
    }
}
mod bald_par {
    pub(crate) struct Par;
}
mod bald_elf_replace_state {
    // Keep the reserved identity distinct from every staged revision.
    #[derive(Clone, Copy, PartialEq, Eq)]
    pub(crate) enum Saved {
        Revision(u64),
        Unpublished,
    }
    pub(crate) const UNPUBLISHED: Saved = Saved::Unpublished;
}
mod bald_output_io {
    use super::Cell;
    pub(crate) enum OutputMode {
        Executable,
    }
    pub(crate) struct OutputTransaction {
        pub(super) slot: Cell<Option<(u16, u8)>>,
        pub(super) attempted: Cell<bool>,
        pub(super) published: Cell<bool>,
        pub(super) publish_ok: bool,
    }
    pub(super) struct Busy;
    impl Busy {
        pub(super) fn to_string(&self) -> &'static str {
            "already reserved"
        }
    }
    pub(super) fn stage_for_patch(path: &u16, file: &u8, tx: &OutputTransaction, _: OutputMode) -> Result<(), Busy> {
        tx.reserve(*path, *file)
    }
    impl OutputTransaction {
        pub(super) fn reserve(&self, path: u16, bytes: u8) -> Result<(), Busy> {
            if self.slot.get().is_some() {
                return Err(Busy);
            }
            self.slot.set(Some((path, bytes)));
            Ok(())
        }
        pub(super) fn publish(&self, _: &super::bald_par::Par) -> Result<(), ()> {
            assert!(self.slot.get().is_some());
            assert!(!self.attempted.replace(true));
            self.published.set(self.publish_ok);
            self.publish_ok.then_some(()).ok_or(())
        }
        pub(super) fn discard(&self, path: &u16) {
            assert!(self.slot.take().unwrap().0 == *path);
            self.published.set(false);
        }
    }
}

pub(super) struct State {
    selected_members: Option<()>,
    staged: Option<u64>,
    save_ok: bool,
    asked_to_save: Cell<Option<bool>>,
}

impl State {
    fn stage_image(&self, _: &u16) -> Option<bald_elf_replace_state::Saved> {
        self.staged.map(bald_elf_replace_state::Saved::Revision)
    }
    fn publish_stage(&self, _: &u16, written: bool) -> bool {
        assert!(self.asked_to_save.replace(Some(written)).is_none());
        written && self.save_ok
    }
}

#[kani::proof]
fn declined_patch_releases_the_full_link_destination() {
    let (path, patch, full): (u16, u8, u8) = kani::any();
    let (write_ok, required, staged, save_ok, parallel): (bool, bool, bool, bool, bool) = kani::any();
    let tx = bald_output_io::OutputTransaction {
        slot: Cell::new(None),
        attempted: Cell::new(false),
        published: Cell::new(false),
        publish_ok: kani::any(),
    };
    let state = State {
        selected_members: required.then_some(()),
        staged: staged.then_some(kani::any()),
        save_ok,
        asked_to_save: Cell::new(None),
    };
    let provisional = ProvisionalImage::stage(&path, &patch, &tx).unwrap();
    assert!(tx.reserve(path, full).is_err());
    let result = provisional.write_and_publish(&bald_par::Par, &state, &!path, parallel, || {
        assert!(tx.slot.get() == Some((path, patch)));
        write_ok.then_some(()).ok_or(())
    });
    let image_ok = write_ok && tx.publish_ok;
    let accepted = image_ok && (!required || (staged && save_ok));
    // Discard returns a slot but cannot undo an externally visible publish.
    assert!(tx.attempted.get() == (write_ok && (!required || staged)));
    assert!(result.is_ok() == accepted);
    assert!(state.asked_to_save.get() == Some(image_ok && staged));
    let expected = if accepted {
        Some(match state.staged {
            Some(id) if save_ok => bald_elf_replace_state::Saved::Revision(id),
            _ => bald_elf_replace_state::Saved::Unpublished,
        })
    } else {
        None
    };
    assert!(result.ok().flatten() == expected);
    if !accepted {
        assert!(tx.reserve(path, full).is_ok());
    }
    assert!(tx.slot.get() == Some((path, if accepted { patch } else { full })));
    assert!(tx.published.get() == accepted);
    kani::cover!(image_ok && required && staged && !save_ok && !parallel, "ledger rename failed after image");
    kani::cover!(image_ok && required && staged && !save_ok && parallel, "joined staging then ledger failure");
    kani::cover!(accepted && !required && !save_ok, "optional state not saved");
    kani::cover!(image_ok && required && !staged && !tx.attempted.get(), "required staging failed");
    kani::cover!(accepted && required, "both published");
}
