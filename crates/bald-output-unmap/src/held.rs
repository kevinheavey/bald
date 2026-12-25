//! The views through which a link's outputs were written, until its end.

/// Views to unmap before their files are removed, or at the link's end.
#[derive(Default)]
pub struct HeldViews {
    views: Vec<Box<dyn Send>>,
    /// New files whose pages to write back in order once the build is released.
    #[cfg(windows)]
    written: Vec<std::fs::File>,
}

impl HeldViews {
    pub fn hold(&mut self, view: Box<dyn Send>) {
        self.views.push(view);
    }

    /// As [`Self::hold`], for a new `file` written through `view`: its pages
    /// are written back in order after the link.
    #[cfg(windows)]
    pub fn hold_written(&mut self, file: std::fs::File, view: Box<dyn Send>) {
        self.views.push(view);
        self.written.push(file);
    }

    /// The outputs are published.
    ///
    /// A command-line link exits next, and its exit unmaps the views far
    /// faster than unmapping them now: dropping Chromium's 6.8 GB PDB view
    /// took 0.45 s of its 8 s link. A link inside a host process unmaps, and
    /// so does one on Windows, whose worker process goes on after the build
    /// was told that the link is done: until the views are gone, the build's
    /// next command cannot open the file and let nobody write.
    pub fn commit(self) {
        if cfg!(windows) || bald_execution::embedded() {
            drop(self.views);
        } else {
            std::mem::forget(self.views);
        }
        #[cfg(windows)]
        if !bald_execution::embedded() {
            for file in self.written {
                // SAFETY: the view's bytes are never read.
                if let Ok(view) = unsafe { bald_output_windows_map::View::<false>::of(&file) } {
                    crate::after_release(move || view.flush());
                }
            }
        }
    }
}
