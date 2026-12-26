//! The views through which a link's outputs were written, until its end.

/// Views to unmap before their files are removed, or at the link's end.
#[derive(Default)]
pub struct HeldViews {
    views: Vec<Box<dyn Send>>,
    /// New files whose pages to write back in order once the build is released.
    #[cfg(windows)]
    written: Vec<std::fs::File>,
    /// What is left of those once published: views only the kernel reads.
    #[cfg(windows)]
    flushes: Vec<bald_output_windows_map::View<false>>,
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

    /// The outputs are in place, and the build may be told so next.
    ///
    /// On Windows that ends the writable views and handles first: until they
    /// are gone, the build's next command cannot open the file and let nobody
    /// write, as CMake's `file(INSTALL)` does. After the release is too late:
    /// the worker process took 12 to 24 ms more to unmap a PDB of 115 MB.
    pub fn publish(&mut self) {
        #[cfg(windows)]
        {
            self.views.clear();
            let written = std::mem::take(&mut self.written);
            if !bald_execution::embedded() {
                // SAFETY: the views' bytes are never read.
                let view = |file| unsafe { bald_output_windows_map::View::<false>::of(&file) }.ok();
                self.flushes.extend(written.into_iter().filter_map(view));
            }
        }
    }

    /// The link succeeded.
    ///
    /// A command-line link exits next, and its exit unmaps the views far
    /// faster than unmapping them now: dropping Chromium's 6.8 GB PDB view
    /// took 0.45 s of its 8 s link. A link inside a host process unmaps.
    pub fn commit(mut self) {
        // Views held since then, if any.
        self.publish();
        if bald_execution::embedded() {
            drop(self.views);
        } else {
            std::mem::forget(self.views);
        }
        #[cfg(windows)]
        for view in self.flushes {
            crate::after_release(move || view.flush());
        }
    }
}
