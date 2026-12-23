//! The inputs without some shared libraries, which keep their places.
use crate::{ExtractionInput, ExtractionView};
use bald_input_types::LazyRows;

pub struct Without<'a, T> {
    pub file: &'a T,
    /// Read as an input without symbols.
    pub gone: bool,
}
impl<'link, T: ExtractionInput<'link>> ExtractionInput<'link> for Without<'_, T> {
    fn group_input_kept(&self) -> bool {
        !self.gone && self.file.group_input_kept()
    }
    fn group_event_pass(&self) -> u32 {
        self.file.group_event_pass()
    }
    fn extraction_view(&self) -> ExtractionView<'_, 'link> {
        if self.gone {
            ExtractionView::Summary { name: "", data: &[], syms: LazyRows::EMPTY, meta: &[], lazy: false }
        } else {
            self.file.extraction_view()
        }
    }
    fn unfiltered_view(&self) -> ExtractionView<'_, 'link> {
        if self.gone { self.extraction_view() } else { self.file.unfiltered_view() }
    }
    fn is_plugin_input(&self) -> bool {
        self.file.is_plugin_input()
    }
    fn grouped(&self) -> bool {
        self.file.grouped()
    }
    fn extraction_queries_complete(&self) -> bool {
        self.file.extraction_queries_complete()
    }
    fn archive_name_len(&self) -> u32 {
        self.file.archive_name_len()
    }
    fn rank(&self) -> u32 {
        self.file.rank()
    }
    fn read_until(&self) -> u32 {
        self.file.read_until()
    }
}
