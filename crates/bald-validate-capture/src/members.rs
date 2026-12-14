//! Preserve the exact selected object order of one already checked link.
//! A member can be a whole input, a range in a regular archive, or the
//! independent bytes of a thin member. Never infer ownership by contents.
use bald_validate_invocation::Input;
use std::collections::BTreeMap;
use std::ops::Range;
use std::path::PathBuf;
use std::sync::Arc;

struct Member {
    bytes: Arc<[u8]>,
    range: Range<usize>,
    whole: Option<PathBuf>,
}

pub struct Members(Vec<Member>);

impl Members {
    pub fn record(inputs: &[Input], selected: &[&[u8]]) -> Option<Self> {
        let mut buffers = BTreeMap::new();
        for file in inputs {
            for (bytes, path) in
                std::iter::once((&file.bytes, Some(&file.path))).chain(file.thin.iter().map(|bytes| (bytes, None)))
            {
                // Shared backing storage cannot distinguish two inputs.
                buffers
                    .entry(bytes.as_ptr().addr())
                    .and_modify(|entry| *entry = (bytes, None))
                    .or_insert((bytes, path));
            }
        }
        let mut members = Vec::with_capacity(selected.len());
        for &object in selected {
            // The address is only an index. Checked slicing and exact
            // pointer + length equality establish the original view.
            let at = object.as_ptr().addr();
            let (&base, &(bytes, path)) = buffers.range(..=at).next_back()?;
            let start = at.checked_sub(base)?;
            let range = start..start.checked_add(object.len())?;
            if object.is_empty() || !std::ptr::eq(bytes.get(range.clone())?, object) {
                return None;
            }
            let whole = path.filter(|_| range.len() == bytes.len()).cloned();
            members.push(Member { bytes: Arc::clone(bytes), range, whole });
        }
        Some(Self(members))
    }

    /// Only whole direct objects have an unambiguous path. An archive
    /// path cannot identify a selected range or an external thin member.
    pub fn whole_path(&self, index: usize) -> Option<&std::path::Path> {
        self.0.get(index)?.whole.as_deref()
    }

    pub fn views(&self) -> Vec<&[u8]> {
        self.0.iter().map(|member| &member.bytes[member.range.clone()]).collect()
    }
}
