//! Preserve the exact selected object order of one already checked link.
//! A member can be a whole input, a range in a regular archive, or the
//! independent bytes of a thin member. Never infer ownership by contents.
use bald_validate_invocation::Input;
use std::collections::BTreeMap;
use std::ops::Range;
use std::sync::Arc;

struct Member {
    bytes: Arc<[u8]>,
    range: Range<usize>,
}

pub struct Members(Vec<Member>);

impl Members {
    pub fn record(inputs: &[Input], selected: &[&[u8]]) -> Option<Self> {
        let buffers: BTreeMap<_, _> = inputs
            .iter()
            .flat_map(|file| std::iter::once(&file.bytes).chain(&file.thin))
            .map(|bytes| (bytes.as_ptr().addr(), bytes))
            .collect();
        let mut members = Vec::with_capacity(selected.len());
        for &object in selected {
            // The address is only an index. Checked slicing and exact
            // pointer + length equality establish the original view.
            let at = object.as_ptr().addr();
            let (&base, &bytes) = buffers.range(..=at).next_back()?;
            let start = at.checked_sub(base)?;
            let range = start..start.checked_add(object.len())?;
            if object.is_empty() || !std::ptr::eq(bytes.get(range.clone())?, object) {
                return None;
            }
            members.push(Member { bytes: Arc::clone(bytes), range });
        }
        Some(Self(members))
    }

    pub fn views(&self) -> Vec<&[u8]> {
        self.0.iter().map(|member| &member.bytes[member.range.clone()]).collect()
    }
}
