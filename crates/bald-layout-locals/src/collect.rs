//! Materialized locals for split work, synthetic symbols, edits and
//! links that must preserve origins.
use super::{LocalChunk, Record};
use bald_input_storage::{LinkArena, LinkStorage};
use bald_par::Par;
use rayon::prelude::*;
use std::mem::MaybeUninit;

pub type Part<'link> = (Vec<Record<'link>>, Vec<u32>);

pub struct Records<'link> {
    rows: &'link mut [MaybeUninit<Record<'link>>],
    indices: &'link mut [u32],
    origins: bool,
    written: usize,
}

impl<'link> Records<'link> {
    pub fn new(arena: &mut LinkArena<'_, 'link>, capacity: usize, origins: bool) -> Self {
        Self {
            rows: arena.slice_uninit(capacity),
            indices: if origins { arena.slice_zeroed(capacity) } else { &mut [] },
            origins,
            written: 0,
        }
    }

    #[inline]
    pub fn push(
        &mut self,
        storage: &'link LinkStorage,
        index: u32,
        record: Record<'link>,
        rest: impl FnOnce() -> usize,
    ) {
        if self.written == self.rows.len() {
            let capacity = self.written + rest();
            storage.with_arena(|arena| {
                let mut grown = Self::new(arena, capacity, self.origins);
                grown.rows[..self.written].copy_from_slice(self.rows);
                if self.origins {
                    grown.indices[..self.written].copy_from_slice(self.indices);
                }
                grown.written = self.written;
                *self = grown;
            });
        }
        self.rows[self.written].write(record);
        if self.origins {
            self.indices[self.written] = index;
        }
        self.written += 1;
    }

    /// The synthesized FILE marker owns origin zero. Reserve its place
    /// up front so adding it never recopies the entire table.
    pub fn join(
        &mut self,
        par: &Par,
        storage: &'link LinkStorage,
        mut parts: Vec<Part<'link>>,
        file_symbol: impl FnOnce() -> Option<Record<'link>>,
    ) {
        let mut count: usize = parts.iter().map(|(records, _)| records.len()).sum();
        if count == 0 {
            return;
        }
        if let Some(file) = file_symbol() {
            parts.insert(0, (vec![file], vec![0; usize::from(self.origins)]));
            count += 1;
        }
        *self = storage.with_arena(|arena| Self::new(arena, count, self.origins));
        // Reserve in symbol order, then copy records and origins together.
        let (mut syms, mut ids) = (&mut *self.rows, &mut *self.indices);
        let jobs: Vec<_> = parts
            .into_iter()
            .map(|(records, indices)| {
                let output = syms.split_off_mut(..records.len()).unwrap();
                let slots = ids.split_off_mut(..indices.len()).unwrap();
                (records, indices, output, slots)
            })
            .collect();
        par.into_iter(jobs).for_each(|(records, indices, output, slots)| {
            output.write_copy_of_slice(&records);
            slots.copy_from_slice(&indices);
        });
        self.written = count;
    }

    pub fn finish(
        self,
        storage: &'link LinkStorage,
        file_symbol: impl FnOnce() -> Option<Record<'link>>,
    ) -> (LocalChunk<'link>, &'link [u32]) {
        // SAFETY: push counts each row after writing it. join sets written
        // only after copying all the disjoint pieces of a fresh allocation.
        let rows = unsafe { self.rows[..self.written].assume_init_ref() };
        let indices = if self.origins { &self.indices[..self.written] } else { &[] };
        if !rows.is_empty()
            && let Some(file) = file_symbol()
        {
            return storage.with_arena(|arena| {
                let values = arena.slice_with(rows.len() + 1, |i| if i == 0 { file } else { rows[i - 1] });
                let indices = if self.origins {
                    let grown = arena.slice_zeroed::<u32>(rows.len() + 1);
                    grown[1..].copy_from_slice(indices);
                    &*grown
                } else {
                    indices
                };
                (LocalChunk::Full(values), indices)
            });
        }
        (LocalChunk::Full(rows), indices)
    }
}
