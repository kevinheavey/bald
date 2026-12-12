use anyhow::Result;
use bald_args_pe::PeArgs;

#[derive(Clone, Copy)]
pub enum SizeField {
    Stack,
    Heap,
}

/// LLVM validates only the last operand for each field, after MinGW forwarding.
#[derive(Default)]
pub struct SizeErrors {
    stack: Option<anyhow::Error>,
    heap: Option<anyhow::Error>,
}

impl SizeErrors {
    pub fn set_llvm(&mut self, pe: &mut PeArgs, field: SizeField, parsed: Result<(u64, Option<u64>)>) {
        let (reserve, commit, error) = match field {
            SizeField::Stack => (&mut pe.header.stack_reserve, &mut pe.header.stack_commit, &mut self.stack),
            SizeField::Heap => (&mut pe.header.heap_reserve, &mut pe.header.heap_commit, &mut self.heap),
        };
        *error = match parsed {
            Ok((size, requested_commit)) => {
                *reserve = size;
                *commit = requested_commit.unwrap_or(0x1000);
                None
            }
            Err(error) => Some(error),
        };
    }

    #[inline]
    pub fn finish(&mut self) -> Result<()> {
        match self.stack.take().or(self.heap.take()) {
            Some(error) => Err(error),
            None => Ok(()),
        }
    }
}
