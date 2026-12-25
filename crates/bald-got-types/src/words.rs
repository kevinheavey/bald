//! What the words of a GOT entry for a thread-local variable get: a number that the linker stores, or one that the loader
//! writes. The writer of the GOT asks here. The one of the loader's records decides by itself and has to agree.

/// The module that the linker makes.
#[derive(Clone, Copy)]
pub struct Module {
    /// A shared library, which does not know the distance of its block from the thread pointer.
    pub shared: bool,
    /// The loader writes the number of this module ([`crate::tls::own_module_dynamic`]). Otherwise it is one.
    pub numbered: bool,
    /// The address of the block's first copy, in the template.
    pub start: u64,
    /// The thread pointer that belongs to the template.
    pub thread: u64,
    /// What an offset in the block is short of the variable's place.
    pub bias: u64,
}

/// What the loader adds to the addend of its record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Base {
    /// The distance of the variable, or of the module's block, from the thread pointer.
    Thread,
    /// The number of the module.
    Module,
    /// The place of the variable in the block of its module.
    Block,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Word {
    /// Nothing changes it later.
    Stored(u64),
    /// The loader writes it, by a record with this addend.
    Loaded(Base, u64),
}

/// The variable of an entry.
#[derive(Clone, Copy)]
pub enum Variable {
    /// The loader finds its definition, by the symbol of the record.
    Bound,
    /// It is in this module, at this address of the template.
    Own(u64),
    /// An optional name that nothing defines.
    Missing,
}

impl Module {
    /// The word for the distance of a variable from the thread pointer.
    #[inline]
    pub fn thread_offset(self, variable: Variable) -> Word {
        match variable {
            Variable::Bound => Word::Loaded(Base::Thread, 0),
            Variable::Own(address) if self.shared => Word::Loaded(Base::Thread, address.wrapping_sub(self.start)),
            Variable::Own(address) => Word::Stored(address.wrapping_sub(self.thread)),
            Variable::Missing if self.shared => Word::Loaded(Base::Thread, 0u64.wrapping_sub(self.start)),
            Variable::Missing => Word::Stored(0),
        }
    }

    /// The words for the module of a variable and its place in the block.
    #[inline]
    pub fn index(self, variable: Variable) -> [Word; 2] {
        match variable {
            Variable::Bound => [Word::Loaded(Base::Module, 0), Word::Loaded(Base::Block, 0)],
            Variable::Own(address) => {
                [self.number(), Word::Stored(address.wrapping_sub(self.start).wrapping_sub(self.bias))]
            }
            Variable::Missing => [self.number(), Word::Stored(0u64.wrapping_sub(self.bias))],
        }
    }

    /// The addend of the record for a descriptor, whose two words the loader always writes.
    #[inline]
    pub fn descriptor(self, variable: Variable) -> u64 {
        match variable {
            Variable::Bound => 0,
            Variable::Own(address) => address.wrapping_sub(self.start),
            Variable::Missing => 0u64.wrapping_sub(self.start),
        }
    }

    /// The word for this module.
    #[inline]
    pub fn number(self) -> Word {
        if self.numbered { Word::Loaded(Base::Module, 0) } else { Word::Stored(1) }
    }
}
