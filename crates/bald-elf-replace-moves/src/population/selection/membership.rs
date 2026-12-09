pub enum Change {
    Add,
    Retire,
    Keep,
}

impl Change {
    pub fn between(old: bool, selected: bool) -> Self {
        match (old, selected) {
            (false, true) => Self::Add,
            (true, false) => Self::Retire,
            _ => Self::Keep,
        }
    }
}

pub fn weak_change(old: bool, selected: bool) -> Option<bald_elf_replace_plan::WeakBinding> {
    use bald_elf_replace_plan::WeakBinding;
    match Change::between(old, selected) {
        Change::Add => Some(WeakBinding::Defined),
        Change::Retire => Some(WeakBinding::Undefined),
        Change::Keep => None,
    }
}
