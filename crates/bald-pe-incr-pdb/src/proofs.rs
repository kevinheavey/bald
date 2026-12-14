// One alias key, one patched object and one outside object. Supply the
// decoded ledger, reference lists, symbols and resolution. The single-key
// sets below check capacity on insert; one-byte names key injectively.
use bald_pe_incr_model::Resolved;
use bald_pe_incr_roots::Action;

mod rustc_hash {
    #[derive(Default)]
    pub struct FxHashSet<T>(pub Option<T>);

    impl<T: Eq> FxHashSet<T> {
        pub fn insert(&mut self, key: T) {
            assert!(self.0.as_ref().is_none_or(|previous| previous == &key));
            self.0 = Some(key);
        }
        pub fn remove(&mut self, key: &T) -> bool {
            self.0.take_if(|value| value == key).is_some()
        }
        pub fn is_empty(&self) -> bool {
            self.0.is_none()
        }
        pub fn extend(&mut self, other: Self) {
            if let Some(key) = other.0 {
                self.insert(key);
            }
        }
    }
}

fn name_key(name: &[u8]) -> u128 {
    assert!(name.len() == 1);
    u128::from(name[0])
}

mod bald_pe_incr_pseudo_state {
    #[derive(Clone, Copy)]
    pub struct View(u128);
    impl View {
        pub fn parse(key: &u128) -> Option<Self> {
            Some(Self(*key))
        }
        pub fn aliases(self) -> Self {
            self
        }
        pub fn get(self, key: u128) -> Option<()> {
            (key == self.0).then_some(())
        }
    }
}

mod bald_pe_incr_live_users {
    pub struct Users {
        pub objects: &'static [u32],
    }
    pub fn users(state: &super::State<'_>, key: u128) -> Option<Users> {
        assert!(state.roots.as_ref().unwrap().key == key);
        Some(Users { objects: state.users })
    }
}

struct Root {
    action: Action,
}

struct Roots {
    key: u128,
    provider: u128,
}

impl Roots {
    fn has_aliases(&self) -> bool {
        true
    }
    fn alias_keys(&self) -> impl Iterator<Item = u128> {
        std::iter::once(self.key)
    }
    fn for_key(&self, key: u128) -> impl Iterator<Item = Root> {
        assert!(self.key == key);
        std::iter::once(Root { action: Action::Alias(self.provider) })
    }
}

struct Output {
    rva: u64,
}

pub struct State<'a> {
    roots: Option<Roots>,
    pseudo: Option<&'a u128>,
    in_patch: [usize; 1],
    users: &'static [u32],
    outputs: [Output; 1],
    offset: u32,
}

impl State<'_> {
    fn resolve_key(&self, key: u128) -> Option<Resolved> {
        assert!(self.roots.as_ref().unwrap().key == key);
        Some(Resolved::Defined { out: 0, rva: self.outputs[0].rva + u64::from(self.offset) })
    }
}

pub struct CoffObject<'a> {
    name: &'a [u8],
    symbols: [bald_coff_types::Symbol; 1],
}

impl CoffObject<'_> {
    fn symbol_name(&self, _: &bald_coff_types::Symbol) -> &[u8] {
        self.name
    }
}

include!("aliases.rs");

fn state(key: u8, users: u8) -> State<'static> {
    let users: &[_] = match users & 3 {
        0 => &[],
        1 => &[0],
        2 => &[1],
        _ => &[0, 1],
    };
    State {
        roots: Some(Roots { key: u128::from(key), provider: kani::any() }),
        pseudo: None,
        in_patch: [0],
        users,
        outputs: [Output { rva: u64::from(kani::any::<u32>()) }],
        offset: kani::any(),
    }
}

fn edit(state: &State<'_>, name: &[u8], storage_class: u8, section_number: i32) -> (Vec<Vec<u8>>, Option<u128>) {
    let symbols = [bald_coff_types::Symbol { storage_class, section_number, ..bald_coff_types::Symbol::placeholder() }];
    let mut retired = rustc_hash::FxHashSet::default();
    let added = alias_edits(state, &[(0, CoffObject { name, symbols })]).apply(&mut retired);
    (added, retired.0)
}

#[kani::proof]
#[kani::unwind(3)]
fn auto_imports_have_exclusive_public_ownership() {
    let (name, ledger, users, class, section): (u8, u8, u8, u8, i32) = kani::any();
    kani::assume(name != 0 && ledger != 0);
    let mut state = state(name, users);
    let key = u128::from(ledger);
    state.pseudo = Some(&key);
    let (added, retired) = edit(&state, &[name], class, section);
    let current = class == 2 && section == 0;
    let owns = name != ledger;
    assert!(added.len() == usize::from(current && owns));
    let remove = owns && !current && users & 3 == 1;
    assert!(retired == remove.then_some(u128::from(name)));
    kani::cover!(!owns && current && users & 3 == 0, "first reference published by ledger");
    kani::cover!(!owns && !current && users & 3 == 1, "only ledger can retire name");
    kani::cover!(owns && current, "ordinary alias coexists with ledger");
    kani::cover!(remove, "only ordinary alias is retired");
}

#[kani::proof]
#[kani::unwind(2)]
fn replacement_callers_publish_the_new_alias_address() {
    let (key, name, users, section): (u8, u8, u8, u16) = kani::any();
    kani::assume(key != 0 && name != 0 && section != 0 && users < 3);
    let state = state(key, users);
    let (added, retired) = edit(&state, &[name], 2, 0);
    let records = alias_publics(&state, &[section], &added).unwrap();
    assert!(records.len() == usize::from(key == name));
    if key == name {
        let (public, provider) = &records[0];
        assert!(public.name == [name]);
        assert!(public.section == section && public.offset == state.offset);
        assert!(*provider == state.roots.as_ref().unwrap().provider);
    }
    let remove = users & 3 == 1 && key != name;
    assert!(retired == remove.then_some(u128::from(key)));
    kani::cover!(key == name && users & 3 == 0 && state.offset != 0, "first caller");
    kani::cover!(key == name && users & 3 == 1, "refresh with no outside callers");
    kani::cover!(key != name && users == 2, "outside caller retains public");
    kani::cover!(remove, "last caller gone");
    std::mem::forget(records);
    std::mem::forget(added);
}
