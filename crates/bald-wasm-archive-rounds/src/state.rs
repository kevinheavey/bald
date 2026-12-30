//! What the rounds have loaded so far.
use crate::meet::{Known, Meeting, record};
use bald_archive_providers::IdMemberOrder;
use bald_wasm_load_symbols::Symbols;
use bald_wasm_object::object::Object;
use bald_wasm_resolution::comdat::select_comdats;
use bald_wasm_resolution::reorder::admit;
use bald_wasm_resolution::winner::Rules;
use hashbrown::{HashMap, HashSet};

/// The symbols of all files have 32-bit numbers, as names do.
const MOST: usize = u32::MAX as usize;

pub struct State<'a> {
    pub objects: Vec<Object<'a>>,
    pub active: Vec<bool>,
    /// The object that each loaded archive member became.
    pub members: Vec<Option<usize>>,
    pub symbols: Symbols,
    pub known: Known<'a>,
    /// What the stub libraries' names need.
    pub stubs: HashMap<String, Vec<String>>,
    /// The object that was loaded last, and its archive member.
    pub last: (usize, usize),
    /// How many objects are not new.
    pub processed: usize,
    /// The COMDAT groups that the objects have.
    pub comdats: HashSet<&'a str>,
}

/// What recording needs besides.
pub struct Context<'x> {
    pub record_lazy_data: bool,
    pub lazy_names: usize,
    pub eager: usize,
    pub extraction: &'x IdMemberOrder,
    pub lazy_positions: &'x [usize],
    /// The numbers of the names that each archive member offers.
    pub offers: &'x [&'x [usize]],
    /// Whether objects have the names of their files, since `--wrap` changes
    /// none.
    pub same_names: bool,
    pub rules: Rules<'x>,
}

impl<'a> State<'a> {
    /// None of `members` archive members is loaded, and all objects are new.
    pub fn new(
        objects: Vec<Object<'a>>,
        members: usize,
        known: Known<'a>,
        stubs: HashMap<String, Vec<String>>,
    ) -> Self {
        Self {
            active: vec![true; objects.len()],
            members: vec![None; members],
            symbols: Symbols::default(),
            known,
            stubs,
            last: (usize::MAX, usize::MAX),
            processed: 0,
            comdats: HashSet::new(),
            objects,
        }
    }

    /// Decide on the COMDAT groups of the new objects.
    pub fn select(&mut self) {
        select_comdats(&mut self.objects[self.processed..], &self.active[self.processed..], &mut self.comdats);
    }

    /// Record the symbols of the new objects, one object after the other.
    pub fn record(&mut self, context: &Context<'_>) -> anyhow::Result<()> {
        let mut object = self.processed;
        while object < self.objects.len() {
            if self.active[object] {
                self.record_object(object, context)?;
            }
            object += 1;
        }
        self.processed = object;
        Ok(())
    }

    /// The numbers of the names that an object defines, if its archive member
    /// offered exactly these.
    fn offered<'x>(&self, object: usize, context: &Context<'x>) -> Option<&'x [usize]> {
        let exact = self.last.0 == object && context.same_names && self.objects[object].comdats.is_empty();
        if exact { Some(context.offers[self.last.1]) } else { None }
    }

    fn record_object(&mut self, object: usize, context: &Context<'_>) -> anyhow::Result<()> {
        bald_wasm_archive_lto::stubs::inherit(&mut self.stubs, &mut self.known.waiting_stubs, &self.objects[object]);
        let provided = self.offered(object, context);
        let meeting = Meeting {
            objects: &self.objects,
            object,
            stubs: &self.stubs,
            record_lazy_data: context.record_lazy_data,
            lazy_names: context.lazy_names,
            eager: context.eager,
            extraction: context.extraction,
            lazy_positions: context.lazy_positions,
            provided,
            rules: context.rules,
        };
        let added = self.objects[object].symbols.len();
        assert!(added <= MOST && self.symbols.all().len() <= MOST - added, "too many symbols");
        record(&mut self.symbols, &meeting, &mut self.known)?;
        assert!(self.known.names.symbol_count() <= MOST, "too many names");
        Ok(())
    }

    /// The object of an archive member comes behind the others.
    #[inline]
    pub fn load(&mut self, member: usize, object: Object<'a>) {
        assert!(self.members[member].is_none(), "archive members are loaded once");
        self.last = (self.objects.len(), member);
        admit((&mut self.objects, &mut self.active, &mut self.members), member, object);
    }
}
