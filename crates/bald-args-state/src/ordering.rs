//! Keep file selection independent of the result of opening the file.
//! Even an empty file conflicts with the other kind of ordering request.
use bald_call_graph_types::CallGraphProfileSort;

#[derive(Default)]
pub struct Orders {
    // In the native driver these flags can precede -arch. Keep a single
    // ordered request until the parser knows which format will consume it.
    pub balanced: bald_balanced_order_types::BalancedOrder,
    pub explicit_call_graph: bool,
    pub temporal_profile: Option<String>,
    pub elf: Requests,
    pub coff: Requests,
    macho: Vec<MachOrder>,
}

pub enum MachOrder {
    Global(Box<str>),
    Section(Box<str>),
}

impl Orders {
    /// A new -order_file replaces the list so far. Its empty spelling
    /// clears it. Legacy -sectorder entries after it append to that list.
    pub fn macho_order(&mut self, path: &str) {
        self.macho.clear();
        if !path.is_empty() {
            self.macho.push(MachOrder::Global(path.into()));
        }
    }

    pub fn macho_section(&mut self, path: &str) {
        self.macho.push(MachOrder::Section(path.into()));
    }

    pub fn take_macho(&mut self) -> Vec<MachOrder> {
        std::mem::take(&mut self.macho)
    }
}

#[derive(Default)]
pub struct Requests(Option<OrderFile>);

#[derive(Debug, PartialEq, Eq)]
pub enum OrderFile {
    Symbols(Box<str>),
    CallGraph(Box<str>),
    Conflict,
}

impl Requests {
    pub fn symbols(&mut self, path: &str) {
        self.0 = Some(match &self.0 {
            None | Some(OrderFile::Symbols(_)) => OrderFile::Symbols(path.into()),
            _ => OrderFile::Conflict,
        });
    }

    pub fn call_graph(&mut self, path: &str) {
        self.0 = Some(match &self.0 {
            None | Some(OrderFile::CallGraph(_)) => OrderFile::CallGraph(path.into()),
            _ => OrderFile::Conflict,
        });
    }

    pub fn has_call_graph(&self) -> bool {
        matches!(self.0, Some(OrderFile::CallGraph(_)))
    }

    /// Both LLVM drivers reject a conflict even with profile sorting
    /// disabled. A graph by itself is read only with sorting enabled.
    pub fn take(&mut self, sort: CallGraphProfileSort) -> Option<OrderFile> {
        match self.0.take() {
            Some(OrderFile::CallGraph(_)) if !sort.enabled() => None,
            request => request,
        }
    }
}
