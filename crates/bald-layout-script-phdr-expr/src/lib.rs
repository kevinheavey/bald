//! PHDR options are evaluated in frontend-specific phases, not at segment VMA.
use bald_elf_abi::layout::ElfClass;
use bald_script_env::{DotProvenance, Env, SectionRef, SymbolOrigin};
use bald_script_expr::Expr;
use bald_script_relro_types::RelroAdjustment;
use bald_script_sections::Sections;
use rustc_hash::FxHashMap;
use std::cell::{Cell, RefCell};

/// A script owns the deduplication state for its missing-region warnings.
#[derive(Clone, Copy)]
pub struct ScriptContext<'a> {
    pub source: &'a Sections,
    pub warnings: Option<&'a RefCell<Vec<String>>>,
}

/// Evaluate an AT/FLAGS expression in the selected frontend phase.
pub fn evaluate<const FLAGS: bool>(
    expression: &Expr,
    layout: &dyn Env,
    class: ElfClass,
    script: Option<ScriptContext<'_>>,
) -> bald_error_core::Result<u64> {
    evaluate_for::<false, FLAGS>(expression, layout, class, script)
}

/// Check FLAGS even when a partial link emits no program-header table.
pub fn evaluate_partial_flags(
    expression: &Expr,
    layout: &dyn Env,
    class: ElfClass,
    script: Option<ScriptContext<'_>>,
) -> bald_error_core::Result<u64> {
    evaluate_for::<true, true>(expression, layout, class, script)
}

fn evaluate_for<const PARTIAL: bool, const FLAGS: bool>(
    expression: &Expr,
    layout: &dyn Env,
    class: ElfClass,
    script: Option<ScriptContext<'_>>,
) -> bald_error_core::Result<u64> {
    const { assert!(!PARTIAL || FLAGS) }
    let phase = Phase {
        layout,
        evaluation: if PARTIAL {
            Evaluation::PartialFlags
        } else if FLAGS {
            Evaluation::Flags
        } else {
            Evaluation::Address
        },
        class,
        unresolved: Cell::new(false),
        dot_used: Cell::new(false),
        script,
        region_depth: Cell::new(0),
        region_deepest: Cell::new(0),
        region_values: RefCell::default(),
        region_error: RefCell::new(None),
    };
    let result = eval_phase(expression, &phase);
    if let Some(error) = phase.region_error.borrow_mut().take() {
        return Err(error);
    }
    if layout.lld() && phase.dot_used.get() {
        return Err(bald_error::message(
            bald_error_core::ErrorKind::InvalidInput,
            "location counter is unavailable in PHDRS expressions",
        ));
    }
    if PARTIAL && !layout.lld() && phase.unresolved.get() {
        return Err(bald_error::message(
            bald_error_core::ErrorKind::InvalidInvocation,
            "nonconstant expression for phdr flags",
        ));
    }
    // BFD leaves an unresolved PHDR option at its initial value, zero.
    // Arithmetic and missing-region diagnostics still belong to the evaluator.
    if !layout.lld() && phase.unresolved.get() {
        return Ok(0);
    }
    // Both reference writers narrow PHDR physical addresses to ELF32 width.
    result.map(|value| if !FLAGS && class == ElfClass::Elf32 { u64::from(value as u32) } else { value })
}

// ALIGN(n) uses the phase's zero cursor implicitly. Keep explicit Dot nodes so
// the existing lazy evaluator still diagnoses only executed forbidden reads.
fn eval_phase(expression: &Expr, phase: &Phase<'_>) -> bald_error_core::Result<u64> {
    if let Expr::Num(value) = expression {
        return Ok(*value);
    }
    if phase.lld() && expression.any(&|expr| matches!(expr, Expr::Align(None, _))) {
        let mut expression = expression.clone();
        explicit_align(&mut expression);
        bald_script_expr::eval(&expression, phase)
    } else {
        bald_script_expr::eval(expression, phase)
    }
}
#[expect(clippy::wildcard_enum_match_arm)]
fn explicit_align(expression: &mut Expr) {
    match expression {
        Expr::Align(value @ None, alignment) => {
            *value = Some(Box::new(Expr::Num(0)));
            explicit_align(alignment);
        }
        Expr::CommandLine(_) => {}
        _ => {
            for child in expression.children_mut() {
                explicit_align(child);
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Evaluation {
    Address,
    Flags,
    PartialFlags,
}

const REGION_LEVELS: usize = 256;

struct Phase<'a> {
    layout: &'a dyn Env,
    evaluation: Evaluation,
    class: ElfClass,
    unresolved: Cell<bool>,
    dot_used: Cell<bool>,
    script: Option<ScriptContext<'a>>,
    region_depth: Cell<usize>,
    /// The deepest nesting since the current region query began.
    region_deepest: Cell<usize>,
    /// Known fields, as (region, whether its LENGTH), and how many nested
    /// queries each took, itself included.
    region_values: RefCell<FxHashMap<(usize, bool), (u64, usize)>>,
    region_error: RefCell<Option<bald_error_core::Error>>,
}
impl Phase<'_> {
    fn early_region<const LENGTH: bool>(&self, name: &[u8]) -> Option<u64> {
        let length = LENGTH;
        let source = self.script?.source;
        let canonical =
            source.aliases().iter().find(|(alias, _)| alias == name).map_or(name, |(_, target)| target.as_bytes());
        let index = source.regions().iter().position(|region| region.name == canonical)?;
        let region = &source.regions()[index];
        let depth = self.region_depth.get();
        if let Some(&(value, nested)) = self.region_values.borrow().get(&(index, length))
            && depth + nested <= REGION_LEVELS
        {
            self.region_deepest.set(self.region_deepest.get().max(depth + nested));
            return Some(value);
        }
        if depth >= REGION_LEVELS {
            *self.region_error.borrow_mut() = Some(bald_error::message(
                bald_error_core::ErrorKind::InvalidInput,
                format!("PHDRS region dependency exceeds {REGION_LEVELS} levels"),
            ));
            return None;
        }
        self.region_depth.set(depth + 1);
        let outer = self.region_deepest.replace(depth + 1);
        let result = eval_phase(if length { &region.length } else { &region.origin }, self);
        self.region_depth.set(depth);
        let deepest = self.region_deepest.get();
        self.region_deepest.set(outer.max(deepest));
        match result {
            Ok(value) => {
                self.region_values.borrow_mut().insert((index, length), (value, deepest - depth));
                Some(value)
            }
            Err(error) => {
                self.region_error.borrow_mut().get_or_insert(error);
                None
            }
        }
    }
}
impl Env for Phase<'_> {
    fn lld(&self) -> bool {
        self.layout.lld()
    }
    fn dot(&self) -> u64 {
        self.dot_used.set(true);
        0
    }
    fn align_dot(&self) -> u64 {
        self.dot()
    }
    fn symbol(&self, name: &[u8]) -> Option<u64> {
        if self.lld() && self.evaluation != Evaluation::Address {
            return None;
        }
        let value = self.layout.symbol(name);
        if value.is_none() {
            self.unresolved.set(true);
        }
        value
    }
    fn defined(&self, name: &[u8]) -> bool {
        !(self.lld() && self.evaluation != Evaluation::Address) && self.layout.defined(name)
    }
    fn section(&self, name: &[u8]) -> Option<(u64, u64)> {
        if self.evaluation == Evaluation::PartialFlags && !self.lld() {
            self.unresolved.set(true);
        }
        self.layout.section(name).map(|(_, size)| (0, if self.lld() { 0 } else { size })).or(Some((0, 0)))
    }
    fn section_exists(&self, _name: &[u8]) -> bool {
        // PHDR query parsers create empty section placeholders for unknown names.
        true
    }
    fn section_identity(&self, name: &[u8]) -> SectionRef {
        if !self.lld() {
            self.unresolved.set(true);
        }
        self.layout.section_identity(name)
    }
    fn section_ref(&self, section: &SectionRef) -> Option<(u64, u64)> {
        self.layout.section_ref(section).map(|(_, size)| (0, size))
    }
    fn section_has_at(&self, name: &[u8]) -> bool {
        self.layout.section_has_at(name)
    }
    fn section_vma_processed(&self, name: &[u8]) -> bool {
        self.layout.section_vma_processed(name)
    }
    fn section_ref_processed(&self, section: &SectionRef) -> bool {
        self.layout.section_ref_processed(section)
    }
    fn section_lma(&self, _name: &[u8], _scope: Option<&SectionRef>) -> Option<u64> {
        if !self.lld() {
            self.unresolved.set(true);
        }
        Some(0)
    }
    fn section_align(&self, name: &[u8]) -> Option<u64> {
        if self.evaluation == Evaluation::PartialFlags && !self.lld() {
            self.unresolved.set(true);
        }
        self.layout
            .section_align(name)
            .map(|align| if self.lld() && self.evaluation != Evaluation::Address { 1 } else { align })
            .or_else(|| self.lld().then_some(1))
    }
    fn region_origin(&self, name: &[u8]) -> Option<u64> {
        if self.lld() && self.evaluation != Evaluation::Address && self.script.is_some() {
            self.early_region::<false>(name)
        } else {
            self.region(name).map(|(origin, _)| origin)
        }
    }
    fn region_length(&self, name: &[u8]) -> Option<u64> {
        if self.lld() && self.evaluation != Evaluation::Address && self.script.is_some() {
            self.early_region::<true>(name)
        } else {
            self.region(name).map(|(_, length)| length)
        }
    }
    fn region(&self, name: &[u8]) -> Option<(u64, u64)> {
        let name = self.script.map_or(name, |script| script.source.region_of(name));
        // PHDR callers own these diagnostics; intercept defaults before the
        // layout hook queues a second lazy warning.
        let missing = !self.lld()
            && self.script.is_some_and(|script| !script.source.regions().iter().any(|region| region.name == name));
        if !missing && let Some(region) = self.layout.region(name) {
            return Some(region);
        }
        if self.lld() {
            return None;
        }
        if let Some(ScriptContext { source, warnings: Some(warnings) }) = self.script
            && source.lazy_warnings.claim_missing_region(name)
        {
            warnings.borrow_mut().push(format!("memory region `{}` not declared", String::from_utf8_lossy(name)));
        }
        Some((0, u64::MAX))
    }
    fn headers_size(&self) -> u64 {
        if self.evaluation == Evaluation::PartialFlags && !self.lld() {
            self.unresolved.set(true);
        }
        if self.lld() { self.class.header_size() } else { 0 }
    }
    fn max_page_size(&self) -> u64 {
        self.layout.max_page_size()
    }
    fn common_page_size(&self) -> u64 {
        self.layout.common_page_size()
    }
    fn segment_start(&self, name: &str) -> Option<u64> {
        self.layout.segment_start(name)
    }
    // PHDR expressions are evaluated before any section is placed: there is
    // no location counter, symbol base, DATA_SEGMENT state or deferred
    // assignment to forward, and nothing to roll back.
    fn effect_checkpoint(&self) -> Option<Box<dyn FnOnce() + '_>> {
        None
    }
    fn dot_section(&self) -> Option<SectionRef> {
        None
    }
    fn dot_provenance(&self) -> DotProvenance {
        DotProvenance::Absolute
    }
    fn symbol_section(&self, _name: &[u8]) -> Option<SectionRef> {
        None
    }
    fn symbol_provenance(&self, _name: &[u8]) -> (Option<SectionRef>, SymbolOrigin) {
        (None, SymbolOrigin::Ordinary)
    }
    fn symbol_from_dot(&self, _name: &[u8]) -> bool {
        false
    }
    fn sane_expr(&self) -> bool {
        false
    }
    fn note_relro_end(&self, _raw: u64, _rounded: u64, _prefix_end: u64) {}
    fn note_headers_read(&self) {}
    fn note_data_segment(&self, _addr: u64, _max_page: u64) {}
    fn data_segment_page_size(&self) -> u64 {
        self.max_page_size()
    }
    fn relro_adjustment(&self) -> Option<RelroAdjustment> {
        None
    }
    fn relro_enabled(&self) -> bool {
        true
    }
    fn note_assert(&self, _msg: &[u8]) -> bool {
        true
    }
    fn defers(&self, _name: &[u8]) -> bool {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_script_env::BaseEnv;
    struct Inputs(bool);
    impl BaseEnv for Inputs {
        fn lld(&self) -> bool {
            self.0
        }
        fn dot(&self) -> u64 {
            0x600000
        }
        fn symbol(&self, name: &[u8]) -> Option<u64> {
            match name {
                b"chosen" | b"permission" => Some(5),
                b"_start" => Some(0x600000),
                _ => None,
            }
        }
        fn section(&self, name: &[u8]) -> Option<(u64, u64)> {
            (name == b".text").then_some((0x600000, 12))
        }
        fn section_align(&self, name: &[u8]) -> Option<u64> {
            (name == b".text").then_some(4)
        }
        fn region(&self, name: &[u8]) -> Option<(u64, u64)> {
            (name == b"FLASH").then_some((0x800000, 0x10000))
        }
        fn headers_size(&self) -> u64 {
            176
        }
        fn max_page_size(&self) -> u64 {
            4096
        }
        fn common_page_size(&self) -> u64 {
            4096
        }
    }
    fn value<const FLAGS: bool>(text: &str, lld: bool) -> bald_error_core::Result<u64> {
        evaluate::<FLAGS>(
            &bald_script_parse::parse_expression_for(text, lld).unwrap(),
            &Inputs(lld),
            ElfClass::Elf64,
            None,
        )
    }
    #[test]
    fn permissions_observe_input_definitions_and_frontend_phase() {
        for (text, gnu, lld) in [
            ("4 | DEFINED(_start)", Some(5), Some(4)),
            ("chosen", Some(5), None),
            ("permission", Some(5), None),
            ("5 | (_start & 0)", Some(5), None),
            (". == 0 ? 5 : 4", Some(5), None),
            ("5 | (ADDR(.text) >> 20)", Some(0), Some(5)),
            ("5 | (LOADADDR(.text) >> 20)", Some(0), Some(5)),
            ("SIZEOF(.text)", Some(12), Some(0)),
            ("ALIGNOF(.text)", Some(4), Some(1)),
            ("5 | missing", Some(0), None),
            ("1 ? 5 : missing", Some(5), Some(5)),
            ("ORIGIN(FLASH) == 0x800000 ? 5 : 6", Some(5), Some(5)),
            ("5 | ADDR(.missing)", Some(0), Some(5)),
            ("5 | LOADADDR(.missing)", Some(0), Some(5)),
            ("SIZEOF(.missing)", Some(0), Some(0)),
            ("ALIGNOF(.missing)", Some(0), Some(1)),
        ] {
            assert_eq!(value::<true>(text, false).ok(), gnu, "GNU FLAGS({text})");
            assert_eq!(value::<true>(text, true).ok(), lld, "LLD FLAGS({text})");
        }
    }
    #[test]
    fn physical_addresses_keep_final_symbols_and_early_section_queries() {
        for (text, gnu, lld) in [
            ("chosen", Some(5), Some(5)),
            (".", Some(0), None),
            ("0x800000 + ADDR(.text)", Some(0), Some(0x800000)),
            ("0x800000 + LOADADDR(.text)", Some(0), Some(0x800000)),
            ("SIZEOF(.text)", Some(12), Some(0)),
            ("ALIGNOF(.text)", Some(4), Some(4)),
            ("SIZEOF_HEADERS", Some(0), Some(64)),
            ("missing", Some(0), None),
            ("5 | ADDR(.missing)", Some(0), Some(5)),
            ("5 | LOADADDR(.missing)", Some(0), Some(5)),
            ("SIZEOF(.missing)", Some(0), Some(0)),
            ("ALIGNOF(.missing)", Some(0), Some(1)),
            ("1 ? 0x800000 : .", Some(0x800000), Some(0x800000)),
            ("ORIGIN(FLASH) + LENGTH(FLASH)", Some(0x810000), Some(0x810000)),
        ] {
            assert_eq!(value::<false>(text, false).ok(), gnu, "GNU AT({text})");
            assert_eq!(value::<false>(text, true).ok(), lld, "LLD AT({text})");
        }
        assert!(value::<false>("1 / (chosen - 5)", false).is_err());
        assert_eq!(value::<true>("ORIGIN(missing)", false).unwrap(), 0);
        assert_eq!(value::<true>("5 + ORIGIN(missing)", false).unwrap(), 5);
        assert_eq!(value::<true>("LENGTH(missing)", false).unwrap(), u64::MAX);
        assert_eq!(value::<false>("LENGTH(missing)", false).unwrap(), u64::MAX);
        assert!(value::<true>("ORIGIN(missing)", true).is_err());
        let length = bald_script_parse::parse_expression("LENGTH(missing)").unwrap();
        assert_eq!(evaluate::<true>(&length, &Inputs(false), ElfClass::Elf32, None).unwrap(), u64::MAX);
        let shifted = bald_script_parse::parse_expression("LENGTH(missing) >> 32").unwrap();
        assert_eq!(evaluate::<false>(&shifted, &Inputs(false), ElfClass::Elf32, None).unwrap(), u64::from(u32::MAX));
        assert_eq!(evaluate::<false>(&length, &Inputs(false), ElfClass::Elf32, None).unwrap(), u64::from(u32::MAX));
    }
    #[test]
    fn implicit_align_preserves_lazy_explicit_dot_and_symbol_phases() {
        for (text, at, flags) in [
            ("ALIGN(0x1000)", Some(0), Some(0)),
            ("ALIGN(., 0x1000)", None, None),
            ("ALIGN(0x400123, 0x1000)", Some(0x401000), Some(0x401000)),
            ("1 ? ALIGN(0x1000) : .", Some(0), Some(0)),
            ("0 ? ALIGN(0x1000) : .", None, None),
            ("ALIGN(1 ? 0x1000 : .)", Some(0), Some(0)),
            ("ALIGN(0 ? 0x1000 : .)", None, None),
            ("0 ? ORIGIN(missing) : ALIGN(0x1000)", Some(0), Some(0)),
            ("1 ? ORIGIN(missing) : ALIGN(0x1000)", None, None),
            ("ALIGN(chosen - 1)", Some(0), None),
            ("1 ? 5 : ALIGN(1 / 0)", Some(5), Some(5)),
        ] {
            for class in [ElfClass::Elf32, ElfClass::Elf64] {
                let expression = bald_script_parse::parse_expression_for(text, true).unwrap();
                assert_eq!(
                    evaluate::<false>(&expression, &Inputs(true), class, None).ok(),
                    at,
                    "AT {text}, class={class:?}"
                );
                assert_eq!(
                    evaluate::<true>(&expression, &Inputs(true), class, None).ok(),
                    flags,
                    "FLAGS {text}, class={class:?}"
                );
            }
        }
        let source = bald_script_parse::parse_linking_for(
            "MEMORY { BASE : ORIGIN = 0x800000, LENGTH = 65536 FLASH : ORIGIN = (1 ? ALIGN(4096) : .), LENGTH = (0 ? ORIGIN(BASE) : ALIGN(4096) + 64) } SECTIONS { .text : { BYTE(1) } }",
            None, false, true,
        ).unwrap().sections.unwrap();
        for (text, expected) in [("ORIGIN(FLASH)", 0), ("LENGTH(FLASH)", 64)] {
            let expression = bald_script_parse::parse_expression_for(text, true).unwrap();
            assert_eq!(
                evaluate::<true>(
                    &expression,
                    &Inputs(true),
                    ElfClass::Elf64,
                    Some(ScriptContext { source: &source, warnings: None })
                )
                .unwrap(),
                expected
            );
        }
    }
    #[test]
    fn missing_region_warnings_belong_to_the_script() {
        let expression = bald_script_parse::parse_expression("LENGTH(missing)").unwrap();
        let warnings = RefCell::new(Vec::new());
        for _ in 0..2 {
            let source = bald_script_parse::parse_linking_for("SECTIONS { .text : { BYTE(1) } }", None, false, false)
                .unwrap()
                .sections
                .unwrap();
            let script = Some(ScriptContext { source: &source, warnings: Some(&warnings) });
            assert_eq!(evaluate::<true>(&expression, &Inputs(false), ElfClass::Elf64, script).unwrap(), u64::MAX);
            assert_eq!(evaluate_partial_flags(&expression, &Inputs(false), ElfClass::Elf64, script).unwrap(), u64::MAX);
        }
        assert_eq!(*warnings.borrow(), ["memory region `missing` not declared"; 2]);
    }
    #[test]
    fn lld_flags_region_fields_use_early_values_independently() {
        let source = bald_script_parse::parse_linking_for(
            "chosen = 5; MEMORY { FLASH : ORIGIN = chosen * 0x200000, LENGTH = 65536 } SECTIONS { .text : { BYTE(1) } }",
            None, false, true,
        ).unwrap().sections.unwrap();
        let expression = |text| bald_script_parse::parse_expression_for(text, true).unwrap();
        let evaluate_flags = |text| {
            evaluate::<true>(
                &expression(text),
                &Inputs(true),
                ElfClass::Elf64,
                Some(ScriptContext { source: &source, warnings: None }),
            )
        };
        assert!(evaluate_flags("ORIGIN(FLASH)").unwrap_err().to_string().contains("chosen"));
        assert_eq!(evaluate_flags("LENGTH(FLASH)").unwrap(), 65536);
        assert_eq!(evaluate_flags("0 ? ORIGIN(FLASH) : 5").unwrap(), 5);
        assert_eq!(
            evaluate::<false>(
                &expression("ORIGIN(FLASH)"),
                &Inputs(true),
                ElfClass::Elf64,
                Some(ScriptContext { source: &source, warnings: None }),
            )
            .unwrap(),
            0x800000
        );
    }
}

#[cfg(test)]
mod partial_tests {
    use super::*;
    use bald_script_env::BaseEnv;
    struct Inputs(bool);
    impl BaseEnv for Inputs {
        fn lld(&self) -> bool {
            self.0
        }
        fn dot(&self) -> u64 {
            0
        }
        fn headers_size(&self) -> u64 {
            64
        }
        fn max_page_size(&self) -> u64 {
            4096
        }
        fn common_page_size(&self) -> u64 {
            4096
        }
        fn symbol(&self, name: &[u8]) -> Option<u64> {
            (name == b"chosen").then_some(5)
        }
        fn defined(&self, name: &[u8]) -> bool {
            name == b"chosen"
        }
        fn section(&self, name: &[u8]) -> Option<(u64, u64)> {
            (name == b".text").then_some((0x400000, 12))
        }
        fn region(&self, name: &[u8]) -> Option<(u64, u64)> {
            (name == b"FLASH").then_some((0x800000, 65536))
        }
    }
    /// An unoptimized build needs more than a test thread's 2 MiB for all levels.
    #[test]
    fn region_chains_that_read_each_region_twice() {
        std::thread::Builder::new().stack_size(16 << 20).spawn(check_region_chains).unwrap().join().unwrap();
    }
    fn check_region_chains() {
        use bald_script_decls::MemoryRegion;
        let read = |index: usize| Expr::Origin(format!("r{index}").into());
        let sum = |a, b| Expr::Bin(bald_script_operators::BinOp::Or, Box::new(a), Box::new(b));
        let regions = (0..300)
            .map(|index| {
                let origin = if index == 0 { Expr::Num(5) } else { sum(read(index - 1), read(index - 1)) };
                MemoryRegion { origin, ..MemoryRegion::implicit(format!("r{index}").into()) }
            })
            .collect();
        let source = Sections::from_parsed(vec![], vec![], vec![], regions, vec![], vec![]);
        let script = Some(ScriptContext { source: &source, warnings: None });
        let value = |expression| evaluate::<true>(&expression, &Inputs(true), ElfClass::Elf64, script);
        assert_eq!(value(read(REGION_LEVELS - 1)).unwrap(), 5);
        assert!(value(read(REGION_LEVELS)).is_err());
        // The nested one was already read, by itself.
        assert!(value(sum(read(REGION_LEVELS - 1), read(REGION_LEVELS))).is_err());
        assert_eq!(value(sum(read(40), read(REGION_LEVELS - 1))).unwrap(), 5);
    }
    #[test]
    fn flags_are_checked_even_without_a_program_header_table() {
        for (text, gnu, lld) in [
            ("5", Some(5), Some(5)),
            ("chosen", Some(5), None),
            ("missing", None, None),
            ("SIZEOF(.text)", None, Some(0)),
            ("ADDR(.text)", None, Some(0)),
            ("1 ? 5 : SIZEOF(.text)", Some(5), Some(5)),
            ("DEFINED(chosen)", Some(1), Some(0)),
            ("ORIGIN(FLASH)", Some(0x800000), Some(0x800000)),
            ("5 + ORIGIN(missing)", Some(5), None),
        ] {
            for (personality, expected) in [(false, gnu), (true, lld)] {
                let expression = bald_script_parse::parse_expression_for(text, personality).unwrap();
                assert_eq!(
                    evaluate_partial_flags(&expression, &Inputs(personality), ElfClass::Elf64, None).ok(),
                    expected,
                    "lld={personality} {text}"
                );
            }
        }
    }
}

#[cfg(test)]
mod member_decisions {
    use super::*;
    use bald_script_env_methods::probe::Distinct;
    use bald_script_env_methods::{Hook, Query};

    #[test]
    fn every_env_member_has_an_explicit_phase_decision() {
        let probe = Distinct::default();
        let phase = Phase {
            layout: &probe,
            evaluation: super::Evaluation::Address,
            class: ElfClass::Elf64,
            unresolved: Cell::new(false),
            dot_used: Cell::new(false),
            script: None,
            region_depth: Cell::new(0),
            region_deepest: Cell::new(0),
            region_values: RefCell::default(),
            region_error: RefCell::new(None),
        };
        for query in Query::ALL {
            let forward = match query {
                Query::SectionHasAt
                | Query::SectionVmaProcessed
                | Query::SectionRefProcessed
                | Query::Lld
                | Query::Symbol
                | Query::Defined
                | Query::SectionIdentity
                | Query::Region
                | Query::MaxPageSize
                | Query::CommonPageSize
                | Query::SegmentStart
                | Query::SectionAlign => true,
                // Fields come from the paired final region, or from early
                // MEMORY values for LLD FLAGS; never the layout's cursor walk.
                Query::RegionOrigin | Query::RegionLength => false,
                // The PHDRS phase has no location counter and zero section
                // VMAs, so placement provenance and dialect bases cannot
                // change a value; sizes, headers and existence follow the
                // frontend phase rather than the final layout.
                Query::AssignmentName
                | Query::Dot
                | Query::AlignDot
                | Query::DotSection
                | Query::DotProvenance
                | Query::SymbolSection
                | Query::SymbolProvenance
                | Query::SymbolFromDot
                | Query::SaneExpr
                | Query::Section
                | Query::SectionRef
                | Query::SectionExists
                | Query::SectionLma
                | Query::HeadersSize => false,
                // Final layout is settled: no forward-reference deferral.
                // DATA_SEGMENT_* here neither replays nor joins the layout's
                // data-segment state; it uses the trait's GNU defaults.
                Query::Defers | Query::RelroAdjustment | Query::RelroEnabled | Query::DataSegmentPageSize => false,
            };
            assert!(!forward || probe.forwards(&phase, query), "{query:?}");
        }
        for hook in Hook::ALL {
            let forward = match hook {
                // PHDRS expressions must not record layout effects or join
                // the layout's convergence transaction; ASSERT fails here.
                Hook::EffectCheckpoint
                | Hook::NoteRelroEnd
                | Hook::NoteHeadersRead
                | Hook::NoteDataSegment
                | Hook::NoteAssert => false,
            };
            assert_eq!(probe.forwards_hook(&phase, hook), forward, "{hook:?}");
        }
    }
}
