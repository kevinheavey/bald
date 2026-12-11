#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Elf,
    MachO,
    Pe,
    Wasm,
}

impl Kind {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Elf => "elf",
            Self::MachO => "macho",
            Self::Pe => "pe",
            Self::Wasm => "wasm",
        }
    }
}

pub(super) struct Target {
    pub(super) name: &'static str,
    pub(super) kind: Kind,
    pub(super) triple: &'static str,
    pub(super) arch: &'static str,
}

pub(super) const TARGETS: &[Target] = &[
    Target { name: "elf-arm", kind: Kind::Elf, triple: "armv7-linux-gnueabihf", arch: "arm" },
    Target { name: "elf-armeb", kind: Kind::Elf, triple: "armeb-linux-gnueabi", arch: "armeb" },
    Target { name: "elf-riscv32", kind: Kind::Elf, triple: "riscv32-linux-gnu", arch: "riscv32" },
    Target { name: "elf-loongarch64", kind: Kind::Elf, triple: "loongarch64-linux-gnu", arch: "loongarch64" },
    Target { name: "elf-s390x", kind: Kind::Elf, triple: "s390x-linux-gnu", arch: "s390x" },
    Target { name: "elf-sparc64", kind: Kind::Elf, triple: "sparcv9-linux-gnu", arch: "sparc64" },
    Target { name: "elf-m68k", kind: Kind::Elf, triple: "m68k-linux-gnu", arch: "m68k" },
    Target { name: "elf-ppc32", kind: Kind::Elf, triple: "powerpc-linux-gnu", arch: "ppc32" },
    Target { name: "elf-ppc64be", kind: Kind::Elf, triple: "powerpc64-linux-gnu", arch: "ppc64be" },
    Target { name: "elf-x64", kind: Kind::Elf, triple: "x86_64-linux-gnu", arch: "x86_64" },
    Target { name: "elf-arm64", kind: Kind::Elf, triple: "aarch64-linux-gnu", arch: "arm64" },
    Target { name: "elf-riscv64", kind: Kind::Elf, triple: "riscv64-linux-gnu", arch: "riscv64" },
    Target { name: "elf-i386", kind: Kind::Elf, triple: "i386-linux-gnu", arch: "i386" },
    Target { name: "elf-arm64be", kind: Kind::Elf, triple: "aarch64_be-linux-gnu", arch: "arm64be" },
    Target { name: "elf-ppc64le", kind: Kind::Elf, triple: "powerpc64le-linux-gnu", arch: "ppc64le" },
    Target { name: "macho-x64", kind: Kind::MachO, triple: "x86_64-apple-macos11", arch: "x86_64" },
    Target { name: "macho-arm64", kind: Kind::MachO, triple: "arm64-apple-macos11", arch: "arm64" },
    Target { name: "pe-x64", kind: Kind::Pe, triple: "x86_64-pc-windows-msvc", arch: "x86_64" },
    Target { name: "pe-arm64", kind: Kind::Pe, triple: "aarch64-pc-windows-msvc", arch: "arm64" },
    Target { name: "pe-i386", kind: Kind::Pe, triple: "i686-pc-windows-msvc", arch: "i386" },
    Target { name: "wasm32", kind: Kind::Wasm, triple: "wasm32", arch: "wasm32" },
    Target { name: "wasm64", kind: Kind::Wasm, triple: "wasm64", arch: "wasm64" },
];

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum LinkOption {
    Default,
    Relocatable,
    EmitRelocs,
    Icf,
    Classic,
    Map,
    BuildId,
}

#[derive(Clone, Copy)]
pub(super) enum Edit {
    Steps(usize),
    Helper(bool),
    Array(u32),
    Call(bool),
    Constant(i32),
    Data(i32),
    String(&'static str),
    NewData(bool),
}

impl Edit {
    pub(super) fn label(self) -> String {
        let boolean = |value| if value { "True" } else { "False" };
        match self {
            Self::Steps(value) => format!("steps-{value}"),
            Self::Helper(value) => format!("helper-{}", boolean(value)),
            Self::Array(value) => format!("array-{value}"),
            Self::Call(value) => format!("call-{}", boolean(value)),
            Self::Constant(value) => format!("constant-{value}"),
            Self::Data(value) => format!("data-{value}"),
            Self::String(value) => format!("string-{value}"),
            Self::NewData(value) => format!("new_data-{}", boolean(value)),
        }
    }
}

pub(super) struct Scenario {
    pub(super) name: &'static str,
    pub(super) edits: &'static [Edit],
    pub(super) option: LinkOption,
    pub(super) debug: bool,
    pub(super) archive: bool,
    pub(super) policy_boundary: bool,
    pub(super) changed_files: usize,
    pub(super) payload_mib: usize,
    pub(super) pure: bool,
    pub(super) ballast_mib: usize,
    pub(super) pointer: bool,
    pub(super) pointer_addend: i32,
    pub(super) tail: bool,
    pub(super) recover_maps: bool,
    pub(super) fold_candidate: bool,
}

impl Scenario {
    const DEFAULT: Self = Self {
        name: "",
        edits: &[],
        option: LinkOption::Default,
        debug: false,
        archive: false,
        policy_boundary: false,
        changed_files: 0,
        payload_mib: 0,
        pure: false,
        ballast_mib: 0,
        pointer: false,
        pointer_addend: 0,
        tail: false,
        recover_maps: false,
        fold_candidate: false,
    };

    pub(super) fn applies_to(&self, target: &Target) -> bool {
        if self.policy_boundary {
            return match target.name {
                "elf-x64" => !matches!(self.payload_mib, 15 | 17),
                "macho-arm64" => matches!(self.payload_mib, 15 | 17),
                _ => false,
            };
        }
        (self.option != LinkOption::EmitRelocs || target.kind == Kind::Wasm)
            && (!self.tail || target.kind == Kind::MachO)
            && (self.pointer_addend == 0 || target.name == "macho-x64")
            && (!self.pointer || target.kind == Kind::MachO)
            && (target.kind != Kind::Pe || !matches!(self.option, LinkOption::Relocatable | LinkOption::BuildId))
            && (target.kind != Kind::MachO || self.option != LinkOption::BuildId)
            && (target.kind != Kind::Wasm || self.option != LinkOption::Icf)
    }
}

pub(super) const SCENARIOS: &[Scenario] = &[
    Scenario {
        name: "partial-growth",
        edits: &[Edit::Steps(80), Edit::Steps(160)],
        option: LinkOption::Relocatable,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "partial-added-function",
        edits: &[Edit::Helper(true)],
        option: LinkOption::Relocatable,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "partial-data-growth",
        edits: &[Edit::Array(8), Edit::Array(16)],
        option: LinkOption::Relocatable,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "emitted-reloc-growth",
        edits: &[Edit::Steps(80), Edit::Steps(160)],
        option: LinkOption::EmitRelocs,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "emitted-reloc-added-call",
        edits: &[Edit::Call(true)],
        option: LinkOption::EmitRelocs,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "icf-fold-unfold",
        edits: &[Edit::Constant(8), Edit::Constant(9)],
        option: LinkOption::Icf,
        fold_candidate: true,
        ..Scenario::DEFAULT
    },
    Scenario { name: "constant", edits: &[Edit::Constant(8), Edit::Constant(9)], ..Scenario::DEFAULT },
    Scenario { name: "data", edits: &[Edit::Data(12), Edit::Data(13)], ..Scenario::DEFAULT },
    Scenario { name: "small-growth", edits: &[Edit::Steps(1), Edit::Steps(2)], ..Scenario::DEFAULT },
    Scenario { name: "pure-growth", edits: &[Edit::Steps(1), Edit::Steps(2)], pure: true, ..Scenario::DEFAULT },
    Scenario {
        name: "moved-function-address",
        edits: &[Edit::Steps(80), Edit::Steps(160)],
        pure: true,
        pointer: true,
        option: LinkOption::Classic,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "moved-function-address-positive",
        edits: &[Edit::Steps(80), Edit::Steps(160)],
        pure: true,
        pointer: true,
        pointer_addend: 65536,
        option: LinkOption::Classic,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "moved-function-address-negative",
        edits: &[Edit::Steps(80), Edit::Steps(160)],
        pure: true,
        pointer: true,
        pointer_addend: -65536,
        option: LinkOption::Classic,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "tail-function-address",
        edits: &[Edit::Steps(80), Edit::Steps(160)],
        pure: true,
        pointer: true,
        option: LinkOption::Classic,
        tail: true,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "tail-address-positive",
        edits: &[Edit::Steps(80), Edit::Steps(160)],
        pure: true,
        pointer: true,
        pointer_addend: 65536,
        option: LinkOption::Classic,
        tail: true,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "tail-address-negative",
        edits: &[Edit::Steps(80), Edit::Steps(160)],
        pure: true,
        pointer: true,
        pointer_addend: -65536,
        option: LinkOption::Classic,
        tail: true,
        ..Scenario::DEFAULT
    },
    Scenario { name: "slot-overflow", edits: &[Edit::Steps(80), Edit::Steps(160)], ..Scenario::DEFAULT },
    Scenario { name: "added-function", edits: &[Edit::Helper(true)], ..Scenario::DEFAULT },
    Scenario { name: "added-call", edits: &[Edit::Call(true)], ..Scenario::DEFAULT },
    Scenario { name: "data-growth", edits: &[Edit::Array(8), Edit::Array(16)], ..Scenario::DEFAULT },
    Scenario {
        name: "string-edit",
        edits: &[Edit::String("omega"), Edit::String("a much longer literal")],
        ..Scenario::DEFAULT
    },
    Scenario { name: "added-data", edits: &[Edit::NewData(true)], ..Scenario::DEFAULT },
    Scenario { name: "debug-constant", edits: &[Edit::Constant(8)], debug: true, ..Scenario::DEFAULT },
    Scenario { name: "debug-growth", edits: &[Edit::Steps(1), Edit::Steps(2)], debug: true, ..Scenario::DEFAULT },
    Scenario { name: "archive-constant", edits: &[Edit::Constant(8)], archive: true, ..Scenario::DEFAULT },
    Scenario { name: "archive-added-function", edits: &[Edit::Helper(true)], archive: true, ..Scenario::DEFAULT },
    Scenario { name: "icf", edits: &[Edit::Constant(8)], option: LinkOption::Icf, ..Scenario::DEFAULT },
    Scenario { name: "map", edits: &[Edit::Constant(8)], option: LinkOption::Map, ..Scenario::DEFAULT },
    Scenario {
        name: "map-recovery",
        edits: &[Edit::Constant(8), Edit::Constant(9)],
        option: LinkOption::Map,
        recover_maps: true,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "map-growth",
        edits: &[Edit::Steps(80), Edit::Steps(160)],
        option: LinkOption::Map,
        ..Scenario::DEFAULT
    },
    Scenario { name: "relocatable", edits: &[Edit::Constant(8)], option: LinkOption::Relocatable, ..Scenario::DEFAULT },
    Scenario {
        name: "content-build-id",
        edits: &[Edit::Constant(8)],
        option: LinkOption::BuildId,
        ..Scenario::DEFAULT
    },
];

pub(super) const POLICIES: &[Scenario] = &[
    Scenario {
        name: "policy-128-files",
        edits: &[Edit::Constant(8)],
        policy_boundary: true,
        changed_files: 128,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "policy-129-files",
        edits: &[Edit::Constant(8)],
        policy_boundary: true,
        changed_files: 129,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "policy-63MiB",
        edits: &[Edit::Constant(8)],
        policy_boundary: true,
        payload_mib: 63,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "policy-65MiB",
        edits: &[Edit::Constant(8)],
        policy_boundary: true,
        payload_mib: 65,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "policy-15MiB",
        edits: &[Edit::Constant(8)],
        policy_boundary: true,
        payload_mib: 15,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "policy-17MiB",
        edits: &[Edit::Constant(8)],
        policy_boundary: true,
        payload_mib: 17,
        ..Scenario::DEFAULT
    },
    Scenario {
        name: "policy-17MiB-low-share",
        edits: &[Edit::Constant(8)],
        policy_boundary: true,
        payload_mib: 17,
        ballast_mib: 128,
        ..Scenario::DEFAULT
    },
];
