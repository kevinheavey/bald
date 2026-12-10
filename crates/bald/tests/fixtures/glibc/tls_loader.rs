//! A fresh process for each set of dlopen/TLS assertions.
use std::ffi::{CStr, CString, c_char, c_int, c_void};
use std::mem::MaybeUninit;
use std::ptr::{self, NonNull};

const LAZY: c_int = 1;
const NOW: c_int = 2;
const GLOBAL: c_int = 0x100;
const NEW_NAMESPACE: isize = -1;
const TLS_MODID: c_int = 9;

unsafe extern "C" {
    fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
    fn dlmopen(namespace: isize, path: *const c_char, mode: c_int) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> c_int;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
    fn dlinfo(handle: *mut c_void, request: c_int, result: *mut c_void) -> c_int;
}

fn error() -> String {
    let raw = unsafe { dlerror() };
    if raw.is_null() {
        return "no dlerror".to_owned();
    }
    unsafe { CStr::from_ptr(raw) }.to_string_lossy().into_owned()
}

struct Library(NonNull<c_void>);

impl Library {
    fn try_open(name: &str, mode: c_int) -> Result<Self, String> {
        let path = CString::new(format!("./{name}")).unwrap();
        NonNull::new(unsafe { dlopen(path.as_ptr(), mode) }).map(Self).ok_or_else(error)
    }

    fn open(name: &str, mode: c_int) -> Self {
        Self::try_open(name, mode).unwrap_or_else(|message| panic!("{name}: {message}"))
    }

    fn in_namespace(name: &str) -> Self {
        let path = CString::new(format!("./{name}")).unwrap();
        NonNull::new(unsafe { dlmopen(NEW_NAMESPACE, path.as_ptr(), NOW) })
            .map(Self)
            .unwrap_or_else(|| panic!("{name}: {}", error()))
    }

    fn symbol(&self, name: &CStr) -> NonNull<c_void> {
        NonNull::new(unsafe { dlsym(self.0.as_ptr(), name.as_ptr()) })
            .unwrap_or_else(|| panic!("{name:?}: {}", error()))
    }

    fn tls(&self, name: &CStr) -> *mut c_int {
        self.symbol(name).cast::<c_int>().as_ptr()
    }

    fn call(&self, name: &CStr) -> c_int {
        // The companion fixture declares each callable symbol with this ABI.
        let function: extern "C" fn() -> c_int = unsafe { std::mem::transmute(self.symbol(name)) };
        function()
    }

    fn tls_id(&self) -> usize {
        let mut id = MaybeUninit::<usize>::uninit();
        assert_eq!(unsafe { dlinfo(self.0.as_ptr(), TLS_MODID, id.as_mut_ptr().cast()) }, 0);
        unsafe { id.assume_init() }
    }
}

impl Drop for Library {
    fn drop(&mut self) {
        // The handle has one owned dlopen reference.
        assert_eq!(unsafe { dlclose(self.0.as_ptr()) }, 0);
    }
}

fn write_and_check(library: &Library, symbol: &CStr, value: c_int, preload_tls: bool) {
    let change: extern "C" fn(c_int, *mut c_int) -> c_int = unsafe { std::mem::transmute(library.symbol(c"change")) };
    let initial = if preload_tls {
        let data = library.tls(symbol);
        unsafe { data.write(value) };
        data
    } else {
        ptr::null_mut()
    };
    assert_eq!(change(value, initial), 0);
    let final_address = library.tls(symbol);
    if preload_tls {
        assert_eq!(initial, final_address);
    }
    assert_eq!(unsafe { final_address.read() }, 16);
}

fn tls_repeated() {
    let mut previous_id = None;
    for i in 0..10 {
        let library = Library::open("base.so", LAZY);
        let id = library.tls_id();
        assert_ne!(id, 0);
        assert_eq!(id, *previous_id.get_or_insert(id));
        assert_eq!(unsafe { library.tls(c"slot").read() }, 0);
        write_and_check(&library, c"slot", 42 + i, true);
    }
}

fn tls_nested(second_module: bool) {
    let mut previous_ids = None;
    for round in 0..10 {
        let parent = Library::open("parent.so", LAZY);
        let parent_id = parent.tls_id();
        assert_ne!(parent_id, 0);
        assert_eq!(parent.call(c"check_parent"), 0);
        if second_module {
            let second = Library::open("second.so", LAZY);
            let second_id = second.tls_id();
            assert_ne!(parent_id, second_id);
            assert_eq!((parent_id, second_id), *previous_ids.get_or_insert((parent_id, second_id)));
            write_and_check(&second, c"other", 21 + round, true);
            if round % 2 == 0 {
                drop(parent);
                drop(second);
            } else {
                drop(second);
                drop(parent);
            }
        } else {
            assert_eq!((parent_id, 0), *previous_ids.get_or_insert((parent_id, 0)));
        }
    }
}

fn tls_initial_after_dynamic() {
    let base = Library::open("base.so", LAZY | GLOBAL);
    let expected = base.tls(c"slot");
    match Library::try_open("request-ie.so", NOW | GLOBAL) {
        Ok(library) => {
            let address: extern "C" fn() -> *mut c_int = unsafe { std::mem::transmute(library.symbol(c"address")) };
            assert_eq!(address(), expected);
        }
        Err(message) => assert!(message.contains("static TLS block"), "{message}"),
    }
}

fn many_tls_modules() {
    let libraries = (0..20).map(|index| Library::open(&format!("module{index}.so"), LAZY)).collect::<Vec<_>>();
    for library in &libraries {
        assert_eq!(library.call(c"check"), 4);
    }
}

fn dynamic_value(library: &Library, expected: c_int) {
    assert_eq!(library.call(c"bump"), expected);
    assert_eq!(unsafe { library.tls(c"slot").read() }, expected);
}

fn concurrent_dynamic() {
    let barrier = std::sync::Barrier::new(2);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            barrier.wait();
            for _ in 0..32 {
                let library = Library::open("dynamic0.so", NOW);
                dynamic_value(&library, 1);
                assert_eq!(library.call(c"reset"), 0);
            }
        });
        barrier.wait();
        for _ in 0..64 {
            std::thread::spawn(|| {
                let library = Library::open("dynamic0.so", NOW);
                dynamic_value(&library, 1);
            })
            .join()
            .unwrap();
        }
    });
}

fn initial_exec(namespaces: bool) {
    let ready = std::sync::Barrier::new(2);
    std::thread::scope(|scope| {
        let (release, start) = std::sync::mpsc::channel();
        let ready = &ready;
        let blocked = scope.spawn(move || {
            ready.wait();
            if start.recv().is_err() {
                return;
            }
            for index in 0..2 {
                let library = Library::open(&format!("initial{index}.so"), NOW);
                dynamic_value(&library, 1);
            }
        });
        ready.wait();
        let namespace_libs = if namespaces {
            (0..3).map(|_| Library::in_namespace("dynamic0.so")).collect::<Vec<_>>()
        } else {
            Vec::new()
        };
        let dynamic = Library::open("dynamic0.so", NOW);
        dynamic_value(&dynamic, 1);
        for library in &namespace_libs {
            dynamic_value(library, 1);
        }
        let initial = (0..2).map(|index| Library::open(&format!("initial{index}.so"), NOW)).collect::<Vec<_>>();
        for library in &initial {
            dynamic_value(library, 1);
        }
        let err = Library::try_open("too-large.so", NOW).err().expect("exhausted static TLS still loaded");
        assert!(err.contains("static TLS block"), "{err}");
        release.send(()).unwrap();
        blocked.join().unwrap();
        for library in &initial {
            dynamic_value(library, 2);
        }
    });
}

fn many_dynamic() {
    let ready = std::sync::Barrier::new(2);
    std::thread::scope(|scope| {
        let (release, start) = std::sync::mpsc::channel();
        let ready = &ready;
        let before_load = scope.spawn(move || {
            ready.wait();
            if start.recv().is_err() {
                return;
            }
            for index in 0..32 {
                let library = Library::open(&format!("dynamic{index}.so"), NOW);
                dynamic_value(&library, 1);
            }
        });
        ready.wait();
        let libraries = (0..32).map(|index| Library::open(&format!("dynamic{index}.so"), NOW)).collect::<Vec<_>>();
        for library in &libraries {
            dynamic_value(library, 1);
        }
        release.send(()).unwrap();
        before_load.join().unwrap();
        for library in &libraries {
            dynamic_value(library, 2);
        }
    });
}

fn reuse_dynamic_ids() {
    let first = Library::open("dynamic0.so", NOW);
    let old = Library::open("dynamic1.so", NOW);
    let retained = Library::open("dynamic2.so", NOW);
    let old_id = old.tls_id();
    dynamic_value(&old, 1);
    drop(old);
    std::thread::spawn(move || {
        let replacement = Library::open("dynamic3.so", NOW);
        assert_eq!(replacement.tls_id(), old_id);
        dynamic_value(&replacement, 1);
    })
    .join()
    .unwrap();
    dynamic_value(&first, 1);
    dynamic_value(&retained, 1);
}

fn reject_executable() {
    for _ in 0..100 {
        let error = Library::try_open("executable", LAZY).err().expect("loaded an executable as a DSO");
        assert!(error.contains("cannot dynamically load") && error.contains("executable"), "{error}");
        std::thread::spawn(|| dynamic_value(&Library::open("dynamic0.so", NOW), 1)).join().unwrap();
    }
}

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("4") => write_and_check(&Library::open("base.so", LAZY), c"slot", 0, false),
        Some("5") => write_and_check(&Library::open("base.so", LAZY), c"slot", 42, true),
        Some("6") => tls_repeated(),
        Some("7") => tls_nested(false),
        Some("8") => tls_nested(true),
        Some("9") => {
            let left = Library::open("left.so", LAZY);
            let right = Library::open("right.so", LAZY);
            assert_ne!(left.tls_id(), right.tls_id());
        }
        Some("13") => {
            for _ in 0..1000 {
                let library = Library::open("parent.so", LAZY);
                assert_eq!(library.call(c"check_parent"), 0);
                assert_eq!(library.call(c"check_parent"), 2);
            }
        }
        Some("15") => {
            let error = Library::try_open("broken.so", NOW).err().expect("broken DSO loaded");
            assert!(error.contains("missing_tls_test_symbol"), "{error}");
            let successor = Library::open("request-ie.so", NOW);
            assert_eq!(successor.call(c"check"), 0);
        }
        Some("16") => tls_initial_after_dynamic(),
        Some("17") => assert_eq!(Library::open("parent.so", LAZY).call(c"check_parent"), 0),
        Some("18") => many_tls_modules(),
        Some("concurrent") => concurrent_dynamic(),
        Some("initial-exec") => initial_exec(false),
        Some("initial-exec-namespaces") => initial_exec(true),
        Some("many-dynamic") => many_dynamic(),
        Some("reuse-id") => reuse_dynamic_ids(),
        Some("reject-executable") => reject_executable(),
        Some("tls19") => assert_eq!(Library::open("entry.so", LAZY | GLOBAL).call(c"verify"), 0),
        Some("first-access") => {
            let lib = Library::open("dynamic0.so", NOW);
            std::thread::spawn(|| {
                let lib = Library::open("dynamic0.so", NOW);
                dynamic_value(&lib, 1);
                dynamic_value(&lib, 2);
            })
            .join()
            .unwrap();
            dynamic_value(&lib, 1);
        }
        other => panic!("unknown TLS case {other:?}"),
    }
}
