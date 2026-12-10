//! A fresh process for each set of dlopen/TLS assertions.
use std::ffi::{CStr, CString, c_char, c_int, c_void};
use std::mem::MaybeUninit;
use std::ptr::{self, NonNull};

const LAZY: c_int = 1;
const NOW: c_int = 2;
const GLOBAL: c_int = 0x100;
const TLS_MODID: c_int = 9;

unsafe extern "C" {
    fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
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
        other => panic!("unknown TLS case {other:?}"),
    }
}
