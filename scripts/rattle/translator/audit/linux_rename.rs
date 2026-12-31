// The audit supplies both raw path arguments in a private directory. Files
// are used so that the negative controls can include embedded NUL bytes.
use std::ffi::OsStr;
use std::io::ErrorKind;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

fn main() {
    let from = std::fs::read("left").unwrap();
    let to = std::fs::read("right").unwrap();
    let a = Path::new(OsStr::from_bytes(&from));
    let b = Path::new(OsStr::from_bytes(&to));
    let result = match std::env::args().nth(1).unwrap().as_str() {
        "package" => bald_output_rename::rename(a, b),
        "borrowed" => rt_rename::rename(a, b),
        "owned" => rt_rename::rename(a.to_owned(), b.to_owned()),
        "mixed" => rt_rename::rename(&a.to_owned(), b),
        "text" => rt_rename::rename(a.to_str().unwrap(), b.to_str().unwrap().to_owned()),
        "buffers" => rt_rename::rename(&a.to_owned(), &b.to_owned()),
        "nested" => rt_rename::rename(&a, &b),
        "strings" => rt_rename::rename(a.to_str().unwrap().to_owned(), &b.to_str().unwrap().to_owned()),
        "owned_os" => rt_rename::rename(a.as_os_str().to_owned(), b.as_os_str().to_owned()),
        "os" => rt_rename::rename(a.as_os_str(), b.as_os_str()),
        _ => panic!("unexpected path form"),
    };
    match result {
        Ok(()) => println!("ok"),
        Err(e) => match e.raw_os_error() {
            Some(code) => println!("error {}", code),
            None => {
                assert_eq!(e.kind(), ErrorKind::InvalidInput);
                println!("invalid {}", e);
            }
        },
    }
}
