use crate::support::Fixture;

fn fault(name: &str, config: &[&str], exception_codes: &[u32]) {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe(name, "fault.rs", config, &[]);
    if let Some(out) = t.execute(&image, &[]) {
        assert!(
            exception_codes.iter().any(|&code| {
                let status = if cfg!(windows) { code as i32 } else { (code & 0xff) as i32 };
                out.status.code() == Some(status)
            }),
            "{name}: expected a Windows exception from the faulting fixture, {out:?}"
        );
    }
}

const INTEGER_DIVIDE_BY_ZERO: u32 = 0xc0000094;
const INTEGER_OVERFLOW: u32 = 0xc0000095;

#[test]
fn t_excpt_int_divzero() {
    fault("t_excpt_int_divzero", &[], &[INTEGER_DIVIDE_BY_ZERO]);
}

#[test]
fn t_excpt_int_divzero_thrd() {
    fault("t_excpt_int_divzero_thrd", &["worker"], &[INTEGER_DIVIDE_BY_ZERO]);
}

#[test]
fn t_excpt_int_overflow() {
    fault("t_excpt_int_overflow", &["division_overflow"], &[INTEGER_DIVIDE_BY_ZERO, INTEGER_OVERFLOW]);
}

#[test]
fn t_excpt_int_overflow_thrd() {
    fault("t_excpt_int_overflow_thrd", &["division_overflow", "worker"], &[INTEGER_DIVIDE_BY_ZERO, INTEGER_OVERFLOW]);
}

#[test]
fn t_nullptrexception() {
    fault("t_nullptrexception", &["null_fault"], &[0xc0000005]);
}

fn jump(name: &str, config: &[&str]) {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe(name, "jump.rs", config, &[]);
    t.expect(&image, &[], 0, "");
}

#[test]
fn t_setjmp() {
    jump("t_setjmp", &[]);
}

#[test]
fn t_setjmpex() {
    jump("t_setjmpex", &["extended"]);
}

#[test]
fn t_longjmp_unwind() {
    jump("t_longjmp_unwind", &["count_unwind"]);
}

#[test]
fn t_longjmp_nounwind() {
    jump("t_longjmp_nounwind", &["count_unwind", "no_unwind"]);
}

#[test]
fn t_sigv() {
    jump("t_sigv", &["signal_test"]);
}

#[test]
fn t_excpt_gcc_cpp() {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe("t_excpt_gcc_cpp", "gcc_exception.rs", &[], &[]);
    t.expect(&image, &[], 0, "");
}

#[test]
fn t_sigfpe() {
    let Some(t) = Fixture::new() else { return };
    let config = if cfg!(windows) { &["native_runtime"][..] } else { &[] };
    let image = t.exe("t_sigfpe", "sigfpe.rs", config, &[]);
    t.expect(&image, &[], 0, "");
}
