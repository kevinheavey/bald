use crate::support::Fixture;

fn run_case(name: &str, config: &str) {
    let Some(t) = Fixture::new() else { return };
    if config == "lfs" {
        std::fs::write(t.dir.path("fixture.txt"), b"0123456789").unwrap();
    }
    let image = t.exe(name, "file_io.rs", &[config], &[]);
    if let Some(out) = t.execute(&image, &[]) {
        if matches!(config, "text_seek" | "seeko") && out.status.code() == Some(77) {
            eprintln!("skipping: {name}: not enough disk space for the upstream file offsets");
            return;
        }
        assert!(out.status.success(), "{name}: {out:?}");
        assert!(out.stdout.is_empty(), "{name}: {out:?}");
        if config == "stderr_buffering" {
            assert_eq!(String::from_utf8_lossy(&out.stderr).replace("\r\n", "\n"), "hello world!\n");
        }
    }
}

macro_rules! test_file {
    ($($name:ident => $config:literal),+ $(,)?) => {
        $(
            #[test]
            fn $name() {
                run_case(stringify!($name), $config);
            }
        )+
    };
}

test_file!(
    t_fseeki64 => "text_seek",
    t_fseeki64_ftelli64 => "seek_tell",
    t_fseeko64 => "seeko",
    t_lseeki64 => "lseek",
    t_lfs => "lfs",
    t_tmpfile => "temporary",
    t_stderr_buffering => "stderr_buffering",
);
