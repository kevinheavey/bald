use crate::support::Fixture;

fn run_case(name: &str, config: &[&str]) {
    let Some(t) = Fixture::new() else { return };
    std::fs::create_dir(t.dir.path("scan")).unwrap();
    std::fs::write(t.dir.path("scan/alpha"), b"1").unwrap();
    std::fs::write(t.dir.path("scan/beta"), b"12").unwrap();
    let mut config = config.to_vec();
    if name == "t_findfirst" && !cfg!(windows) && t.ucrt() {
        config.push("wine_ucrt");
    }
    let image = t.exe(name, "directory.rs", &config, &[]);
    t.expect(&image, &[], 0, "");
}

#[test]
fn t_findfirst() {
    run_case("t_findfirst", &["find_first"]);
}

#[test]
fn t_readdir() {
    run_case("t_readdir", &["read_dir"]);
}

#[test]
fn t_wreaddir() {
    run_case("t_wreaddir", &["read_dir", "wide"]);
}
