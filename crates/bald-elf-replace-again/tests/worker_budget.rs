use bald_elf_replace_again::schedule::sized;
use bald_test_support_par::{install, par};

#[test]
fn respect_the_limit_before_any_link_pool_starts_and_reuse_an_installed_pool() {
    // With no metadata, an uncapped patch can use every CPU.
    let output = std::path::Path::new("");
    rayon::set_default_num_threads(8);
    bald_execution::set_explicit_workers(Some(1));
    let width = par(|par| sized(par, output, |_| rayon::current_num_threads()));
    assert_eq!(width, 1);

    let active = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    let width = install(&active, |par| sized(par, output, |_| rayon::current_num_threads()));
    assert_eq!(width, 2);
    bald_execution::set_explicit_workers(None);
}
