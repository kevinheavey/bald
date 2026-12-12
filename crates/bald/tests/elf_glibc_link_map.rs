//! Public link-map and address lookup coverage adapted from glibc's elf tests.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_libc::glibc_static_available;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_dynamic::driver::with_bald;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &TestDir, name: &str, objects: &[&Path], flags: &[&str]) -> PathBuf {
    let image = t.path(name);
    with_bald("cc", t)
        .args(objects)
        .args(flags)
        .output_file(&image)
        .checked_as(&format!("link object lookup fixture {name}"));
    image
}

fn library(t: &mut TestDir, name: &str, nodelete: bool) {
    let object = t.obj(
        &format!("{name}.c"),
        "int value = 42; int read_value(void) {return value;}",
        &["-fPIC", "-fasynchronous-unwind-tables"],
    );
    let soname = format!("-Wl,-soname,{name},--eh-frame-hdr");
    let mut flags = vec!["-shared", &soname];
    if nodelete {
        flags.push("-Wl,-z,nodelete");
    }
    link(t, name, &[&object], &flags);
}

const HEADER: &str = r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void *load(const char *file) {
    void *handle = dlopen(file, RTLD_NOW);
    if (!handle) { fputs(dlerror(), stderr); abort(); }
    return handle;
}
static void *symbol(void *handle, const char *name) {
    void *result = dlsym(handle, name);
    if (!result) { fputs(dlerror(), stderr); abort(); }
    return result;
}
static struct link_map *map_of(void *handle) {
    struct link_map *map;
    if (dlinfo(handle, RTLD_DI_LINKMAP, &map)) abort();
    return map;
}
static void mapped(void *address, struct link_map *expected) {
    struct dl_find_object object;
    if (_dl_find_object(address, &object)) abort();
    if (object.dlfo_link_map != expected) abort();
    if ((uintptr_t)address < (uintptr_t)object.dlfo_map_start ||
        (uintptr_t)address >= (uintptr_t)object.dlfo_map_end ||
        !object.dlfo_eh_frame) abort();
}
static void close_checked(void *handle) {
    if (dlclose(handle)) abort();
}
"#;

fn fixture(t: &mut TestDir, source: &str, static_link: bool) -> PathBuf {
    let source = format!("{HEADER}\n{source}");
    let main = t.obj("main.c", &source, &["-fPIE", "-fasynchronous-unwind-tables"]);
    let args = if static_link {
        &["-static", "-no-pie", "-ldl", "-Wl,--eh-frame-hdr"][..]
    } else {
        &["-pie", "-ldl", "-pthread", "-Wl,-rpath,$ORIGIN,--eh-frame-hdr"][..]
    };
    link(t, "lookup", &[&main], args)
}

fn check(t: &TestDir, image: &Path) {
    Command::new(image).env("LD_LIBRARY_PATH", t.dir.path()).checked_as("check address lookup against link maps");
}

fn lookup_objects(static_link: bool) {
    if static_link && !glibc_static_available() {
        eprintln!("skipping static link-map test: static glibc development files unavailable");
        return;
    }
    let mut t = TestDir::new();
    library(&mut t, "normal.so", false);
    library(&mut t, "pinned.so", true);
    let source = r#"
static int main_data;
int main(void) {
    struct dl_find_object object;
    if (_dl_find_object(&main_data, &object) ||
        !object.dlfo_link_map || object.dlfo_link_map->l_name[0]) return 1;
    mapped(&main_data, object.dlfo_link_map);
    mapped((void *)&main, object.dlfo_link_map);
    if (_dl_find_object((void *)1, &object) != -1) return 2;
    void *ordinary = load("normal.so");
    void *address = symbol(ordinary, "value");
    mapped(address, map_of(ordinary));
    mapped(symbol(ordinary, "read_value"), map_of(ordinary));
    uintptr_t former_address = (uintptr_t)address;
    close_checked(ordinary);
    if (_dl_find_object((void *)former_address, &object) != -1) return 3;
    void *pinned = load("pinned.so");
    struct link_map *pinned_map = map_of(pinned);
    void *pinned_address = symbol(pinned, "value");
    close_checked(pinned);
    mapped(pinned_address, pinned_map);
    ordinary = load("normal.so");
    mapped(symbol(ordinary, "value"), map_of(ordinary));
    close_checked(ordinary);
    return 0;
}
"#;
    let exe = fixture(&mut t, source, static_link);
    check(&t, &exe);
}

#[test]
fn tst_dl_find_object() {
    lookup_objects(false);
}

#[test]
fn tst_dl_find_object_static() {
    lookup_objects(true);
}

#[test]
fn tst_dl_find_object_threads() {
    let mut t = TestDir::new();
    for name in ["stable1.so", "stable2.so", "transient1.so", "transient2.so", "transient3.so"] {
        library(&mut t, name, false);
    }
    let exe = fixture(
        &mut t,
        r#"
#include <pthread.h>
#include <stdatomic.h>
static atomic_int done;
static atomic_uint checks;
struct sample {void *handle, *address; struct link_map *map;};
static void *verify(void *arg) {
    struct sample *sample = arg;
    do {
        mapped(sample->address, sample->map);
        atomic_fetch_add(&checks, 1);
    } while (!atomic_load(&done));
    return NULL;
}
int main(void) {
    const char *stable[] = {"stable1.so", "stable2.so"};
    const char *churn[] = {"transient1.so", "transient2.so", "transient3.so"};
    struct sample samples[2];
    pthread_t workers[2];
    for (int i=0; i<2; ++i) {
        samples[i].handle = load(stable[i]);
        samples[i].address = symbol(samples[i].handle, "value");
        samples[i].map = map_of(samples[i].handle);
        if (pthread_create(&workers[i], NULL, verify, &samples[i])) return 1;
    }
    for (int i=0; i<500; ++i) {
        void *handle = load(churn[i % 3]);
        mapped(symbol(handle, "read_value"), map_of(handle));
        close_checked(handle);
    }
    atomic_store(&done, 1);
    for (int i=0; i<2; ++i) {
        if (pthread_join(workers[i], NULL)) return 2;
        close_checked(samples[i].handle);
    }
    return atomic_load(&checks) < 2;
}
"#,
        false,
    );
    check(&t, &exe);
}

fn contiguous(case: &str) {
    let mut t = TestDir::new();
    let source = format!(
        "#define CHOICE {case}\n{}",
        r#"
#include <unistd.h>
static int visits;
static int check_segments(struct dl_phdr_info *info, size_t size, void *arg) {
    struct link_map *chosen = arg;
    if (info->dlpi_addr != chosen->l_addr) return 0;
    ++visits;
    uintptr_t page = (uintptr_t)sysconf(_SC_PAGESIZE);
    if (!page || (page & (page-1))) abort();
    for (size_t index = 0; index < info->dlpi_phnum; ++index) {
        const ElfW(Phdr) *ph = &info->dlpi_phdr[index];
        if (ph->p_type != PT_LOAD || !ph->p_memsz) continue;
        uintptr_t start = info->dlpi_addr + ph->p_vaddr;
        uintptr_t end = start + ph->p_memsz;
        mapped((void *)start, chosen);
        mapped((void *)(end - 1), chosen);
    }
    return 0;
}
int main(void) {
    const char *name = CHOICE == 0 ? NULL : (CHOICE == 1 ? "libc.so.6" : "ld-linux-x86-64.so.2");
    void *handle = load(name);
    if (dl_iterate_phdr(check_segments, map_of(handle))) return 1;
    close_checked(handle);
    return visits != 1;
}
"#
    );
    let exe = fixture(&mut t, &source, false);
    check(&t, &exe);
}

#[test]
fn tst_link_map_contiguous_main() {
    contiguous("0");
}

#[test]
fn tst_link_map_contiguous_libc() {
    contiguous("1");
}

#[test]
fn tst_link_map_contiguous_ldso() {
    contiguous("2");
}
