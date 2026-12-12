//! Compare first-in-link-order COMDAT selection across direct, partial,
//! and whole-archive links. Check group signatures in relocatable objects.
mod partial_link;
use anyhow::{Result, ensure};
use bald_test_support_fuzz::{Case, RUNTIME_C, Rng, Target, checked, semantic};
use partial_link::{Links, compile_entry};
use serde::Serialize;
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Serialize, Clone, Copy)]
struct GroupCopy {
    group: usize,
    copy: usize,
    bundle: usize,
    binding: &'static str,
    data: u32,
    local: u32,
    bias: u32,
    value: u32,
}

impl GroupCopy {
    fn source(&self, target: Target) -> String {
        let signature = format!("group_{}", self.group);
        let data_name = format!("{signature}_data");
        let local_name = format!(".L{signature}_local");
        let binding = if self.binding == "weak" { ".weak" } else { ".globl" };
        // A wider alignment on LoongArch references the object's first
        // aligned section, which may belong to a discarded group.
        let align = if target.name == "loongarch64" { 2 } else { 4 };
        let body = target.asm_sum_words(&signature, &[data_name.clone(), local_name.clone()], self.bias);
        format!(
            r#"
.section .text.{signature},"axG",@progbits,{signature},comdat
.p2align {align}
{binding} {signature}
.type {signature}, @function
{signature}:
{body}.size {signature}, .-{signature}

.section .rodata.{signature},"aG",@progbits,{signature},comdat
.p2align 2
{binding} {data_name}
.type {data_name}, @object
{data_name}:
  .long {data}
.size {data_name}, .-{data_name}

.section .rodata.{signature}.local,"aG",@progbits,{signature},comdat
.p2align 2
{local_name}:
  .long {local}
"#,
            data = self.data,
            local = self.local
        )
    }
}

#[derive(Serialize)]
struct Bundle {
    id: usize,
    copies: Vec<GroupCopy>,
    object: String,
}

fn generate(rng: &mut Rng, mode: &str, groups: usize) -> (Vec<Bundle>, Vec<GroupCopy>) {
    let n = rng.int(2, 5);
    let mut bundles: Vec<_> =
        (0..n).map(|id| Bundle { id, copies: vec![], object: format!("bundle-{id}.o") }).collect();
    let mut all = vec![];
    let indices: Vec<_> = (0..n).collect();
    for group in 0..groups {
        let count = rng.int(2, n);
        let selected = rng.sample(&indices, count);
        // LLD requires the binding of a group to agree across copies.
        let bindings = ["weak", "global"];
        let common = rng.choice(&bindings);
        for (copy, bundle) in selected.into_iter().enumerate() {
            let binding = if mode == "gnu" { rng.choice(&bindings) } else { common };
            let [data, local, bias] = std::array::from_fn(|_| rng.int(1, 61) as u32);
            let item = GroupCopy { group, copy, bundle, binding, data, local, bias, value: data + local + bias };
            bundles[bundle].copies.push(item);
            all.push(item);
        }
    }
    bundles.retain(|b| !b.copies.is_empty());
    rng.shuffle(&mut bundles);
    for b in &mut bundles {
        rng.shuffle(&mut b.copies);
    }
    (bundles, all)
}

fn entry(count: usize) -> String {
    let mut source = String::from(RUNTIME_C);
    for i in 0..count {
        source += &format!("\nunsigned int group_{i}(void);");
    }
    source += "\nu64 compute(void) {\n  u64 sum = 0;\n";
    for i in 0..count {
        source += &format!("  sum += (u64)group_{i}() * {}u;\n", i % 7 + 1);
    }
    source += "  return sum;\n}\n";
    source
}

fn signatures(c: &Case, path: &str) -> Result<BTreeSet<usize>> {
    let out = checked(c.cmd(c.target.tool("readelf")).args(["--section-groups", "--wide", path]), 10, false)?;
    Ok(String::from_utf8_lossy(&out.stdout)
        .split("[group_")
        .skip(1)
        .filter_map(|s| s.split_once(']')?.0.parse().ok())
        .collect())
}

fn case(c: &Case, rng: &mut Rng) -> Result<()> {
    let group_count = rng.int(3, 8);
    let (bundles, all_copies) = generate(rng, c.mode, group_count);
    let mut winners = BTreeMap::new();
    for b in &bundles {
        let mut src = String::new();
        for copy in &b.copies {
            winners.entry(copy.group).or_insert(copy);
            src += &copy.source(c.target);
        }
        src += ".section .note.GNU-stack,\"\",@progbits\n";
        c.assemble(&format!("bundle-{}", b.id), &src)?;
    }
    ensure!(winners.len() == group_count, "generator omitted a COMDAT signature");
    let expected: u64 = winners.iter().map(|(i, w)| ((i % 7 + 1) as u64) * u64::from(w.value)).sum();
    compile_entry(c, &entry(group_count))?;
    let objects: Vec<_> = bundles.iter().map(|b| b.object.clone()).collect();
    let split = rng.int(1, objects.len() - 1);
    let (prefix, suffix) = objects.split_at(split);
    let prefix_groups: BTreeSet<_> = bundles[..split].iter().flat_map(|b| b.copies.iter().map(|s| s.group)).collect();
    let gc = rng.chance(0.5);
    let start = rng.below(objects.len());
    let end = rng.int(start + 1, objects.len());
    let members = &objects[start..end];
    checked(c.cmd(c.target.ar()).args(["rcs", "libbundles.a"]).args(members), 10, false)?;
    let mut archive_inputs = objects[..start].to_vec();
    archive_inputs.extend(["--whole-archive", "libbundles.a", "--no-whole-archive"].map(str::to_owned));
    archive_inputs.extend_from_slice(&objects[end..]);
    let manifest = json!({
        "arch":c.target.name,"mode":c.mode,"group_count":group_count,"coverage":{
            "weak_winner":winners.values().any(|w|w.binding=="weak"),
            "partial_missing_group":prefix_groups.len()<group_count,
            "multiple_archive_members":members.len()>1,
        },
        "bundles":bundles,"objects":objects,"split":split,"prefix":prefix,"suffix":suffix,
        "prefix_groups":prefix_groups,"winners":winners,"expected_sum":expected,"gc_sections":gc,
        "archive_start":start,"archive_end":end,"archive_members":members,
        "archive_inputs":archive_inputs,"all_copies":all_copies
    });
    c.write("manifest.json", serde_json::to_vec_pretty(&manifest)?)?;

    let all_groups = (0..group_count).collect();
    for (inputs, partial, after, groups, label) in [
        (&objects, prefix, suffix, &prefix_groups, ""),
        (&archive_inputs, archive_inputs.as_slice(), &[][..], &all_groups, "archive-"),
    ] {
        let before = ["entry.o".to_owned()];
        let mut direct = before.to_vec();
        direct.extend_from_slice(inputs);
        Links { direct: &direct, partial, before: &before, after, gc, prefix: label }.check(c, |path, value, _| {
            if let Some(value) = value {
                ensure!(value == expected, "{path}: sum {value}, expected {expected}");
            } else {
                let got = signatures(c, path)?;
                ensure!(&got == groups, "{path}: partial groups {got:?}, expected {groups:?}");
            }
            Ok(())
        })?;
    }
    Ok(())
}

fn main() {
    semantic("semantic COMDAT", &["gcc", "ar", "readelf"], case);
}

#[test]
fn lld_bindings_agree_across_objects() {
    let (_, copies) = generate(&mut Rng::new(42), "lld", 8);
    for i in 0..8 {
        let mut group = copies.iter().filter(|s| s.group == i);
        let first = group.next().unwrap();
        assert!(group.clone().count() >= 1);
        assert!(group.all(|s| s.binding == first.binding));
    }
}
