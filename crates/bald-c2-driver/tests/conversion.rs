use bald_c2_driver::batches::run;
use bald_c2_inputs::CONVERSION_BATCH;
use bald_c2_inputs::producer::{TypeSource, type_source};
use std::sync::atomic::{AtomicUsize, Ordering};

fn gl(types: &[u8]) -> Vec<u8> {
    let mut data = vec![0; 32 + 60];
    data[34] = 1;
    data[52..60].copy_from_slice(b".cil$db\0");
    data[68..72].copy_from_slice(&(types.len() as u32).to_le_bytes());
    data[72] = 60;
    data.extend(types);
    data
}

#[test]
fn type_servers_use_the_guid_for_short_and_long_record_lengths() {
    let guid = [0x55; 16];
    for size in [46u16, 222] {
        let mut bytes = vec![12, 0, 10, 0, 3, 4, 4, 0, 0, 0, 11];
        if size < 128 {
            bytes.push(size as u8);
        } else {
            bytes.push(0x80);
            bytes.extend(size.to_le_bytes());
        }
        let end = bytes.len() + usize::from(size);
        bytes.extend([0x15, 0x15]);
        bytes.extend(guid);
        bytes.extend(1u32.to_le_bytes());
        bytes.resize(end - 1, b'A');
        bytes.push(0);
        for n in 0..bytes.len() {
            assert_eq!(type_source(&gl(&bytes[..n])), TypeSource::Unknown);
        }
        assert_eq!(type_source(&gl(&bytes)), TypeSource::Server(guid));
        bytes[end - 1] = b'B';
        assert_eq!(type_source(&gl(&bytes)), TypeSource::Unknown);
    }
}

#[test]
fn conversion_collects_inputs_in_selection_order_and_checks_partial_results() {
    let data = gl(&[12, 0, 10, 0, 3, 4, 4, 0, 0, 0, 11, 6, 1, 18, 0, 0, 0, 0]);
    assert_eq!(type_source(&data), TypeSource::Embedded);
    let order: [usize; 39] = std::array::from_fn(|i| 38 - i);
    let inputs = order.map(|i| (i, data.as_slice()));
    bald_test_support_par::par(|par| {
        let batches = AtomicUsize::new(0);
        let objects = run(par, &inputs, |modules| {
            assert!((1..=CONVERSION_BATCH).contains(&modules.len()));
            batches.fetch_add(1, Ordering::Relaxed);
            Ok(modules.iter().map(|&(i, _)| vec![i as u8]).collect())
        })
        .unwrap();
        assert_eq!(batches.into_inner(), 8);
        assert_eq!(objects, order.map(|i| vec![i as u8]));
        assert!(run(par, &inputs, |_| Ok(Vec::new())).is_err());
        let error = run(par, &inputs, |modules| {
            modules
                .iter()
                .map(|&(i, _)| {
                    anyhow::ensure!(![37, 20, 0].contains(&i), "failed on {i}");
                    Ok(vec![i as u8])
                })
                .collect()
        })
        .unwrap_err();
        assert_eq!(error.to_string(), "failed on 37");
    });
}
