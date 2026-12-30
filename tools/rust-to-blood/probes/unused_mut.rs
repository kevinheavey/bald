pub struct S { p: Vec<i32>, q: Vec<String>, t: [i32; 3], r: Vec<Vec<i32>>, k: i32 }
fn s() -> S { S { p: vec![1, 2], q: vec!["a".into()], t: [1, 2, 3], r: vec![vec![1]], k: 0 } }
fn o1(s: &mut S, i: usize) -> Option<&mut i32> { Some(&mut s.p[i]) }
fn o2(s: &mut S, i: usize) -> Option<&mut String> { Some(&mut s.q[i]) }
fn o3(s: &mut S, i: usize) -> Option<&mut i32> { if i > 5 { return None; } Some(&mut s.r[i][0]) }
fn o4(s: &mut S, i: usize) -> Option<&mut [i32]> { Some(&mut s.p[i..]) }
fn r1(s: &mut S, i: usize) -> Result<&mut i32, i32> { Ok(&mut s.p[i]) }
fn r2(s: &mut S, i: usize) -> Result<&mut i32, i32> { if i > 5 { return Err(1); } Ok(&mut s.t[i]) }
fn m1(s: &mut S, i: usize) -> &mut i32 { &mut s.p[i] }
fn m2(s: &mut S, i: usize) -> &mut Vec<i32> { &mut s.r[i] }
fn m3(s: &mut S, i: usize) -> &mut [i32] { &mut s.p[i..] }
fn t1(s: &mut S, i: usize) -> (&mut i32, i32) { (&mut s.p[i], 4) }
fn g1(s: &S, i: usize) -> &i32 { &s.p[i] }
fn g2(s: &S, i: usize) -> &str { &s.q[0][i..] }
fn g3(s: &S, i: usize) -> &[i32] { &s.p[i..] }
fn i1(s: &S, i: usize) -> impl Iterator<Item = &i32> { s.p[i..].iter() }
fn i2(s: &mut S, i: usize) -> impl Iterator<Item = &mut i32> { s.r[i].iter_mut() }
pub fn c_1() -> String { let mut s = s(); let mut a = 0; a = o1(&mut s, 5).is_some() as i32; format!("{a} {}", s.k) }
pub fn c_2() -> String { let mut s = s(); let mut a = 0; let _ = o1(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_3() -> String { let mut s = s(); let mut a = 0; o1(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_4() -> String { let mut s = s(); let mut a = 0; if let Some(_) = o1(&mut s, 5) { a = 1; } format!("{a} {}", s.k) }
pub fn c_5() -> String { let mut s = s(); let mut a = 0; if let Some(_x) = o1(&mut s, 5) { a = 1; } format!("{a} {}", s.k) }
pub fn c_6() -> String { let mut s = s(); let mut a = 0; if let Some(x) = o1(&mut s, 5) { a = 1; let _y = x; } format!("{a} {}", s.k) }
pub fn c_7() -> String { let mut s = s(); let mut a = 0; match o1(&mut s, 5) { Some(_) => a = 2, None => a = 3 } format!("{a} {}", s.k) }
pub fn c_8() -> String { let mut s = s(); let mut a = 0; a = o1(&mut s, 5).map_or(1, |_| 2); format!("{a} {}", s.k) }
pub fn c_9() -> String { let mut s = s(); let mut a = 0; let z = o1(&mut s, 5); s.k = 2; format!("{a} {}", s.k) }
pub fn c_10() -> String { let mut s = s(); let mut a = 0; let Some(_x) = o1(&mut s, 5) else { return "n".into() }; a = 1; format!("{a} {}", s.k) }
pub fn c_11() -> String { let mut s = s(); let mut a = 0; if o1(&mut s, 5).is_none() { a = 2; } format!("{a} {}", s.k) }
pub fn c_12() -> String { let mut s = s(); let mut a = 0; o1(&mut s, 5).unwrap(); format!("{a} {}", s.k) }
pub fn c_13() -> String { let mut s = s(); let mut a = 0; let _x = o1(&mut s, 5).unwrap(); a = 2; format!("{a} {}", s.k) }
pub fn c_14() -> String { let mut s = s(); let mut a = 0; a = o2(&mut s, 5).is_some() as i32; format!("{a} {}", s.k) }
pub fn c_15() -> String { let mut s = s(); let mut a = 0; let _ = o2(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_16() -> String { let mut s = s(); let mut a = 0; o2(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_17() -> String { let mut s = s(); let mut a = 0; if let Some(_) = o2(&mut s, 5) { a = 1; } format!("{a} {}", s.k) }
pub fn c_18() -> String { let mut s = s(); let mut a = 0; if let Some(_x) = o2(&mut s, 5) { a = 1; } format!("{a} {}", s.k) }
pub fn c_19() -> String { let mut s = s(); let mut a = 0; if let Some(x) = o2(&mut s, 5) { a = 1; let _y = x; } format!("{a} {}", s.k) }
pub fn c_20() -> String { let mut s = s(); let mut a = 0; match o2(&mut s, 5) { Some(_) => a = 2, None => a = 3 } format!("{a} {}", s.k) }
pub fn c_21() -> String { let mut s = s(); let mut a = 0; a = o2(&mut s, 5).map_or(1, |_| 2); format!("{a} {}", s.k) }
pub fn c_22() -> String { let mut s = s(); let mut a = 0; let z = o2(&mut s, 5); s.k = 2; format!("{a} {}", s.k) }
pub fn c_23() -> String { let mut s = s(); let mut a = 0; let Some(_x) = o2(&mut s, 5) else { return "n".into() }; a = 1; format!("{a} {}", s.k) }
pub fn c_24() -> String { let mut s = s(); let mut a = 0; if o2(&mut s, 5).is_none() { a = 2; } format!("{a} {}", s.k) }
pub fn c_25() -> String { let mut s = s(); let mut a = 0; o2(&mut s, 5).unwrap(); format!("{a} {}", s.k) }
pub fn c_26() -> String { let mut s = s(); let mut a = 0; let _x = o2(&mut s, 5).unwrap(); a = 2; format!("{a} {}", s.k) }
pub fn c_27() -> String { let mut s = s(); let mut a = 0; a = o3(&mut s, 3).is_some() as i32; format!("{a} {}", s.k) }
pub fn c_28() -> String { let mut s = s(); let mut a = 0; let _ = o3(&mut s, 3); format!("{a} {}", s.k) }
pub fn c_29() -> String { let mut s = s(); let mut a = 0; o3(&mut s, 3); format!("{a} {}", s.k) }
pub fn c_30() -> String { let mut s = s(); let mut a = 0; if let Some(_) = o3(&mut s, 3) { a = 1; } format!("{a} {}", s.k) }
pub fn c_31() -> String { let mut s = s(); let mut a = 0; if let Some(_x) = o3(&mut s, 3) { a = 1; } format!("{a} {}", s.k) }
pub fn c_32() -> String { let mut s = s(); let mut a = 0; if let Some(x) = o3(&mut s, 3) { a = 1; let _y = x; } format!("{a} {}", s.k) }
pub fn c_33() -> String { let mut s = s(); let mut a = 0; match o3(&mut s, 3) { Some(_) => a = 2, None => a = 3 } format!("{a} {}", s.k) }
pub fn c_34() -> String { let mut s = s(); let mut a = 0; a = o3(&mut s, 3).map_or(1, |_| 2); format!("{a} {}", s.k) }
pub fn c_35() -> String { let mut s = s(); let mut a = 0; let z = o3(&mut s, 3); s.k = 2; format!("{a} {}", s.k) }
pub fn c_36() -> String { let mut s = s(); let mut a = 0; let Some(_x) = o3(&mut s, 3) else { return "n".into() }; a = 1; format!("{a} {}", s.k) }
pub fn c_37() -> String { let mut s = s(); let mut a = 0; if o3(&mut s, 3).is_none() { a = 2; } format!("{a} {}", s.k) }
pub fn c_38() -> String { let mut s = s(); let mut a = 0; o3(&mut s, 3).unwrap(); format!("{a} {}", s.k) }
pub fn c_39() -> String { let mut s = s(); let mut a = 0; let _x = o3(&mut s, 3).unwrap(); a = 2; format!("{a} {}", s.k) }
pub fn c_40() -> String { let mut s = s(); let mut a = 0; a = o3(&mut s, 7).is_some() as i32; format!("{a} {}", s.k) }
pub fn c_41() -> String { let mut s = s(); let mut a = 0; let _ = o3(&mut s, 7); format!("{a} {}", s.k) }
pub fn c_42() -> String { let mut s = s(); let mut a = 0; o3(&mut s, 7); format!("{a} {}", s.k) }
pub fn c_43() -> String { let mut s = s(); let mut a = 0; if let Some(_) = o3(&mut s, 7) { a = 1; } format!("{a} {}", s.k) }
pub fn c_44() -> String { let mut s = s(); let mut a = 0; if let Some(_x) = o3(&mut s, 7) { a = 1; } format!("{a} {}", s.k) }
pub fn c_45() -> String { let mut s = s(); let mut a = 0; if let Some(x) = o3(&mut s, 7) { a = 1; let _y = x; } format!("{a} {}", s.k) }
pub fn c_46() -> String { let mut s = s(); let mut a = 0; match o3(&mut s, 7) { Some(_) => a = 2, None => a = 3 } format!("{a} {}", s.k) }
pub fn c_47() -> String { let mut s = s(); let mut a = 0; a = o3(&mut s, 7).map_or(1, |_| 2); format!("{a} {}", s.k) }
pub fn c_48() -> String { let mut s = s(); let mut a = 0; let z = o3(&mut s, 7); s.k = 2; format!("{a} {}", s.k) }
pub fn c_49() -> String { let mut s = s(); let mut a = 0; let Some(_x) = o3(&mut s, 7) else { return "n".into() }; a = 1; format!("{a} {}", s.k) }
pub fn c_50() -> String { let mut s = s(); let mut a = 0; if o3(&mut s, 7).is_none() { a = 2; } format!("{a} {}", s.k) }
pub fn c_51() -> String { let mut s = s(); let mut a = 0; o3(&mut s, 7).unwrap(); format!("{a} {}", s.k) }
pub fn c_52() -> String { let mut s = s(); let mut a = 0; let _x = o3(&mut s, 7).unwrap(); a = 2; format!("{a} {}", s.k) }
pub fn c_53() -> String { let mut s = s(); let mut a = 0; a = o4(&mut s, 5).is_some() as i32; format!("{a} {}", s.k) }
pub fn c_54() -> String { let mut s = s(); let mut a = 0; let _ = o4(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_55() -> String { let mut s = s(); let mut a = 0; o4(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_56() -> String { let mut s = s(); let mut a = 0; if let Some(_) = o4(&mut s, 5) { a = 1; } format!("{a} {}", s.k) }
pub fn c_57() -> String { let mut s = s(); let mut a = 0; if let Some(_x) = o4(&mut s, 5) { a = 1; } format!("{a} {}", s.k) }
pub fn c_58() -> String { let mut s = s(); let mut a = 0; if let Some(x) = o4(&mut s, 5) { a = 1; let _y = x; } format!("{a} {}", s.k) }
pub fn c_59() -> String { let mut s = s(); let mut a = 0; match o4(&mut s, 5) { Some(_) => a = 2, None => a = 3 } format!("{a} {}", s.k) }
pub fn c_60() -> String { let mut s = s(); let mut a = 0; a = o4(&mut s, 5).map_or(1, |_| 2); format!("{a} {}", s.k) }
pub fn c_61() -> String { let mut s = s(); let mut a = 0; let z = o4(&mut s, 5); s.k = 2; format!("{a} {}", s.k) }
pub fn c_62() -> String { let mut s = s(); let mut a = 0; let Some(_x) = o4(&mut s, 5) else { return "n".into() }; a = 1; format!("{a} {}", s.k) }
pub fn c_63() -> String { let mut s = s(); let mut a = 0; if o4(&mut s, 5).is_none() { a = 2; } format!("{a} {}", s.k) }
pub fn c_64() -> String { let mut s = s(); let mut a = 0; o4(&mut s, 5).unwrap(); format!("{a} {}", s.k) }
pub fn c_65() -> String { let mut s = s(); let mut a = 0; let _x = o4(&mut s, 5).unwrap(); a = 2; format!("{a} {}", s.k) }
pub fn c_66() -> String { let mut s = s(); let mut a = 0; a = o4(&mut s, 2).is_some() as i32; format!("{a} {}", s.k) }
pub fn c_67() -> String { let mut s = s(); let mut a = 0; let _ = o4(&mut s, 2); format!("{a} {}", s.k) }
pub fn c_68() -> String { let mut s = s(); let mut a = 0; o4(&mut s, 2); format!("{a} {}", s.k) }
pub fn c_69() -> String { let mut s = s(); let mut a = 0; if let Some(_) = o4(&mut s, 2) { a = 1; } format!("{a} {}", s.k) }
pub fn c_70() -> String { let mut s = s(); let mut a = 0; if let Some(_x) = o4(&mut s, 2) { a = 1; } format!("{a} {}", s.k) }
pub fn c_71() -> String { let mut s = s(); let mut a = 0; if let Some(x) = o4(&mut s, 2) { a = 1; let _y = x; } format!("{a} {}", s.k) }
pub fn c_72() -> String { let mut s = s(); let mut a = 0; match o4(&mut s, 2) { Some(_) => a = 2, None => a = 3 } format!("{a} {}", s.k) }
pub fn c_73() -> String { let mut s = s(); let mut a = 0; a = o4(&mut s, 2).map_or(1, |_| 2); format!("{a} {}", s.k) }
pub fn c_74() -> String { let mut s = s(); let mut a = 0; let z = o4(&mut s, 2); s.k = 2; format!("{a} {}", s.k) }
pub fn c_75() -> String { let mut s = s(); let mut a = 0; let Some(_x) = o4(&mut s, 2) else { return "n".into() }; a = 1; format!("{a} {}", s.k) }
pub fn c_76() -> String { let mut s = s(); let mut a = 0; if o4(&mut s, 2).is_none() { a = 2; } format!("{a} {}", s.k) }
pub fn c_77() -> String { let mut s = s(); let mut a = 0; o4(&mut s, 2).unwrap(); format!("{a} {}", s.k) }
pub fn c_78() -> String { let mut s = s(); let mut a = 0; let _x = o4(&mut s, 2).unwrap(); a = 2; format!("{a} {}", s.k) }
pub fn c_79() -> String { let mut s = s(); let mut a = 0; a = r1(&mut s, 5).is_ok() as i32; format!("{a} {}", s.k) }
pub fn c_80() -> String { let mut s = s(); let mut a = 0; let _ = r1(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_81() -> String { let mut s = s(); let mut a = 0; if let Ok(_) = r1(&mut s, 5) { a = 1; } format!("{a} {}", s.k) }
pub fn c_82() -> String { let mut s = s(); let mut a = 0; if let Ok(_x) = r1(&mut s, 5) { a = 1; } format!("{a} {}", s.k) }
pub fn c_83() -> String { let mut s = s(); let mut a = 0; match r1(&mut s, 5) { Ok(_) => a = 2, Err(e) => a = e } format!("{a} {}", s.k) }
pub fn c_84() -> String { let mut s = s(); let mut a = 0; let _x = r1(&mut s, 5).unwrap(); a = 2; format!("{a} {}", s.k) }
pub fn c_85() -> String { let mut s = s(); let mut a = 0; let r = (|| -> Result<i32, i32> { let _x = r1(&mut s, 5)?; Ok(1) })(); a = r.unwrap_or(9); format!("{a} {}", s.k) }
pub fn c_86() -> String { let mut s = s(); let mut a = 0; let r = (|| -> Result<i32, i32> { r1(&mut s, 5)?; Ok(1) })(); a = r.unwrap_or(9); format!("{a} {}", s.k) }
pub fn c_87() -> String { let mut s = s(); let mut a = 0; if r1(&mut s, 5).is_err() { a = 3; } format!("{a} {}", s.k) }
pub fn c_88() -> String { let mut s = s(); let mut a = 0; a = r2(&mut s, 3).is_ok() as i32; format!("{a} {}", s.k) }
pub fn c_89() -> String { let mut s = s(); let mut a = 0; let _ = r2(&mut s, 3); format!("{a} {}", s.k) }
pub fn c_90() -> String { let mut s = s(); let mut a = 0; if let Ok(_) = r2(&mut s, 3) { a = 1; } format!("{a} {}", s.k) }
pub fn c_91() -> String { let mut s = s(); let mut a = 0; if let Ok(_x) = r2(&mut s, 3) { a = 1; } format!("{a} {}", s.k) }
pub fn c_92() -> String { let mut s = s(); let mut a = 0; match r2(&mut s, 3) { Ok(_) => a = 2, Err(e) => a = e } format!("{a} {}", s.k) }
pub fn c_93() -> String { let mut s = s(); let mut a = 0; let _x = r2(&mut s, 3).unwrap(); a = 2; format!("{a} {}", s.k) }
pub fn c_94() -> String { let mut s = s(); let mut a = 0; let r = (|| -> Result<i32, i32> { let _x = r2(&mut s, 3)?; Ok(1) })(); a = r.unwrap_or(9); format!("{a} {}", s.k) }
pub fn c_95() -> String { let mut s = s(); let mut a = 0; let r = (|| -> Result<i32, i32> { r2(&mut s, 3)?; Ok(1) })(); a = r.unwrap_or(9); format!("{a} {}", s.k) }
pub fn c_96() -> String { let mut s = s(); let mut a = 0; if r2(&mut s, 3).is_err() { a = 3; } format!("{a} {}", s.k) }
pub fn c_97() -> String { let mut s = s(); let mut a = 0; a = r2(&mut s, 7).is_ok() as i32; format!("{a} {}", s.k) }
pub fn c_98() -> String { let mut s = s(); let mut a = 0; let _ = r2(&mut s, 7); format!("{a} {}", s.k) }
pub fn c_99() -> String { let mut s = s(); let mut a = 0; if let Ok(_) = r2(&mut s, 7) { a = 1; } format!("{a} {}", s.k) }
pub fn c_100() -> String { let mut s = s(); let mut a = 0; if let Ok(_x) = r2(&mut s, 7) { a = 1; } format!("{a} {}", s.k) }
pub fn c_101() -> String { let mut s = s(); let mut a = 0; match r2(&mut s, 7) { Ok(_) => a = 2, Err(e) => a = e } format!("{a} {}", s.k) }
pub fn c_102() -> String { let mut s = s(); let mut a = 0; let _x = r2(&mut s, 7).unwrap(); a = 2; format!("{a} {}", s.k) }
pub fn c_103() -> String { let mut s = s(); let mut a = 0; let r = (|| -> Result<i32, i32> { let _x = r2(&mut s, 7)?; Ok(1) })(); a = r.unwrap_or(9); format!("{a} {}", s.k) }
pub fn c_104() -> String { let mut s = s(); let mut a = 0; let r = (|| -> Result<i32, i32> { r2(&mut s, 7)?; Ok(1) })(); a = r.unwrap_or(9); format!("{a} {}", s.k) }
pub fn c_105() -> String { let mut s = s(); let mut a = 0; if r2(&mut s, 7).is_err() { a = 3; } format!("{a} {}", s.k) }
pub fn c_106() -> String { let mut s = s(); let mut a = 0; let _ = m1(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_107() -> String { let mut s = s(); let mut a = 0; m1(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_108() -> String { let mut s = s(); let mut a = 0; let _x = m1(&mut s, 5); a = 1; format!("{a} {}", s.k) }
pub fn c_109() -> String { let mut s = s(); let mut a = 0; let x = m1(&mut s, 5); a = 1; let _y = x; format!("{a} {}", s.k) }
pub fn c_110() -> String { let mut s = s(); let mut a = 0; let _ = m2(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_111() -> String { let mut s = s(); let mut a = 0; m2(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_112() -> String { let mut s = s(); let mut a = 0; let _x = m2(&mut s, 5); a = 1; format!("{a} {}", s.k) }
pub fn c_113() -> String { let mut s = s(); let mut a = 0; let x = m2(&mut s, 5); a = 1; let _y = x; format!("{a} {}", s.k) }
pub fn c_114() -> String { let mut s = s(); let mut a = 0; let _ = m3(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_115() -> String { let mut s = s(); let mut a = 0; m3(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_116() -> String { let mut s = s(); let mut a = 0; let _x = m3(&mut s, 5); a = 1; format!("{a} {}", s.k) }
pub fn c_117() -> String { let mut s = s(); let mut a = 0; let x = m3(&mut s, 5); a = 1; let _y = x; format!("{a} {}", s.k) }
pub fn c_118() -> String { let mut s = s(); let mut a = 0; let _ = t1(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_119() -> String { let mut s = s(); let mut a = 0; t1(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_120() -> String { let mut s = s(); let mut a = 0; let _x = t1(&mut s, 5); a = 1; format!("{a} {}", s.k) }
pub fn c_121() -> String { let mut s = s(); let mut a = 0; let x = t1(&mut s, 5); a = 1; let _y = x; format!("{a} {}", s.k) }
pub fn c_122() -> String { let mut s = s(); let mut a = 0; let _ = g1(&s, 5); format!("{a} {}", s.k) }
pub fn c_123() -> String { let mut s = s(); let mut a = 0; g1(&s, 5); format!("{a} {}", s.k) }
pub fn c_124() -> String { let mut s = s(); let mut a = 0; let _x = g1(&s, 5); a = 1; format!("{a} {}", s.k) }
pub fn c_125() -> String { let mut s = s(); let mut a = 0; let _ = g2(&s, 5); format!("{a} {}", s.k) }
pub fn c_126() -> String { let mut s = s(); let mut a = 0; g2(&s, 5); format!("{a} {}", s.k) }
pub fn c_127() -> String { let mut s = s(); let mut a = 0; let _x = g2(&s, 5); a = 1; format!("{a} {}", s.k) }
pub fn c_128() -> String { let mut s = s(); let mut a = 0; let _ = g3(&s, 5); format!("{a} {}", s.k) }
pub fn c_129() -> String { let mut s = s(); let mut a = 0; g3(&s, 5); format!("{a} {}", s.k) }
pub fn c_130() -> String { let mut s = s(); let mut a = 0; let _x = g3(&s, 5); a = 1; format!("{a} {}", s.k) }
pub fn c_131() -> String { let mut s = s(); let mut a = 0; let _ = i1(&s, 5); format!("{a} {}", s.k) }
pub fn c_132() -> String { let mut s = s(); let mut a = 0; let x = i1(&s, 5); a = 1; format!("{a} {}", s.k) }
pub fn c_133() -> String { let mut s = s(); let mut a = 0; i1(&s, 5); format!("{a} {}", s.k) }
pub fn c_134() -> String { let mut s = s(); let mut a = 0; let _ = i2(&mut s, 5); format!("{a} {}", s.k) }
pub fn c_135() -> String { let mut s = s(); let mut a = 0; { let x = i2(&mut s, 5); a = 1; } format!("{a} {}", s.k) }
pub fn c_136() -> String { let mut s = s(); let mut a = 0; let (_, y) = t1(&mut s, 5); a = y; format!("{a} {}", s.k) }
pub fn c_137() -> String { let mut s = s(); let mut a = 0; a = t1(&mut s, 5).1; format!("{a} {}", s.k) }
pub fn c_138() -> String { let mut s = s(); let mut a = 0; for _ in i1(&s, 5).take(0) {} format!("{a} {}", s.k) }
pub fn c_139() -> String { let mut s = s(); let mut a = 0; let x = i1(&s, 5).size_hint(); a = 1; format!("{a} {}", s.k) }
pub fn c_140() -> String { let mut s = s(); let mut a = 0; let x = Some(&mut s.p[5]); a = x.is_some() as i32; format!("{a} {}", s.k) }
pub fn c_141() -> String { let mut s = s(); let mut a = 0; let x: Result<&mut i32, i32> = Ok(&mut s.p[5]); a = x.is_ok() as i32; format!("{a} {}", s.k) }
pub fn c_142() -> String { let mut s = s(); let mut a = 0; let x = Some(&s.p[5]); a = x.is_some() as i32; format!("{a} {}", s.k) }
pub fn c_143() -> String { let mut s = s(); let mut a = 0; let x = [&s.p[0], &s.p[5]]; a = x.len() as i32; format!("{a} {}", s.k) }
pub fn c_144() -> String { let mut s = s(); let mut a = 0; let x = (&s.p[5], 1); a = x.1; format!("{a} {}", s.k) }
pub fn c_145() -> String { let mut s = s(); let mut a = 0; let x = Some(&s.p[5..]); a = x.is_some() as i32; format!("{a} {}", s.k) }
