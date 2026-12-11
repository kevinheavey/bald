/*
 This Software is provided under the Zope Public License (ZPL) Version 2.1.

 Copyright (c) 2009, 2010 by the mingw-w64 project

 See the AUTHORS file for the list of contributors to the mingw-w64 project.

 This license has been certified as open source. It has also been designated
 as GPL compatible by the Free Software Foundation (FSF).

 Redistribution and use in source and binary forms, with or without
 modification, are permitted provided that the following conditions are met:

   1. Redistributions in source code must retain the accompanying copyright
      notice, this list of conditions, and the following disclaimer.
   2. Redistributions in binary form must reproduce the accompanying
      copyright notice, this list of conditions, and the following disclaimer
      in the documentation and/or other materials provided with the
      distribution.
   3. Names of the copyright holders must not be used to endorse or promote
      products derived from this software without prior written permission
      from the copyright holders.
   4. The right to distribute this software or to use it for any purpose does
      not give you the right to use Servicemarks (sm) or Trademarks (tm) of
      the copyright holders.  Use of them is covered by separate agreement
      with the copyright holders.
   5. If any files are modified, you must cause the modified files to carry
      prominent notices stating that you changed the files and the date of
      any change.

 Disclaimer

 THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS ``AS IS'' AND ANY EXPRESSED
 OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES
 OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO
 EVENT SHALL THE COPYRIGHT HOLDERS BE LIABLE FOR ANY DIRECT, INDIRECT,
 INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
 LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA,
 OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF
 LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING
 NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE,
 EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
*/
// Rust translation of the MinGW-w64 complex testcase tables, 2026-12-10.

use super::{Row, Value};

const ZERO: Value = Value::new(0.0, 0, 0);
const INF: Value = Value::new(f64::INFINITY, 0x8000_0000_0000_0000, 0x7fff);
const NAN: Value = Value::new(f64::NAN, 0xc000_0000_0000_0000, 0x7fff);
const ONE: Value = Value::new(1.0, 0x8000_0000_0000_0000, 0x3fff);
const LARGE: Value = Value::new(42.42, 0xa9ae_147a_e147_ae14, 0x4004);
const PI: Value = Value::new(3.141592653589793, 0xc90f_daa2_2168_c235, 0x4000);
const PI_2: Value = Value::new(1.5707963267948966, 0xc90f_daa2_2168_c235, 0x3fff);
const PI_3_4: Value = Value::new(2.356194490192345, 0x96cb_e3f9_990e_91a8, 0x4000);
const PI_4: Value = Value::new(0.7853981633974483, 0xc90f_daa2_2168_c235, 0x3ffe);
const PI_3_2: Value = Value::new(4.71238898038469, 0x96cb_e3f9_990e_91a8, 0x4001);
const PI_4_2: Value = Value::new(6.283185307179586, 0xc90f_daa2_2168_c235, 0x4001);
const PI_5_2: Value = Value::new(7.853981633974483, 0xfb53_d14a_a9c2_f2c2, 0x4001);
const OVERFLOW: Value = Value {
    single: 88.72283905206835_f32 + 1.0,
    double: 7.09782712893383996843e2 + 1.0,
    wide: super::Wide::new(0xb176_17f7_d1cf_79ac, 0x400c),
};

#[cfg(cabs)]
pub const ROWS: &[Row] = &[
    Row([ZERO, LARGE], [LARGE, NAN], [false, false]),
    Row([ZERO.neg(), LARGE], [LARGE, NAN], [false, false]),
    Row([INF, LARGE], [INF, NAN], [false, false]),
    Row([INF.neg(), LARGE], [INF, NAN], [false, false]),
    Row([INF, NAN], [INF, NAN], [false, false]),
    Row([INF.neg(), NAN], [INF, NAN], [false, false]),
    Row([LARGE, ZERO], [LARGE, NAN], [false, false]),
    Row([LARGE.neg(), ZERO], [LARGE, NAN], [false, false]),
    Row([LARGE, INF], [INF, NAN], [false, false]),
    Row([LARGE.neg(), INF], [INF, NAN], [false, false]),
    Row([NAN, INF], [INF, NAN], [false, false]),
    Row([NAN.neg(), INF], [INF, NAN], [false, false]),
];

#[cfg(cacos)]
pub const ROWS: &[Row] = &[
    Row([ZERO, ZERO], [PI_2, ZERO.neg()], [false, false]),
    Row([ZERO.neg(), ZERO], [PI_2, ZERO.neg()], [false, false]),
    Row([ZERO, NAN], [PI_2, NAN], [false, false]),
    Row([ZERO.neg(), NAN], [PI_2, NAN], [false, false]),
    Row([LARGE, INF], [PI_2, INF.neg()], [false, false]),
    Row([LARGE, NAN], [NAN, NAN], [false, false]),
    Row([INF.neg(), LARGE], [PI, INF.neg()], [false, false]),
    Row([INF, LARGE], [ZERO, INF.neg()], [false, false]),
    Row([INF.neg(), INF], [PI_3_4, INF.neg()], [false, false]),
    Row([INF, INF], [PI_4, INF.neg()], [false, false]),
    Row([INF, NAN], [NAN, INF], [false, true]),
    Row([INF.neg(), NAN], [NAN, INF], [false, true]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([NAN, INF], [NAN, INF.neg()], [false, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(cacosh)]
pub const ROWS: &[Row] = &[
    Row([ZERO, ZERO], [ZERO, PI_2], [false, false]),
    Row([ZERO.neg(), ZERO], [ZERO, PI_2], [false, false]),
    Row([LARGE, INF], [INF, PI_2], [false, false]),
    Row([LARGE, NAN], [NAN, NAN], [false, false]),
    Row([INF.neg(), LARGE], [INF, PI], [false, false]),
    Row([INF, LARGE], [INF, ZERO], [false, false]),
    Row([INF.neg(), INF], [INF, PI_3_4], [false, false]),
    Row([INF, INF], [INF, PI_4], [false, false]),
    Row([INF, NAN], [INF, NAN], [false, false]),
    Row([INF.neg(), NAN], [INF, NAN], [false, false]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([NAN, INF], [INF, NAN], [false, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(carg)]
pub const ROWS: &[Row] = &[
    Row([ZERO.neg(), ZERO.neg()], [PI.neg(), NAN], [false, false]),
    Row([ZERO.neg(), ZERO], [PI, NAN], [false, false]),
    Row([ZERO, ZERO.neg()], [ZERO.neg(), NAN], [false, false]),
    Row([ZERO, ZERO], [ZERO, NAN], [false, false]),
    Row([ZERO.neg(), LARGE.neg()], [PI_2.neg(), NAN], [false, false]),
    Row([ZERO, LARGE.neg()], [PI_2.neg(), NAN], [false, false]),
    Row([ZERO.neg(), LARGE], [PI_2, NAN], [false, false]),
    Row([ZERO, LARGE], [PI_2, NAN], [false, false]),
    Row([LARGE.neg(), ZERO.neg()], [PI.neg(), NAN], [false, false]),
    Row([LARGE.neg(), ZERO], [PI, NAN], [false, false]),
    Row([LARGE, ZERO.neg()], [ZERO.neg(), NAN], [false, false]),
    Row([LARGE, ZERO], [ZERO, NAN], [false, false]),
    Row([LARGE.neg(), INF.neg()], [PI_2.neg(), NAN], [false, false]),
    Row([LARGE, INF.neg()], [PI_2.neg(), NAN], [false, false]),
    Row([LARGE.neg(), INF], [PI_2, NAN], [false, false]),
    Row([LARGE, INF], [PI_2, NAN], [false, false]),
    Row([INF.neg(), LARGE.neg()], [PI.neg(), NAN], [false, false]),
    Row([INF.neg(), LARGE], [PI, NAN], [false, false]),
    Row([INF, LARGE.neg()], [ZERO.neg(), NAN], [false, false]),
    Row([INF, LARGE], [ZERO, NAN], [false, false]),
    Row([INF.neg(), INF.neg()], [PI_3_4.neg(), NAN], [false, false]),
    Row([INF.neg(), INF], [PI_3_4, NAN], [false, false]),
    Row([INF, INF.neg()], [PI_4.neg(), NAN], [false, false]),
    Row([INF, INF], [PI_4, NAN], [false, false]),
    Row([NAN, ZERO], [NAN, NAN], [false, false]),
    Row([NAN, ZERO.neg()], [NAN, NAN], [false, false]),
    Row([ZERO, NAN], [NAN, NAN], [false, false]),
    Row([ZERO.neg(), NAN], [NAN, NAN], [false, false]),
    Row([NAN, INF], [NAN, NAN], [false, false]),
    Row([NAN, INF.neg()], [NAN, NAN], [false, false]),
    Row([INF, NAN], [NAN, NAN], [false, false]),
    Row([INF.neg(), NAN], [NAN, NAN], [false, false]),
];

#[cfg(casin)]
pub const ROWS: &[Row] = &[
    Row([ZERO, ZERO], [ZERO, ZERO], [false, false]),
    Row([ZERO, NAN], [ZERO, NAN], [false, false]),
    Row([LARGE, NAN], [NAN, NAN], [false, false]),
    Row([LARGE, INF], [ZERO, INF], [false, false]),
    Row([INF, LARGE], [PI_2, INF], [false, false]),
    Row([INF, INF], [PI_4, INF], [false, false]),
    Row([INF, NAN], [NAN, INF], [false, true]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([NAN, INF], [NAN, INF], [false, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(casinh)]
pub const ROWS: &[Row] = &[
    Row([ZERO, ZERO], [ZERO, ZERO], [false, false]),
    Row([LARGE, INF], [INF, PI_2], [false, false]),
    Row([LARGE, NAN], [NAN, NAN], [false, false]),
    Row([INF, LARGE], [INF, ZERO], [false, false]),
    Row([INF, INF], [INF, PI_4], [false, false]),
    Row([INF, NAN], [INF, NAN], [false, false]),
    Row([NAN, ZERO], [NAN, ZERO], [false, false]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([NAN, INF], [INF, NAN], [true, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(catan)]
pub const ROWS: &[Row] = &[
    Row([ZERO, ZERO], [ZERO, ZERO], [false, false]),
    Row([ZERO, ONE], [ZERO, INF], [false, false]),
    Row([ZERO, INF], [PI_2, ZERO], [false, false]),
    Row([ZERO, NAN], [NAN, NAN], [false, false]),
    Row([LARGE, INF], [PI_2, ZERO], [false, false]),
    Row([LARGE, NAN], [NAN, NAN], [false, false]),
    Row([INF, LARGE], [PI_2, ZERO], [false, false]),
    Row([INF, INF], [PI_2, ZERO], [false, false]),
    Row([INF, NAN], [PI_2, ZERO], [false, true]),
    Row([NAN, ZERO], [NAN, ZERO], [false, false]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([NAN, INF], [NAN, ZERO], [false, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(catanh)]
pub const ROWS: &[Row] = &[
    Row([ZERO, ZERO], [ZERO, ZERO], [false, false]),
    Row([ZERO, NAN], [ZERO, NAN], [false, false]),
    Row([ONE, ZERO], [INF, ZERO], [false, false]),
    Row([LARGE, INF], [ZERO, PI_2], [false, false]),
    Row([LARGE, NAN], [NAN, NAN], [false, false]),
    Row([INF, ZERO], [ZERO, PI_2], [false, false]),
    Row([INF, LARGE], [ZERO, PI_2], [false, false]),
    Row([INF, INF], [ZERO, PI_2], [false, false]),
    Row([INF, NAN], [ZERO, NAN], [false, false]),
    Row([NAN, ZERO], [NAN, NAN], [false, false]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([NAN, INF], [ZERO, PI_2], [true, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(ccos)]
pub const ROWS: &[Row] = &[
    Row([ZERO.neg(), ZERO], [ONE, ZERO], [false, false]),
    Row([ZERO.neg(), INF], [INF, ZERO], [false, false]),
    Row([ZERO.neg(), NAN], [NAN, ZERO], [false, true]),
    Row([INF.neg(), ZERO], [NAN, ZERO], [false, true]),
    Row([INF.neg(), LARGE], [NAN, NAN], [false, false]),
    Row([INF.neg(), INF], [INF, NAN], [true, false]),
    Row([INF.neg(), NAN], [NAN, NAN], [false, false]),
    Row([LARGE.neg(), INF], [INF, INF.neg()], [false, false]),
    Row([LARGE.neg(), NAN], [NAN, NAN], [false, false]),
    Row([NAN, ZERO], [NAN, ZERO], [false, true]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([NAN, INF], [INF, NAN], [false, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(ccosh)]
pub const ROWS: &[Row] = &[
    Row([ZERO, ZERO], [ONE, ZERO], [false, false]),
    Row([ZERO, INF], [NAN, ZERO], [false, true]),
    Row([ZERO, NAN], [NAN, ZERO], [false, true]),
    Row([LARGE, INF], [NAN, NAN], [false, false]),
    Row([LARGE, NAN], [NAN, NAN], [false, false]),
    Row([INF, ZERO], [INF, ZERO], [false, false]),
    Row([INF, LARGE], [INF, INF.neg()], [false, false]),
    Row([INF, INF], [INF, NAN], [true, false]),
    Row([INF, NAN], [INF, NAN], [false, false]),
    Row([NAN, ZERO], [NAN, ZERO], [false, true]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([NAN, INF], [NAN, NAN], [false, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(cexp)]
pub const ROWS: &[Row] = &[
    Row([ZERO, ZERO], [ONE, ZERO], [false, false]),
    Row([ZERO.neg(), ZERO], [ONE, ZERO], [false, false]),
    Row([LARGE, INF], [NAN, NAN], [false, false]),
    Row([LARGE, NAN], [NAN, NAN], [false, false]),
    Row([LARGE.neg(), INF], [NAN, NAN], [false, false]),
    Row([LARGE.neg(), NAN], [NAN, NAN], [false, false]),
    Row([INF, ZERO], [INF, ZERO], [false, false]),
    Row([INF.neg(), LARGE], [ZERO, ZERO.neg()], [false, false]),
    Row([INF.neg(), ZERO], [ZERO, ZERO], [false, false]),
    Row([INF, LARGE], [INF, INF.neg()], [false, false]),
    Row([INF.neg(), INF], [ZERO, ZERO], [true, true]),
    Row([INF, INF], [INF, NAN], [true, false]),
    Row([INF.neg(), NAN], [ZERO, ZERO], [true, true]),
    Row([INF, NAN], [INF, NAN], [true, false]),
    Row([NAN, ZERO], [NAN, ZERO], [false, false]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([NAN, INF], [NAN, NAN], [false, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
    Row([OVERFLOW, ZERO], [INF, ZERO], [false, false]),
];

#[cfg(cimag)]
pub const ROWS: &[Row] = &[
    Row([ZERO.neg(), LARGE.neg()], [LARGE.neg(), NAN], [false, false]),
    Row([ZERO, LARGE.neg()], [LARGE.neg(), NAN], [false, false]),
    Row([ZERO.neg(), LARGE], [LARGE, NAN], [false, false]),
    Row([ZERO, LARGE], [LARGE, NAN], [false, false]),
    Row([LARGE.neg(), INF.neg()], [INF.neg(), NAN], [false, false]),
    Row([LARGE, INF.neg()], [INF.neg(), NAN], [false, false]),
    Row([LARGE.neg(), INF], [INF, NAN], [false, false]),
    Row([LARGE, INF], [INF, NAN], [false, false]),
    Row([INF.neg(), LARGE.neg()], [LARGE.neg(), NAN], [false, false]),
    Row([INF, LARGE.neg()], [LARGE.neg(), NAN], [false, false]),
    Row([INF.neg(), LARGE], [LARGE, NAN], [false, false]),
    Row([INF, LARGE], [LARGE, NAN], [false, false]),
    Row([INF.neg(), INF.neg()], [INF.neg(), NAN], [false, false]),
    Row([INF, INF.neg()], [INF.neg(), NAN], [false, false]),
    Row([INF.neg(), INF], [INF, NAN], [false, false]),
    Row([INF, INF], [INF, NAN], [false, false]),
    Row([NAN, LARGE.neg()], [LARGE.neg(), NAN], [false, false]),
    Row([NAN, LARGE], [LARGE, NAN], [false, false]),
    Row([LARGE.neg(), NAN], [NAN, NAN], [false, false]),
    Row([LARGE, NAN], [NAN, NAN], [false, false]),
    Row([NAN, INF.neg()], [INF.neg(), NAN], [false, false]),
    Row([NAN, INF], [INF, NAN], [false, false]),
    Row([INF.neg(), NAN], [NAN, NAN], [false, false]),
    Row([INF, NAN], [NAN, NAN], [false, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(clog)]
pub const ROWS: &[Row] = &[
    Row([ZERO.neg(), ZERO], [INF.neg(), PI], [false, false]),
    Row([ZERO, ZERO], [INF.neg(), ZERO], [false, false]),
    Row([LARGE, INF], [INF, PI_2], [false, false]),
    Row([ZERO, INF], [INF, PI_2], [false, false]),
    Row([LARGE.neg(), INF], [INF, PI_2], [false, false]),
    Row([LARGE, NAN], [NAN, NAN], [false, false]),
    Row([ZERO, NAN], [NAN, NAN], [false, false]),
    Row([LARGE.neg(), NAN], [NAN, NAN], [false, false]),
    Row([INF.neg(), ZERO], [INF, PI], [false, false]),
    Row([INF, ZERO], [INF, ZERO], [false, false]),
    Row([INF.neg(), LARGE], [INF, PI], [false, false]),
    Row([INF, LARGE], [INF, ZERO], [false, false]),
    Row([INF.neg(), INF], [INF, PI_3_4], [false, false]),
    Row([INF, INF], [INF, PI_4], [false, false]),
    Row([INF.neg(), NAN], [INF, NAN], [false, false]),
    Row([INF, NAN], [INF, NAN], [false, false]),
    Row([NAN, ZERO], [NAN, NAN], [false, false]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([NAN, INF], [INF, NAN], [false, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(conj)]
pub const ROWS: &[Row] = &[
    Row([LARGE, LARGE], [LARGE, LARGE.neg()], [false, false]),
    Row([LARGE, LARGE.neg()], [LARGE, LARGE], [false, false]),
    Row([LARGE.neg(), LARGE], [LARGE.neg(), LARGE.neg()], [false, false]),
    Row([LARGE.neg(), LARGE.neg()], [LARGE.neg(), LARGE], [false, false]),
    Row([LARGE, ZERO], [LARGE, ZERO.neg()], [false, false]),
    Row([LARGE, ZERO.neg()], [LARGE, ZERO], [false, false]),
    Row([LARGE.neg(), ZERO], [LARGE.neg(), ZERO.neg()], [false, false]),
    Row([LARGE.neg(), ZERO.neg()], [LARGE.neg(), ZERO], [false, false]),
    Row([LARGE, INF], [LARGE, INF.neg()], [false, false]),
    Row([LARGE, INF.neg()], [LARGE, INF], [false, false]),
    Row([LARGE.neg(), INF], [LARGE.neg(), INF.neg()], [false, false]),
    Row([LARGE.neg(), INF.neg()], [LARGE.neg(), INF], [false, false]),
    Row([LARGE, NAN], [LARGE, NAN.neg()], [false, false]),
    Row([LARGE, NAN.neg()], [LARGE, NAN], [false, false]),
    Row([LARGE.neg(), NAN], [LARGE.neg(), NAN.neg()], [false, false]),
    Row([LARGE.neg(), NAN.neg()], [LARGE.neg(), NAN], [false, false]),
];

#[cfg(cproj)]
pub const ROWS: &[Row] = &[
    Row([INF.neg(), LARGE.neg()], [INF, ZERO.neg()], [false, false]),
    Row([INF, LARGE.neg()], [INF, ZERO.neg()], [false, false]),
    Row([INF.neg(), LARGE], [INF, ZERO], [false, false]),
    Row([INF, LARGE], [INF, ZERO], [false, false]),
    Row([INF.neg(), INF.neg()], [INF, ZERO.neg()], [false, false]),
    Row([INF, INF.neg()], [INF, ZERO.neg()], [false, false]),
    Row([INF.neg(), INF], [INF, ZERO], [false, false]),
    Row([INF, INF], [INF, ZERO], [false, false]),
    Row([INF.neg(), NAN.neg()], [INF, ZERO.neg()], [false, false]),
    Row([INF, NAN.neg()], [INF, ZERO.neg()], [false, false]),
    Row([INF.neg(), NAN], [INF, ZERO], [false, false]),
    Row([INF, NAN], [INF, ZERO], [false, false]),
    Row([NAN.neg(), INF.neg()], [INF, ZERO.neg()], [false, false]),
    Row([NAN, INF.neg()], [INF, ZERO.neg()], [false, false]),
    Row([NAN.neg(), INF], [INF, ZERO], [false, false]),
    Row([NAN, INF], [INF, ZERO], [false, false]),
    Row([LARGE.neg(), LARGE.neg()], [LARGE.neg(), LARGE.neg()], [false, false]),
    Row([LARGE.neg(), LARGE], [LARGE.neg(), LARGE], [false, false]),
    Row([LARGE, LARGE.neg()], [LARGE, LARGE.neg()], [false, false]),
    Row([LARGE, LARGE], [LARGE, LARGE], [false, false]),
    Row([NAN, LARGE.neg()], [NAN, LARGE.neg()], [false, false]),
    Row([NAN, LARGE], [NAN, LARGE], [false, false]),
    Row([LARGE.neg(), NAN], [LARGE.neg(), NAN], [false, false]),
    Row([LARGE, NAN], [LARGE, NAN], [false, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(creal)]
pub const ROWS: &[Row] = &[
    Row([ZERO.neg(), LARGE.neg()], [ZERO.neg(), NAN], [false, false]),
    Row([ZERO, LARGE.neg()], [ZERO, NAN], [false, false]),
    Row([ZERO.neg(), LARGE], [ZERO.neg(), NAN], [false, false]),
    Row([ZERO, LARGE], [ZERO, NAN], [false, false]),
    Row([LARGE.neg(), INF.neg()], [LARGE.neg(), NAN], [false, false]),
    Row([LARGE, INF.neg()], [LARGE, NAN], [false, false]),
    Row([LARGE.neg(), INF], [LARGE.neg(), NAN], [false, false]),
    Row([LARGE, INF], [LARGE, NAN], [false, false]),
    Row([INF.neg(), LARGE.neg()], [INF.neg(), NAN], [false, false]),
    Row([INF, LARGE.neg()], [INF, NAN], [false, false]),
    Row([INF.neg(), LARGE], [INF.neg(), NAN], [false, false]),
    Row([INF, LARGE], [INF, NAN], [false, false]),
    Row([INF.neg(), INF.neg()], [INF.neg(), NAN], [false, false]),
    Row([INF, INF.neg()], [INF, NAN], [false, false]),
    Row([INF.neg(), INF], [INF.neg(), NAN], [false, false]),
    Row([INF, INF], [INF, NAN], [false, false]),
    Row([NAN, LARGE.neg()], [NAN, NAN], [false, false]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([LARGE.neg(), NAN], [LARGE.neg(), NAN], [false, false]),
    Row([LARGE, NAN], [LARGE, NAN], [false, false]),
    Row([NAN, INF.neg()], [NAN, NAN], [false, false]),
    Row([NAN, INF], [NAN, NAN], [false, false]),
    Row([INF.neg(), NAN], [INF.neg(), NAN], [false, false]),
    Row([INF, NAN], [INF, NAN], [false, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(csin)]
pub const ROWS: &[Row] = &[
    Row([ZERO, ZERO], [ZERO, ZERO], [false, false]),
    Row([ZERO, INF], [ZERO, INF], [false, false]),
    Row([ZERO, NAN], [ZERO, NAN], [false, false]),
    Row([LARGE, INF], [INF.neg(), INF], [false, false]),
    Row([LARGE, NAN], [NAN, NAN], [false, false]),
    Row([INF.neg(), ZERO], [NAN, ZERO], [false, true]),
    Row([INF.neg(), LARGE], [NAN, NAN], [false, false]),
    Row([INF.neg(), INF], [NAN, INF], [false, true]),
    Row([INF.neg(), NAN], [NAN, NAN], [false, false]),
    Row([NAN, ZERO], [NAN, ZERO], [false, true]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([NAN, INF], [NAN, INF], [false, true]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(csinh)]
pub const ROWS: &[Row] = &[
    Row([ZERO, ZERO], [ZERO, ZERO], [false, false]),
    Row([ZERO, INF], [ZERO, NAN], [true, false]),
    Row([ZERO, NAN], [ZERO, NAN], [true, false]),
    Row([LARGE, INF], [NAN, NAN], [false, false]),
    Row([LARGE, NAN], [NAN, NAN], [false, false]),
    Row([INF, ZERO], [INF, ZERO], [false, false]),
    Row([INF, LARGE], [INF, INF.neg()], [false, false]),
    Row([INF, INF], [INF, NAN], [true, false]),
    Row([INF, NAN], [INF, NAN], [true, false]),
    Row([NAN, ZERO], [NAN, ZERO], [false, false]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([NAN, INF], [NAN, NAN], [false, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(csqrt)]
pub const ROWS: &[Row] = &[
    Row([ZERO, ZERO], [ZERO, ZERO], [false, false]),
    Row([ZERO.neg(), ZERO], [ZERO, ZERO], [false, false]),
    Row([LARGE, INF], [INF, INF], [false, false]),
    Row([LARGE.neg(), INF], [INF, INF], [false, false]),
    Row([LARGE, NAN], [NAN, NAN], [false, false]),
    Row([LARGE.neg(), NAN], [NAN, NAN], [false, false]),
    Row([INF.neg(), ZERO], [ZERO, INF], [false, false]),
    Row([INF, ZERO], [INF, ZERO], [false, false]),
    Row([INF.neg(), LARGE], [ZERO, INF], [false, false]),
    Row([INF, LARGE], [INF, ZERO], [false, false]),
    Row([INF.neg(), NAN], [NAN, INF], [false, true]),
    Row([INF, NAN], [INF, NAN], [false, false]),
    Row([NAN, ZERO], [NAN, NAN], [false, false]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([NAN, INF], [INF, INF], [false, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(ctan)]
pub const ROWS: &[Row] = &[
    Row([ZERO, ZERO], [ZERO, ZERO], [false, false]),
    Row([ZERO, INF], [ZERO, ONE], [false, false]),
    Row([ZERO, NAN], [ZERO, NAN], [false, false]),
    Row([LARGE, NAN], [NAN, NAN], [false, false]),
    Row([LARGE, INF], [ZERO.neg(), ONE], [false, false]),
    Row([INF, LARGE], [NAN, NAN], [false, false]),
    Row([INF, INF], [ZERO, ONE], [true, false]),
    Row([INF, NAN], [NAN, NAN], [false, false]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([NAN, INF], [ZERO, ONE], [true, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
];

#[cfg(ctanh)]
pub const ROWS: &[Row] = &[
    Row([ZERO, ZERO], [ZERO, ZERO], [false, false]),
    Row([LARGE, INF], [NAN, NAN], [false, false]),
    Row([LARGE, NAN], [NAN, NAN], [false, false]),
    Row([INF, LARGE], [ONE, ZERO.neg()], [false, false]),
    Row([INF, INF], [ONE, ZERO], [false, true]),
    Row([INF, NAN], [ONE, ZERO], [false, true]),
    Row([NAN, ZERO], [NAN, ZERO], [false, false]),
    Row([NAN, LARGE], [NAN, NAN], [false, false]),
    Row([NAN, INF], [NAN, NAN], [false, false]),
    Row([NAN, NAN], [NAN, NAN], [false, false]),
    Row([INF, ZERO], [ONE, ZERO], [false, false]),
    Row([INF, PI_4], [ONE, ZERO], [false, false]),
    Row([INF, PI_2], [ONE, ZERO], [false, false]),
    Row([INF, PI_3_4], [ONE, ZERO.neg()], [false, false]),
    Row([INF, PI], [ONE, ZERO], [false, false]),
    Row([INF, PI_3_2], [ONE, ZERO], [false, false]),
    Row([INF, PI_4_2], [ONE, ZERO], [false, false]),
    Row([INF, PI_5_2], [ONE, ZERO], [false, false]),
];
